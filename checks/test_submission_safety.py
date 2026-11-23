"""Negative controls for accidentally disclosing private source material.

These fixtures cover leaks invisible in the rendered paper and nearby files
that must never be swept into an anonymous source archive. They do not test
mathematical claims or establish complete anonymity.
"""
from pathlib import Path
import hashlib
import json
import tempfile
import unittest
from unittest.mock import patch
from pypdf import PdfWriter
from pypdf.generic import DictionaryObject, NameObject, DecodedStreamObject
from document_utils import CLASS_ASSETS, TEMPLATE_ASSETS, build_differences, pdf_anonymity_findings
from package_sources import collect_source_files


class SubmissionSafety(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.manuscript = self.root/'manuscript'
        self.manuscript.mkdir()
        (self.manuscript/'template').mkdir()
        (self.root/'build').mkdir()
        (self.manuscript/'PESS_Complete_Paper.tex').write_text(
            r'\documentclass[10pt,a4paper]{article}' + '\n' +
            r'\input{frame}\input{body}\bibliographystyle{plainurl}\bibliography{references}' + '\n')
        (self.manuscript/'frame.tex').write_text(r'\author{Markus Baumann}' + '\n')
        (self.manuscript/'frame-icalp.tex').write_text(r'\author{Anonymous author(s)}' + '\n')
        (self.manuscript/'body.tex').write_text('Anonymous research text.\n')
        (self.manuscript/'references.bib').write_text('@misc{public, title={Public source}}\n')
        for variant in ('icalp', 'arxiv'):
            (self.root/'build'/variant).mkdir()
            (self.root/'build'/variant/'main.bbl').write_text(r'\begin{thebibliography}{1}\end{thebibliography}')
        files = {}
        for name in (*TEMPLATE_ASSETS, 'LICENSE.md'):
            relative = 'template/LICENSE.md' if name == 'LICENSE.md' else name
            data = ('upstream fixture ' + name).encode()
            (self.manuscript/relative).write_bytes(data)
            files[name] = hashlib.sha256(data).hexdigest()
        (self.manuscript/'template/UPSTREAM.json').write_text(json.dumps({
            'release': 'v2021.1.3', 'files': files}))

    def tearDown(self):
        self.temporary.cleanup()

    def test_builds_differ_in_the_author_file_alone(self):
        anonymous, _ = collect_source_files(self.root)
        named, _ = collect_source_files(self.root, variant='arxiv')
        self.assertEqual(set(anonymous) - set(CLASS_ASSETS), set(named))
        self.assertEqual([n for n in named if anonymous[n] != named[n]], ['frame.tex'])
        self.assertEqual(anonymous['frame.tex'], (self.manuscript/'frame-icalp.tex').read_bytes())
        self.assertIn(b'Markus Baumann', named['frame.tex'])

    def test_author_named_outside_the_author_file_is_rejected_in_both_builds(self):
        (self.manuscript/'body.tex').write_text('Text by Markus Baumann.\n')
        for variant in ('icalp', 'arxiv'):
            with self.assertRaisesRegex(ValueError, 'Identity leak'):
                collect_source_files(self.root, variant=variant)

    def test_anonymous_author_file_cannot_name_the_author(self):
        (self.manuscript/'frame-icalp.tex').write_text(r'\author{M. Baumann}' + '\n')
        with self.assertRaisesRegex(ValueError, 'Identity leak'):
            collect_source_files(self.root)

    def test_numbering_comparison_detects_any_difference(self):
        label = r'\newlabel{thm:a}{{1.1}{2}{Theorem}{theorem.1.1}{}}' + '\n'
        cite = r'\bibcite{KEY}{7}' + '\n'
        self.assertEqual(build_differences(label + cite, label.replace('{2}', '{9}') + cite), [])
        self.assertTrue(build_differences(label + cite, label.replace('1.1', '1.2') + cite))
        self.assertTrue(build_differences(label + cite, label + cite.replace('{7}', '{8}')))
        self.assertTrue(build_differences(label + cite, label))
        self.assertTrue(build_differences('', ''))

    def test_source_comments_cannot_leak_author(self):
        (self.manuscript/'body.tex').write_text('Text.\n% Contact Markus Baumann\n')
        with self.assertRaisesRegex(ValueError, 'Identity leak'):
            collect_source_files(self.root)

    def test_bibliography_notes_and_built_bbl_are_scanned(self):
        for target in (self.manuscript/'references.bib', self.root/'build/icalp/main.bbl'):
            original = target.read_bytes()
            target.write_text('Hidden note: https://github.com/eybmits/pess-quantum\n')
            with self.assertRaisesRegex(ValueError, 'Identity leak'):
                collect_source_files(self.root)
            target.write_bytes(original)

    def test_neighboring_files_are_not_packaged(self):
        (self.manuscript/'private-notes.tex').write_text('Markus Baumann\n')
        (self.manuscript/'author-version.pdf').write_bytes(b'private author PDF')
        (self.manuscript/'extra.png').write_bytes(b'private picture')
        files, _ = collect_source_files(self.root)
        self.assertEqual({n for n in files if n.endswith('.pdf')}, {n for n in CLASS_ASSETS if n.endswith('.pdf')})
        self.assertNotIn('frame-icalp.tex', files)
        self.assertNotIn('private-notes.tex', files)
        self.assertNotIn('extra.png', files)
        self.assertNotIn('template/UPSTREAM.json', files)

    def test_dependency_cannot_escape_source_directory(self):
        (self.root/'outside.tex').write_text('Private outside source.')
        for command in (r'\input{../outside}', r'\bibliography{../outside}'):
            (self.manuscript/'body.tex').write_text(command)
            with self.assertRaisesRegex(ValueError, 'escapes'):
                collect_source_files(self.root)

    def test_symlink_dependency_cannot_escape_source_directory(self):
        outside = self.root/'outside.tex'
        outside.write_text('Private outside source.')
        (self.manuscript/'leak.tex').symlink_to(outside)
        (self.manuscript/'body.tex').write_text(r'\input{leak}')
        with self.assertRaisesRegex(ValueError, 'escapes'):
            collect_source_files(self.root)

    def test_pdf_metadata_and_link_targets_are_checked(self):
        class Object(dict):
            def get_object(self):
                return self

        class Page(Object):
            def extract_text(self):
                return 'Anonymous author. Public manuscript.'

        class Reader:
            metadata = {'/Author': 'Markus Baumann'}
            pages = [Page({'/Annots': [Object({'/A': Object({
                '/URI': 'https://github.com/eybmits/pess-quantum'})})]})]

        findings = pdf_anonymity_findings(Reader())
        self.assertIn('author_name', findings)
        self.assertIn('account_or_private_repository', findings)

    def write_figure(self, *, author='', text='Public diagram'):
        """A real one-page PDF so figure identity checks exercise extraction."""
        path = self.manuscript/'figures/balance.pdf'
        path.parent.mkdir(exist_ok=True)
        writer = PdfWriter()
        page = writer.add_blank_page(width=200, height=100)
        font = DictionaryObject({NameObject('/Type'): NameObject('/Font'),
                                 NameObject('/Subtype'): NameObject('/Type1'),
                                 NameObject('/BaseFont'): NameObject('/Helvetica')})
        page[NameObject('/Resources')] = DictionaryObject({NameObject('/Font'):
            DictionaryObject({NameObject('/F1'): writer._add_object(font)})})
        stream = DecodedStreamObject()
        stream.set_data(f'BT /F1 10 Tf 10 20 Td ({text}) Tj ET'.encode())
        page[NameObject('/Contents')] = writer._add_object(stream)
        writer.add_metadata({'/Author': author})
        with path.open('wb') as output:
            writer.write(output)
        return path

    @patch("document_utils.FIGURE_ASSETS", frozenset({"figures/balance.pdf"}))
    @patch("package_sources.FIGURE_ASSETS", frozenset({"figures/balance.pdf"}))
    def test_only_requested_anonymous_figure_is_packaged(self):
        figure = self.write_figure()
        (self.manuscript/'figures/private.tex').write_text('Private figure source')
        (self.manuscript/'body.tex').write_text(r'\includegraphics[width=.8\linewidth]{figures/balance.pdf}')
        files, _ = collect_source_files(self.root)
        self.assertEqual(files['figures/balance.pdf'], figure.read_bytes())
        self.assertNotIn('figures/private.tex', files)

    def test_nonallowlisted_figure_is_rejected(self):
        (self.manuscript/'body.tex').write_text(r'\includegraphics{private-figure.pdf}')
        with self.assertRaisesRegex(ValueError, 'Nonallowlisted figure'):
            collect_source_files(self.root)

    def test_inline_drawing_requires_selected_source(self):
        (self.manuscript/'body.tex').write_text(r'\begin{tikzpicture}\end{tikzpicture}')
        with self.assertRaisesRegex(ValueError, 'Unapproved inline drawing'):
            collect_source_files(self.root)
        with patch('document_utils.INLINE_FIGURE_SOURCES', frozenset({'body.tex'})):
            files, _ = collect_source_files(self.root)
            self.assertIn('body.tex', files)

    @patch("document_utils.FIGURE_ASSETS", frozenset({"figures/balance.pdf"}))
    def test_figure_metadata_and_visible_identity_are_rejected(self):
        (self.manuscript/'body.tex').write_text(r'\includegraphics{figures/balance.pdf}')
        for metadata, visible in (('Markus Baumann', 'Public diagram'), ('', 'Markus Baumann')):
            self.write_figure(author=metadata, text=visible)
            with self.assertRaisesRegex(ValueError, 'Identity leak in figure'):
                collect_source_files(self.root)

    def test_figure_dependency_cannot_escape(self):
        (self.manuscript/'body.tex').write_text(r'\includegraphics{../private.pdf}')
        with self.assertRaisesRegex(ValueError, 'escapes'):
            collect_source_files(self.root)

    def test_allowlisted_figure_symlink_cannot_escape(self):
        (self.manuscript/'figures').mkdir()
        (self.root/'private.pdf').write_bytes(b'private PDF')
        (self.manuscript/'figures/balance.pdf').symlink_to(self.root/'private.pdf')
        (self.manuscript/'body.tex').write_text(r'\includegraphics{figures/balance.pdf}')
        with self.assertRaisesRegex(ValueError, 'escapes'):
            collect_source_files(self.root)


if __name__ == '__main__':
    unittest.main()
