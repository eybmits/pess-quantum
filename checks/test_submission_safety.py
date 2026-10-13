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
from document_utils import TEMPLATE_ASSETS, pdf_anonymity_findings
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
            r'\documentclass[a4paper,anonymous]{lipics-v2021}' + '\n' +
            r'\input{body}\bibliographystyle{plainurl}\bibliography{references}' + '\n')
        (self.manuscript/'body.tex').write_text('Anonymous research text.\n')
        (self.manuscript/'references.bib').write_text('@misc{public, title={Public source}}\n')
        (self.root/'build/PESS_Complete_Paper.bbl').write_text(r'\begin{thebibliography}{1}\end{thebibliography}')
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

    def test_source_comments_cannot_leak_author(self):
        (self.manuscript/'body.tex').write_text('Text.\n% Contact Markus Baumann\n')
        with self.assertRaisesRegex(ValueError, 'Identity leak'):
            collect_source_files(self.root)

    def test_bibliography_notes_and_built_bbl_are_scanned(self):
        for target in (self.manuscript/'references.bib', self.root/'build/PESS_Complete_Paper.bbl'):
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
        self.assertEqual({n for n in files if n.endswith('.pdf')},
                         {'cc-by.pdf', 'lipics-logo-bw.pdf', 'orcid.pdf'})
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


if __name__ == '__main__':
    unittest.main()
