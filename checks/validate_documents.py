"""Artifact checks, distinct from the mathematical and Lean proof checks."""
from pathlib import Path
import json,re
from pypdf import PdfReader

root=Path(__file__).resolve().parents[1]
out={}
abstract=(root/'manuscript/abstract.tex').read_text()
abstract=re.sub(r'\$[^$]*\$',' FORMULA ',abstract,flags=re.S)
abstract=re.sub(r'\\(?:begin|end)\{abstract\}','',abstract)
words=abstract.split()
assert 180<=len(words)<=230,len(words)
discussion=(root/'manuscript/discussion.tex').read_text()
discussion=re.sub(r'\$[^$]*\$',' FORMULA ',discussion,flags=re.S)
discussion=re.sub(r'\\[A-Za-z]+\{[^{}]*\}','',discussion)
assert len(discussion.split())<=800,len(discussion.split())
for name in ['PESS_Quantum_Paper','PESS_Supplementary_Information','PESS_Complete_Paper']:
    reader=PdfReader(root/'build'/(name+'.pdf'))
    texts=[p.extract_text() for p in reader.pages]
    text='\n'.join(texts)
    assert '??' not in text,name
    assert 'Lean' in text,name
    if name != 'PESS_Quantum_Paper':
        assert all(c in text for c in ['104','236','340']),name
    assert reader.metadata.title=='Faster Quantum Algorithms for Pigeonhole Equal Subset Sum',name
    for forbidden in ['TODO','FIXME']:
        assert forbidden not in text,(name,forbidden)
    assert all(len(x.strip())>150 for x in texts),name
    assert all(abs(float(p.mediabox.width)-612)<0.1 and
               abs(float(p.mediabox.height)-792)<0.1 for p in reader.pages),name
    if name != 'PESS_Supplementary_Information':
        assert 'Abstract' in texts[0] and '1 Introduction' in texts[1],name
        assert 'Lean' not in texts[0],name
        early=' '.join(' '.join(texts[1:13]).split())
        # The conceptual comparison, concurrent work and main proof must all
        # occur in the first twelve body pages, after the separate title page.
        for required in ['Internal comparison', 'FOCS 2026',
                         'Proof of Theorem 1', 'Proof of Theorem 3']:
            assert required in early,(name,required)
    if name != 'PESS_Supplementary_Information':
        assert 'Bhati' in text and 'Dutta' in text,name
    out[name]={'pages':len(reader.pages),'unresolved_references':False,
               'blank_pages':False,'paper_size':'US Letter',
               'first_twelve_body_pages_checked':name!='PESS_Supplementary_Information',
               'lean_scope_present':True,
               'scoped_lean_count':340 if all(c in text for c in ['104','236','340']) else None}
# Label crosswalk must refer to actual retained LaTeX labels.
labels=set()
for p in (root/'manuscript').glob('*.tex'):
    labels.update(re.findall(r'\\label\{([^}]+)\}',p.read_text()))
out['abstract_words_formula_as_one']=len(words)
out['discussion_words_formula_as_one']=len(discussion.split())
out['manuscript_labels']=sorted(labels)
(root/'checks/document_checks.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='manuscript_labels'},indent=2))
