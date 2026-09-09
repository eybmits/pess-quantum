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
assert len(words)<=150,len(words)
discussion=(root/'manuscript/discussion.tex').read_text()
discussion=re.sub(r'\$[^$]*\$',' FORMULA ',discussion,flags=re.S)
discussion=re.sub(r'\\[A-Za-z]+\{[^{}]*\}','',discussion)
assert 500<=len(discussion.split())<=800,len(discussion.split())
for name in ['PESS_Quantum_Paper','PESS_Supplementary_Information','PESS_Complete_Paper']:
    reader=PdfReader(root/'build'/(name+'.pdf'))
    texts=[p.extract_text() for p in reader.pages]
    text='\n'.join(texts)
    assert '??' not in text,name
    assert '236' in text,name
    for forbidden in ['Bhati','FOCS 2026','Full-text comparison pending','TODO','FIXME']:
        assert forbidden not in text,(name,forbidden)
    assert all(len(x.strip())>150 for x in texts),name
    out[name]={'pages':len(reader.pages),'unresolved_references':False,
               'blank_pages':False,'scoped_lean_count':236}
# Label crosswalk must refer to actual retained LaTeX labels.
labels=set()
for p in (root/'manuscript').glob('*.tex'):
    labels.update(re.findall(r'\\label\{([^}]+)\}',p.read_text()))
out['abstract_words_formula_as_one']=len(words)
out['discussion_words_formula_as_one']=len(discussion.split())
out['manuscript_labels']=sorted(labels)
(root/'checks/document_checks.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='manuscript_labels'},indent=2))
