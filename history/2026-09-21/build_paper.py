"""Build the article, supplement and single-file reading version."""
from pathlib import Path
import json
import re
import subprocess

root=Path(__file__).resolve().parent
build=root/'build'
build.mkdir(exist_ok=True)
docs=['PESS_Quantum_Paper','PESS_Supplementary_Information']
# The separate PDFs cross-reference each other's labels. Two complete rounds
# seed and resolve those external labels; latexmk settles internal references.
for name in docs+docs+['PESS_Complete_Paper']:
    with (build/(name+'_console.log')).open('w') as f:
        subprocess.run(['latexmk','-pdf','-interaction=nonstopmode','-halt-on-error',
                        '-outdir=../build',name+'.tex'],cwd=root/'manuscript',
                       stdout=f,stderr=subprocess.STDOUT,check=True)
report={}
for name in docs+['PESS_Complete_Paper']:
    log=(build/(name+'.log')).read_text(errors='replace')
    bad=re.findall(r'^.*(?:Warning|Overfull|undefined|multiply-defined).*$' ,log,re.M)
    if bad: raise RuntimeError(name+':\n'+'\n'.join(bad))
    report[name]={'pdf':str(Path('build')/(name+'.pdf')),
                  'latex_warnings':bad,'compiled':True}
(build/'document_build.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
