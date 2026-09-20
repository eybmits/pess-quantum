"""Render each page and make contact sheets for visual inspection."""
from pathlib import Path
import argparse
import subprocess
from PIL import Image,ImageOps,ImageDraw

root=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output',type=Path,default=root/'visual_review')
dest=parser.parse_args().output.resolve()
dest.mkdir(parents=True,exist_ok=True)
for name in ['PESS_Quantum_Paper','PESS_Supplementary_Information','PESS_Complete_Paper']:
    pages=dest/name
    pages.mkdir(exist_ok=True)
    for stale in pages.glob('page-*.png'):
        stale.unlink()
    for stale in dest.glob(name+'_sheet_*.jpg'):
        stale.unlink()
    subprocess.run(['pdftoppm','-scale-to','1400','-png',str(root/'build'/(name+'.pdf')),str(pages/'page')],check=True)
    paths=sorted(pages.glob('page-*.png'))
    for start in range(0,len(paths),6):
        sheet=Image.new('RGB',(1260,1815),'#e1e4e8')
        draw=ImageDraw.Draw(sheet)
        for j,p in enumerate(paths[start:start+6]):
            im=Image.open(p).convert('RGB')
            im.thumbnail((600,850))
            x=20+(j%2)*630; y=35+(j//2)*595
            im.thumbnail((595,555))
            sheet.paste(im,(x,y))
            draw.text((x,y-20),name+' / '+p.stem,fill='black')
        sheet.save(dest/(name+'_sheet_'+str(start//6+1)+'.jpg'),quality=90)
print(dest)
