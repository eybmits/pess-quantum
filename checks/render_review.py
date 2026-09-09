"""Render each page and make contact sheets for visual inspection."""
from pathlib import Path
import subprocess
from PIL import Image,ImageOps,ImageDraw

root=Path(__file__).resolve().parents[1]
dest=root/'visual_review'
dest.mkdir(exist_ok=True)
for name in ['PESS_Quantum_Paper','PESS_Supplementary_Information']:
    pages=dest/name
    pages.mkdir(exist_ok=True)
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
