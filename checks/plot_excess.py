from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
plt.rcParams.update({'font.size':11.5,'axes.labelsize':11.5,
                     'xtick.labelsize':11.5,'ytick.labelsize':11.5})

root=Path(__file__).resolve().parents[1]
out=root/'manuscript/figures'
out.mkdir(parents=True,exist_ok=True)
b=np.linspace(0,1,801)
g=np.maximum((2-b)/4,(4-3*b)/7)
old=np.maximum((2-b)/4,2*(1-b)/3)
a=2*np.log2(3)/7
fig,ax=plt.subplots(figsize=(6.4,2.85),layout='constrained')
ax.plot(b,g,color='#143D66',lw=2,label=r'Uniform excess bound $g(\beta)$')
ax.plot(b,old,color='#87929C',lw=1.2,ls=':',label='Single-bin bound')
ax.axhline(a,color='#9A5923',lw=1.5,ls='--',label='Signed ESS via 7-SUM')
ax.fill_between(b,g,a,where=g<a,color='#D8E5ED',alpha=.7)
ax.axvline(1/6,color='#596872',lw=1,ls='--',alpha=.65)
ax.plot([1/6],[.5],marker='o',ms=4,color='#143D66')
ax.annotate(r'PESS crossover $\beta=1/6$',(1/6,.5),xytext=(.025,.37),fontsize=11.5,
            arrowprops={'arrowstyle':'-','color':'#596872','lw':.8})
ax.plot([.4],[.4],marker='o',ms=4,color='#143D66')
ax.annotate(r'$\beta=2/5$',(.4,.4),xytext=(.43,.355),fontsize=11.5)
ax.set(xlim=(0,1),ylim=(.225,.70),xlabel=r'Excess scale $\beta$ for $\Delta\geq 2^{\beta m}$',ylabel=r'Time exponent in $m$')
ax.spines[['top','right']].set_visible(False)
ax.grid(axis='y',alpha=.16)
ax.legend(frameon=False,fontsize=11.5,loc='upper right')
fig.savefig(out/'excess_spectrum.pdf')
fig.savefig(out/'excess_spectrum.png',dpi=180)
plt.close(fig)
