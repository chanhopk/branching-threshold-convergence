"""Regenerate print values and vector polyline from the archived grid."""
from pathlib import Path
from math import log10,isfinite
from fractions import Fraction
import csv,sys,tempfile
from trace import q,d,k,K,L,J,H,low,high,T,delta,end,certificate,require,main,scale,cap,r0,solve

def data(path):
    with path.open() as f:
        r=csv.reader(f)
        require(next(r)==['tau','distance','x1','y1','z1','x2','y2','z2'],'columns')
        a=[list(map(float,line)) for line in r]
    require(len(a)==4*end+1 and all(len(row)==8 and row[0]==i/4 and min(row[1:])>0 and all(map(isfinite,row)) for i,row in enumerate(a)),'bad grid')
    return a

def latex(v):
    v=Fraction(v)
    return str(v.numerator) if v.denominator==1 else str(v.numerator)+'/'+str(v.denominator)
def make(base):
    a,b,r1,r2=certificate()
    nums={'retainval':q,'ratioval':d,'scaleval':L,'affval':k,'poolval':T,'privateval':2*H,'lowval':low,'highval':high,'leftval':a,'rightval':b,'cutval':q*K/(d-q),'firstcomplex':J,'privatecomplex':H,'afftwo':K,'poolscale':scale,'maxscale':cap,'rmin':r0,'allpools':2*(T+2*H),'ratiofrac':2*(T+2*H)*scale/low,'offsetval':delta,'lastval':end,'stepval':Fraction(1,64)}
    lines=['\\newcommand{\\'+name+'}{'+latex(v)+'}' for name,v in nums.items()]
    lines.append(r'\newcommand{\refineval}{10^{-11}}')
    for name,total in [('low',low),('high',high)]:
        pts=data(base/(name+'.csv'))
        require(all(abs(sum(row[2:])-float(total)) < 1e-10*float(total) for row in pts),'mass')
        require(all(-12<log10(row[1])<0 for row in pts),'axis')
        path=' '.join('(%g,%.7f)'%(row[0],log10(row[1])+12) for row in pts)
        lines.append('\\newcommand{\\'+name+'curve}{'+path+'}')
    return '\n'.join(lines)+'\n'
if __name__=='__main__':
    base=Path(__file__).resolve().parent
    if sys.argv[1:]==['generate']:
        (base/'values.tex').write_text(make(base))
    elif sys.argv[1:]==['verify']:
        require((base/'values.tex').read_text()==make(base),'print data changed')
        with tempfile.TemporaryDirectory() as tmp:
            main(Path(tmp))
            for name in ['low','high']:
                finer=solve(low if name=='low' else high,128)
                grid=data(base/(name+'.csv'))
                require(len(finer)==len(grid) and all(x[0]==y[0] and abs(x[1]-y[1])<1e-11 for x,y in zip(grid,finer)),'step refinement')
                p=name+'.csv'
                for r,s in zip(data(base/p),data(Path(tmp)/p)):
                    require(all(abs(x-y)<=1e-10*max(1,abs(y)) for x,y in zip(r,s)),'site discrepancy')
                    require(abs(r[1]-s[1])<=1e-3*s[1],'log scale discrepancy')
        print('Finite illustration replay passed.')
    else: raise SystemExit('expected generate or verify')
