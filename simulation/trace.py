"""Six total concentrations. Time variable tau = e*c1*time. Fixed illustrative case."""
from fractions import Fraction as R
import csv,math,sys
from pathlib import Path
q,d,L=R(1,4),R(3,4),R(3)
k,K=R(1),R(32)
J=d*L/q
H=(1-q)*J
T=1+J+L
low,high=R(15),R(212)
delta=R(1,10000)
scale=R(1,1000)
cap=R(1,100)
r0=R(4999,5000)
end=48
def require(ok,message):
    if not ok: raise ArithmeticError(message)
def state(r,e):
    F=13-12*r
    return [9*r*(e+1/F),3*r*(e+32/F),r*H*e+r/(2-r)]
def certificate():
    require((q,d,k,K,J,L,H,T,low,high,delta,scale,cap,r0)==
        (R(1,4),R(3,4),1,32,9,3,R(27,4),13,15,212,R(1,10000),R(1,1000),R(1,100),R(4999,5000)),'case')
    require(0<q<d and 0<scale<=cap and 0<low<high and low*d<q*(K+low),'test')
    require(2*sum(state(r0,cap))<high==2*sum(state(R(1),R(0))),'load')
    F=13-12*r0
    def enclosure(t):
        D0,D1=K/F,K+cap
        B0,B1=K*L*r0/F**2,K*L
        C0,C1=2/H/(2-r0)**2,cap+2/H
        lo=(q+d+t*D0)/(d+t*(D1+B1))
        hi=(q+d+t*D1)/(d+t*(D0+B0))
        return (t/F+1-d+(d+t*r0*J/F**2)*lo-(1-q)/(1+t*C0),
                t*(cap+1)+1-d+(d+t*J)*hi-(1-q)/(1+t*C1))
    a,b=R(1,32),R(1,16)
    left,right=enclosure(a)[1],enclosure(b)[0]
    require(left<0<right,'uniform mode signs')
    return a,b,left,right
def bisect(fn,lo,hi):
    require(fn(lo)<=0<=fn(hi),'bracket')
    for _ in range(64):
        mid=(lo+hi)/2
        if fn(mid)>0: hi=mid
        else: lo=mid
    return (lo+hi)/2
E=float(scale)
def equilibrium(total):
    require(total in (float(low),float(high)),'total')
    r=bisect(lambda r:2*sum(state(r,E))-total,0.,1.)
    return state(r,E)*2
def flux(x,y,z):
    require(min(x,y,z)>=0,'negative state')
    f=bisect(lambda s:s+x*s/(1+E*s)+y*s/(32+E*s)-13,0.,13.)
    b=1+z-E*13.5
    g=27/(math.sqrt(b*b+54*E)+b)
    return x*f/(1+E*f),.75*y*f/(32+E*f),z*g/(1+E*g)
Q=float(q)
def rhs(u):
    a,b,c=flux(*u[:3])
    f,g,h=flux(*u[3:])
    return [c+g-a,Q*a-b,(1-Q)*a-c,h+b-f,Q*f-g,(1-Q)*f-h]
def add(u,f,h):return [x+h*y for x,y in zip(u,f)]
def solve(total,n):
    ref=equilibrium(float(total))
    require(max(map(abs,rhs(ref)))<1e-10,'steady')
    u=ref.copy()
    for i,sgn in [(0,1),(3,-1)]: u[i]*=1+sgn*float(delta)
    h=1/n
    rows=[]
    for j in range(end*n+1):
        if j%(n//4)==0:
            require(abs(sum(u)-float(total))<1e-10*float(total),'mass')
            dist=sum(abs(x-y) for x,y in zip(u,ref))/float(total)
            rows.append([j*h,dist,*u])
        if j==end*n: break
        a=rhs(u);b=rhs(add(u,a,h/2));c=rhs(add(u,b,h/2));f=rhs(add(u,c,h))
        u=add(u,[i+2*j+2*l+m for i,j,l,m in zip(a,b,c,f)],h/6)
    return rows
def main(out):
    a,b,r1,r2=certificate()
    out.mkdir(exist_ok=True,parents=True)
    print('exact',low,high,r1,r2)
    for name,total in [('low',low),('high',high)]:
        rows=solve(total,64)
        with (out/(name+'.csv')).open('w',newline='') as f:
            w=csv.writer(f,lineterminator='\n')
            w.writerow(['tau','distance','x1','y1','z1','x2','y2','z2'])
            w.writerows(rows)
        print(name, rows[0],rows[-1],max(r[1] for r in rows))
if __name__=='__main__': main(Path(sys.argv[1]))
