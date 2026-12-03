"""Evaluate the 1/L coefficient for board sizes N=3L+1+residue, by integer accumulation."""
from pathlib import Path
from fractions import Fraction as F
from math import factorial
from collections import defaultdict

here=Path(__file__).resolve().parent

from verify_menu import ROUTES,PUBLISHED
def weighted_menu(T):
    if T==9:return [(tuple(map(int,s)),w) for s,w in zip(ROUTES,PUBLISHED)]
    lines=(here/("routes-%d.tsv"%T)).read_text().splitlines()
    return [(tuple(map(int,s)),int(w)) for s,w in (l.split() for l in lines if l and l[0].isdigit())]

def coeffs(T, residue=0):
    if residue not in (0, 1, 2):
        raise ValueError("residue must be 0, 1 or 2")
    menus=weighted_menu(T);total=sum(w for route,w in menus)**2
    area=defaultdict(lambda:[[0]*3 for _ in range(2)])
    end=defaultdict(lambda:[0,0])
    for ia,(one,wi) in enumerate(menus):
      for ib,(two,wj) in enumerate(menus[:ia+1]):
        pair=wi*wj*(1 if ia==ib else 2)
        tour=[0]*9;row=[0]*3;col=[0]*3
        ua=[2,2,2];vb=[2,2,2];ww=False;D=0
        sq=0;sr=0;sc=0
        for slot,(a,b) in enumerate(zip(one,two)):
            both=bool(a and b)
            if not(a or b):ww=True
            bucket=area[D,both]
            for j in (0,1,2):
                U=ua.copy();V=vb.copy()
                if a and not b and U[a-1]:U[a-1]=2-j
                if b and not a and V[b-1]:V[b-1]=2-j
                A=sum(U);B=sum(V);mass=A*B
                X=2*D+j*both
                if both:
                    i=a-1;k=b-1;q=3*i+k
                    cov=9*(sq+4*tour[q]*j+j*j)-3*(sr+4*row[i]*j+j*j+sc+4*col[k]*j+j*j)+X*X
                    corr=2*sum(g*h for g,h in zip(U,row))+U[i]*j
                    ccol=2*sum(g*h for g,h in zip(V,col))+V[k]*j
                    sampling=8*D+j*j+2*j
                else:
                    cov=9*sq-3*(sr+sc)+X*X
                    corr=2*sum(g*h for g,h in zip(U,row))
                    ccol=2*sum(g*h for g,h in zip(V,col))
                    sampling=8*D
                g=mass*(cov-3*sampling-12*X-72)+36*(B*corr+A*ccol)+2592*(not ww)
                # Padding changes the active-home probabilities and the table mean.
                g += residue * ((12 * X - 144) * mass + 432 * (A + B))
                f=216*mass
                bucket[0][j]+=pair*f
                bucket[1][j]+=pair*g
                if slot+1==T and j==2:
                    end[D+bool(both)][0]+=pair*f
                    end[D+bool(both)][1]+=pair*g
            if both:
                i=a-1;k=b-1;q=3*i+k
                sq+=8*tour[q]+4;sr+=8*row[i]+4;sc+=8*col[k]+4
                tour[q]+=1;row[i]+=1;col[k]+=1;D+=1
            elif a:ua[a-1]=0
            elif b:vb[b-1]=0
    return area,end,7776*total

class I:
    def __init__(self,l,h=None):self.l=F(l);self.h=F(l if h is None else h)
    def __add__(self,v):
        v=iv(v);return I(self.l+v.l,self.h+v.h)
    __radd__=__add__
    def __neg__(self):return I(-self.h,-self.l)
    def __sub__(self,v):return self+-iv(v)
    def __rsub__(self,v):return iv(v)+-self
    def __mul__(self,v):
        v=iv(v);vals=[a*b for a in (self.l,self.h) for b in (v.l,v.h)];return I(min(vals),max(vals))
    __rmul__=__mul__
    def __truediv__(self,v):
        v=iv(v);assert v.l>0;return self*I(1/v.h,1/v.l)
def iv(v):return v if isinstance(v,I) else I(v)
def evaluate(T, residue=0):
    area,end,denom=coeffs(T, residue)
    part=lambda n:sum(F((-1)**k,3**k*factorial(k)) for k in range(n+1))
    z=I(part(37),part(36));power=[I(1)]
    for j in range(T):power.append(power[-1]*z)
    plain=[I(1),I(F(1,2)),I(F(1,3))]
    expints=[3*(1-z)]
    for l in [1,2]:expints.append(3*l*expints[-1]-3*z)
    integrals=[I(0),I(0)]
    for (d,b),table in area.items():
        ints=expints if b else plain
        for l,(p,q,r) in enumerate(table):
            poly=[p,4*q-3*p-r,2*(p-2*q+r)]
            integrals[l]+=power[d]*sum(v*x for v,x in zip(poly,ints))/denom
    end0=sum(power[d]*col[0]/denom for d,col in end.items())
    end1=sum(power[d]*col[1]/denom for d,col in end.items())
    a0=integrals[0]/3
    a1=(integrals[1]+(1-end0)/2)/3-(1+residue)*integrals[0]/9
    r0=a0/(1-end0)
    r1=(a1+r0*end1)/(1-end0)
    # Print decimal bounds rounded outwards to 10 decimal places.
    def show(v):
        scale=10**10
        l=(v.l*scale).__floor__();h=(v.h*scale).__ceil__()
        def fmt(k):return ('-' if k<0 else '')+str(abs(k)//scale)+'.'+str(abs(k)%scale).zfill(10)
        return "["+fmt(l)+", "+fmt(h)+"]"
    print("T",T,"padding",residue,"normalized limit",show(r0),"1/L coefficient",show(r1),
          "additive time correction",show(3*r1),flush=True)
    return r0,r1
if __name__=="__main__":
    for t in [9,12,15,18]:
        for residue in range(3):
            evaluate(t, residue)
