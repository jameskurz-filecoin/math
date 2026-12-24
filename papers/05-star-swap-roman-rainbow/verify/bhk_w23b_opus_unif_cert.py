#!/usr/bin/env python3
"""Wave 23B certificate: tau_k(G)tau_k(H) <= C k|D| + |U| for EVERY real k>=1 (default C=51/20).   usage: unif_cert.py [C] [n] [near]
y=s/k is the relative cell size; for y>1, |T| is floor(y) or floor(y)+1 with mean y, phi_y(x)=E x^|T|.  Need G(y)=y on [0,1] and
   phi_y(1-r/y) <= G(y)-G(r) for 0<=r<y, y>1;   sup G <= C-1.
r<=1 follows from r=1 (phi_y(1-r/y)+r is nondecreasing in r on [0,1]).  G is piecewise linear and nondecreasing on nodes y_0=1<...<y_N=Y.
phi_y(x) decreases in y, phi_y(x)/x increases in x.  Integers scaled by 2^28, rounded up.
 near (y-r<=delta): slope of G on cell j >= phi_{y_{j-1}}(delta/y_{j-1})/delta (this bound decreases along the grid, so it also covers later y);
 far (y in cell j, r in cell i, cells more than the near zone apart): G(y_{j-1}) >= G(y_i)+phi_{y_{j-1}}(1-y_{i-1}/y_j).
 y>Y: G(y)=C-1-A/y;  (i) G(r)+e^{-r}<=C-1-A/Y for r<=Y;  (ii) Y e^{2-Y}<=A."""
import sys,time,numpy as np
from fractions import Fraction as F
C=F(sys.argv[1]) if len(sys.argv)>1 else F(51,20); n=int(sys.argv[2]) if len(sys.argv)>2 else 3000; t0=time.time()
E=28; ONE=1<<E; assert 21<<(2*E) < 1<<63; up=lambda x:-((-x.numerator*ONE)//x.denominator)
# nodes are integers /2^E; the step grows from h to 2h on [1,2] and is 2h afterwards; integers 1,2,3,.. are nodes
Y=12; nodes=[ONE]; h=ONE//n
while nodes[-1]<Y*ONE:
    y=nodes[-1]; st=min(y*h//ONE,2*h); nx=(y//ONE+1)*ONE; nodes.append(nx if y+st>nx-h//2 else y+st)
y=np.array(nodes,dtype=np.int64); N=len(y)-1; near=int(sys.argv[3]) if len(sys.argv)>3 else 100; delta=near*h
def phi(yl,x):                                       # x int64 array in [0,ONE]; upper bound of phi_{yl}(x)
    f=int(yl>>E); p=int(yl-(f<<E)); z=np.full_like(x,ONE)
    for _ in range(f): z=((z*x)>>E)+1
    return ((z*(ONE-p)+(((z*x)>>E)+1)*p)>>E)+1
G=np.zeros(N+1,dtype=np.int64); G[0]=ONE; worstjump=0
for j in range(1,N+1):                              # first G(y_{j-1}) must satisfy the far bound for cell j, then extend by the near slope
    lo,hi=int(y[j-1]),int(y[j])
    i=np.arange(1,j)                                 # cells i=1..j-1 with hi-y_{i-1}>delta : not covered by the near bound
    i=i[hi-y[i-1]>delta]
    if len(i):
        x=ONE-(y[i-1]*ONE)//hi; need=int((G[i]+phi(lo,x)).max())
        if need>G[j-1]:                              # raise G at y_{j-1} (keeps all earlier constraints: they only bound G(y_{j-1}) from below; later ones use the new value)
            assert i.max()<j-1; worstjump=max(worstjump,need-int(G[j-1])); G[j-1]=need
    d=np.array([-((-delta*ONE)//lo)],dtype=np.int64); ph=int(phi(lo,d)[0])
    G[j]=G[j-1]-((-ph*(hi-lo))//delta)+1
def em(r):                                           # upper bound of e^{-r}, r=int/2^E : 1/(sum of Taylor terms)
    q=F(int(r),ONE); s=t=F(1)
    for m in range(1,60):
        t=F(int(t*q/m*2**80),2**80); s+=t
    return up(1/s)
A=F(1,1000); Gb=C-1; GB=(Gb.numerator*ONE)//Gb.denominator
m1=min(GB-up(A/Y)-int(G[j])-em(y[j-1]) for j in range(1,N+1)); m0=GB-up(A/Y)-int(G.max())
e18=em((Y-2)*ONE); ok=m0>=0 and m1>=0 and Y*e18<=(A.numerator*ONE)//A.denominator
r1=min(GB-up(A/Y)-ONE-em(ONE),1<<60)
print(f'every real k>=1: C={C} ({float(C)}), rainbow constant {C+1}-1/k: {"VERIFIED" if ok and r1>=0 else "NOT verified"}; {N} cells, sup G on [1,{Y}] {int(G.max())/ONE:.5f}, margins {m0/ONE:.5f} {m1/ONE:.5f}, largest repair {worstjump/ONE:.2e}, {time.time()-t0:.0f}s'); assert ok and r1>=0
