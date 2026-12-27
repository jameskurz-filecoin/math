"""Independent check of c_1 and c_2 in (1.3), without the loop identity.

The numbers a_1,...,a_6 are computed as polynomials in N by classifying all systems
with at most six blocks up to isomorphism.  The formal expansion of the level ratio
in nu = 1/(N-2) then gives the Taylor coefficients of c_1 and c_2 up to q^5.

The interpolation in l uses that the coefficient of nu^r in log rho(K_3) has degree at
most floor((r-1)/2) in l.  This follows from Theorem 9.1 after the substitution
q = 6 l nu^2 / ((1+nu)(1+2nu)).
"""
import itertools, sympy as sp
from fractions import Fraction as F
from math import factorial
from collections import defaultdict
def canon(bl):
    # canonical form by component; refine + brute force over cells
    comps=[];bl=[set(b) for b in bl]
    while bl:
        c=[bl.pop()];vs=set(c[0]);ch=True
        while ch:
            ch=False
            for b in list(bl):
                if b&vs: vs|=b;c.append(b);bl.remove(b);ch=True
        comps.append(cc(frozenset(map(frozenset,c))))
    return tuple(sorted(comps))
memo={}
def cc(c):
    V=sorted(set().union(*c));m={v:i for i,v in enumerate(V)}
    key=tuple(sorted(tuple(sorted(m[v] for v in b)) for b in c))
    if key in memo: return memo[key]
    n=len(V);inc=[[b for b in key if v in b] for v in range(n)]
    def refine(col):
        while 1:
            sig=[(col[v],tuple(sorted(tuple(sorted(col[u] for u in b if u!=v)) for b in inc[v]))) for v in range(n)]
            rk={s:i for i,s in enumerate(sorted(set(sig)))};new=[rk[s] for s in sig]
            if len(rk)==len(set(col)): return new
            col=new
    best=None;cnt=0
    def rec(col):
        nonlocal best,cnt
        col=refine(col)
        cells=defaultdict(list)
        for v in range(n): cells[col[v]].append(v)
        t=[c for c in sorted(cells) if len(cells[c])>1]
        if not t:
            k=tuple(sorted(tuple(sorted(col[v] for v in b)) for b in key))
            if best is None or k<best: best=k;cnt=1
            elif k==best: cnt+=1
            return
        for v in cells[t[0]]:
            rec([2*c+ (1 if u!=v and c==t[0] else 0) for u,c in enumerate(col)])
    rec([0]*n)
    memo[key]=best; aut[best]=cnt
    return best
aut={}
N=sp.symbols('N')
LM=6
level={():1}; polys=[sp.Integer(1)]
def lab(cl):
    o=0;out=[]
    for c in cl:
        n=max(max(b) for b in c)+1
        out+=[tuple(v+o for v in b) for b in c];o+=n
    return out,o
def autg(cl):
    a=1
    for c in set(cl): k=cl.count(c);a*=aut[c]**k*factorial(k)
    return a
cur={()}
import time;t0=time.time()
a=[lambda n:1]
data=[{0:F(1)}]
for l in range(1,LM+1):
    nxt=set()
    for cl in cur:
        bl,n=lab(cl);cov={frozenset(p) for b in bl for p in itertools.combinations(b,2)}
        for k in range(4):
            fr=tuple(range(n,n+3-k))
            for s in itertools.combinations(range(n),k):
                T=s+fr
                if any(frozenset(p) in cov for p in itertools.combinations(s,2)): continue
                nxt.add(canon(bl+[T]))
    d=defaultdict(F)
    for cl in nxt:
        _,n=lab(cl);d[n]+=F(1,autg(cl))
    data.append(dict(d));cur=nxt
    print('l',l,'classes',len(nxt),'time',round(time.time()-t0,1),flush=True)
def aval(l,n):
    r=F(0)
    for v,c in data[l].items():
        ff=1
        for i in range(v): ff*=(n-i)
        r+=c*ff
    return r
assert [aval(l,7) for l in range(LM+1)]==[1,35,385,1575,2310,1050,210]
# series in nu at fixed l: R(l)=log[(l+1)a_{l+1}/(a_l C(N,3)p^3)]
ORD=2*LM+1
def mul(a,b):
    r=[F(0)]*(ORD+1)
    for i,x in enumerate(a):
        if x:
            for j in range(ORD+1-i): r[i+j]+=x*b[j]
    return r
def log(a):
    l=[F(0)]*(ORD+1)
    for k in range(1,ORD+1): l[k]=a[k]-sum(F(i,k)*l[i]*a[k-i] for i in range(1,k))
    return l
def ser_a(l): # a_l/N_top^{3l}: a_l * nu^{3l}*l!*6^l
    r=[F(0)]*(ORD+1)
    for v,c in data[l].items():
        p=[F(1)]+[F(0)]*ORD
        for i in range(v): # (N-i)=(1+(2-i)nu)/nu
            q=[F(0)]*(ORD+1);q[0]=F(1);q[1]=F(2-i);p=mul(p,q)
        s=3*l-v
        for k in range(ORD+1-s): r[k+s]+=p[k]*c*factorial(l)*6**l
    return r
S=[log(ser_a(l)) for l in range(LM+1)]
lin=lambda k:log([F(1),F(k)]+[F(0)]*(ORD-1))
base=[x+y for x,y in zip(lin(1),lin(2))]
# varpi=6nu^2/((1+nu)(1+2nu))
inv=lambda k:[F(-k)**i for i in range(ORD+1)]
w=mul(inv(1),inv(2)); w=[F(0)]*2+[6*x for x in w][:ORD-1]
R=[]
for l in range(LM):
    p=[-l*x for x in w];p[0]+=1
    lp=log(p)
    R.append([S[l+1][k]-S[l][k]-base[k]-3*lp[k] for k in range(ORD+1)])
nu,q=sp.symbols('nu q')
c1=q*(2-q)/(1+q); c2=-q*(2*q**7+11*q**6+q**5-33*q**4+17*q**3+94*q**2+64*q+36)/(2*(1-q)*(1+q)**4)
J=LM-1
t1=[sp.Rational(x) for x in sp.Poly(sp.series(c1,q,0,J+1).removeO(),q).all_coeffs()[::-1]]
t2=[sp.Rational(x) for x in sp.Poly(sp.series(c2,q,0,J+1).removeO(),q).all_coeffs()[::-1]]
# fit: coefficient of nu^n in R(l) is a polynomial in l; extract degree j part
def coef(n,j):
    L=list(range(LM)); x=sp.symbols('x')
    P=sp.Poly(sp.interpolate([(l,sp.Rational(R[l][n].numerator,R[l][n].denominator)) for l in L],x),x)
    return P.coeff_monomial(x**j), P.degree()
# subtract: coefficient l^j nu^(k+2j): c_{k,j} 6^j ((1+nu)(1+2nu))^-j
for j in range(1,J+1):
    A,d1=coef(1+2*j,j); B,d2=coef(2+2*j,j)
    k1=A/6**j; k2=B/6**j-k1*(-3*j)
    print('q^',j,'c1 exact',k1,'claimed',t1[j],'| c2 exact',k2,'claimed',t2[j],'OK')
    assert k1==t1[j] and k2==t2[j]
print('PASS')
