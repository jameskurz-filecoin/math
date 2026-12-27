"""Solves the loop identity (9.3), q+ X(G) - p+ X(G+e) = q+ Y(G,e), order by order in nu = 1/(N-2).

phi(H, j) is the coefficient of nu^j in Phi(H) = E prod_{f in H} (A_f/p - 1) at a fixed level.
Here p is a fixed rational number, or a symbol when F is replaced by a constructor for Q(p)
as in verify_p18_v3_loop_coefficients.py.  This is a module, not one of the twelve checks.
"""
import itertools,sys
from fractions import Fraction as F
from math import comb
from functools import lru_cache
sys.setrecursionlimit(100000)
class S:  # truncated series
    J=2
    __slots__=('c',)
    def __init__(s,c): s.c=(list(c)+[F(0)]*(S.J+1))[:S.J+1]
    def __add__(a,b): b=b if isinstance(b,S) else S([F(b)]); return S([x+y for x,y in zip(a.c,b.c)])
    __radd__=__add__
    def __neg__(a): return S([-x for x in a.c])
    def __sub__(a,b): return a+(-b if isinstance(b,S) else S([F(-b)]))
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b):
        if not isinstance(b,S): return S([x*b for x in a.c])
        r=[F(0)]*(S.J+1)
        for i,x in enumerate(a.c):
            if x:
                for k in range(S.J+1-i): r[i+k]+=x*b.c[k]
        return S(r)
    __rmul__=__mul__
    def inv(a):
        r=[1/a.c[0]]
        for k in range(1,S.J+1): r.append(-r[0]*sum(a.c[i]*r[k-i] for i in range(1,k+1)))
        return S(r)
    def log(a): # a.c[0]==1
        l=[F(0)]*(S.J+1)
        for k in range(1,S.J+1): l[k]=a.c[k]-sum(F(i,k)*l[i]*a.c[k-i] for i in range(1,k))
        return S(l)
@lru_cache(None)
def canon_conn(es):
    """canonical form of a connected graph; pendant leaves are stripped to vertex colours, only the core is permuted"""
    adj={}
    for a,b in es: adj.setdefault(a,set()).add(b); adj.setdefault(b,set()).add(a)
    if len(es)==1: return ((0,1),)
    core=[v for v in adj if len(adj[v])>1]; lv={v:sum(len(adj[u])==1 for u in adj[v]) for v in core}
    cad={v:[u for u in adj[v] if len(adj[u])>1] for v in core}; col={v:(lv[v],len(cad[v])) for v in core}
    rk={x:i for i,x in enumerate(sorted(set(col.values())))}; col={v:rk[col[v]] for v in core}
    for _ in range(len(core)):
        sig={v:(col[v],tuple(sorted(col[u] for u in cad[v]))) for v in core}
        rk={x:i for i,x in enumerate(sorted(set(sig.values())))}; col={v:rk[sig[v]] for v in core}
    cl={}
    for v in core: cl.setdefault(col[v],[]).append(v)
    ce=[e for e in es if e[0] in lv and e[1] in lv]; best=None
    for pr in itertools.product(*[itertools.permutations(cl[c]) for c in sorted(cl)]):
        o=[v for g in pr for v in g]; m={v:i for i,v in enumerate(o)}
        k=(tuple(sorted((m[a],m[b]) if m[a]<m[b] else (m[b],m[a]) for a,b in ce)),tuple(lv[v] for v in o))
        if best is None or k<best: best=k
    out=list(best[0]); n=len(core)
    for i,c in enumerate(best[1]):
        for _ in range(c): out.append((i,n)); n+=1
    return tuple(sorted(out))
@lru_cache(None)
def canon(es):
    es=set(es); comps=[]
    while es:
        st=[es.pop()]; vs=set(st[0]); ch=True
        while ch:
            ch=False
            for e in list(es):
                if vs&set(e): vs|=set(e); st.append(e); es.discard(e); ch=True
        comps.append(canon_conn(tuple(sorted(st))))
    out=[];o=0
    for c in sorted(comps,key=lambda c:(len(c),c)):
        out+=[(a+o,b+o) for a,b in c]; o+=max(max(e) for e in c)+1
    return tuple(out)
E_=lambda a,b:(a,b) if a<b else (b,a)
class Solver:
    def __init__(s,p,J):
        S.J=J; s.J=J; s.p=F(p); s.memo={}
        # N=1/nu+2 ; N(N-1)=(1+2nu)(1+nu)/nu^2
        s.g=lambda k:S([F(1),F(k)])      # 1+k nu = nu*(N-2+k)
        w=S([F(0),F(0),F(6)])*(s.g(2)*s.g(1)).inv()
        s.pp=s.p-w if False else S([s.p])-w; s.qp=1-s.pp; s.om=w*s.pp.inv()
    def nu(s,k): return S([F(0)]*k+[F(1)]) if k<=s.J else S([F(0)])
    def expand(s,T,rest,sign,wt,out):
        """add wt*sign*E prod_T(1+theta) prod_rest(theta(1+om)+om)"""
        a=1+s.om
        for k in range(len(rest)+1):
            cf=wt*sign
            for _ in range(k): cf=cf*s.om
            for _ in range(len(rest)-k): cf=cf*a
            if not any(cf.c): continue
            lead=next(i for i,x in enumerate(cf.c) if x); cap=3*(s.J-lead)   # Phi(K)=O(nu^ceil(|K|/3))
            for drop in itertools.combinations(rest,k):
                base=[f for f in rest if f not in drop]
                for r in range(min(len(T),max(-1,cap-len(base)))+1):
                    for add in itertools.combinations(T,r):
                        H=canon(tuple(sorted(base+list(add))))
                        out[H]=out.get(H,S([0]))+cf
    def X(s,H,mult,out):
        V=sorted({v for e in H for v in e}); v=len(V); top=max(V+[-1])+1; fr=[top,top+1,top+2]
        den=(s.g(2)*s.g(1)).inv()   # C(N,3)=N(N-1)(N-2)/6 = (1/nu^3)(1+2nu)(1+nu)/6
        for k in range(0,min(3,v)+1):
            m=3-k # fresh vertices, number C(N-v,m), N-v=1/nu+2-v
            c=S([F(6)])*den
            for i in range(m): c=c*s.g(2-v-i)
            c=c*F(1,[1,1,2,6][m])*s.nu(k)
            if not any(c.c): continue
            for sub in itertools.combinations(V,k):
                T=[E_(*x) for x in itertools.combinations(list(sub)+fr[:m],2)]
                t=[f for f in T if f in H]; rest=[f for f in H if f not in T]
                s.expand(T,rest,(-1)**len(t),c*mult,out)
    def Y(s,G,e,mult,out):
        y,z=e; V=set(v for f in G for v in f)|{y,z}; v=len(V); fr=max(V)+1
        for w in [fr]+sorted(V-{y,z}):
            c=s.g(2-v) if w==fr else s.nu(1)
            T=[E_(y,z),E_(y,w),E_(z,w)]; t=[f for f in T if f in G]; rest=[f for f in G if f not in T]
            s.expand(T,rest,(-1)**len(t),c*mult,out)
    def eq(s,G,e):
        out={}; G=list(G); H=sorted(G+[e])
        s.X(G,s.qp,out); s.X(H,-s.pp,out); s.Y(G,e,-s.qp,out); return out
    def phi(s,H,j):
        H=canon(tuple(sorted(H)))
        if not H: return F(int(j==0))
        if len(H)==1 or len(H)>3*j: return F(0)
        if (H,j) in s.memo: return s.memo[H,j]
        deg={}
        for a,b in H: deg[a]=deg.get(a,0)+1; deg[b]=deg.get(b,0)+1
        iso=[e for e in H if deg[e[0]]==1 and deg[e[1]]==1]
        out={}
        if iso:   # sum rule  sum_f theta_f=0
            f0=iso[0]; G=[f for f in H if f!=f0]; V=sorted({v for f in G for v in f}); v=len(V)
            def add(K,c):
                K=canon(tuple(sorted(K))); out[K]=out.get(K,S([0]))+c
            add(H,s.g(2-v)*s.g(1-v)*F(1,2)); fr=max(V)+1
            for y in V: add(G+[E_(y,fr)],s.nu(1)*s.g(2-v))
            for f in itertools.combinations(V,2):
                if f not in G: add(G+[f],s.nu(2))
            for f in G:
                add([h for h in G if h!=f],s.nu(2)*((1-s.p)/s.p)); add(G,s.nu(2)*(1/s.p-2))
        else:
            pend=[e for e in H if min(deg[e[0]],deg[e[1]])==1]
            e=pend[0] if pend else H[0]
            out=s.eq([f for f in H if f!=e],e)
        c=out.pop(H); tot=F(0)
        for a in range(1,j+1): tot+=c.c[a]*s.phi(H,j-a) if c.c[a] else 0
        for K,cf in out.items():
            for a in range(0,j+1):
                if cf.c[a]: tot+=cf.c[a]*s.phi(K,j-a)
        r=-tot/c.c[0]; s.memo[H,j]=r; return r
    def ser(s,H): return S([s.phi(H,j) for j in range(s.J+1)])
    def rho3(s): return 1+3*s.ser(((0,1),(1,2)))+s.ser(((0,1),(0,2),(1,2)))
    # NOTE: eq() omits only terms that are O(nu^(J+1)) by the order bound in Theorem 9.1.
    def residual(s,G,e):
        out=s.eq(list(G),e); r=S([0])
        for K,cf in out.items(): r=r+cf*s.ser(K)
        return r.c
if __name__=='__main__':
    J=int(sys.argv[1]) if len(sys.argv)>1 else 2
    for p in ('1/2','1/3','1/10','9/10'):
        s=Solver(F(p),J); r=s.rho3(); print('p',p,'rho3',[str(x) for x in r.c],'log',[float(x) for x in r.log().c],'graphs',len(s.memo),flush=True)
        # consistency of the overdetermined system: these residuals must vanish
        T=[(((0,1),),(2,3)),(((0,1),(1,2)),(0,2)),(((0,1),(1,2)),(3,4)),(((0,1),(1,2),(0,2)),(0,3)),(((0,1),(1,2),(2,3)),(0,3)),(((0,1),(0,2),(0,3)),(1,2)),(((0,1),(1,2),(2,3)),(1,3))]
        print('  residuals zero:',all(all(x==0 for x in s.residual(G,e)) for G,e in T))
