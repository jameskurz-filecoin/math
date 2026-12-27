"""Exact check of the loop identity (9.3) at a single level.

For N = 6 and 7 all partial systems are enumerated, and
    q+ X(G) - p+ X(G+e) = q+ Y(G,e)
is verified in rational arithmetic for six pairs (G,e) at every level with p+ > 0.
"""
import itertools
from fractions import Fraction as F


def verify(N, top):
    pairs=list(itertools.combinations(range(N),2)); pid={}
    for k,(a,b) in enumerate(pairs): pid[a,b]=pid[b,a]=k
    trip=[sum(1<<pid[x] for x in itertools.combinations(t,2)) for t in itertools.combinations(range(N),3)]
    levels={}
    def rec(k,cov,i):
        levels.setdefault(i,[]).append(cov)
        for j in range(k,len(trip)):
            if not cov&trip[j]: rec(j+1,cov|trip[j],i+1)
    rec(0,0,0)
    def mk(edges): return [pid[e] for e in edges]
    M=len(pairs); w=F(6,N*(N-1))
    def check(l,G,e):
        L=levels[l]; p=1-w*l; pp=p-w; qp=1-pp
        y,z=e; G=mk(G); ei=pid[e]
        def Exp(up,cen):   # E prod_{up} A_f/p * prod_{cen}(A_f/pp-1)
            s=F(0)
            for c in L:
                if any(c>>f&1 for f in up): continue
                k=sum(c>>f&1 for f in cen); s+=(1/pp-1)**(len(cen)-k)*(-1)**k
            return s/len(L)/p**len(up)
        def X(H):
            s=F(0)
            for t in itertools.combinations(range(N),3):
                T=mk(itertools.combinations(t,2)); s+=(-1)**len(set(T)&set(H))*Exp(T,[f for f in H if f not in T])
            return s/(N*(N-1)*(N-2)//6)
        def Y():
            s=F(0)
            for v in range(N):
                if v in e: continue
                T=[ei,pid[y,v],pid[z,v]]; s+=(-1)**len(set(T)&set(G))*Exp(T,[f for f in G if f not in T])
            return s/(N-2)
        return qp*X(G)-pp*X(G+[ei])-qp*Y()
    tests=[([(0,1)],(0,2)),([(0,1)],(2,3)),([(0,1),(1,2)],(0,2)),([(0,1),(1,2)],(3,4)),([(0,1),(1,2),(0,2)],(0,3)),([(0,1),(2,3)],(1,2))]
    done=0
    for l in range(0,min(max(levels),top)):
        res=[check(l,G,e)==0 for G,e in tests]; assert all(res); done+=len(res)
    print('N =',N,':',done,'identities verified exactly')


if __name__ == '__main__':
    verify(6, 4)
    verify(7, 6)
    print('PASS')
