"""Finite exact checks for Sections 3.2 and 5.  Standard library only.

(1) Selected diagram weights (3.12) by enumerating endpoint partitions up to order five,
    and the coefficient 1/12 of k/r^2.
(2) Formula (5.7) for C_a, the diagonal of B_0^2, the 4-walk identity and the
    two-monomer differences (5.12), on all 1024 graphs with five vertices and all
    monomer sets, at p = 2/5 in scaled integers.
"""
from itertools import combinations, permutations
from math import factorial, prod
from collections import Counter
from fractions import Fraction as F

def partitions(a):  # restricted growth words
    word=[0]
    def rec(m):
        if len(word)==a:
            yield tuple(word)
            return
        for t in range(m+2):
            word.append(t)
            yield from rec(max(m,t))
            word.pop()
    yield from rec(0)

def check_diagrams():
    for j in range(2,6):
        result=Counter()
        for w in partitions(2*j):
            edges=[tuple(sorted(w[i:i+2])) for i in range(0,2*j,2)]
            if any(x==y for x,y in edges): continue
            deg=Counter(w)
            if min(deg.values())<2: continue
            comp={0}
            for _ in deg:
                for x,y in edges:
                    if x in comp or y in comp: comp.update((x,y))
            if len(comp)<len(deg): continue
            key=(tuple(sorted(deg.values())),tuple(sorted(Counter(edges).values())))
            mu=prod((-1)**(v-1)*factorial(v-1) for v in deg.values())
            result[key]+=F(mu,2**j*factorial(j))
        assert result[((2,)*j,(1,)*j if j>2 else (2,))]==F((-1)**j,2*j)
        if j==3: assert result[((3,3),(3,))]==F(1,3)
        if j==4: assert result[((2,2,4),(2,2))]==F(-3,4)
    # coefficient of 1/k in a4 - a2^2
    dc=sum(range(1,8,2))-2*sum(range(1,4,2))
    assert F(dc,2*16)+F(1,4)-F(3,4)+F(1,3)==F(1,12)
    print('Connected endpoint partitions through order five and k/r^2 coefficient OK')

def check_graphs():
    # L=5, N=6. G_x can be any simple graph for these algebraic identities.
    # Center using p=2/5. Every centered entry and input is scaled by h=5.
    L,h,b=5,5,2
    v=range(L)
    pairs=list(combinations(v,2))
    moves=0
    for mask in range(1<<len(pairs)):
        A=[[0]*L for _ in v]
        for i,(x,y) in enumerate(pairs):
            A[x][y]=A[y][x]=(mask>>i)&1
        B=[[h*A[x][y]-b*(x!=y) for y in v] for x in v]
        D=list(map(sum,B))
        def mul(M,u):
            return [sum(m*a for m,a in zip(row,u)) for row in M]
        B2=[mul(B,col) for col in B] # symmetric
        B3=[mul(B,col) for col in B2]
        for x in v:
            assert B2[x][x]==(h-2*b)*D[x]+(L-1)*b*(h-b)
        W4=sum(z*z for row in A for z in mul(A,row))
        oriented=sum(prod(A[z[i-1]][z[i]] for i in range(4)) for z in permutations(v,4))
        assert W4==oriented+sum(2*sum(row)**2-sum(row) for row in A)
        for us in range(1<<L):
            U=[(us>>x)&1 for x in v]
            u=[h*i-b for i in U]
            G,T,Z=[mul(M,u) for M in (B,B2,B3)]
            e=sum(u)
            assert sum(a*c for a,c in zip(G,T))==sum(a*c for a,c in zip(u,Z))
            for x in v:
                if not U[x]: continue
                assert h*h*sum(a*c for a,c in zip(A[x],U))-(L+1)*b*b==G[x]+b*(D[x]+e)-b*(h+b)
                for y in v:
                    if not (A[x][y] and U[y]): continue
                    moves+=1
                    w=[s-h*(i in (x,y)) for i,s in enumerate(u)]
                    g,t,z=[sum(a*c for a,c in zip(M[x],w)) for M in (B,B2,B3)]
                    dg=h*(h-b)
                    dt=h*(B2[x][x]+B2[x][y])
                    assert (G[x]-g,T[x]-t,Z[x]-z)==(dg,dt,h*(B3[x][x]+B3[x][y]))
                    assert G[x]*T[x]-g*t==dg*T[x]+(G[x]-dg)*dt
                    for val,diff in ((D[x],0),(e,2*h)):
                        assert val*T[x]-(val-diff)*t==val*dt+diff*(T[x]-dt)
                        assert val*G[x]**2-(val-diff)*g*g==val*(2*dg*G[x]-dg**2)+diff*(G[x]-dg)**2
    assert moves==81920
    print('All 1024 ambient graphs on five vertices, all monomer sets,',moves,'ordered differences OK')
if __name__=='__main__':
    check_diagrams()
    check_graphs()
    print('PASS')
