"""Exact checks over all partial systems on 6 points (or N given as argument).

(i)  Conditional second moment (5.18) of V_y - V_z on a two-anchor fibre, integrated
     against 1, S and S^2, for the centred matrix X and also for A itself.
(ii) The deletion identity (5.10) for all fourteen tests of Lemma 5.3.
(iii) Formula (5.7), the diagonal of B_0^2, and g = X^2-row - p 1_S.
"""
import sys
from fractions import Fraction as Fr
from itertools import combinations
from collections import defaultdict
N=int(sys.argv[1]) if len(sys.argv)>1 else 6; V=range(N); L=N-1
tri=list(combinations(V,3))
levels=defaultdict(list)
def rec(k,used,P):
    levels[len(P)].append(tuple(P))
    for j in range(k,len(tri)):
        a,b,c=tri[j]; e={(a,b),(a,c),(b,c)}
        if used&e: continue
        rec(j+1,used|e,P+[tri[j]])
rec(0,frozenset(),[])
print('N',N,'levels',{i:len(v) for i,v in sorted(levels.items())})
def leave(P):
    A=[[int(i!=j) for j in V] for i in V]
    for a,b,c in P:
        for x,y in ((a,b),(a,c),(b,c)): A[x][y]=A[y][x]=0
    return A
def paths(P,A,y,z):
    My,Mz={},{}
    for T in P:
        for (c,M) in ((y,My),(z,Mz)):
            if c in T and not(y in T and z in T):
                a,b=[q for q in T if q!=c]; M[a]=b; M[b]=a
    ends=[w for w in V if w not in(y,z) and A[y][w]!=A[z][w]]
    out=[];seen=set()
    for w in ends:
        if w in seen: continue
        cur=w; use=My if w in My else Mz
        assert (w in My)!=(w in Mz)
        while cur in use:
            cur=use[cur]; use=Mz if use is My else My
        assert cur in ends and cur!=w
        seen|={w,cur}; out.append((w,cur))
    return out
# (i)
for i,Ps in sorted(levels.items()):
    if i==0: continue
    p=1-Fr(6*i,N*L); t=1-p
    tot={}
    data=[]
    for P in Ps:
        A=leave(P); Xm=[[Fr(A[a][b])-(p if a!=b else 0) for b in V] for a in V]
        pp={(y,z):paths(P,A,y,z) for y,z in ((0,1),(1,2))}
        for (y,z) in pp:
            for x in V:
                if x in(y,z): continue
                for tag,M in (('A',A),('X',Xm)):
                    W=[w for w in V if w not in(x,y,z)]
                    dy=sum(M[x][w]*M[w][y] for w in W); dz=sum(M[x][w]*M[w][z] for w in W)
                    c=N*p*p if tag=='A' else 0
                    S=dy+dz-2*c
                    cross=0
                    for w,v in pp[y,z]:
                        a=M[x][w] if w!=x else 0; b=M[x][v] if v!=x else 0
                        cross+=2*a*b*(A[y][w]-A[z][w])*(A[y][v]-A[z][v])
                    if tag=='A':
                        rhs=2*N*p*p+S-2*sum(A[x][w]*A[y][w]*A[z][w] for w in W)+cross
                    else:
                        sa=sum(M[x][w] for w in W)
                        rhs=(1-2*p)*(S+2*p*sa)+p*t*sum(A[y][w]+A[z][w] for w in W)-2*sum(M[x][w]**2*A[y][w]*A[z][w] for w in W)+cross
                    for k in (0,1,2):
                        tot[tag,k]=tot.get((tag,k),0)+(S**k)*((dy-dz)**2-rhs)
    assert all(v==0 for v in tot.values()),(i,tot)
print('fibre identities exact against 1,S,S^2 at every level')
# (ii),(iii)
names=['D','G','D2','DG','eG','G2','T','G3','GT','eT','DT','eG2','DG2','B3u']
def tests(B,u):
    I=range(L); mul=lambda v:[sum(B[a][b]*v[b] for b in I) for a in I]
    D=[sum(r) for r in B]; G=mul(u); T=mul(G); Z=mul(T); e=sum(u)
    return {'D':D,'G':G,'D2':[a*a for a in D],'DG':[a*b for a,b in zip(D,G)],'eG':[e*a for a in G],
     'G2':[a*a for a in G],'T':T,'G3':[a**3 for a in G],'GT':[a*b for a,b in zip(G,T)],
     'eT':[e*a for a in T],'DT':[a*b for a,b in zip(D,T)],'eG2':[e*a*a for a in G],
     'DG2':[d*a*a for d,a in zip(D,G)],'B3u':Z}
def root(P,A,x,p):
    idx=[v for v in V if v!=x]; I=range(L)
    Gx=[[A[a][b] for b in idx] for a in idx]
    for T in P:
        if x in T:
            a,b=[idx.index(q) for q in T if q!=x]; Gx[a][b]=Gx[b][a]=1
    U=[A[x][a] for a in idx]
    B=[[Fr(Gx[a][b])-(p if a!=b else 0) for b in I] for a in I]
    return idx,Gx,U,B,[Fr(q)-p for q in U]
x=0
for i in sorted(levels):
    if i==0: continue
    Ps,Qs=levels[i],levels[i-1]
    if N==7 and i not in(2,5,7): continue
    p=1-Fr(6*i,N*L); t=1-p; I=range(L)
    lhs=dict.fromkeys(names,Fr(0)); rhs=dict.fromkeys(names,Fr(0))
    for P in Ps:
        A=leave(P); idx,Gx,U,B,u=root(P,A,x,p); F=tests(B,u)
        for n in names: lhs[n]+=sum((1-U[a])*F[n][a] for a in I)
        e=sum(u); D=F['D'];G=F['G'];T=F['T']
        for a in I:
            Ca=sum(Gx[a][b]*U[b] for b in I)-N*p*p
            assert Ca==G[a]+p*D[a]+p*e-p*u[a]-2*p*p
            assert sum(q*q for q in B[a])==(1-2*p)*D[a]+(L-1)*p*t
            X2=sum((A[x][w]-p)*(A[w][idx[a]]-(p if w!=idx[a] else 0)) for w in V if w!=x)
            assert G[a]==X2-p*(1-U[a])
        assert sum(q*r for q,r in zip(G,T))==sum(q*r for q,r in zip(u,F['B3u']))
    for P in Qs:   # level i-1, same p_i
        A=leave(P); idx,Gx,U,B,u=root(P,A,x,p); F=tests(B,u)
        for a in I:
            for b in I:
                if Gx[a][b] and U[a] and U[b]:
                    # F_a - d_ab F_a computed literally at the two-monomer input
                    w=list(u); w[a]-=1; w[b]-=1
                    Fw=tests(B,w)
                    for n in names: rhs[n]+=Fw[n][a]
    assert lhs==rhs,(i,)
    print('level',i,'exact deletion identity OK for',len(names),'tests')
print('PASS')
