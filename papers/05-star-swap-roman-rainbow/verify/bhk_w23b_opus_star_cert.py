#!/usr/bin/env python3
"""Wave 23B certificate for tau_k(G)tau_k(H) <= C k|D| + |U| at fixed integer k (star-potential proof).   usage: star_cert.py [k ...]
Integers scaled by 2^36, rounded up.  Data (tables q_s for small s): notes/wave23b_opus_star_tables.json, entries /10^4.
Cell size s<=S: mass min(s,k); for s beyond the table, |T| is floor(tau s) or +1 with mean tau*s, tau=rho/k, a=rho*k.
 g(s) := max over 1<=v<=s, 0<=d<=v of  k*sum q_t[1-C(s-d,t)/C(s,t)] + sum q_t C(v-d,t)/C(s,t) - a d + g(s-v).     Need g(1)=1 and
 (T0) g(s)<=Gb, Gb:=k*C-a.  Cells s>S: t=floor(tau s), g(s):=Gb-A/s, with
 (T1) k*lam^r+g(r)<=Gb-A/S for 0<=r<=S, lam=1-tau+1/S;   (T2) k*S*mu^S<=A, mu=1-tau+2/S, S(1-mu)>=1."""
import sys,json,time,numpy as np
from fractions import Fraction as F
from math import comb,floor
E=36; ONE=1<<E; up=lambda x:-((-x.numerator*ONE)//x.denominator); dn=lambda x:(x.numerator*ONE)//x.denominator
data=json.load(open(__file__.rsplit('/',1)[0]+'/../notes/wave23b_opus_star_tables.json')) if len(sys.argv)<2 or sys.argv[1]!='-f' else json.load(open(sys.argv.pop(2)))
ks=[x for x in sys.argv[1:] if x!='-f'] or list(data)
for K in ks:
    t0=time.time(); z=data[K]; k=int(K); C=F(z['C']); rho=F(z['rho']); S=z['S']; a=rho*k; tau=rho/k; Gb=k*C-a; g=[0]; tab=z['q']
    for s in range(1,S+1):
        m=min(s,k)
        if str(s) in tab: q={int(t):F(n,10**4) for t,n in tab[str(s)].items()}
        else: f=floor(tau*s); p=tau*s-f; q={t:x for t,x in ((f,m*(1-p)),(f+1,m*p)) if x}
        assert sum(q.values())==m and min(q)>=1 and max(q)<=s and min(q.values())>0
        den={t:comb(s,t) for t in q}
        P=np.array([up(k*sum(x*(1-F(comb(s-d,t),den[t])) for t,x in q.items())-a*d) for d in range(s+1)],dtype=np.int64)
        M=np.array([up(sum(x*F(comb(w,t),den[t]) for t,x in q.items())) for w in range(s+1)],dtype=np.int64)
        g.append(max(int((P[:v+1]+M[v::-1]).max())+g[s-v] for v in range(1,s+1)))
    A=F(1,1000); GB=dn(Gb); ok0=max(g)<=GB and g[1]==ONE
    lam=1-tau+F(1,S); mu=1-tau+F(2,S); L=up(lam); pw=ONE; bad=1<<60
    for r in range(S+1):
        bad=min(bad,GB-up(A/S)-g[r]-k*pw); pw=((pw*L)>>E)+1
    x=ONE; Mu=up(mu)
    for _ in range(S): x=((x*Mu)>>E)+1
    ok=ok0 and bad>=0 and k*S*x<=dn(A) and S*(1-mu)>=1
    print(f'k={k}: C={C} ({float(C):.4f}), rainbow constant {C+1-F(1,k)} ({float(C+1-F(1,k)):.4f}): {"VERIFIED" if ok else "NOT verified"}; S={S}, margin T0 {(GB-max(g))/ONE:.5f}, T1 {bad/ONE:.5f}, T2 {float(A)-k*S*x/ONE:.1e}; {time.time()-t0:.0f}s',flush=True)
    assert ok
