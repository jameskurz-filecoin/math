#!/usr/bin/env python3
"""Wave 27D certificate for Theorem A: tau_k(G)tau_k(H) <= C k|D| + cU|U|, fixed integer k.   usage: cert.py TABLES.json [S]
All table entries are integers over 10^4; g and all probabilities are integers scaled by 2^36 and rounded against us.
Checks (names as in the note): (E) all cell events s<=S (g is computed as the least solution), g<=Gamma-A/S; (T1),(T2) tail s>S (|T|=floor or ceil of tau*s, mean tau*s, g(s)=Gamma-A/s);
(I0)-(I4) load-interval conditions.  Prints cU, the certified coefficient of |U|."""
import sys,json,time,numpy as np
from fractions import Fraction as F
from math import comb,floor
E=36;ONE=1<<E;N=10**4
up=lambda x:-((-x.numerator*ONE)//x.denominator);dn=lambda x:(x.numerator*ONE)//x.denominator
def verify(z,S):
    k=z['k'];C=F(z['C']);w=F(z['w'],N);a=F(z['a'],N);Gam=F(z['Gamma'],N);th=F(k,k+1);e=1-F(1,k);C1=C-w;A=F(1,1000);tau=a/k**2
    h=[F(x,N) for x in z['h']];sg=[F(x,N) for x in z['sig']];nu=[F(x,N) for x in z['nu']];ka=[F(x,N) for x in z['kap']];J=len(h);lo=[F(0)]+h[:-1]
    m=[max(th,1-w+w*e*x) for x in h];beta=lambda s:min(s,k)
    def need(c,msg):
        if not c: raise SystemExit('invalid table: '+msg)
    need(isinstance(k,int) and k>=2 and S>=k and 0<tau<1 and tau*S>=1,'range of k, S, a')
    need(len(sg)==len(nu)==len(ka)==J and all(p<q for p,q in zip(lo,h)) and min(sg)>0 and min(nu+ka)>=0,'signs or lengths')
    res={}
    res['I0']=w>=F(1,k+1) and w<=1 and nu[0]==ka[0]==0
    res['I1']=all((s_*Gam+a)*x/k+n*x+kk<=C1*x for s_,n,kk,l,u in zip(sg,nu,ka,lo,h) for x in (l,u))
    res['I2']=all(n+w*e*l<=C1*l for n,l in list(zip(nu,lo))[1:])
    X=h[-1];res['I4']=C1*X>=k and 1-w<=(C1-w*e)*X and C1>=w*e
    M4=[up(x)*1 for x in m];g=[0];mm=[-((-x.numerator*10**6)//x.denominator) for x in m]                 # m_j rounded up /10^6
    for s in range(1,S+1):
        mass=beta(s)
        if str(s) in z['q']: q={int(t):F(n,N) for t,n in z['q'][str(s)].items()}
        else: f=floor(tau*s);p=tau*s-f;q={t:x for t,x in ((f,mass*(1-p)),(f+1,mass*p)) if x}
        need(sum(q.values())==mass and min(q)>=1 and max(q)<=s and min(q.values())>0,'weights at s=%d'%s)
        den={t:comb(s,t) for t in q}
        H=[up(k*sum(x*(1-F(comb(s-d,t),den[t])) for t,x in q.items())-a*d) for d in range(s+1)]
        Mi=[up(sum(x*F(comb(v,t),den[t]) for t,x in q.items())) for v in range(s+1)]
        best=0
        H=np.array(H,dtype=np.int64);Mi=np.array(Mi,dtype=np.int64)
        for j in range(J):
            Mj=(Mi*mm[j]+10**6-1)//10**6
            for v in range(1,s+1):
                c=int((H[:v+1]+Mj[v::-1]).max())-dn(nu[j]*(mass-beta(s-v))+ka[j]*mass)      # max over 0<=d<=v
                best=max(best,-((-c*sg[j].denominator)//sg[j].numerator)+g[s-v])
        g.append(best)
    res['E']=max(g)<=dn(Gam-A/S)
    lam=1-tau+F(1,S);mu=1-tau+F(2,S);bad=1<<60;P=[]                      # P[r] >= E(1-t/s)^r for |T| in {f,f+1} of mean tau*s, s>S
    def pows(b,n):
        o=[ONE];L=up(b)
        for _ in range(n): o.append(((o[-1]*L)>>E)+1)
        return o
    p0,p1=pows(1-tau,S),pows(lam,S)
    for r in range(S+1): P.append(p0[r]+(-((-r*(r-1)*p1[r-2])//(8*S*S)) if r>1 else 0))
    for j in range(J):
        for r in range(S+1): bad=min(bad,dn(sg[j]*(Gam-A/S)+nu[j]*(k-beta(r))+ka[j]*k)-up(sg[j]*F(g[r],ONE))-up(m[j]*k*F(P[r],ONE)))
    res['T1']=bad>=0
    x=ONE;Mu=up(mu)
    for _ in range(S): x=((x*Mu)>>E)+1
    t2=max(float(mj*k*S*F(x,ONE)/(s_*A)) for mj,s_ in zip(m,sg))
    res['T2']=S*(1-mu)>=1 and all(mj*k*S*F(x,ONE)<=s_*A for mj,s_ in zip(m,sg))
    g1=F(g[1],ONE);cU=max(s_*g1+n for s_,n in zip(sg,nu))+w;cU=F(-((-cU.numerator*1000)//cU.denominator),1000);res['I3']=cU<=C
    return res,cU,float(Gam)-max(g)/ONE,bad/ONE,J,t2
if __name__=='__main__':
    T=json.load(open(sys.argv[1]));S=int(sys.argv[2]) if len(sys.argv)>2 else None;ok=True
    if 'q' in T: T={str(T['k']):T}
    for K,z in T.items():
        t0=time.time();S_=S or z['S'];res,cU,mg,mt,J,t2=verify(z,S_);good=all(res.values());ok&=good;C=F(z['C']);k=z['k']
        print(f"k={k}: C={C} ({float(C):.4f}), cU={cU} ({float(cU):.3f}), rainbow C+cU(1-1/k)={float(C+cU*(1-F(1,k))):.4f}: {'VERIFIED' if good else 'NOT verified '+str([a for a in res if not res[a]])}; S={S_}, J={J}, margins g {mg:.5f}, tail r<=S {mt:.5f}, tail r>S uses {t2:.3f} of 1; {time.time()-t0:.0f}s",flush=True)
    sys.exit(0 if ok else 1)
