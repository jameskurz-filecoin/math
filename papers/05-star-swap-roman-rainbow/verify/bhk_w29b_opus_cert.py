#!/usr/bin/env python3
"""Wave 29B exact certificate for the two-draw star-swap theorem (Roman domination, k=2).   usage: cert.py TABLES.json [segment indices...]
All table entries are integers over N=10^6 (the potential g over NG).  No floating point takes part in any decision: probabilities are exact fractions,
then integers scaled by 2^36 and rounded against us.  (Q),(E),(K),(I),(U) and the covers are the conditions of the note;
(P) = interval of y, (G) = properties of g and of the lines g0+g1*k, (T) = cells s>SB (section 3 of the note)."""
import sys,json,time,numpy as np
from fractions import Fraction as F
from math import comb,floor
E=36;ONE=1<<E;N=10**6
up=lambda x:-((-x.numerator*ONE)//x.denominator)
class Bad(Exception): pass
def need(c,m):
    if not c: raise Bad(m)
def law(tab,dens,s,S):
    """exact law {t: weight} for cell size s"""
    if s<=S: return {int(t):F(v,N) for t,v in tab.get(str(s),{}).items() if v}
    o={}
    for rho,w in dens:
        m=rho*s;a=floor(m);p=m-a
        for t,x in ((a,1-p),(a+1,p)):
            if x: o[t]=o.get(t,0)+w*x
    return o
def verify(Z,k):
    C=F(Z['C'][0],Z['C'][1]);S,SB=Z['S'],Z['SB'];A=F(Z['A'],N);psi=lambda s:F(Z['psi'][s-1],N) if s<=len(Z['psi']) else F(0)
    sg=Z['segments'][k];nd=[Z];ys=[F(v,N) for v in sg['y']];need(0<=ys[0]<ys[1]<=1,'(P)');ab=[a for a,_ in Z['chi']];need(max(ab)<=S and all(j+1<=S for _,j in Z['chi']) and len(Z['psi'])<=S and all(0<=v<=N for v in Z['psi']),'chi/psi range')
    be=lambda s:min(s,2)
    G=[]                                                     # g on 0..SB; g(s)=Gamma-A/s for s>SB
    for n in nd:
        g=[F(v,Z['NG']) for v in n['g']];Gam=F(n['Gamma'],Z['NG']);need(len(g)==SB+1 and g[0]==0 and min(g)>=0 and max(g)<=Gam-A/SB,'(G) range');lines=[]
        for a,j in Z['chi']:
            g1=g[j+1]-g[j];g0=max([g[s]-g1*s for s in range(SB+1)]+[Gam-g1*SB]);need(g1>=0,'(G) line %d,%d'%(a,j));lines.append((a,g0,g1))   # g(s)<=g0+g1*s for all s>=0
        need(len(lines)==len(Z['chi']),'(G) lines');G.append((g,Gam,lines))
    lam=F(sg['lam'],N);need(0<=lam<=1,'lam');T=[];rate=[]
    dn=[[(F(r,N),F(w,N)) for r,w in d] for d in (sg['w1'],sg['w2'])]
    for j,(tab,b,tot) in enumerate(((sg['q1'],sg['b1'],lam),(sg['q2'],sg['b2'],1-lam))):
        b=[F(x,N) for x in b];need(min(b)>=0 and all(y*b[0]+(1-y)*b[1]>=tot for y in ys),'(Q) revenue');rt=F(0)
        for rho,w in dn[j]: need(w>=0 and rho<1 and rho*(S+1)>=1 and SB*(rho-F(2,SB))>=1 and (1-rho)*(SB+1)>=Z['d0'],'(Q) density')
        for s in range(1,SB+1):
            q=law(tab,dn[j],s,S);need(all(1<=t<=s and x>0 for t,x in q.items()),'(Q) weights')
            need(sum(q.values())>=be(s)*(psi(s)*b[0]+(1-psi(s))*b[1]),'(Q) mass s=%d'%s);rt=max(rt,sum(x*F(t,s) for t,x in q.items()))
        rt=max(rt,sum(w*r for r,w in dn[j]));rate.append(rt)
    # (I) classes
    cl=sg['classes'];KK=F(sg['cap'][0],N);sc,ac=F(sg['cap'][1],N),F(sg['cap'][2],N);cov={}
    need(sc>=0 and ac>=0 and all((sc*Gam+ac)/2<=KK*(1-lam) for g,Gam,_ in G),'(K) constant')
    cu=F(0)
    for c in cl:
        lo,hi,l,h,e=[F(c[z],N) for z in ('lo','hi','l','h','e')];m=[F(v,N) for v in c['m']];chi=[F(v,N) for v in c['chi']];need(len(m)==5 and len(chi)==len(Z['chi']) and min(m+chi)>=0 and 0<=e<=1 and 0<=l<=h<=1 and 0<=lo<hi,'signs')
        con=(1-lam)*(2*e*e-l*h);cov.setdefault((lo,hi),[]).append((l,h));need(m[2]<=C*lo,'(I) nu')
        for y in ys:
            g,Gam,lines=G[0]
            for x in (lo,hi): need((m[0]*Gam+m[1])*x/2+m[2]*x+y*m[3]+(1-y)*m[4]+sum(z*g0 for z,(a,g0,g1) in zip(chi,lines))*x/2+con<=C*x,'(I) class %s'%c)
        cu=max(cu,rate[0]+(1+h)*rate[1])
    iv=sorted(cov);need(iv[0][0]==0 and all(iv[i][1]==iv[i+1][0] for i in range(len(iv)-1)) and C*iv[-1][1]>=2,'(I) load cover')
    for (lo,hi),L in cov.items(): L.sort();need(L[0][0]==0 and all(L[i][1]>=L[i+1][0] for i in range(len(L)-1)) and L[-1][1]>=min(F(1),KK*hi),'(I) miss cover')
    need(cu<=C,'(U) %s'%float(cu))
    # (E),(K) all cells s<=SB
    fl=lambda x:(x.numerator*ONE*N)//x.denominator           # floor in units 1/(N*2^36)
    worst=1<<62;cnt=0
    for s in range(1,SB+1):
        H=[];M=[]
        for j,tab in enumerate((sg['q1'],sg['q2'])):
            q=law(tab,dn[j],s,S);tot=sum(q.values());av=[sum(x*F(comb(s-n,t),comb(s,t)) for t,x in q.items()) for n in range(s+1)]
            H.append(np.array([up(tot-a) for a in av],dtype=np.int64));M.append(np.array([up(a) for a in av],dtype=np.int64))
        rr=np.concatenate([np.full(s-r+1,r) for r in range(s)]);dd=np.concatenate([np.arange(s-r+1) for r in range(s)]);nn=rr+dd;dc=np.minimum(dd,12)      # credit a*d is only used up to d=12 (weaker, and avoids overflow)
        for g,Gam,lines in G:
            base=[g[s]-g[r] for r in range(s)];sw=[[(g[s]-g[r]-g1*(s-r)) if s<=a else None for r in range(s)] for a,g0,g1 in lines]
            for c in cl:
                m=[F(v,N) for v in c['m']];k0=be(s)*(psi(s)*m[3]+(1-psi(s))*m[4]);use=[(F(v,N),w) for v,w in zip(c['chi'],sw) if v and w[0] is not None]
                R=np.array([fl(m[0]*base[r]+m[2]*(be(s)-be(r))+k0+sum(z*w[r] for z,w in use)) for r in range(s)],dtype=np.int64)
                need(max(abs(int(R.max())),abs(int(R.min())))+12*c['m'][1]*ONE<2**62 and (2*N*(int(H[0].max())+int(M[0].max()))+4*N*(int(H[1].max())+int(M[1].max())))<2**62,'overflow guard')
                cost=2*N*H[0][dd]+N*M[0][nn]+4*(N-c['e'])*H[1][dd]+(c['l']+c['h'])*M[1][nn]
                worst=min(worst,int((R[rr]+c['m'][1]*dc*ONE-cost).min()));cnt+=len(rr)
            R=np.array([fl(sc*b) for b in base],dtype=np.int64);need(abs(int(R.max()))+abs(int(R.min()))+12*sg['cap'][2]*ONE<2**62,'overflow guard');worst=min(worst,int((R[rr]+sg['cap'][2]*dc*ONE-N*M[1][nn]).min()));cnt+=len(rr)
        need(worst>=0,'(E)/(K) s=%d margin %.3g'%(s,worst/ONE/N))
    # (T) cells s>SB
    d0=Z['d0'];w1,w2=[sum(w for r,w in d) for d in dn];tw=None
    def avp(d,n): return sum(w*((1-r)**n+(F(n*(n-1),8*SB*SB)*(1-r+F(1,SB))**(n-2) if n>1 else 0)) for r,w in d)
    def hit(d,n):
        o=F(0)
        for r,w in d:
            p=F(1)
            for i in range(n): p*=max(F(0),1-r*SB/(SB-i))
            o+=w*(1-p)
        return o
    R3=lambda x:F(-((-x.numerator*10**15)//x.denominator),10**15)             # round up, keeps fractions short
    AV=[[R3(avp(d,n)) for n in range(SB+d0+1)] for d in dn];HT=[[R3(hit(d,n)) for n in range(d0+1)] for d in dn]
    mu=[[(1-r+F(2,SB),w) for r,w in d] for d in dn];far=[R3(sum(w*SB*x**SB for x,w in d)) for d in mu]
    for c in cl:
        l,h,e=[F(c[z],N) for z in ('l','h','e')];m=[F(v,N) for v in c['m']]
        need(2*w1+w2*max(4*(1-e),l+h)<=m[1]*(d0+1)+2*m[4],'(T) many hits')
        hc=[2*HT[0][d]+4*(1-e)*HT[1][d] for d in range(d0+1)];mc=[AV[0][n]+(l+h)*AV[1][n] for n in range(SB+d0+1)]
        gap=min(m[1]*d+2*m[4]-hc[d] for d in range(d0+1));need(gap>=mc[SB] or (gap>=0 and far[0]+(l+h)*far[1]<=m[0]*A),'(T) r>SB %s gap %.4g'%(c,gap))
        for g,Gam,_ in G:
            for r in range(SB+1):
                rhs=m[0]*(Gam-A/SB-g[r])+m[2]*(2-be(r))+2*m[4]
                for d in range(d0+1):
                    v=rhs+m[1]*d-hc[d]-mc[r+d];tw=v if tw is None else min(tw,v);need(v>=0,'(T) r=%d d=%d %.4g'%(r,d,v))
    need(far[1]<=sc*A and all(AV[1][r]<=sc*(Gam-A/SB-g[r]) for g,Gam,_ in G for r in range(SB+1)),'(T) cap')
    return dict(cu=cu,margin=worst/ONE/N,tail=float(tw),cases=cnt,classes=len(cl),y=[float(y) for y in ys])
if __name__=='__main__':
    Z=json.load(open(sys.argv[1]));n=len(Z['segments']);ks=[int(a) for a in sys.argv[2:]] or range(n);ok=True
    yy=[z['y'] for z in Z['segments']];full=yy[0][0]==0 and yy[-1][1]==N and all(a[1]==b[0] for a,b in zip(yy,yy[1:]))
    for k in ks:
        t0=time.time()
        try: r=verify(Z,k);print('segment %d y=[%.3f,%.3f] VERIFIED: %d classes, %d cell cases, least margins %.3g (s<=SB) %.3g (tail), c_U=%.4f, %.0fs'%(k,*r['y'],r['classes'],r['cases'],r['margin'],r['tail'],float(r['cu']),time.time()-t0),flush=True)
        except Bad as x: ok=False;print('segment %d NOT verified: %s'%(k,x),flush=True)
    print('C = %s/%s:'%tuple(Z['C']),('ALL %d SEGMENTS VERIFIED, they cover y in [0,1]'%n if ok and full and len(set(ks))==n else 'partial run, all requested segments verified' if ok else 'FAILED'))
    sys.exit(0 if ok else 1)
