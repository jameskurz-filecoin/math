"""Wave 27D float: exact column-sampling game on small H, empty sample excluded (no claim rests on it). W27D float: column-sampling game value C_k(H), hit cost k*1[T meets D]; local search for hard H + structure of optimal T.
usage game2.py SEED SECONDS k nmax | game2.py show k"""
import sys,time,random,numpy as np
from scipy.optimize import linprog
def game(N,k):
    n=len(N);M=1<<n;full=M-1;T=np.arange(M);c=np.array([bin(x).count('1') for x in range(M)])
    ND=np.zeros(M,dtype=int)
    for D in range(1,M): l=(D&-D).bit_length()-1; ND[D]=ND[D&(D-1)]|N[l]
    b=min(k*c[D]+n-c[ND[D]] for D in range(M)); R=[]
    for D in range(M):
        rest=full&~ND[D];U=rest
        while True:
            if (D|U) and k*c[D]+c[U]<=b*k: R.append((D,U))
            if U==0:break
            U=(U-1)&rest
    R=np.array(R);Da=R[:,0];Va=ND[Da]|R[:,1];w=(k*c[Da]+c[R[:,1]])/b
    line=lambda i:(k*((T&Da[i])!=0)+(((T&Da[i])==0)&((T&~Va[i])==0)))/w[i]
    act=set(random.Random(1).sample(range(len(R)),min(80,len(R))));act|=set(np.argsort(w)[:40].tolist())
    A=[line(i) for i in act]
    for it in range(80):
        r=linprog(np.r_[np.zeros(M),1],A_ub=np.c_[np.array(A),-np.ones(len(A))],b_ub=np.zeros(len(A)),A_eq=[np.r_[np.ones(M),0]],b_eq=[1],bounds=[(0,0)]+[(0,None)]*M,method='highs')
        p=r.x[:-1];sup=np.nonzero(p>1e-10)[0];val=np.zeros(len(R))
        for t in sup: val+=p[t]*(k*((t&Da)!=0)+(((t&Da)==0)&((t&~Va)==0)))
        val/=w;o=[i for i in np.argsort(-val)[:40] if val[i]>r.x[-1]+1e-7]
        if not o:break
        A+=[line(i) for i in o]
    return r.x[-1],b,[(int(t),round(float(p[t]*b),3)) for t in sup]
bits=lambda x:[i for i in range(x.bit_length()) if x>>i&1]
def cyc(n,J): return [sum(1<<((i+j)%n) for j in J)|sum(1<<((i-j)%n) for j in J)|1<<i for i in range(n)]
def E(n,es):
    N=[1<<i for i in range(n)]
    for i,j in es:N[i]|=1<<j;N[j]|=1<<i
    return N
if __name__=='__main__':
    if sys.argv[1]=='show':
        k=float(sys.argv[2]);L={}
        for n in range(4,11): L[f'C{n}']=cyc(n,[1])
        for n in range(3,10): L[f'P{n}']=E(n,[(i,i+1) for i in range(n-1)])
        for m in (2,3,5,8): L[f'K1,{m}']=E(m+1,[(0,i) for i in range(1,m+1)])
        L['K33']=E(6,[(i,j) for i in range(3) for j in range(3,6)]);L['K44']=E(8,[(i,j) for i in range(4) for j in range(4,8)])
        L['K44-M']=E(8,[(i,j) for i in range(4) for j in range(4,8) if j-i!=4]);L['cube']=E(8,[(i,i^(1<<b)) for i in range(8) for b in range(3) if i<i^(1<<b)])
        L['Petersen']=E(10,[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)])
        L['C9(1,2)']=cyc(9,[1,2]);L['C10(1,4)']=cyc(10,[1,4]);L['K222']=E(6,[(i,j) for i in range(6) for j in range(i) if i//2!=j//2]);L['K2222']=E(8,[(i,j) for i in range(8) for j in range(i) if i//2!=j//2])
        for nme,N in L.items():
            v,b,s=game(N,k);print(nme,f'C={v:.4f} tau={b}',[(bits(t),m) for t,m in s][:12],flush=True)
        sys.exit()
    seed,sec,k,nm=int(sys.argv[1]),float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]);rnd=random.Random(seed);t0=time.time();best=0;cur=None;cnt=0;cv=0
    while time.time()-t0<sec:
        if cur and rnd.random()<.93:
            N=list(cur);n=len(N)
            for _ in range(rnd.choice([1,1,2,3])):
                i,j=rnd.sample(range(n),2);N[i]^=1<<j;N[j]^=1<<i
        else:
            n=rnd.randint(max(4,nm-2),nm);q=rnd.random();N=E(n,[(i,j) for i in range(n) for j in range(i) if rnd.random()<q]);cur=None;cv=0
        v,b,s=game(N,k);cnt+=1
        if v>=cv-1e-9:cur=N;cv=v
        if v>best+1e-6:best=v;print(f'k={k} C={v:.4f} n={len(N)} tau={b} N={N} T={[(bits(t),m) for t,m in s][:14]}',flush=True)
    print('graphs',cnt,'best',best)
