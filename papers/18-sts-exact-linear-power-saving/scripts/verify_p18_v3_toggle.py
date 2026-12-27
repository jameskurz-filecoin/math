"""Exact cancellation in the proof of Proposition 9.9.

All partial systems on 7 or 8 points with a given number of blocks are enumerated,
together with all systems of one or two alternating paths of 2j steps.  The signed
sum over the systems in which some path has no conflict must vanish exactly.  The
sum over the remaining systems is printed; it is not zero in general.
"""
import itertools
pr=lambda a,b:(a,b) if a<b else (b,a)
def packs(k,used,cur):
    if len(cur)==l: yield tuple(cur); return
    for m in range(k,len(trip)):
        ps={pr(a,b) for a,b in itertools.combinations(sorted(trip[m]),2)}
        if not ps&used: yield from packs(m+1,used|ps,cur+[trip[m]])
def paths(third,x,a,b):
    un=lambda u,v: pr(u,v) not in third
    out=[]
    if not un(x,a) or un(x,b): return out
    def go(seq):
        if len(seq)==2*j+1:
            if seq[-1]==b: out.append(seq)
            return
        g=seq[-1]
        for v in range(N):
            if v==x or v in seq or not un(g,v) or un(x,v): continue
            w=third[pr(x,v)]
            if w in seq: continue
            go(seq+[v,w])
    go([a]); return out
supp=lambda x,s:{pr(x,v) for v in s}|{pr(s[k],s[k+1]) for k in range(len(s)-1)}
def run(size,cfg,F,D):
    global N,l,j,trip
    N,l,j=size; trip=[frozenset(t) for t in itertools.combinations(range(N),3)]
    good=bad=0; nsys=0; E0=set(F)|{pr(x,v) for x,a,b in D for v in (a,b)}
    for P in packs(0,set(),[]):
        third={}
        for T in P:
            a,b,c=T; third[pr(a,b)]=c; third[pr(a,c)]=b; third[pr(b,c)]=a
        if any(f in third for f in F): continue
        w=1
        for x,a,b in D: w*=(pr(x,b) in third)-(pr(x,a) in third)
        if not w: continue
        fam=[[(1,s) for s in paths(third,x,a,b)]+[(-1,s) for s in paths(third,x,b,a)] for x,a,b in cfg]
        for sy in itertools.product(*fam):
            S=[supp(c[0],s) for c,(_,s) in zip(cfg,sy)]; sg=w
            for g,_ in sy: sg*=g
            iso=any(not(S[i]&E0) and all(not(S[i]&S[k]) for k in range(len(S)) if k!=i) for i in range(len(S)))
            nsys+=1
            if iso: good+=sg
            else: bad+=sg
    assert good==0
    print('N',N,'blocks',l,'j',j,'paths',cfg,'F',F,'D',D,'| systems',nsys,'| conflicted part',bad)
    return bad
CASES=[([(0,1,2)],[(1,3)],[]),([(0,1,2),(3,4,5)],[],[]),([(0,1,2),(0,3,4)],[],[]),
       ([(0,1,2)],[(1,3)],[(3,4,5)]),([(0,1,2),(5,3,4)],[(1,3)],[]),
       ([(0,1,2),(5,3,4)],[(1,3),(1,5)],[]),([(0,1,2)],[(1,3)],[(4,3,5)])]
if __name__=='__main__':
    rest=[run(size,*c) for size in ((7,3,1),(7,4,2),(8,3,1)) for c in CASES]
    assert len(rest)==21 and any(rest)
    print('All 21 conflict-free signed sums are exactly zero')
    print('PASS')
