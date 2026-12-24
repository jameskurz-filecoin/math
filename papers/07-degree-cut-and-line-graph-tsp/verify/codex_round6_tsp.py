# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "networkx>=3.4", "scipy>=1.13", "ortools>=9.12", "pynauty", "sympy"]
# ///
"""Round 6A. Numerical proposals, integer verification. Run with assertions enabled."""

import argparse
import ctypes
import itertools
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

import codex_round5 as r5
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# For large batches use 128-bit integer products. All certificate errors in units 1/B.
# Solve L V_i = b_i. Check the residual and correct via V_j^T (b_i-L V_i).
source = r"""
#include <algorithm>
#include <vector>
#include <cassert>
#include <cstdint>
using namespace std;
using I=int64_t;
using X=__int128;
const I B=I(1)<<50;
X ax(X x){ return x<0?-x:x; }
I up(X x){assert(x>=0 && x<X(B)*B); return (x+B-1)>>50;}
// Optional rational targets in numerator/denominator pairs, one per column.
extern "C" void certify_target(int batch,int n,I *edges,I *w,I *V,I *K,I *G,I *ans,I *target){
 const I C=target?1<<24:1<<20;
 assert(!target || batch==1);
 const int shift=target?76:80;
 int m=2*n;
 assert(n>=5 && n<=256);
 vector<I> R(n*m),H(m*m);
 vector<X> b(n);
 for(int z=0;z<batch;z++,edges+=2*m,w+=m,V+=n*m,K+=m*m,G+=m*m,ans+=3){
   I worst=0, maxw=0, eps=0;
   for(int j=0;j<m;j++){
     assert(w[j]>=B && w[j]<=(target?1024:64)*B);
     maxw=max(maxw,w[j]);
     assert(edges[2*j]>=0 && edges[2*j]<n && edges[2*j+1]>=0 && edges[2*j+1]<n);
     for(int l=0;l<n;l++) assert(ax(V[j*n+l])<=2*B);
   }
   for(int i=0;i<m;i++){
     fill(b.begin(),b.end(),0);
     b[edges[2*i]]=X(B)*B; b[edges[2*i+1]]=-X(B)*B;
     I *v=V+i*n;
     for(int j=0;j<m;j++){
       X t=X(w[j])*(v[edges[2*j]]-v[edges[2*j+1]]);
       b[edges[2*j]]-=t; b[edges[2*j+1]]+=t;
     }
     I s=0;
     for(int l=0;l<n;l++){
       assert(ax(b[l])<X(B)*(1<<27));
       R[i*n+l]=(b[l]+B/2)>>50;
       s+=abs(R[i*n+l])+1;
     }
     worst=max(worst,s);
     if(target){
       assert(s<(1<<28));
       // Evaluate diagonal with extra guard bits before multiplying by w.
       X cv=X(v[edges[2*i]]-v[edges[2*i+1]])*(1<<16);
       for(int l=0;l<n;l++) cv+=(((b[l]+(X(1)<<33))>>34)*v[l]+B/2)>>50;
       X num=target[2*i],den=target[2*i+1];
       assert(num>=0 && num<=den && den<=1000000000);
       assert(ax(cv)<(X(1)<<66));
       X diag=(cv*w[i]+(X(1)<<65))>>66;
       eps=max(eps,I((ax(diag*den-num*B)+den-1)/den)+1+
                  up(X(w[i])*((2*n*B>>16)+X(n)*s*s)/B+1));
     }
   }
   assert(worst<(1<<29));
   // Exact voltage difference b_j^T L^+ b_i differs from corrected one
   // by at most n*worst^2/B^2 plus rounding of the residual.
   I voltage=n+1+up(X(n)*worst*worst);
   I ke=0;
   for(int i=0;i<m;i++) for(int j=i;j<m;j++){
     X y=0;
     for(int l=0;l<n;l++) y+=X(R[i*n+l])*V[j*n+l];
     I v=V[i*n+edges[2*j]]-V[i*n+edges[2*j+1]]+((y+B/2)>>50);
     I k=K[i*m+j];
     assert(k==K[j*m+i] && ax(k)<=B);
     // sqrt proposal, then certify by squaring.
     I a=I(__builtin_sqrt(double(w[i])*w[j])+0.5);
     I tol=target?512:16;
     assert(a>=B && a<=1025*B && X(a-tol)*(a-tol)<=X(w[i])*w[j]
                   && X(a+tol)*(a+tol)>=X(w[i])*w[j]);
     I err=up(ax(X(a)*v-X(B)*k)+X(tol)*ax(v)+X(maxw)*voltage);
     ke=max(ke,err);
     if(!target && i==j) eps=max(eps,err+I((ax(X(m)*k-X(n-1)*B)+m-1)/m));
     // H/C approximates covariance + J/m, entry error <= 2/C if ke small.
     X p=X(i==j?B:0)*k-X(k)*k;
     H[i*m+j]=H[j*m+i]=((p+(X(1)<<(shift-1)))>>shift)+(C+m/2)/m;
   }
   assert(ke<(target?1<<24:1<<25));
   I norm=0,defect=0;
   for(int i=0;i<m;i++){
     I s=0;
     for(int j=0;j<m;j++){assert(ax(G[i*m+j])<4096*C);s+=abs(G[i*m+j]);}
     norm=max(norm,s);
   }
   for(int i=0;i<m;i++){
     X s=0;
     for(int j=0;j<m;j++){
       X y=0;
       for(int l=0;l<m;l++) y+=X(G[i*m+l])*H[l*m+j];
       s+=ax(y-(i==j?C*C:0));
     }
     assert(s<X(C)*C);
     defect=max(defect,I(s));
   }
   assert(defect+X(2)*m*norm<C*C/2);
   // Inverse norm <= 2*norm/C. Covariance on ball >= half.
   I r=1;while(r*r<m)r++;
   I root=(X(4)*norm*eps*r)/C+1;
   assert(root*4*m<B);
   ans[0]=ke;ans[1]=eps;ans[2]=root;
 }
}
extern "C" void certify(int batch,int n,I *edges,I *w,I *V,I *K,I *G,I *ans){
 certify_target(batch,n,edges,w,V,K,G,ans,nullptr);
}
// Verify a proposed orthogonal diagonalization of S=I-2K. d <= 32.
extern "C" void signs(int batch,int d,I *S,I *Q,I *D,I *err,I *out){
 assert(d>=2 && d<=32);
 for(int z=0;z<batch;z++,S+=d*d,Q+=d*d,D+=d,err++,out+=3){
   for(int i=0;i<d*d;i++)assert(ax(S[i])<=2*B && ax(Q[i])<=2*B);
   I maxres=0;
   for(int i=0;i<d;i++){
     assert(ax(D[i])<=2*B && (i==0 || D[i-1]<=D[i]));
     for(int j=0;j<d;j++){
       X a=0,b=0;
       for(int l=0;l<d;l++){
         a+=X(Q[l*d+i])*Q[l*d+j];
         b+=X(S[i*d+l])*Q[l*d+j];
       }
       assert(ax(a-(i==j?X(B)*B:0))<=128*X(B));
       maxres=max(maxres,up(ax(b-X(Q[i*d+j])*D[j])));
     }
   }
   // Replace Q by its orthogonal polar factor (distance <=128d/B).
   // ||S||<=2, ||diag||<=2. Weyl, then clip to [-1,1].
   I rad=d*(maxres+512)+*err;
   I det=B, h=0, amb=0;
   for(int i=0;i<d;i++){
     I a=clamp(D[i],-B,B);
     if(ax(a)<=rad)amb++;
     else if(a<0)h++;
     det=(X(det)*a+B/2)>>50;
   }
   out[0]=det;out[1]=d*(rad+1);out[2]=amb?(-10*amb-h):h;
 }
}
"""
B = 1 << 50


def compile_checker():
    with tempfile.TemporaryDirectory() as t:
        p = Path(t) / "verify.so"
        subprocess.run(
            [
                "c++",
                "-shared",
                "-fPIC",
                "-O3",
                "-std=c++17",
                "-x",
                "c++",
                "-",
                "-o",
                str(p),
            ],
            input=source.encode(),
            check=True,
        )
        obj = ctypes.CDLL(str(p))
    for f, count in [(obj.certify, 6), (obj.certify_target, 7), (obj.signs, 5)]:
        f.argtypes = [ctypes.c_int] * 2 + [
            np.ctypeslib.ndpointer(np.int64, flags="C_CONTIGUOUS")
        ] * count
        f.restype = None
    return obj


def fixed(a, scale=B):
    return np.ascontiguousarray(np.rint(a * scale), dtype=np.int64)


def fit(E, checker):
    batch, m, _ = E.shape
    n = m // 2
    A = np.zeros((batch, n, m))
    for j in (0, 1):
        A[np.arange(batch)[:, None], E[:, :, j], np.arange(m)] = 1 - 2 * j
    A = A[:, 1:]
    x = np.zeros((batch, m))
    for step in range(25):
        w = np.exp(x - x.min(axis=1, keepdims=True))
        V = np.linalg.solve((A * w[:, None]) @ A.transpose(0, 2, 1), A)
        D = np.sqrt(w)
        K = (A.transpose(0, 2, 1) @ V) * D[:, None] * D[:, :, None]
        K = (K + K.transpose(0, 2, 1)) / 2
        p = np.diagonal(K, axis1=1, axis2=2)
        H = 1 / m - K * K + np.eye(m) * p[:, None]
        if np.max(abs(p - (n - 1) / m)) < 2e-13:
            break
        x += np.linalg.solve(H, ((n - 1) / m - p)[:, :, None])[:, :, 0]
    assert np.max(abs(p - (n - 1) / m)) < 1e-10
    v = fixed(np.pad(V.transpose(0, 2, 1), ((0, 0), (0, 0), (1, 0))))
    result = np.empty((batch, 3), np.int64)
    k = fixed(K)
    checker.certify(
        batch, n, E, fixed(w), v, k, fixed(np.linalg.inv(H), 1 << 20), result
    )
    ke, _eps, root = result.T
    # K projection varies at speed <= 1 per unit Euclidean log-weight step.
    # S error for all restrictions (size <=6).
    err = 2 * (6 * ke + root)
    assert np.all(err < B // 100)
    return k, err, w


def spectral(k, err, idx, checker):
    batch, t, d = idx.shape
    S = (
        B * np.eye(d, dtype=np.int64)
        - 2
        * k[
            np.arange(batch)[:, None, None, None],
            idx[:, :, :, None],
            idx[:, :, None, :],
        ]
    )
    a, q = np.linalg.eigh(S / B)
    out = np.empty((batch, t, 3), np.int64)
    checker.signs(
        batch * t,
        d,
        np.ascontiguousarray(S),
        fixed(q),
        fixed(a),
        np.repeat(err, t),
        out,
    )
    return out.transpose(2, 0, 1)


def sweep(E, checker):
    batch, m, _ = E.shape
    n = m // 2
    k, err, w = fit(E, checker)
    inc = (np.argsort(E.reshape(batch, -1), axis=1) // 2).reshape(batch, n, 4)
    p, pr, _ = spectral(k, err, inc, checker)
    p = B - p  # numerator over 2B
    u, v = E.transpose(2, 0, 1)
    a = np.arange(batch)[:, None]
    cuts = np.concatenate([inc[a, u], inc[a, v]], axis=2)
    # Both copies of a common index disappear from the parity cut.
    if np.any(np.all(E[:, 1:] == E[:, :-1], axis=2)):
        assert batch == 1
        rows = []
        for i, j in E[0]:
            ix = sorted(set(inc[0, i]) ^ set(inc[0, j]))
            rows.append(spectral(k, err, np.array([[ix]]), checker)[:, 0, 0])
        d, dr, h = np.array(rows).T[:, None, :]
    else:
        ix = cuts[cuts != np.arange(m)[None, :, None]].reshape(batch, m, 6)
        d, dr, h = spectral(k, err, ix, checker)
    om = B - d
    tau = p[a, u] + p[a, v] + om
    tr = pr[a, u] + pr[a, v] + dr
    return [(p - pr, p + pr), (om - dr, om + dr), (tau - tr, tau + tr)], h, w


def named():
    return {
        "Belt": r5.belt(),
        "Petersen": r5.wire(nx.petersen_graph()),
        "Flower": r5.wire(r5.flower(5)),
        "Tutte": r5.wire(nx.tutte_graph()),
        "Meredith": r5.meredith(),
        "Ring": r5.wire(nx.petersen_graph(), 4),
        "R30": nx.random_regular_graph(4, 30, seed=7),
        "R50": nx.random_regular_graph(4, 50, seed=11),
    }


def summarize(stats, h):
    fmt = lambda a, b: (int(a) * 10**8 // b, -((-int(a) * 10**8) // b))
    for (lo, hi), den in zip(stats, [2 * B, 2 * B, 4 * B]):
        print(
            (fmt(lo.min(), den)[0], fmt(hi.min(), den)[1]),
            (fmt(lo.max(), den)[0], fmt(hi.max(), den)[1]),
            end=" ",
        )
    print(Counter(map(int, h.flat)), flush=True)


def catalog(geng, top, checker):
    for n in range(5, top + 1):
        labels = []
        graphs = []
        for lab in subprocess.check_output(
            [geng, "-cq", "-d4", "-D4", str(n)]
        ).splitlines():
            _, E = r5.data(nx.from_graph6_bytes(lab))
            if r5.tier2(n, E):
                labels.append(lab)
                graphs.append(E)
        res = []
        hist = []
        ties = 0
        for j in range(0, len(graphs), 256):
            st, h, _ = sweep(np.array(graphs[j : j + 256], np.int64), checker)
            res.append(
                np.array([[lo.min(), hi.min(), lo.max(), hi.max()] for lo, hi in st])
            )
            for i, e in zip(*np.where(h < 0)):
                null, neg = divmod(-int(h[i, e]), 10)
                assert tie_nullity(graphs[j + i], graphs[j + i][e]) >= null, (
                    labels[j + i],
                    e,
                )
                h[i, e] = neg
                ties += 1
            hist.append(h)
        print("catalog", n, len(labels), "ties", ties, end=" ")
        r = np.array(res)
        summarize(
            [
                (
                    np.array([x[:, 0].min(), x[:, 2].max()]),
                    np.array([x[:, 1].min(), x[:, 3].max()]),
                )
                for x in r.transpose(1, 0, 2)
            ],
            np.concatenate(hist),
        )


def run_named(checker):
    # Smallest counterexample to the no-three-heavy-roots conjecture.
    n, E = r5.data(nx.from_graph6_bytes(b"FUzro"))
    assert r5.tier2(n, E)
    st, h, _ = sweep(np.array([E], np.int64), checker)
    e = E.index((0, 2))
    assert h[0, e] == 3 and st[1][0][0, e] > B
    print("FUzro (0,2) h=3, omega interval", *[F(int(x[0, e]), 2 * B) for x in st[1]])
    for name, g in named().items():
        n, E = r5.data(g)
        print(name, n, r5.tier2(n, E), end=" ", flush=True)
        st, h, _ = sweep(np.array([E], np.int64), checker)
        assert h.min() >= 0
        summarize(st, h)


def tie_nullity(E, e):
    """For a tie prove nullity via an orbit-wise shrunk subspace."""
    import sympy as sp

    n = len(E) // 2
    parts, _ = r5.orbits(n, E)
    blocks = []
    for part in parts:
        A = sp.zeros(n - 1)
        for i in part:
            a, b = E[i]
            col = sp.eye(n)[:, a] - sp.eye(n)[:, b]
            col = col[:-1, :]
            A += (-1) ** len(set(e) & set(E[i])) * col * col.T
        blocks.append(A)
    rng = np.random.default_rng(32)
    cols = []
    for _ in range(4):
        L = sum((int(rng.integers(1, 100)) * a for a in blocks), sp.zeros(n - 1))
        cols.extend(L.nullspace())
    assert cols
    U = sp.Matrix.hstack(*cols)
    return U.rank() - sp.Matrix.hstack(*(a * U for a in blocks)).rank()


def torus(m):
    import sympy as sp

    n = m * m
    dirs = [(1, 0), (-1, 0), (0, 1), (0, -1)]

    def idx(x, y):
        return tuple(sorted(min(i % m, -i % m) for i in (x, y)))

    def add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    I = {
        p: j
        for j, p in enumerate(sorted({idx(x, y) for x in range(m) for y in range(m)}))
    }
    L = 4 * sp.eye(len(I))
    rhs = -sp.ones(len(I), 1)
    for p, i in I.items():
        for a in dirs:
            L[i, I[idx(*add(p, a))]] -= 1
    rhs[0] = n - 1
    g = sp.zeros(1, 1).col_join(L[1:, 1:].inv(method="DM") * rhs[1:, :] / n)
    assert L * g * n == rhs

    def z(a, b):
        return g[I[idx(a[0] - b[0], a[1] - b[1])]]

    u, v = (0, 0), (1, 0)
    E = [(u, v)] + [
        (w, add(w, a)) for w in (u, v) for a in dirs if add(w, a) not in (u, v)
    ]
    K = sp.Matrix([[z(a, c) + z(b, d) - z(a, d) - z(b, c) for c, d in E] for a, b in E])
    assert all(x == sp.Rational(n - 1, 2 * n) for x in K.diagonal())
    p = F(1 - (sp.eye(4) - 2 * K[:4, :4]).det()) / 2
    S = sp.eye(6) - 2 * K[1:, 1:]
    o = F(1 - S.det()) / 2
    t = p + o / 2
    # Descartes is exact because all roots are real.
    coeff = [sp.sign(c) for c in (-S).charpoly().all_coeffs() if c]
    h = sum(a != b for a, b in itertools.pairwise(coeff))
    print(
        "torus",
        m,
        h,
        *[int(x * 10**9) for x in (p, o, t, F(4, 3) - F(1, n) + t / 6)],
        p,
        o,
    )


def ledger(margin=F(0), old=False, verbose=False):
    from codex_round2 import patterns
    from scipy.sparse import coo_matrix

    # sparse global LP. Each variable is a unit linear form.
    class L(Counter):
        def __add__(self, y):
            r = L(self)
            r.update(y if isinstance(y, L) else {0: y})
            return r

        __radd__ = __add__

        def __neg__(self):
            return self * (-1)

        def __sub__(self, y):
            return self + -y

        def __rsub__(self, y):
            return -self + y

        def __mul__(self, y):
            return L({k: v * y for k, v in self.items()})

        __rmul__ = __mul__

        def __truediv__(self, y):
            return self * F(1, y)

    names = ["one"]

    def var(name=""):
        names.append(name)
        return L({len(names) - 1: 1})

    rows = []
    tags = []
    tag = "global"

    def le(x, y, name=""):
        rows.append(L() + x - y)
        tags.append((tag, name))

    g, a, U, V, M, h, cap, cheap = [var(x) for x in "gaUVMhcD"]
    b = F(1, 4)
    s = g / 2 if old else var("s")
    # global rows
    le(4 * M + g + margin, 4 * b)
    le(2 * h, M)
    le(a, b)
    le(a - F(1, 8), h)
    if not old:
        le(a, 2 * h)
        le(s, h)
        le(h, s)
        le(s, F(1, 10))
        le(s, (1 - 2 * F(1, 27) - F(1, 16)) / 8)
    le(g, 2 * h)
    le(g, F(4, 27) if old else F(1, 5))
    triple = F(5, 72) if old else F(1, 10)
    le(g, h + triple)
    le(g, s + triple)
    le(g, 2 * s)
    le(h, a)
    if old:
        le(2 * cap + 2 * h + g, 2 * b)
    else:
        le(cap, s)
        le(2 * h + g, 2 * b)
    le(a, F(13, 54))
    if old:
        le(b / 2 + 2 * a, 2 * M)
        le(b + a, 2 * cheap)
        le(b / 2, a)
        for x in [U, M - b / 2]:
            le(M - b / 2 + x + a + g, 2 * b)
    else:
        le(b * F(3, 2), 2 * M)
        le(b * F(3, 2), 2 * cheap)
        for x in [V, M - b / 2]:
            le(M - b / 2 + x + b / 2 + g, 2 * b)
    cnt = 0
    global_count = len(rows)
    # K5 terminal balance, conditioning on internal degree parity class.
    trees = list(nx.SpanningTreeIterator(nx.complete_graph(4)))
    assert len(trees) == 16
    for j in (1, 2, 3):
        for parity in (0, 1):
            sub = [T for T in trees if (T.degree(0) + T.degree(1)) % 2 == parity]
            assert (
                len(sub) == 8
                and sum(T.degree(0) - T.has_edge(0, j) == 1 for T in sub) >= 4
            )
    for pa in patterns():
        E0, bottom, W = pa
        star = E0 == [(0, 1), (0, 2), (0, 3)] and sum(bottom) == 4
        for branch in [1, 2, 3] if star else [0]:
            cnt += 1
            tag = (E0, bottom, W, branch)
            E = E0 + [
                (i, 4) for i in range(4) for _ in range(3 - sum(i in e for e in E0))
            ]
            t = []
            A = []
            r = []
            d = [[] for _ in range(4)]
            for k, (i, j) in enumerate(E):
                x, y, z = var(), var(), var()
                d[i].append(y)
                if j < 4:
                    d[j].append(z)
                credit = 0
                if branch == 3 and k in (1, 2):
                    credit = var()
                    le(2 * credit, y)
                    le(2 * credit, z)
                top = j < 4 and not (bottom[i] or bottom[j]) and len(E0) < 6
                c = y + z - credit
                t.append(x)
                A.append(c)
                r.append(
                    (x if old or (i, 4) not in E[:k] else x - s)
                    if j == 4
                    else x * (F(3, 4) if top else F(1, 2))
                )
                le(x, 0 if (i, j) in W else a, "t")
                if top:
                    le(x, F(1, 8))
                le(c, U, "U")
                le(c - 3 * x / 8, V, "V")
                if j == 4:
                    le(z, 0)
                    le(c + s, x, "s")
                    le(c, cap, "cap")
            for i in range(4):
                J = [k for k, e in enumerate(E) if i in e]
                m = cheap if (branch == 1 and i < 2) or (branch == 2 and i >= 2) else M
                q, loss, far, near = (
                    (b / 2, m - b / 2, b / 2, m - b / 2)
                    if bottom[i]
                    else (5 * a / 8, V, a if old else a / 2, U if old else V)
                )
                le(q, sum(d[i]), "budget")
                if branch == 3:
                    le(sum(d[i]), q)
                le(sum(A[k] - t[k] for k in J) + g + loss, q, "terminal")
                le(sum(r[k] for k in J) + far, 2 * M, "M")
                N = [c if old else c + x - y for c, x, y in zip(A, r, t)]
                for k in J:
                    H = [j for j in J if j != k]
                    le(sum(N[j] for j in H) + r[k] + far + g, 2 * b, "end far")
                    le(N[k] + sum(r[j] for j in H) + near + g, 2 * b, "end near")
    trip = [
        (i, j, float(v))
        for i, row in enumerate(rows)
        for j, v in row.items()
        if j and v
    ]
    i, j, v = zip(*trip)
    mat = coo_matrix((v, (i, j)), shape=(len(rows), len(names))).tocsr()
    cost = np.zeros(len(names))
    cost[1] = -1
    rhs = [-float(r[0]) for r in rows]
    sol = linprog(
        cost,
        mat,
        rhs,
        bounds=[(1, 1)] + [(0, None)] * (len(names) - 1),
        method="highs-ds",
    )
    assert sol.success
    if verbose:
        for i, y in enumerate(sol.ineqlin.marginals):
            if y:
                print(i, tags[i], F(float(y)).limit_denominator(10**6))

    def rat(x):
        return F(float(x)).limit_denominator(10**8)

    p = list(map(rat, sol.x))
    assert p[0] == 1 and min(p) >= 0
    for i, row in enumerate(rows):
        d = sum(p[j] * v for j, v in row.items())
        assert d <= 0, (tags[i], d)
    dual = L()
    for y, row in zip(sol.ineqlin.marginals, rows):
        if y:
            assert y < 0
            dual = dual + row * (-rat(y))
    assert (
        dual[0] == -p[1]
        and dual[1] == 1
        and all(v >= 0 for j, v in dual.items() if j > 1)
    ), dual
    assert cnt == 120
    if margin in (0, F(1, 128)) and not old:
        assert p[1] == F(549, 2936) and F(3, 2) - p[1] / 24 == F(35049, 23488)
    assert all(isinstance(v, (int, F)) for row in rows for v in row.values())
    print(
        "ledger",
        old,
        margin,
        cnt,
        len(rows),
        global_count,
        len(p) - 1,
        *p[1 : 10 if not old else 9],
        F(3, 2) - p[1] / 24,
    )


def wilson(n, E, w, samples):
    import bisect

    rng = np.random.default_rng(48)
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(E):
        adj[u].append((v, w[i]))
        adj[v].append((u, w[i]))
    p = [np.cumsum([x for _, x in row]) for row in adj]
    c = [(x / x[-1]).tolist() for x in p]
    for _ in range(samples):
        visited = {0}
        nxt = {}
        odd = np.zeros(n, dtype=bool)
        for u in range(1, n):
            v = u
            while v not in visited:
                nxt[v] = adj[v][bisect.bisect(c[v], rng.random())][0]
                v = nxt[v]
            v = u
            while v not in visited:
                visited.add(v)
                odd[v] ^= True
                odd[nxt[v]] ^= True
                v = nxt[v]
        yield odd, np.array([nxt.get(u) == v or nxt.get(v) == u for u, v in E])


def charges(n, E, c, cuts):
    from scipy.optimize import linear_sum_assignment

    u, v = np.array(E).T
    inc = np.argsort(np.array(E).flatten()).reshape(n, 4) // 2
    near = inc[np.arange(n), np.argmin(c[inc], axis=1)]
    cheap = c[near]
    gains = np.maximum(0, cheap[u] + cheap[v] - c)
    price = np.zeros((n, n), dtype=int)
    price[u, v] = price[v, u] = gains

    def get(odd, active):
        ee = ~(odd[u] | odd[v])
        extra = 2 * (~ee).astype(int)

        def eligible(extra):
            ok = ee.copy()
            ok[active[extra[active].sum(axis=1) < 6]] = False
            assert np.all((4 + extra - ok)[active].sum(axis=1) >= 24)
            return ok

        share = eligible(extra)
        J = np.flatnonzero(odd)
        p = price[np.ix_(J, J)]
        i, j = linear_sum_assignment(p, maximize=True)
        if n <= 10:
            # Check absence of profitable assignment cycles.
            change = p[:, j] - p[i, j][:, None]
            for k in i:
                change = np.maximum(change, change[:, k, None] + change[None, k, :])
            assert np.all(change.diagonal() <= 0)
        keep = p[i, j] > 0
        mat = np.zeros((n, n), dtype=int)
        mat[J[i[keep]], J[j[keep]]] = 1
        used = mat[u, v] + mat[v, u]
        rest = 2 * odd.astype(int) - mat.sum(0) - mat.sum(1)
        assert min(rest) >= 0
        x = 4 * used
        np.add.at(x, near, 4 * rest)
        assert x @ c == 8 * cheap[odd].sum() - 4 * p[i, j].sum()
        assert np.all(x[inc[odd]].sum(axis=1) >= 8)
        reroute = eligible(x)
        # Each row is an augmentation in units of 1/24.
        return np.array(
            [ee, share, reroute, 4 + extra, 4 + extra - share, 4 + x, 4 + x - reroute],
            dtype=np.int64,
        )

    return get


def costs(n, E):
    rng = np.random.default_rng(97)
    z = rng.integers(1, 10, n)
    return {
        "unit": np.ones(2 * n, dtype=int),
        "vertex": np.array([z[u] + z[v] for u, v in E]),
        "edge": rng.integers(1, 10, 2 * n),
    }


def sample(checker, samples):
    for name, g in list(named().items())[:4] + [
        (
            "T10",
            nx.convert_node_labels_to_integers(nx.grid_2d_graph(10, 10, periodic=True)),
        )
    ]:
        n, E = r5.data(g)
        assert r5.tier2(n, E)
        cuts = r5.sixcuts(n, E)
        _, _, w = fit(np.array([E]), checker)
        cs = costs(n, E)
        rules = [charges(n, E, c, cuts) for c in cs.values()]
        sums = np.zeros((len(cs), 7, len(E)), dtype=np.int64)
        for o, t in wilson(n, E, w[0], samples):
            active = cuts[t[cuts].sum(axis=1) % 2 == 1]
            for j, r in enumerate(rules):
                sums[j] += r(o, active)
        for (kind, c), a in zip(cs.items(), sums):
            num = a[3:] @ c
            print(
                name,
                kind,
                "min",
                *a[:3].min(axis=1),
                "ratios",
                *(round(1 - 1 / n + k / (12 * samples * c.sum()), 6) for k in num),
                "max fixed",
                round(1 - 1 / n + a[4].max() / (12 * samples), 6),
                flush=True,
            )


def exact_small(geng, checker, top=9):
    import sympy as sp

    for n in range(5, top + 1):
        worst = np.zeros((3, 4))
        low = np.ones((3, 3))
        cnt = 0
        for lab in subprocess.check_output(
            [geng, "-cq", "-d4", "-D4", str(n)]
        ).splitlines():
            _, E = r5.data(nx.from_graph6_bytes(lab))
            if not r5.tier2(n, E):
                continue
            cnt += 1
            cuts = r5.sixcuts(n, E)
            _, err, w = fit(np.array([E]), checker)
            # For the exact rounded law use all parity characters by the matrix tree theorem.
            # For target law, each event probability changes by <= n * log-weight radius.
            A = sp.zeros(n - 1, len(E))
            for k, (i, j) in enumerate(E):
                A[i, k] = 1
                if j < n - 1:
                    A[j, k] = -1
            D = A * sp.diag(*map(int, fixed(w[0])))
            masks = [(1 << i) | (1 << j) for i, j in E]
            co = []
            shores = {}
            for S in range(1 << (n - 1)):
                ix = tuple(i for i, x in enumerate(masks) if (x & S).bit_count() == 1)
                co.append(
                    int(
                        ((D - 2 * D[:, ix] * sp.eye(2 * n)[list(ix), :]) * A.T).det(
                            method="domain-ge"
                        )
                    )
                    if ix
                    else int((D * A.T).det(method="domain-ge"))
                )
                if len(ix) == 6:
                    shores[ix] = S
            shore = [shores[tuple(row)] for row in cuts]
            assert len(shore) == len(shores)
            total = co[0] * len(co)
            for j in range(n - 1):
                for i in range(len(co)):
                    k = i ^ (1 << j)
                    if k > i:
                        co[i], co[k] = co[i] + co[k], co[i] - co[k]
            assert sum(co) == total and min(co) >= 0 and co[0] == 0
            cs = costs(n, E)
            rules = [charges(n, E, c, cuts) for c in cs.values()]
            vals = np.zeros((3, 7, len(E)), dtype=object)
            for i, q in enumerate(co):
                if q:
                    odd = np.array(
                        [bool(i >> j & 1) for j in range(n - 1)]
                        + [bool(i.bit_count() % 2)]
                    )
                    active = cuts[[bool((i & S).bit_count() % 2) for S in shore]]
                    for j, r in enumerate(rules):
                        vals[j] += q * r(odd, active).astype(object)
            delta = F(n * int(err[0]), B)
            for j, c in enumerate(cs.values()):
                for k, row in enumerate(vals[j][:3]):
                    x = F(min(row), total) - delta
                    assert x > 0, (lab, j, k, x)
                    low[j, k] = min(low[j, k], int(x * 10**6) / 10**6)
                for k, row in enumerate(vals[j][3:]):
                    val = (
                        F(n - 1, n) + F(row @ c, 12 * total * int(c.sum())) + 2 * delta
                    )
                    worst[j, k] = max(worst[j, k], -((-val * 10**6) // 1) / 10**6)
        print("exact", n, cnt, low, worst, flush=True)


def polynomials():
    from math import comb

    import sympy as sp

    x, z = sp.symbols("x z")

    def verify(poly, l, r):
        f = sp.Poly(sp.cancel(poly).subs(x, l + (r - l) * z), z)
        n = f.degree()
        co = [
            sum(f.nth(j) * F(comb(k, j), comb(n, j)) for j in range(k + 1))
            for k in range(n + 1)
        ]
        print("Bernstein", l, r, *co)
        assert min(co) >= 0

    Q = sp.Rational
    e = (1 - 2 * x) * x * x / 2
    p = (1 - x) * (1 + x) ** 2 / 4
    verify((p - Q(1, 27)) / 2 - (1 - x) * (3 * e + Q(1, 10)), 0, Q(1, 3))
    verify(p - Q(1, 27) - 4 * e - Q(1, 5), 0, Q(1, 5))
    verify(p - 4 * e - Q(1, 5), Q(1, 5), Q(1, 3))
    verify(
        p - 4 * e - Q(1, 5) - 4 * (Q(1, 54) - p * x / (4 * (1 - x))), Q(1, 5), Q(1, 3)
    )


def planar(geng, top):
    for n in range(5, top + 1):
        count = 0
        for lab in subprocess.check_output(
            [geng, "-cq", "-d4", "-D4", str(n)]
        ).splitlines():
            g = nx.from_graph6_bytes(lab)
            _, E = r5.data(g)
            if not r5.tier2(n, E) or not nx.check_planarity(g)[0]:
                continue
            assert r5.decomposition(n, E)
            count += 1
        print("planar", n, count, flush=True)
    for b in [r5.planar_base(), nx.tutte_graph()]:
        assert r5.quotient(b, 2) >= F(1, 3)


def rescore():
    # Replicate the 300 draws and indexing of frankfurt_track1_test.
    import random

    import frankfurt_track1_test as ft

    for g in [
        nx.complete_graph(5),
        nx.octahedral_graph(),
        nx.complete_bipartite_graph(4, 4),
        ft.build_belt(),
        ft.build_petersen_ring(),
        named()["R30"],
        named()["R50"],
    ]:
        nodes = list(g)
        n = len(g)
        rng = random.Random(42)
        E = [tuple(sorted(e)) for e in g.edges()]
        idx = {e: j for j, e in enumerate(E)}
        masks = set()
        trees = []
        odds = []
        touch = []
        for t in range(300):
            root = rng.choice(nodes)
            if t < 225:
                seq = [(root, iter(rng.sample(list(g[root]), g.degree(root))))]
                seen = {root}
                edges = []
                while seq:
                    u, it = seq[-1]
                    v = next(it, None)
                    if v is None:
                        seq.pop()
                    elif v not in seen:
                        seen.add(v)
                        edges.append((u, v))
                        adj = list(g[v])
                        rng.shuffle(adj)
                        seq.append((v, iter(adj)))
            else:
                H = nx.Graph()
                for u, v in E:
                    H.add_edge(u, v, weight=rng.random())
                edges = nx.minimum_spanning_tree(H).edges()
            key = tuple(sorted(idx[tuple(sorted(e))] for e in edges))
            if key in masks:
                continue
            masks.add(key)
            tree = nx.Graph([E[i] for i in key])
            assert nx.is_tree(tree) and len(tree) == n
            trees.append([int(i in key) for i in range(len(E))])
            odds.append([tree.degree(v) % 2 for v in nodes])
            touch.append(
                [int(bool(tree.degree(u) % 2 or tree.degree(v) % 2)) for u, v in E]
            )
        k = len(trees)
        A = np.array(trees).T
        scores = []
        for par, d in [(odds, 3), (touch, 6)]:
            mat = np.vstack(
                (
                    np.c_[A, -np.ones(len(E)) / 2, np.zeros(len(E))],
                    np.c_[
                        np.array(par).T, np.zeros(len(par[0])), -np.ones(len(par[0]))
                    ],
                )
            )
            sol = linprog(
                [0] * k + [1, 1 / d],
                mat,
                np.zeros(len(mat)),
                [[1] * k + [0, 0]],
                [1],
                method="highs",
            )
            assert sol.success
            w = [round(x * 10**12) for x in sol.x[:k]]
            assert min(w) >= 0 and 0 < sum(w) < 2**60
            a = F(int(max(A @ w)), sum(w)) * 2 + F(1, 3)
            b = F(int(max(np.array(touch).T @ w)), sum(w) * 6)
            if d == 3:
                scores.append(a + F(int(max(np.array(odds).T @ w)), sum(w) * 3))
            scores.append(a + b)
        print("pool", n, k, *(int(-((-v * 10**7) // 1)) for v in scores))


def factors():
    # Complementary 2-factors via alternating Euler tours. Connect cycles by
    # Kruskal, then take a uniform orbit average and the shared join.
    import random

    rng = random.Random(703)
    for name, g in named().items():
        n, E = r5.data(g)
        if not r5.tier2(n, E):
            continue
        parts, _ = r5.orbits(n, E)
        adj = [[i for i, e in enumerate(E) if v in e] for v in range(n)]
        rows = set()
        for _ in range(500):
            seen = set()
            st = [(0, None)]
            order = []
            for a in adj:
                rng.shuffle(a)
            ix = [0] * n
            while st:
                v, e = st[-1]
                while ix[v] < 4 and adj[v][ix[v]] in seen:
                    ix[v] += 1
                if ix[v] == 4:
                    st.pop()
                    if e is not None:
                        order.append(e)
                else:
                    i = adj[v][ix[v]]
                    seen.add(i)
                    st.append((sum(E[i]) - v, i))
            row = np.zeros(2 * n, dtype=int)
            for t in [0, 1]:
                forest = nx.utils.UnionFind(range(n))
                f = np.zeros(2 * n, dtype=int)
                for i in order[t::2]:
                    f[i] = 1
                    forest.union(*E[i])
                assert np.all(f[adj].sum(axis=1) == 2)
                seq = list(order[1 - t :: 2])
                rng.shuffle(seq)
                for i in seq:
                    u, v = E[i]
                    if forest[u] != forest[v]:
                        forest.union(u, v)
                        f[i] = 1
                assert len(list(forest.to_sets())) == 1
                o = f[adj].sum(axis=1) % 2
                row += 12 * f + 2 + np.array([o[u] | o[v] for u, v in E])
            rows.add(tuple(int(row[j].sum()) for j in parts))
        T = np.array(sorted(rows)).T
        s = np.array(list(map(len, parts)))
        sol = linprog(
            [0] * len(rows) + [1],
            np.c_[T, -s],
            np.zeros(len(s)),
            [[1] * len(rows) + [0]],
            [1],
        )
        assert sol.success
        w = np.rint(sol.x[:-1] * 10**9).astype(np.int64)
        assert w.min() >= 0 and 0 < w.sum() <= 2 * 10**9
        # factor pair sum / 2, charges scaled by 12, divide by 1/2.
        ratio = max(F(int(a), int(b) * int(w.sum()) * 12) for a, b in zip(T @ w, s))
        print("factors", name, len(rows), ratio, float(ratio), flush=True)


def matching():
    import sympy as sp

    # Attain F=1/16 in the local PSD relaxation.
    K = sp.ones(6) / 6 + sp.diag(*[sp.eye(3) - sp.ones(3) / 3] * 2) / 4
    assert K.eigenvals() == {1: 1, sp.Rational(1, 4): 4, 0: 1}
    assert set(K.diagonal()) == {sp.Rational(1, 3)}
    assert 2 * (sp.eye(3) - 2 * K[:3, :3]).det() - (
        sp.eye(6) - 2 * K
    ).det() == sp.Rational(1, 16)
    eps = F(1, 5000)
    p = eps / 8
    d = F(1, 10000)
    h = F(1, 500)
    t = F(1, 16) - eps
    assert F(1, 64) + F(1, 27) < t and F(1, 27) < t
    assert 4 * eps < h and eps < F(1, 100)
    r = F(8, 25)
    assert (1 - F(1, 10)) / 2 - h >= F(2, 5)
    x = r - h
    D = (1 - 2 * x) * ((1 + 4 * d + 2 * h + 2 * x) / 3) ** 3
    assert 4 * x > 1 and D < F(3, 50)
    assert max(F(1, 27), F(9, 160)) + F(3, 500) < t
    assert (1 - 2 * d - h - 3 * r) * (1 - F(1, 3) / F(2, 5)) > h
    rho = 2 * r * F(3, 2)
    assert rho == F(24, 25)
    both = F(2, 3) * (1 - rho) * (1 - (F(5, 3) - rho)) * F(2, 5) ** 2
    assert both > F(1, 1000) > p and (1 - r) ** 5 * F(2, 5) > p
    slack = 1 - F(1, 6) - F(15, 384) - F(2, 3)
    assert slack / 20000 > p / 6 and slack > 7 * p / 6
    assert F(187, 128) - p / 6 == F(10957, 7500)
    print("matching", D, both, slack, p, F(187, 128) - p / 6)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "mode",
        choices=["proof", "named", "catalog", "sample", "exact", "planar", "all"],
        nargs="?",
        default="proof",
    )
    parser.add_argument("--top", type=int, default=14)
    parser.add_argument("--small", type=int, default=9)
    parser.add_argument("--geng", default="geng")
    parser.add_argument("--samples", type=int, default=4000)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run with assertions")

    def run(mode):
        return args.mode in (mode, "all")

    if run("proof"):
        polynomials()
        ledger(old=True)
        ledger()
        ledger(F(1, 128))
        matching()
    if any(run(t) for t in ["catalog", "named", "sample", "exact"]):
        checker = compile_checker()
    if run("named"):
        run_named(checker)
        for m in (20, 32):
            torus(m)
        rescore()
        factors()
    if run("catalog"):
        catalog(args.geng, args.top, checker)
    if run("sample"):
        sample(checker, args.samples)
    if run("exact"):
        exact_small(args.geng, checker, args.small)
    if run("planar"):
        planar(args.geng, args.top)


if __name__ == "__main__":
    main()
