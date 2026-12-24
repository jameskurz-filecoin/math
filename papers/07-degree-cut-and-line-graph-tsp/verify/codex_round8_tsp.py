# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "networkx>=3.4", "scipy>=1.13", "ortools>=9.12", "pynauty", "sympy"]
# ///
"""Metric TSP Round 8. Run with assertions. See notes/codex_round8_tsp.md."""

import argparse
import ctypes
import random
import subprocess
import tempfile
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

import codex_round5 as r5
import codex_round6_tsp as r6
import networkx as nx
import numpy as np
import pynauty
from codex_round6_tsp import B, fixed
from scipy.optimize import brentq, linprog


def graphs(geng, d, n):
    for s in subprocess.check_output([geng, "-cq", f"-d{d}D{d}", str(n)]).splitlines():
        yield nx.from_graph6_bytes(s)


def matchings(n, E):
    adj = [[] for _ in range(n)]
    for a, b in E:
        adj[a].append(b)
        adj[b].append(a)

    def rec(mask, skip):
        if not mask:
            yield ()
            return
        u = (mask & -mask).bit_length() - 1
        mask ^= 1 << u
        if skip:
            yield from rec(mask, False)
        for v in adj[u]:
            if mask >> v & 1:
                for p in rec(mask ^ (1 << v), skip):
                    yield ((u, v),) + p

    yield from rec((1 << n) - 1, n % 2)


# Specialization of the Round 6A integer checker for contracted graphs.
# One instance, m columns, rational targets, and signed blocks up to order 32.
CHECKER_SOURCE = r"""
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
// Rational targets in numerator/denominator pairs, one per column.
extern "C" void certify_target(int m,int n,I *edges,I *w,I *V,I *K,I *G,I *ans,I *target){
 const I C=1<<24;
 assert(target);
 const int shift=76;

 assert(n>=3 && n<=256 && m>=n && m<=3*n);
 vector<I> R(n*m),H(m*m);
 vector<X> b(n);
 {
   I worst=0, maxw=0, eps=0;
   for(int j=0;j<m;j++){
     assert(w[j]>=B && w[j]<=1024*B);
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
     {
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
     I tol=512;
     assert(a>=B && a<=1025*B && X(a-tol)*(a-tol)<=X(w[i])*w[j]
                   && X(a+tol)*(a+tol)>=X(w[i])*w[j]);
     I err=up(ax(X(a)*v-X(B)*k)+X(tol)*ax(v)+X(maxw)*voltage);
     ke=max(ke,err);
     // H/C approximates covariance + J/m, entry error <= 2/C if ke small.
     X p=X(i==j?B:0)*k-X(k)*k;
     H[i*m+j]=H[j*m+i]=((p+(X(1)<<(shift-1)))>>shift)+(C+m/2)/m;
   }
   assert(ke<1<<24);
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
   assert(root*8*n<B);
   ans[0]=ke;ans[1]=eps;ans[2]=root;
 }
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


def make_checker():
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
            input=CHECKER_SOURCE.encode(),
            check=True,
        )
        obj = ctypes.CDLL(str(p))
    for f, count in [(obj.certify_target, 7), (obj.signs, 5)]:
        f.argtypes = [ctypes.c_int] * 2 + [
            np.ctypeslib.ndpointer(np.int64, flags="C_CONTIGUOUS")
        ] * count
        f.restype = None
    return obj


def fit(Q, s, checker):
    n = max(map(max, Q)) + 1
    m = len(Q)
    assert m * s == n - 1
    target = np.tile(np.array([s.numerator, s.denominator], dtype=np.int64), (m, 1))
    A = np.zeros((n, m))
    u, v = np.array(Q).T
    A[u, np.arange(m)] = 1
    A[v, np.arange(m)] = -1
    A = A[1:]
    x = np.zeros(m)
    for _ in range(60):
        w = np.exp(x - x.min())
        V = np.linalg.solve((A * w) @ A.T, A)
        K = (A.T @ V) * np.sqrt(w)[:, None] * np.sqrt(w)
        K = (K + K.T) / 2
        p = np.diag(K)
        H = np.diag(p) - K * K + 1 / m
        diff = float(s) - p
        if max(abs(diff)) < (3e-14 if n < 100 else 3e-12):
            break
        step = np.linalg.solve(H, diff)
        x += step / max(1, max(abs(step)) / 2)
    else:
        raise ArithmeticError("no convergence")
    assert max(w) < 1024, (max(w), max(abs(diff)))
    k = fixed(K)
    ans = np.zeros(3, dtype=np.int64)
    checker.certify_target(
        m,
        n,
        np.array(Q),
        fixed(w),
        fixed(np.pad(V.T, ((0, 0), (1, 0)))),
        k,
        fixed(np.linalg.inv(H), 1 << 24),
        ans,
        target,
    )
    return k, int(ans[0]), int(ans[2])


def torus_fit(Q, m, s):
    # Contract vertical dimers, leaving two horizontal copies and one vertical.
    h = m // 2
    n = h * m
    freq = lambda l: 4 * np.sin(np.pi * np.arange(l) / l) ** 2

    def green(t):
        den = freq(h)[:, None] + 2 * t * t * freq(m)
        den[0, 0] = 1
        return np.fft.ifft2(1 / den).real

    def residual(t):
        g = green(t)
        return 2 * t * t * (g[0, 0] - g[0, 1]) - float(s)

    D = 10**10

    def bracket(a):
        g = fixed(green(a / D)).astype(object)
        g = np.maximum(g, g[(-np.arange(h)) % h][:, (-np.arange(m)) % m])
        r = D * D * (n * (2 * g - np.roll(g, 1, 0) - np.roll(g, -1, 0)) + B)
        r += 2 * a * a * n * (2 * g - np.roll(g, 1, 1) - np.roll(g, -1, 1))
        r[0, 0] -= B * D * D * n
        assert r.sum() == 0
        return (
            g,
            F(a * a * (2 * g[0, 0] - g[0, 1] - g[0, -1]), B * D * D),
            F(abs(r).sum(), B * D * D * n),
        )

    a = round(D * brentq(residual, 0.1, 4, xtol=1e-14)) - 5
    b = a + 10
    G, p, e = bracket(a)
    _, q, f = bracket(b)
    assert a > 0 and p + e < s < q - f and max(map(abs, G.flat)) < 2**59
    u, v = np.array(Q).T

    def at(i, j):
        return np.array(
            G[(i[:, None] // m - j // m) % h, (i[:, None] % m - j % m) % m],
            dtype=np.int64,
        )

    L = at(u, u) + at(v, v) - at(u, v) - at(v, u)
    w = np.where(u // m == v // m, a, D).astype(object)
    k = np.array(
        (L.astype(object) * w[:, None] * w + D * D // 2) // (D * D), dtype=np.int64
    )
    assert np.array_equal(k, k.T)
    return (
        k,
        1 - int(-2 * e * B * F(max(a, D) ** 2, min(a, D) ** 2) // 1),
        1 + 2 * (b - a) * B // a,
    )


def orientation(n, E, M, checker, torus=0):
    # OE,OE on f=uv means even,odd,even,odd in the residual tree.
    mate = {x: y for a, b in M for x, y in [(a, b), (b, a)]}
    pair = {x: i for i, p in enumerate(M) for x in p}
    R = [e for e in E if e not in M]
    Q = [(pair.get(a, len(M)), pair.get(b, len(M))) for a, b in R]
    s = F(n - len(M) - 1, len(R))
    tests = [(u, mate[u], v, mate[v]) for u, v in R if u in mate and v in mate]
    if n == 5:
        # Exposed singleton must be a leaf. One of four parallel edges
        # between pairs, and one of four at the leaf, independently.
        choices = [[e for e, q in zip(R, Q) if (2 in q) == bit] for bit in (0, 1)]
        assert list(map(len, choices)) == [4, 4]

        def count(T):
            return sum(
                all((sum(x in e for e in row) % 2) == i % 2 for i, x in enumerate(T))
                for row in product(*choices)
            )

        p = [(count(T) * B, T) for T in tests]
        return min(p), max(p), 0, len(p)
    K, ke, radius = torus_fit(Q, torus, s) if torus else fit(Q, s, checker)
    inc = r5.masks(n, R)
    cuts = {0: 0}
    rows = []
    for a, b, c, d in tests:
        masks = [0]
        for v in (a, c, b, d):
            masks += [i ^ inc[v] for i in masks]
        rows.append([cuts.setdefault(i, len(cuts)) for i in masks])
    groups = defaultdict(list)
    for mask, i in cuts.items():
        if mask:
            idx = []
            while mask:
                bit = mask & -mask
                idx.append(bit.bit_length() - 1)
                mask ^= bit
            groups[len(idx)].append((i, idx))
    chars = np.full(len(cuts), B, dtype=np.int64)
    err = 0
    for size, grp in groups.items():
        ix, z = zip(*grp)
        if size == 1:
            chars[list(ix)] = B - 2 * K[np.array(z).ravel(), np.array(z).ravel()]
            err = max(err, 2 * (ke + radius))
            continue
        val, eps, _ = r6.spectral(
            K[None], np.array([2 * (size * ke + radius)]), np.array([z]), checker
        )
        chars[list(ix)] = val[0]
        err = max(err, int(eps.max()))
    nums = chars[rows] @ np.repeat([1, -1, -1, 1], 4)
    i, j = int(nums.argmin()), int(nums.argmax())
    assert -16 * err <= nums[i] <= nums[j] <= 16 * (B + err)
    return (int(nums[i]), tests[i]), (int(nums[j]), tests[j]), 16 * err, len(rows)


def scan(name, cases, checker, torus=0):
    lo, hi = None, None
    nm = nf = ng = error = 0
    for n, E, law in cases:
        ng += 1
        for M in law:
            a, b, eps, count = orientation(n, E, M, checker, torus)
            nm += 1
            nf += count
            error = max(error, eps)
            if lo is None or lo > a[0]:
                lo = a[0]
                witness = (a[1], M, E)
            hi = b[0] if hi is None else max(hi, b[0])
    D = 16 * B
    if lo <= error and 5 < n <= 11:
        # Confirm a true zero by exhaustive support search, independent of weights.
        T, M, E = witness
        for row in combinations([e for e in E if e not in M], n - 1 - len(M)):
            if all(sum(x in e for e in row) % 2 == i % 2 for i, x in enumerate(T)):
                assert len(set(components(n, M + row))) > 1
        print("zero by support", n)
    print(
        name,
        ng,
        nm,
        nf,
        lo,
        hi,
        error,
        "range*1e8",
        (lo - error) * 10**8 // D,
        -(-(hi + error) * 10**8 // D),
        "argmin",
        witness if n <= 12 else witness[0],
        flush=True,
    )


def small(geng, top):
    checker = make_checker()
    for n in range(5, top + 1):
        scan(
            n,
            (
                (n, E, matchings(n, E))
                for G in graphs(geng, 4, n)
                for _, E in [r5.data(G)]
                if r5.tier2(n, E)
            ),
            checker,
        )


def named():
    checker = make_checker()
    for name, G in r6.named().items():
        if name not in ("Belt", "Petersen", "Flower", "Tutte"):
            continue
        n, E = r5.data(G)
        assert r5.tier2(n, E)
        if name == "Belt":
            law = matchings(n, E)
        else:

            def sample(n=n, E=E):
                for seed in range(24):
                    rng = random.Random(seed)
                    g = nx.Graph()
                    g.add_weighted_edges_from((a, b, rng.getrandbits(40)) for a, b in E)
                    M = nx.max_weight_matching(g, maxcardinality=True)
                    assert len(M) == n // 2
                    yield tuple(sorted(tuple(sorted(e)) for e in M))

            law = sorted(set(sample()))
        scan(name, [(n, E, law)], checker)
    for m in (6, 8, 20, 32):
        G = nx.convert_node_labels_to_integers(nx.grid_2d_graph(m, m, periodic=True))
        n, E = r5.data(G)
        M = tuple((i, i + m) for i in range(n) if i // m % 2 == 0)
        assert set(M) <= set(E)
        scan("torus" + str(m), [(n, E, [M])], checker, m)


def obstruction():
    for k in range(4, 21, 2):
        n = 2 * k
        G = nx.circulant_graph(n, [1, 2])
        _, E = r5.data(G)
        assert r5.tier2(n, E)
        colors = [[] for _ in range(4)]
        for i in range(n):
            colors[i % 2].append(tuple(sorted((i, (i + 1) % n))))
            colors[2 + i // 2 % 2].append(tuple(sorted((i, (i + 2) % n))))
        assert sorted(e for row in colors for e in row) == E
        assert all(len(set(sum(M, ()))) == n for M in colors)
        bundle = [(0, 0), (1, 0), (1, 1)]
        for x, y in bundle:
            count = sum(
                b != x and c != y for (_, b), (c, _) in product(bundle, repeat=2)
            )
            assert count == (4 if (x, y) == (1, 0) else 2)
        print("square", n, F(2, 9 * k), F(4, 9 * k))


def components(n, edges):
    p = list(range(n))
    for a, b in edges:
        if p[a] != p[b]:
            x, y = p[a], p[b]
            p = [y if i == x else i for i in p]
    return p


def cubic(G):
    n = len(G)
    E = sorted(tuple(sorted(e)) for e in G.edges())
    assert set(G) == set(range(n)) and all(d == 3 for _, d in G.degree)
    # For cubic 3-edge-connected graphs every 3- or 4-cut is a bond.
    basis = r5.cycle_basis(n, E)
    syn = [sum((b >> i & 1) << j for j, b in enumerate(basis)) for i in range(len(E))]
    if 0 in syn or len(set(syn)) < len(E):
        return
    single = {x: i for i, x in enumerate(syn)}
    pairs = defaultdict(list)
    cuts = []
    for i, j in combinations(range(len(E)), 2):
        x = syn[i] ^ syn[j]
        if x in single and j < single[x]:
            cuts.append((i, j, single[x]))
        for a, b in pairs[x]:
            if b < i:
                cuts.append((a, b, i, j))
        pairs[x].append((i, j))

    def cyclic(S):
        p = Counter(components(n, [e for i, e in enumerate(E) if i not in S]))
        assert len(p) == 2
        return min(p.values()) > len(S) - 2

    five = not any(map(cyclic, cuts))
    options = list(matchings(n, E))
    mat = np.array([[int(e in M) for e in E] for M in options])
    sol = linprog(
        np.zeros(len(mat)), A_eq=mat.T, b_eq=np.ones(len(E)), method="highs-ds"
    )
    assert sol.success
    law = [
        (M, F(float(x)).limit_denominator(10**7) / 3)
        for M, x in zip(options, sol.x)
        if x > 1e-9
    ]
    assert all(w > 0 for M, w in law) and sum(w for M, w in law) == 1
    assert all(sum(w for M, w in law if e in M) == F(1, 3) for e in E)
    ix = dict(zip(E, range(len(E))))
    inc = [[ix[e] for e in E if v in e] for v in range(n)]
    links = [ab for row in inc for ab in combinations(row, 2)]
    assert len(set(links)) == 3 * n and all(len(r) == 3 for r in inc)
    total = Counter()
    maxq = loops = cols = 0
    for M, w in law:
        A = {ix[e] for e in M}
        assert all(len(A.intersection(c)) == 1 for c in cuts if len(c) == 3)
        C = components(n, [e for e in E if e not in M])
        q = len(set(C))
        maxq = max(q, maxq)
        loops += sum(C[a] == C[b] for a, b in M)
        for num, cap in [(2, 1), (5, 2)] if five else [(2, 1)]:
            # Pack num spanning trees with edge capacities cap, then pad to equality.
            rem = [cap] * len(M)
            trees = []

            def search(trees=trees, num=num, rem=rem, q=q, M=M):
                if len(trees) == num:
                    return True
                for I in combinations([i for i, r in enumerate(rem) if r], q - 1):
                    if trees and I < trees[-1]:
                        continue
                    if (
                        len(
                            set(
                                components(
                                    n, [e for e in E if e not in M] + [M[i] for i in I]
                                )
                            )
                        )
                        > 1
                    ):
                        continue
                    trees.append(I)
                    for i in I:
                        rem[i] -= 1
                    if search():
                        return True
                    for i in I:
                        rem[i] += 1
                    trees.pop()
                return False

            assert search()
            sets = [set(t) for t in trees]
            for i, r in enumerate(rem):
                for S in [S for S in sets if i not in S][:r]:
                    S.add(i)
            assert all(sum(i in S for S in sets) == cap for i in range(len(M)))
            for S, side in product(sets, (0, 1)):
                flip = {m[side] for i, m in enumerate(M) if i not in S}
                J = []
                for h, row in enumerate(inc):
                    for ab in combinations(row, 2):
                        if bool(A.intersection(ab)) != (h in flip):
                            J.append(ab)
                            total[num, ab] += w / (2 * num)
                deg = Counter(x for ab in J for x in ab)
                assert all(deg[i] in (2, 4) for i in range(len(E)))
                assert len(set(components(len(E), J))) == 1 and len(set(J)) == len(J)
                cols += 1
    assert all(total[2, e] == F(7, 12) for e in links)
    assert not five or all(total[5, e] == F(17, 30) for e in links)
    return int(five), len(options), len(law), maxq, loops, cols


def cubics(geng, top):
    for n in range(4, top + 1, 2):
        results = [cubic(g) for g in graphs(geng, 3, n)]
        ok = list(filter(None, results))
        print(
            "cubic",
            n,
            len(results),
            len(ok),
            sum(r[0] for r in ok),
            max(r[3] for r in ok),
            sum(r[-1] for r in ok),
            flush=True,
        )
    for name, g in [
        ("Petersen", nx.petersen_graph()),
        ("Flower", r5.flower(5)),
        ("Tutte", nx.tutte_graph()),
        ("Dodeca", nx.dodecahedral_graph()),
    ] + [("prism" + str(i), nx.circular_ladder_graph(i)) for i in range(3, 11)]:
        print(name, cubic(g), flush=True)


def faces(G):
    ok, P = nx.check_planarity(G)
    assert ok
    seen = set()
    F = []
    for a, b in P.edges():
        if (a, b) not in seen:
            F.append(tuple(P.traverse_face(a, b, seen)))
    assert len(F) == 2 + G.size() - len(G)
    return F


def canonical(G):
    return pynauty.certificate(
        pynauty.Graph(len(G), adjacency_dict={v: list(G[v]) for v in G})
    )


def polyhedra(n):
    # Flip graph of simple sphere triangulations. Then remove independent
    # seams between pairs of triangles, preserving 3-connectivity.
    g = nx.complete_graph(4)
    for v in range(4, n):
        g.add_edges_from((x, v) for x in [0, 1, v - 1])
    triang = [(g, faces(g))]
    seen = {canonical(g)}
    for g, facets in triang:
        opposites = defaultdict(list)
        for f in facets:
            for u, v in combinations(f, 2):
                opposites[tuple(sorted((u, v)))].append(
                    next(x for x in f if x not in (u, v))
                )
        for e, (a, b) in opposites.items():
            if g.has_edge(a, b):
                continue
            h = g.copy()
            h.remove_edge(*e)
            h.add_edge(a, b)
            k = canonical(h)
            if k not in seen:
                seen.add(k)
                triang.append((h, faces(h)))
    for g, facets in triang:
        yield g, facets
        count = Counter(
            tuple(sorted(e)) for f in facets if len(f) == 3 for e in combinations(f, 2)
        )
        for (a, b), c in count.items():
            if c < 2 or min(g.degree(a), g.degree(b)) < 4:
                continue
            h = g.copy()
            h.remove_edge(a, b)
            k = canonical(h)
            if k in seen:
                continue
            seen.add(k)
            # The only new separator must disconnect the deleted edge's ends.
            if nx.node_connectivity(h, a, b) >= 3:
                triang.append((h, faces(h)))


def forest(n, pairs):
    return len(set(components(n, pairs))) == n - len(pairs)


def verify_medial(G, facets, plans):
    E = list(G.edges)
    ix = {frozenset(e): i for i, e in enumerate(E)}
    corners = {
        (j, x): (ix[frozenset((x, f[i - 1]))], ix[frozenset((x, f[(i + 1) % len(f)]))])
        for j, f in enumerate(facets)
        for i, x in enumerate(f)
    }
    assert len(corners) == 2 * len(E)
    hist = Counter()
    for mask, omitted in enumerate(plans, 1):
        cut = [(x, len(G) + j) for j, group in enumerate(omitted) for x in group]
        assert forest(len(G) + len(facets), cut)
        J = [ab for (j, x), ab in corners.items() if x not in omitted[j]]
        deg = Counter(i for ab in J for i in ab)
        assert len(set(components(len(E), J))) == 1 and all(
            deg[i] in (2, 4) for i in range(len(E))
        )
        hist.update((j, x) for j, row in enumerate(omitted) for x in row)
    assert set(hist) == set(corners) and len(plans) == 3


def colorings(G):
    col = {}

    def search():
        if len(col) == len(G):
            yield tuple(col[x] for x in range(len(G)))
            return
        outside = [x for x in G if x not in col]

        def used(x):
            return {col[y] for y in G[x] if y in col}

        x = max(outside, key=lambda v: (len(used(v)), G.degree(v), -v))
        for c in range(min(4, 2 + max(col.values(), default=-1))):
            if c not in used(x):
                col[x] = c
                yield from search()
                del col[x]

    yield from search()


def mixed(G, facets, col):
    # For each face enumerate every triple of legal choices covering its corners.
    n = len(G)
    choices = []
    for f in facets:
        cand = []
        for i in (1, 2, 3):
            groups = [
                tuple(x for x in f if ((col[x] in (0, i)) == side))
                for side in (True, False)
            ]
            cand.append([g for g in groups if len(g) <= len(f) // 2])
        choices.append([z for z in product(*cand) if set(sum(z, ())) == set(f)])
    order = sorted(range(len(facets)), key=lambda j: len(choices[j]))
    plans = [[None] * len(facets) for _ in range(3)]

    def dfs(pos, rows):
        if pos == len(facets):
            return True
        j = order[pos]
        for z in choices[j]:
            new = [r + ([p] if len(p) == 2 else []) for r, p in zip(rows, z)]
            if all(forest(n, r) for r in new):
                for i in range(3):
                    plans[i][j] = z[i]
                if dfs(pos + 1, new):
                    return True
        return False

    if dfs(0, [[], [], []]):
        verify_medial(G, facets, plans)
        return True
    return False


def planar(top):
    for n in range(4, top + 1):
        freq = Counter()
        for G, facets in polyhedra(n):
            assert set(map(len, facets)) <= {3, 4}
            quads = [f for f in facets if len(f) == 4]
            B1 = forest(
                n + len(quads), [(x, n + j) for j, f in enumerate(quads) for x in f]
            )
            freq["all"] += 1
            freq["B1"] += int(B1)
            freq["tri"] += int(not quads)
            freq["quad"] += int(len(quads) == len(facets))
            for i, col in enumerate(colorings(G)):
                if mixed(G, facets, col):
                    freq["retry"] += int(i > 0)
                    freq["maxtries"] = max(freq["maxtries"], i + 1)
                    break
                assert not B1
            else:
                raise ValueError(nx.to_graph6_bytes(G))
        print("plane", n, dict(freq), flush=True)
    for m in (6, 8, 10, 12, 20, 32, 64):
        E = [{tuple(sorted((x, (x + i) % m))) for x in range(m)} for i in (1, 2)]
        swap = {(0, 1), (2, 3), (0, 2), (1, 3)}
        for cycle in E:
            J = cycle ^ swap
            assert len(set(components(m, J))) == 1 and len(J) == m
            assert set(Counter(x for e in J for x in e).values()) == {2}
    for k in (3, 4):
        anti = nx.circulant_graph(2 * k, [1, 2])
        facets = faces(anti)
        assert set(map(len, facets)) == {3, k}
        assert any(mixed(anti, facets, c) for c in colorings(anti))
    # Radial of the triangular bipyramid, a bad *fixed* coloring.
    g = nx.complete_graph(5)
    g.remove_edge(3, 4)
    h = nx.Graph((v, j + 5) for j, f in enumerate(faces(g)) for v in f)
    facets = faces(h)
    assert len(facets) == 9 and not mixed(h, facets, (0,) * 5 + (1,) * 6)
    assert any(mixed(h, facets, c) for c in colorings(h))
    print("antiprisms and radial checks passed")


# Extend the Round 7 ledger, retaining its rational basis and dual checks.
def solve_basis(equations, size):
    """Solve homogeneous tight rows with coordinate zero fixed to one."""
    basis = {}
    for row in equations:
        r = {j: F(v) for j, v in row.items() if v}
        while r:
            k = max(r)
            assert k, "inconsistent proposed basis"
            if k not in basis:
                basis[k] = {j: v / r[k] for j, v in r.items()}
                break
            scale = r[k]
            for j, v in basis[k].items():
                r[j] = r.get(j, 0) - scale * v
                if not r[j]:
                    del r[j]
    assert len(basis) == size - 1, "incomplete proposed basis"
    p = [F(1)]
    for j in range(1, size):
        p.append(-sum((v * p[k] for k, v in basis[j].items() if k != j), F(0)))
    return p


def exact_dual(rows, sol):
    """HiGHS proposes a support and zero reduced costs, never rational values."""
    support = [i for i, y in enumerate(sol.ineqlin.marginals) if y < -1e-10]
    columns = {1: {0: -1}}
    for k, i in enumerate(support, 1):
        for j, v in rows[i].items():
            if j and v and abs(sol.lower.marginals[j]) < 1e-10:
                columns.setdefault(j, {})[k] = v
    weights = solve_basis(columns.values(), len(support) + 1)
    assert min(weights) >= 0
    return dict(zip(support, weights[1:], strict=True))


def ledger(
    mode,
    verbose=False,
    *,
    lam=F(3, 8),
    cycle=F(1, 4),
    exchange9=False,
    net=F(1, 2),
    excess=None,
    certificate=None,
):
    """Optional Round 9 inputs change the LP only, not the Round 8 proof."""
    if mode != "experiment":
        assert (lam, cycle, exchange9, net, excess) == (
            F(3, 8),
            F(1, 4),
            False,
            F(1, 2),
            None,
        )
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

    g, a, V, M, h = [var(x) for x in "gaVMh"]
    b = cycle
    disjoint = (1 - F(1, 27) - (1 - lam) * F(1, 16) - lam * F(8, 27)) / 8
    if exchange9:
        le(h, (1 - lam) * F(373, 3456) + lam * F(149, 1728))
    else:
        le(h, min(F(1, 10), disjoint))
    if excess is not None:
        le(g, M + excess)
    le(h, M / 2)
    if mode == "third":
        le(h, g / 3)
        le(a, g / 3 + F(1, 8))
    if mode == "proved":
        le(g, M + F(2, 125))
    le(4 * M + g, 4 * b)
    le(h, a)
    le(a, min(b, F(13, 54)))
    le(a, M / 2 + F(1, 8))

    le(3 * b / 2, 2 * M)
    for x in [V, M - b / 2]:
        le(M - b / 2 + x + b / 2 + g, 2 * b)
    qtop = F(5, 8) + lam / 8
    cnt = 0
    assert mode == "experiment" or disjoint >= F(1, 10)
    assert (1 - F(1, 27) - F(1, 4)) / 8 >= F(1, 12)
    assert (1 - F(1, 16) - F(2, 27)) / 8 >= F(1, 10)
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
        active = (len(E0) == 3 or (len(E0) == 2 and len(set(sum(E0, ()))) == 3)) and (
            W or exchange9
        )
        pair = []
        if active:
            e = min(W or E0, key=lambda e: bottom[e[0]])
            f = next(a for a in E0 if len(set(e + a)) == 3)
            pair = [e, f]
            assert all(sum(len(set(w + a)) == 3 for a in pair) == 1 for w in W)
        if exchange9 and active:
            # Uniform among adjacent exchanges separating every marked star pair.
            choices = [
                p
                for p in combinations(E0, 2)
                if len(set(sum(p, ()))) == 3
                and all(sum(len(set(w + edge)) == 3 for edge in p) == 1 for w in W)
            ]
            assert choices
            changed = [
                F(sum(any(i in e for e in p) for p in choices), len(choices))
                for i in range(4)
            ]
            assert all(
                changed[i] == 1 for i in range(4) if sum(i in e for e in E0) == 2
            )
        # Retain the three original bottom-star tests.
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
                top = j < 4 and not (bottom[i] or bottom[j]) and len(E0) < 6
                c = y + z
                t.append(x)
                A.append(c)
                weak = (i, j) in W
                if j == 4:
                    reserve = h if (i, 4) in E[:k] else 0
                    if len(E0) == 4:
                        reserve = F(1, 12)
                    elif active and sum(i in f for f in E0) == 2:
                        assert any(i in edge for edge in pair)
                        reserve = lam / 12
                    if (
                        exchange9
                        and active
                        and sum(i in e for e in E0) == 1
                        and (i, 4) not in E[:k]
                    ):
                        reserve = changed[i] * lam * F(149, 1728)
                    if mode == "uniform":
                        reserve = F(1, 12)
                    if mode == "third" and len(E0) == 4:
                        reserve = g / 3
                    le(reserve, x, "reserve")
                    r.append(x - reserve)
                else:
                    r.append(
                        x / 2
                        if len(E0) == 4
                        else x
                        if weak
                        else x * (F(3, 4) if top else F(1, 2))
                    )
                le(x, a, "t")
                if weak:
                    le(
                        x,
                        F(1, 4) if len(E0) == 4 else 7 * lam / 32 if active else 0,
                        "weak",
                    )
                if top:
                    le(x, F(1, 8))

                le(c - (1 - qtop) * x, V, "V")
                if j == 4:
                    le(z, 0)
                    le(
                        c
                        + (
                            0
                            if mode == "free"
                            else g / 3
                            if mode == "third"
                            else g * net
                        ),
                        x,
                        "s",
                    )
                    le(c, h, "cap")
            for i in range(4):
                J = [k for k, e in enumerate(E) if i in e]
                m = M
                q, loss, far, near = (
                    (b / 2, m - b / 2, b / 2, m - b / 2)
                    if bottom[i]
                    else (
                        qtop * a,
                        V,
                        a / 2,
                        V,
                    )
                )
                le(q, sum(d[i]), "budget")
                le(sum(A[k] - t[k] for k in J) + g + loss, q, "terminal")
                R = list(r)
                if bottom[i]:
                    for k in J:
                        if 4 in E[k]:
                            R[k] = r[k] * (1 - b / 2)
                for k in J:
                    le(sum(R[j] for j in J if j != k) + r[k] + far, 2 * M, "M")
                N = [c + x - y for c, x, y in zip(A, r, t)]
                for k in J:
                    H = [j for j in J if j != k]
                    le(
                        sum(A[j] + R[j] - t[j] for j in H) + r[k] + far + g,
                        2 * b,
                        "end far",
                    )
                    le(N[k] + sum(R[j] for j in H) + near + g, 2 * b, "end near")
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
    # Highest column first keeps local systems separate until only
    # global coordinates remain. Check all rows, including inactive ones.
    tight = [{j: 1} for j, val in enumerate(sol.x) if abs(val) < 1e-9]
    tight.extend(row for row, slack in zip(rows, sol.slack) if slack <= 1e-9)
    p = solve_basis(tight, len(names))
    assert p[0] == 1 and min(p) >= 0
    for i, row in enumerate(rows):
        d = sum(p[j] * v for j, v in row.items())
        assert d <= 0, (tags[i], d)
    dual = L()
    weights = exact_dual(rows, sol)
    for i, w in weights.items():
        if verbose:
            print(i, tags[i], -w)
        dual = dual + rows[i] * w
    assert (
        dual[0] == -p[1]
        and dual[1] == 1
        and all(v >= 0 for j, v in dual.items() if j > 1)
    ), dual
    if certificate is not None:
        certificate(rows, tags, p, weights)
    assert cnt == 120
    G, T, _U, P, H = p[1:6]
    assert sum(name == "reserve" for _, name in tags) == 820
    if mode == "proved":
        assert (G, P / 2) == (G_STAR, H_STAR)
        ratio = F(3, 2) - G / 24
        assert ratio == F(53413441973, 35818831104)
        # 1.491211 is a rounded display, strictly below the exact value.
        assert 1491211 < ratio * 10**6 < F(2982423, 2)
        assert F(3, 16) <= P < F(1, 5) and P < G <= F(2, 9) and G / 2 <= T
        assert G - P / 2 >= G / 2 and F(2, 125) + G / 2 <= 3 * P / 2
        assert G - P <= F(2, 125) and G + F(2, 125) <= 2 * P and 2 * G <= 2 * b
        assert F(1, 12) <= P / 2 and H <= P / 2 and G >= 2 * H and 3 * P / 2 >= G
    if mode == "third":
        assert G == F(477, 1984) and G / 3 <= min(P / 2, F(1, 12)) and G / 3 >= lam / 12
        assert H <= G / 3 <= T and 2 * G <= 2 * b
    if mode == "uniform":
        assert (
            F(6, 25) < G <= F(243, 1000)
            and F(1, 12) <= P / 2 <= G / 2 <= T
            and 2 * G <= 2 * b
        )
    print(mode, cnt, len(rows), len(p) - 1, *p[1:6], F(3, 2) - G / 24)
    return tuple(p[1:6])


G_STAR = F(314804683, 1492451296)
H_STAR = F(147155887, 1492451296)


def estimates():
    from math import isqrt

    P = lambda x: (1 - x) * (1 + x) ** 2 / 4
    E = lambda x: (1 - 2 * x) * x**2 / 2
    # P-4E-2/9 = (1-3x)^2(1+15x)/36. For x >= 1/4
    # the attachment cap excludes a > 1/3. No penalties there.
    for t in map(F, range(4)):
        assert P(t) - 4 * E(t) - F(2, 9) == (1 - 3 * t) ** 2 * (1 + 15 * t) / 36
    assert 11**2 < 4 * 2 * 24 and F(1, 8) >= G_STAR - H_STAR
    assert G_STAR <= F(2, 9)
    assert 1 - F(27, 2) * P(F(0)) * (1 - F(2, 3)) < 0

    def certify(x, y, a, b):
        # Only the positive-penalty region needs subdivision. For three
        # edges trim the mass to 1/(2(1-x)), using monotonicity of the
        # original leaf and reflection bounds in a before taking penalties.
        c = 1 - F(27, 2) * P(x) * (1 - 2 * b)
        if c <= 0 or a > (F(1, 2) - x) / (1 - x):
            return 1
        sigma = a / (1 - a)
        v = 1 - sigma
        z = F(1 + isqrt(v.numerator * 10**16 // v.denominator), 10**8)
        assert z * z >= v
        B = (1 - sigma / 4 - z) / 4  # h is increasing
        gap = max(0, P(y) * b - E(x) - B)
        penalty = c * min(F(1, 54), v / 8, gap / (F(1, 2) + c))
        three = max(F(1, 8), (1 + x) ** 2 / 8 - 3 * E(y)) - penalty
        four = P(x) - 4 * E(y) - 2 * penalty
        if three >= G_STAR - H_STAR and four >= F(2, 9):
            return 1
        assert y - x > F(1, 10**6)
        return sum(
            certify(l, r, s, t)
            for l, r in [(x, (x + y) / 2), ((x + y) / 2, y)]
            for s, t in [(a, (a + b) / 2), ((a + b) / 2, b)]
        )

    assert 1 / (2 * (1 - F(1, 4))) == F(2, 3)
    count = certify(F(0), F(1, 4), F(1, 3), F(1, 2))
    d = F(2, 125)
    L = 8 * d / (1 - 8 * d)
    assert 2 * L < 1 and L <= F(39, 100) ** 2
    assert (F(25, 27) - 2 * F(39, 100) - F(1, 16)) / 8 >= d / 2
    assert (F(25, 27) - F(39, 100)) / 4 > G_STAR / 2
    print("estimate rectangles", count, "floors", G_STAR - H_STAR, F(2, 9))


def proof(verbose):
    import codex_round7_radical as r7

    estimates()
    r7.ledger(False)
    for mode in ("proved", "uncapped", "uniform", "third", "free"):
        ledger(mode, verbose)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "task",
        choices=["proof", "named", "small", "cubic", "plane", "all"],
        nargs="?",
        default="all",
    )
    parser.add_argument("--geng", default="geng")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions required")
    if args.task in ("proof", "all"):
        proof(args.verbose)
        obstruction()
    if args.task in ("cubic", "all"):
        cubics(args.geng, 14)
    if args.task in ("plane", "all"):
        planar(10)
    if args.task in ("named", "all"):
        named()
    if args.task in ("small", "all"):
        small(args.geng, 12)


if __name__ == "__main__":
    main()
