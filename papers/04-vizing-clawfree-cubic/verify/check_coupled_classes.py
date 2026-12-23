#!/usr/bin/env python3
"""Round 13, coupled reception on classes. Checks for notes/opus_round13_coupled_classes.md.

  certs                     exact integer certificates for L(M12), L(M18) and the static ceiling 29/6
  fuzz  SEED SECONDS        every inequality on actual dominating sets of products (exact gamma, rho, alpha)
  scan  SEED SECONDS KIND   transfer LP against gamma (floating point); KIND = cubic | lcubic | line | gen
  stuck                     the cubic graph where the small transfer family stops short of gamma
"""
import itertools, random, sys, time, warnings
from functools import lru_cache
import networkx as nx, numpy as np
warnings.filterwarnings("ignore")

# ---------- bitmask graphs ----------
def masks(G):
    G = nx.convert_node_labels_to_integers(G, ordering="sorted"); n = len(G)
    return n, [(1 << v) | sum(1 << u for u in G[v]) for v in range(n)]
def pop(x): return bin(x).count("1")
def cov(N, S):
    r = 0
    while S: b = S & -S; r |= N[b.bit_length()-1]; S ^= b
    return r
def gamma(n, N, U=None):
    U = (1 << n)-1 if U is None else U
    best = [pop(U)]; big = max(map(pop, N))
    def go(U, k):
        if not U: best[0] = min(best[0], k); return
        if k-(-pop(U)//big) >= best[0]: return
        v = (U & -U).bit_length()-1
        for w in sorted((i for i in range(n) if N[v] >> i & 1), key=lambda i: -pop(N[i] & U)): go(U & ~N[w], k+1)
    go(U, 0); return best[0]
def indep(adj, A):
    @lru_cache(None)
    def f(A):
        if not A: return 0
        v = (A & -A).bit_length()-1; r = 1+f(A & ~adj[v])
        return max(r, f(A & ~(1 << v))) if adj[v] & A & ~(1 << v) else r
    return f(A)
def rho(n, N, A=None): return indep([cov(N, x) for x in N], (1 << n)-1 if A is None else A)
def alpha(n, N): return indep(N, (1 << n)-1)
def clawfree(H): return all(H.subgraph(c).number_of_edges() for v in H for c in itertools.combinations(H[v], 3))

# ---------- transfer prices ----------
def price2(T, C, N, S, K):
    """Doubled price of row types T (array) with C = N[T], for target S and transfer set K."""
    hit = (T & S) != 0; cv = (S & ~C) == 0; tk = (T & K) != 0; F = K
    for h, x in enumerate(N):
        if S & ~x == 0: F |= 1 << h
    return np.where(hit, 2, (cv | tk).astype(np.int64)+(cv & ((F & ~C) == 0)))
def types(n, g):
    if g < 2: return np.zeros(0, np.int64)
    return np.concatenate([(np.int64(1) << np.array(list(itertools.combinations(range(n), k)), np.int64)).sum(1) for k in range(1, g)])
def nbs(T, N):
    C = np.zeros_like(T)
    for i, x in enumerate(N): C |= np.where(T >> i & 1, x, 0)
    return C

# ---------- fuzz ----------
def placement(a, NG, b, NH, rng):
    nb = {(g, h): [(g, x) for x in range(b) if NH[h] >> x & 1]+[(x, h) for x in range(a) if NG[g] >> x & 1 and x != g]
          for g in range(a) for h in range(b)}
    un = set(nb); D = set(); mode = rng.random(); pref = {k: rng.random() for k in nb}
    while un:
        v = rng.choice(sorted(un)) if mode < .5 else min(un, key=pref.get)
        w = max(nb[v], key=lambda z: sum(q in un for q in nb[z])+rng.random()*(2 if mode < .7 else .5))
        D.add(w); un -= set(nb[w])
    cnt = {k: sum(q in D for q in nb[k]) for k in nb}
    for z in sorted(D, key=lambda _: rng.random()):
        if all(cnt[q] >= 2 for q in nb[z]):
            D.discard(z)
            for q in nb[z]: cnt[q] -= 1
    assert all(any(q in D for q in nb[k]) for k in nb)
    return D
def first(rng):
    k = rng.random(); s = rng.randrange(10**9)
    if k < .4: return nx.gnp_random_graph(rng.randint(2, 8), rng.uniform(.15, .7), seed=s)
    if k < .6: return nx.cycle_graph(rng.randint(3, 10))
    if k < .8:
        n = rng.randint(2, 9); return nx.Graph([(i, rng.randrange(i)) for i in range(1, n)])
    return nx.disjoint_union(nx.cycle_graph(4), nx.cycle_graph(rng.choice([4, 5])))
def second(rng):
    k = rng.random()
    if k < .4: return "cubic", nx.random_regular_graph(3, rng.choice([4, 6, 8, 8, 10, 12]), seed=rng.randrange(10**9))
    while k < .75:
        L = nx.line_graph(nx.gnm_random_graph(rng.randint(4, 8), rng.randint(4, 12), seed=rng.randrange(10**9)))
        if len(L) > 2: return "line", L
    while 1:
        H = nx.gnp_random_graph(rng.randint(4, 9), rng.uniform(.4, .8), seed=rng.randrange(10**9))
        if clawfree(H): return "claw-free", H
def fuzz(seed, limit):
    rng = random.Random(seed); end = time.time()+limit; seen = {}; places = checks = 0
    while time.time() < end:
        a, NG = masks(first(rng)); kind, H = second(rng); b, NH = masks(H)
        m, r, n, al = gamma(a, NG), rho(a, NG), gamma(b, NH), alpha(b, NH)
        q = max(map(pop, NH)); cf = clawfree(H); dup = (a, tuple(NG), b, tuple(NH))
        seen.setdefault(kind, set()).add(dup)
        if kind == "cubic": assert 26*n <= 11*b and 8*n <= 3*b
        for _ in range(2):
            D = placement(a, NG, b, NH, rng); d = len(D); places += 1
            T = [sum(1 << h for g, h in D if g == x) for x in range(a)]; C = [cov(NH, t) for t in T]
            assert (q+1)*d >= b*(2*m-r) and q*d >= q*r*n+(m-r)*b                     # degree_pair, degree_reserve
            assert d*(q*(q+1)*n-b) >= m*b*(2*q*n-b)                                  # degree_bound
            for s in range(b):                                                       # one label of `paired`
                hit = sum(t >> s & 1 for t in T); U = sum(1 << x for x in range(a) if C[x] >> s & 1 and not T[x] >> s & 1)
                assert 2*m <= 2*hit+pop(U)+rho(a, NG, U)
            for _ in range(6):                                                       # two_covers
                S = sum(1 << i for i in rng.sample(range(b), rng.randint(1, min(3, b))))
                K = sum(1 << i for i in rng.sample(range(b), rng.randint(0, min(3, b))))
                assert 2*m <= int(price2(np.array(T), np.array(C), NH, S, K).sum())
            if kind == "cubic": assert 1067*d >= 806*m*n and 39*d >= 32*m*n
            if cf:
                assert 2*d >= al*(2*m-r) and 2*d >= 2*r*n+(m-r)*al and 4*d > 3*m*n
                assert 4*n*d >= al*m*(4*n-al) if al <= 2*n else d >= m*n
            checks += 1
    print("fuzz seed", seed, {k: len(v) for k, v in seen.items()}, "distinct labeled products", sum(map(len, seen.values())),
          "placements", places, "violations 0", flush=True)

# ---------- exact certificates ----------
def ladder(n):
    F = nx.cycle_graph(n); F.add_edges_from((i, i+n//2) for i in range(n//2))
    E = sorted(tuple(sorted(e)) for e in F.edges()); ix = {e: i for i, e in enumerate(E)}
    N = [sum(1 << j for j, f in enumerate(E) if set(e) & set(f)) for e in E]
    P = [[ix[tuple(sorted(((s*u+t) % n, (s*v+t) % n)))] for u, v in E] for s in (1, -1) for t in range(n)]
    return E, N, P
def move(x, p): return sum(1 << j for i, j in enumerate(p) if x >> i & 1)
def certs():
    for n, g, k, dom, base in ((12, 5, 8, 66073, [([(0, 1)], [], 1), ([(7, 8)], [(0, 11), (3, 4)], 2), ([(0, 6), (2, 8), (4, 10)], [], 2)]),
                               (18, 7, 18, 19071497, [([(0, 1)], [], 1), ([(3, 4)], [(0, 17), (7, 8)], 4), ([(2, 11)], [(0, 9), (4, 13)], 4)])):
        E, N, P = ladder(n); M = len(E); enc = lambda L: sum(1 << E.index(e) for e in L)
        cols = [(s, t, w) for S, K, w in base for s, t in sorted({(move(enc(S), p), move(enc(K), p)) for p in P})]
        T = types(M, g); C = nbs(T, N); size = sum((T >> i) & 1 for i in range(M))
        tot = sum(w*price2(T, C, N, s, t) for s, t, w in cols); W = sum(c[2] for c in cols)
        assert (tot <= 2*k*size).all() and W == k*g                    # rows of size >= g cost at most 2W
        assert (C != (1 << M)-1).all() and cov(N, dom) == (1 << M)-1 and pop(dom) == g
        print(f"L(M{n}): gamma={g}, {len(cols)} columns, {len(T)} smaller types, sum of weights {W}={k}*{g}: exact")
    E, N, P = ladder(12); S = np.arange(1, 1 << 18, dtype=np.int64); t = np.zeros(len(S), np.int64); mass = 0
    for a, w in ((788, 4), (2052, 1), (8388, 8), (16932, 2)):
        orb = sorted({move(a, p) for p in P}); mass += w*pop(a)
        for x in orb:
            c = cov(N, x); hit = (S & x) != 0; cv = (S & ~c) == 0; act = np.zeros(len(S), bool)
            for h in range(18):
                if not c >> h & 1: act |= (S & ~N[h]) == 0
            t += w*(24//len(orb))*np.where(hit, 2, cv.astype(np.int64)+(cv & ~act))
    assert t.min() >= 2*12*24 and mass*6 == 29*12
    print("L(M12): coupled reception WITHOUT transfers is at most 29/6 on all", len(S), "targets")

# ---------- LP scan ----------
def tau(H, kmax=2, rich=False):
    from scipy.optimize import linprog
    n, N = masks(H); g = gamma(n, N); T = types(n, g)
    if g == 1: return 1, 1, 1
    C = nbs(T, N); size = np.array([pop(int(t)) for t in T], float); S = [1 << i for i in range(n)]
    if rich: S = sorted(set(S) | set(N) | {x & ~(1 << i) for i, x in enumerate(N)}-{0} | {1 << i | 1 << j for i in range(n) for j in range(i)})
    Ks = [sum(1 << i for i in c) for k in range(kmax+1) for c in itertools.combinations(range(n), k)]
    cand = [(s, K) for s in S for K in Ks if not s & K]
    A = np.array([price2(T, C, N, s, K) for s, K in cand], np.float32)/2; act = [i for i, c in enumerate(cand) if not c[1]]; t0 = None
    for _ in range(80):
        for me in ("highs", "highs-ds", "highs-ipm"):
            r = linprog(-np.ones(len(act)), A_ub=A[act].T.astype(float), b_ub=size, method=me)
            if r.fun is not None: break
        if r.fun is None: return g, None, None
        t0 = min(-r.fun, g) if t0 is None else t0
        if -r.fun >= g-1e-7: return g, t0, g
        y = -r.ineqlin.marginals; s = y > 1e-10; pr = A[:, s] @ y[s].astype(np.float32); old = set(act)
        new = [i for i in np.argsort(pr)[:60] if pr[i] < 1-1e-5 and i not in old]
        if not new: break
        act += new
    return g, t0, -r.fun
def scan(seed, limit, kind):
    rng = random.Random(seed); end = time.time()+limit; c = {}; bad = []
    while time.time() < end:
        s = rng.randrange(10**9)
        if kind == "cubic": H = nx.random_regular_graph(3, rng.choice([10, 12, 12, 14, 14, 16]), seed=s)
        elif kind == "lcubic": H = nx.line_graph(nx.random_regular_graph(3, rng.choice([8, 10, 12]), seed=s))
        elif kind == "line": H = nx.line_graph(nx.gnm_random_graph(rng.randint(8, 12), rng.randint(11, 16), seed=s))
        else: H = nx.gnm_random_graph(rng.randint(10, 13), rng.randint(12, 20), seed=s)
        if len(H) < 4 or not nx.is_connected(H): continue
        g, a, b = tau(H); key = "solver failed" if b is None else (g, "static=g" if a > g-1e-6 else "static<g", "transfer=g" if b > g-1e-6 else "transfer<g")
        c[key] = c.get(key, 0)+1
        if b is not None and b < g-1e-6: bad.append((round(b, 5), g))
    print("scan", kind, "seed", seed, "graphs", sum(c.values()), c, "below gamma:", bad, flush=True)
STUCK = [(0,7),(0,8),(1,3),(1,9),(3,11),(4,7),(4,8),(4,12),(0,5),(5,6),(5,10),(2,6),(6,13),(1,8),(7,9),(9,13),(2,10),(10,11),(11,13),(2,12),(3,12)]

if __name__ == "__main__":
    a = sys.argv[1:] or ["certs"]
    if a[0] == "certs": certs()
    elif a[0] == "fuzz": fuzz(int(a[1]), float(a[2]))
    elif a[0] == "scan": scan(int(a[1]), float(a[2]), a[3])
    elif a[0] == "stuck":
        H = nx.Graph(STUCK); print("singletons, |K|<=2:", tau(H), " |K|<=3:", tau(H, 3), " larger targets:", tau(H, 2, True))
