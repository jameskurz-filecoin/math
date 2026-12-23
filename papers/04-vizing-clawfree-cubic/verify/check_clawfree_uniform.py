#!/usr/bin/env python3
"""Round 14 checks for notes/opus_round14_line_claw_cubic.md. Every mode is time-limited.

  fuzz SEED SECONDS     each lemma of LineCubicBoost.lean on actual dominating sets of products
  const                 exact rational check of the final arithmetic for 3/4 + 1/25000
  lp                    what the row inequalities alone allow on small claw-free graphs, with and without `One`
  named NAME...         symmetrized transfer LP on named line graphs (no NAME: list them)
  adv SEED SECONDS KIND hill climbing for a line graph that defeats transfers; KIND = gen | cubic
"""
import importlib.util, itertools, os, random, signal, sys, time
from fractions import Fraction as Q
import networkx as nx, numpy as np
_s = importlib.util.spec_from_file_location("r13", os.path.join(os.path.dirname(os.path.abspath(__file__)), "opus_round13_coupled_classes.py"))
r13 = importlib.util.module_from_spec(_s); _s.loader.exec_module(r13)
masks, pop, cov, gamma, rho, alpha, clawfree = r13.masks, r13.pop, r13.cov, r13.gamma, r13.rho, r13.alpha, r13.clawfree
price2, types, nbs, placement, first, move, tau = r13.price2, r13.types, r13.nbs, r13.placement, r13.first, r13.move, r13.tau

# ---------- fuzz ----------
def bits(x): return [i for i in range(x.bit_length()) if x >> i & 1]
def maxindep(N, within, rng, start=0):
    J = start; c = bits(within); rng.shuffle(c)
    for v in c:
        if not N[v] & J: J |= 1 << v
    return J
def second(rng):
    while 1:
        if rng.random() < .55:
            H = nx.line_graph(nx.gnm_random_graph(rng.randint(4, 8), rng.randint(4, 12), seed=rng.randrange(10**9)))
            if len(H) > 2: return "line", H
        else:
            H = nx.gnp_random_graph(rng.randint(4, 9), rng.uniform(.3, .85), seed=rng.randrange(10**9))
            if clawfree(H): return "claw-free", H
def fuzz(seed, limit):
    rng = random.Random(seed); end = time.time()+limit; seen = {}; places = 0; hits = dict(ones=0, picked=0, lost=0, matched=0)
    while time.time() < end:
        a, NG = masks(first(rng)); kind, H = second(rng); b, N = masks(H)
        m, r, n = gamma(a, NG), rho(a, NG), gamma(b, N); q = 2*m-r; full = (1 << b)-1
        seen.setdefault(kind, set()).add((a, tuple(NG), b, tuple(N)))
        for _ in range(2):
            D = placement(a, NG, b, N, rng); d = len(D); places += 1; E = 2*d-q*n; assert E >= 0
            T = [sum(1 << h for g, h in D if g == x) for x in range(a)]; C = [cov(N, t) for t in T]
            mk = [sum(t >> v & 1 for t in T) for v in range(b)]
            nb = [sum(pop(N[s] & t) for t in T) for s in range(b)]; psi = [x+y for x, y in zip(nb, mk)]
            one = [[not T[g] >> u & 1 and N[u] & ~C[g] == 0 and pop(N[u] & T[g]) == 1 for u in range(b)] for g in range(a)]
            ones = [sum(one[g][u] for g in range(a)) for u in range(b)]; hits["ones"] += sum(ones)
            for s in range(b):                                       # psi_rho, psi_ones, psi_gamma
                assert 2*m <= psi[s]+r and 2*m <= psi[s]+ones[s] and m+mk[s] <= psi[s]
            load = lambda J, v: pop(N[v] & J)+(J >> v & 1)
            I = maxindep(N, full, rng)
            def budget(J, S, U):
                assert all(load(J, v) <= 1 for v in U) and all(load(J, v) <= 2 for v in range(b))
                assert sum(psi[s] for s in S)+sum(mk[v] for v in U)+q*n <= 2*d+q*len(S)
            J = maxindep(N, full, rng); budget(J, [s for s in bits(J) if rng.random() < .5], [v for v in range(b) if load(J, v) <= 1])
            low = [v for v in range(b) if not I >> v & 1 and pop(N[v] & I) <= 1]
            waste = [sum(t >> v & 1 for v in low)+sum(max(pop(N[x] & t)-1, 0) for x in bits(I)) for t in T]; assert sum(waste) <= E
            L = rng.choice([Q(158, 100)*m, Q(2*m), Q(3*m)]); R = [c & I for c in C]
            two = [u for u in range(b) if not I >> u & 1 and pop(N[u] & I) == 2 and all(psi[x] <= L for x in bits(N[u] & I))]
            val = [sum(mk[u] for u in two if one[g][u]) for g in range(a)]
            assert m*n <= d+sum(psi[x] for x in bits(I) if psi[x] > L)+sum(mk[u] for u in two)          # two_mass
            for _ in range(3):                                       # lost, family
                F = [g for g in range(a) if rng.random() < .5]; X = 0
                for g in F: X |= T[g]
                Lm = maxindep(N, X, rng); ov = sum(max(sum(R[g] >> x & 1 for g in F)-1, 0) for x in bits(I)); w = sum(waste[g] for g in F)
                assert pop(X & ~Lm) <= ov+w; hits["lost"] += pop(X & ~Lm)
                assert sum(val[g] for g in F)+q*n <= 2*d+q*2*(ov+w)+2*L*ov; hits["picked"] += sum(val[g] for g in F)
            k = Q(m, rng.choice([1, 4, 32])); assert k*sum(val) <= k*(2*q*E+2*k*d+(2*q+2*L)*E)+(2*q+2*L)*q*E      # values
            sg = Q(46, 100)*m; O = [u for u in two if ones[u] <= sg]; rng.shuffle(O); M = []; Y = 0
            for u in O:
                if not N[u] & I & Y: M.append(u); Y |= N[u] & I
            assert all(not N[u] >> v & 1 for u in M for v in M if u != v)
            assert (r-sg)*len(M) <= E and sum(mk[u] for u in O) <= E+2*q*len(M); hits["matched"] += len(M)      # matched
            assert 25000*d >= 18751*m*n
    print("fuzz seed", seed, {k: len(v) for k, v in seen.items()}, "distinct labeled products", sum(map(len, seen.values())),
          "placements", places, "nonzero terms", hits, "violations 0", flush=True)

# ---------- final arithmetic ----------
def const():
    """Normalize m = n = 1 and take d = 3/4 + 1/25000. The chain must end in a contradiction."""
    c = Q(1, 25000); d = Q(3, 4)+c; q = Q(3, 2)+2*c; E = 4*c; r = 2-q; L = Q(158, 100); k = Q(1, 32); s = Q(46, 100)
    heavy = E/(1-q/L); values = 2*q*E+2*k*d+(2*q+2*L)*E+(2*q+2*L)*q*E/k; few = E+2*q*E/(r-s)
    lhs, rhs = s*(1-d-heavy-few), values
    print("needed mass", float(lhs), "> allowed", float(rhs)); assert lhs > rhs

# ---------- row LP ----------
def rowlp(H, use):
    from scipy.optimize import linprog
    n, N = masks(H); g = gamma(n, N); T = types(n, g+1); C = nbs(T, N); f = (1 << n)-1; UN = nbs(f & ~C, N); sz = np.array([pop(int(t)) for t in T], float)
    row = lambda X: np.array([(X >> s) & 1 for s in range(n)], float)
    t, c, iso = row(T), row(C), row(C & ~T & ~UN)
    def ok(r):
        A = [-c, -(c+t)]; b = [-np.ones(n), -(2-r)*np.ones(n)]
        if use: A.append(-(c+t+iso)); b.append(-2*np.ones(n))
        return linprog(sz, A_ub=np.vstack(A), b_ub=np.concatenate(b), method="highs").fun/g > (1+r)/2
    lo, hi = 0., 1.
    for _ in range(20):
        mid = (lo+hi)/2; lo, hi = (mid, hi) if ok(mid) else (lo, mid)
    return g, alpha(n, N), round((1+hi)/2, 4)
def lp():
    K = nx.complete_graph; B = nx.complete_bipartite_graph; W = nx.line_graph
    for k, H in {"C5": nx.cycle_graph(5), "C7": nx.cycle_graph(7), "L(K4)": W(K(4)), "L(K5)": W(K(5)), "L(K6)": W(K(6)), "L(K33)": W(B(3, 3)), "L(K44)": W(B(4, 4))}.items():
        g, al, x = rowlp(H, False); print(f"{k}: gamma={g} alpha={al} without One {x}, with One {rowlp(H, True)[2]}", flush=True)

# ---------- named line graphs ----------
def sym_tau(F, name, kmax=2):
    """Transfer LP on L(F) with rows and columns averaged over automorphisms of F."""
    t0 = time.time(); E = sorted(tuple(sorted(e)) for e in F.edges()); ix = {e: i for i, e in enumerate(E)}; n = len(E)
    N = [sum(1 << j for j, f in enumerate(E) if set(e) & set(f)) for e in E]; g = gamma(n, N); P = []
    for a in nx.isomorphism.GraphMatcher(F, F).isomorphisms_iter():
        P.append([ix[tuple(sorted((a[u], a[v])))] for u, v in E])
        if len(P) > 400: P = [list(range(n))]; break
    T = types(n, g); keep = np.ones(len(T), bool)
    for p in P:
        i = np.nonzero(keep)[0]; x = T[i]; y = np.zeros_like(x)
        for u, v in enumerate(p): y |= ((x >> u) & 1) << v
        keep[i] = y >= x
    T = T[keep]; C = nbs(T, N); size = sum((T >> i) & 1 for i in range(n)).astype(float); seen = set(); cand = []
    for i in range(n):
        for K in (sum(1 << j for j in c) for k in range(kmax+1) for c in itertools.combinations(range(n), k)):
            if K >> i & 1: continue
            o = frozenset((1 << p[i], move(K, p)) for p in P)
            if o not in seen: seen.add(o); cand.append(sorted(o))
    from scipy.optimize import linprog
    A = np.array([sum(price2(T, C, N, s, K) for s, K in o)/2/len(o) for o in cand], np.float32); act = [i for i, o in enumerate(cand) if not o[0][1]]; v0 = None
    while 1:
        z = linprog(-np.ones(len(act)), A_ub=A[act].T.astype(float), b_ub=size, method="highs"); v = -z.fun; v0 = min(v, g) if v0 is None else v0
        if v >= g-1e-7: v = g; break
        y = -z.ineqlin.marginals; s = y > 1e-10; pr = A[:, s] @ y[s]; old = set(act); new = [i for i in np.argsort(pr)[:60] if pr[i] < 1-1e-6 and i not in old]
        if not new: break
        act += new
    print(f"L({name}): {n} vertices, |Aut|={len(P)}, gamma={g}, no transfers {v0:.5f}, transfers {v:.5f}", "reaches gamma" if v == g else "BELOW", f"{time.time()-t0:.0f}s", flush=True)
def mob(n): return nx.circulant_graph(n, [1, n//2])
def gp(n, k):
    F = nx.Graph()
    for i in range(n): F.add_edges_from([(i, (i+1) % n), (i, n+i), (n+i, n+(i+k) % n)])
    return F
def flower(k):
    F = nx.Graph()
    for i in range(k):
        j = (i+1) % k; F.add_edges_from([(("a", i), (x, i)) for x in "bcd"]+[(("b", i), ("b", j))])
        F.add_edges_from([(("c", i), ("c" if j else "d", j)), (("d", i), ("d" if j else "c", j))])
    return nx.convert_node_labels_to_integers(F)
def blanusa():
    A = nx.relabel_nodes(nx.petersen_graph(), lambda i: i); B = nx.relabel_nodes(nx.petersen_graph(), {i: i+10 for i in range(10)})
    A.remove_edges_from([(0, 1), (2, 3)]); r = [x for x in B[10] if x != 11]+[x for x in B[11] if x != 10]; B.remove_nodes_from([10, 11])
    F = nx.union(A, B); F.add_edges_from(zip(range(4), r)); return nx.convert_node_labels_to_integers(F)
NAMED = {"Petersen": nx.petersen_graph, "Heawood": nx.heawood_graph, "Pappus": nx.pappus_graph, "Frucht": nx.frucht_graph, "MobiusKantor": nx.moebius_kantor_graph,
         "TruncTet": nx.truncated_tetrahedron_graph, "Icosahedron": nx.icosahedral_graph, "Q4": lambda: nx.hypercube_graph(4), "Grid44": lambda: nx.grid_2d_graph(4, 4),
         "Blanusa": blanusa, "FlowerJ5": lambda: flower(5), "K55": lambda: nx.complete_bipartite_graph(5, 5), "C13": lambda: nx.cycle_graph(13), "C16": lambda: nx.cycle_graph(16)}
NAMED.update({f"M{n}": (lambda n=n: mob(n)) for n in (12, 14, 16, 18, 20, 24)}); NAMED.update({f"Prism{n}": (lambda n=n: nx.circular_ladder_graph(n)) for n in range(6, 11)})
NAMED.update({f"GP{n}_{k}": (lambda n=n, k=k: gp(n, k)) for n, k in ((7, 2), (8, 3), (9, 2), (10, 2), (10, 3))})

# ---------- adversarial search ----------
def adv(seed, limit, kind):
    rng = random.Random(seed); end = time.time()+limit; tot = 0; fails = []; worst = (9,)
    def clean(F): F.remove_nodes_from([v for v in list(F) if not F.degree(v)]); return nx.convert_node_labels_to_integers(F)
    def ev(F, k):
        H = nx.line_graph(F)
        if len(H) < 4 or not nx.is_connected(H): return None
        z = tau(H, k); return None if z[2] is None or z[0] > 6 else z
    def mut(F):
        K = F.copy()
        for _ in range(rng.choice([1, 1, 2])):
            z = rng.random(); E = list(K.edges()); V = list(K)
            if kind == "cubic":
                (a, b), (c, d) = rng.sample(E, 2)
                if len({a, b, c, d}) == 4 and not K.has_edge(a, c) and not K.has_edge(b, d): K.remove_edges_from([(a, b), (c, d)]); K.add_edges_from([(a, c), (b, d)])
            elif z < .3 and len(E) < 17: K.add_edge(rng.choice(V), max(V)+1)
            elif z < .6 and len(E) < 17: K.add_edge(*rng.sample(V, 2))
            elif z < .75 and len(E) < 17: a, b = rng.choice(E); K.remove_edge(a, b); K.add_edges_from([(a, max(V)+1), (max(V)+1, b)])
            else: K.remove_edge(*rng.choice(E))
        return clean(K)
    while time.time() < end:
        F = clean(nx.random_regular_graph(3, rng.choice([10, 12]), seed=rng.randrange(10**9)) if kind == "cubic" else nx.gnm_random_graph(rng.randint(7, 12), rng.randint(9, 16), seed=rng.randrange(10**9)))
        cur = None; idle = 0
        while idle < 25 and time.time() < end:
            K = F if cur is None else mut(F); z = ev(K, 1) if K.number_of_edges() > 3 else None; idle += 1
            if z is None:
                if cur is None: break
                continue
            tot += 1; sc = (z[2]/z[0], z[1]/z[0]); worst = min(worst, sc)
            if z[2] < z[0]-1e-6:
                y = ev(K, 2)
                if y is None or y[2] < y[0]-1e-6: fails.append((y, sorted(K.edges())))
            if cur is None or sc <= cur:
                if cur is None or sc < cur: idle = 0
                F, cur = K, sc
    print("adv", kind, "seed", seed, "graphs", tot, "below gamma with |K|<=2:", fails, "worst ratios (|K|<=1, no transfer)", tuple(round(x, 4) for x in worst), flush=True)

if __name__ == "__main__":
    a = sys.argv[1:] or ["const"]
    if a[0] == "fuzz": fuzz(int(a[1]), float(a[2]))
    elif a[0] == "const": const()
    elif a[0] == "lp": lp()
    elif a[0] == "adv": adv(int(a[1]), float(a[2]), a[3])
    elif a[0] == "named":
        if len(a) == 1: print(*NAMED)
        for k in a[1:]: sym_tau(NAMED[k](), k)
