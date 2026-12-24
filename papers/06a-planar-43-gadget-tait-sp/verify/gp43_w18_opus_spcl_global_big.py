#!/usr/bin/env python3
"""Wave 18D (Opus) -- (1) EXACT both-axes Marked-Parity receipt, (2) Monte-Carlo end-to-end validity on
large random SP trees.

(1) Root law mu_root in G_p (default: the symmetric vertex (D= + Dx + RJ)/3).  Every edge e of Gamma, incl.
    the closing edge e0, gets  c_H(e) = Pr[the two faces at e differ]  and  c_V(e) = Pr[the two ends of e
    differ]; we compute both EXACTLY (top-down demands are deterministic, every leaf's law is a child
    marginal) and check c_H = c_V = 2/3 for every edge, together with every angle load <= 2/3 (exact, from
    the per-node outcome laws) -- i.e. Marked Parity with every vertex marked along BOTH axes at once.
(2) For random k-ary SP trees with up to ~120 edges we SAMPLE colourings top-down from the same law and check
    each sample directly on the explicit radial graph Q and medial graph G: mono subgraph a forest; T a
    connected spanning even subgraph (degrees 2 or 4).
"""
import sys, os, random, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from gp43_w18_opus_spcl_construct import outcomes, parent_state, child_state, interior_mono
from gp43_w18_opus_spcl_global import Builder, UF, CANON, alt_tree, tstr, to_kary

T3 = F(1, 3)
ROOT_SYM = {'D=': T3, 'Dx': T3, 'RJ': T3}
NU = {'Eq1': T3, 'Eq2': T3, 'RJ': T3}
RD_STATES = ('Eq1', 'Eq2', 'D=', 'Dx')
ENDS_DIFF = ('D=', 'Dx', 'h1', 'h2')


def annotate(st, mu, wmode, rng):
    """Attach demand law, outcome law and exact interior monos to every node, top-down."""
    st['mu'] = {s: F(v) for s, v in mu.items() if v}
    if st['leaf']:
        return
    k = st['k']
    rho = st['mu'].get('RJ', F(0))
    if wmode == 'uniform':
        w = [rho / (k - 1)] * (k - 1)
    else:
        r = [F(rng.randint(0, 4)) for _ in range(k - 1)]
        if sum(r) == 0:
            r[0] = F(1)
        w = [rho * x / sum(r) for x in r]
    st['outs'] = outcomes(st['mu'], k, w)
    edge = [c['leaf'] for c in st['kids']]
    claws = [dict() for _ in range(k)]
    mono = [[F(0), F(0)] for _ in range(k + 1)]
    for p, o in st['outs']:
        for i in range(k):
            s = child_state(o, i + 1, edge[i])
            claws[i][s] = claws[i].get(s, F(0)) + p
        for i in range(1, k):
            m = interior_mono(o, i)
            for b in range(2):
                if m[b]:
                    mono[i][b] += p
    st['mono'] = mono
    for i in range(k):
        annotate(st['kids'][i], claws[i], wmode, rng)


def collect(st, leaves, monos):
    if st['leaf']:
        leaves.append(st['mu'])
        return
    for i in range(1, st['k']):
        monos.extend(st['mono'][i])
    for c in st['kids']:
        collect(c, leaves, monos)


def sample(st, state, col, rng):
    """Given the node's uniform state and the concrete colours of its 4 boundary Q-vertices (in col),
    sample the internal colours."""
    if st['leaf']:
        return
    k = st['k']; xs = st['xs']; r1 = st['names'][0]
    opts = [(p, o) for p, o in st['outs'] if parent_state(o, k) == state]
    tot = sum(p for p, _ in opts)
    x = F(rng.random()) * tot
    acc = F(0)
    for p, o in opts:
        acc += p
        if x < acc:
            break
    kind, d = o
    xcol = list(d) if kind == 'RD' else [1 if j == d else 0 for j in range(k + 1)]
    flip = 1 - col[r1]                  # outcome colours are relative to r1 = 1
    for j in range(1, k):
        col[xs[j]] = xcol[j] ^ flip
    for i, c in enumerate(st['kids']):
        sample(c, child_state(o, i + 1, c['leaf']), col, rng)


def closed(X, root_mu, wmode='uniform', rng=None):
    rng = rng or random.Random(0)
    B = Builder()
    names = ('a', 'b', 's', 't') if X[0] == 'S' else ('s', 't', 'a', 'b')
    st = B.build(X, *names, None)
    e0 = B.nedges; B.nedges += 1
    angles = list(B.angles)
    for key, ge in st['ports'].items():
        u, v = tuple(key)
        angles.append((u, v, ge, e0))
    annotate(st, root_mu, wmode, rng)
    return B, st, angles, e0


def exact_receipt(X, root_mu, wmode='uniform', rng=None):
    B, st, angles, e0 = closed(X, root_mu, wmode, rng)
    leaves, monos = [], []
    collect(st, leaves, monos)
    mu = st['mu']
    # root ports (uniform port formula; J/RJ/EJ contribute nothing)
    pm = [mu.get('Eq1', 0) + mu.get('D=', 0) + mu.get('h1', 0), mu.get('Eq2', 0) + mu.get('Dx', 0) + mu.get('h1', 0),
          mu.get('Eq1', 0) + mu.get('Dx', 0) + mu.get('h2', 0), mu.get('Eq2', 0) + mu.get('D=', 0) + mu.get('h2', 0)]
    allmono = monos + pm
    assert len(allmono) == len(angles)
    laws = leaves + [mu]                 # e0's quad is the root boundary
    cH = [sum(L.get(s, 0) for s in RD_STATES) for L in laws]      # rails differ
    cV = [sum(L.get(s, 0) for s in ENDS_DIFF) for L in laws]      # ends differ
    return dict(edges=len(laws), minmono=min(allmono), cH=(min(cH), max(cH)), cV=(min(cV), max(cV)))


def mc_check(X, root_mu, nsamp, rng, wmode='uniform'):
    B, st, angles, e0 = closed(X, root_mu, wmode, rng)
    nG = B.nedges
    states = list(st['mu'])
    r1, r2, e1, e2 = st['names']
    bichrom = [0] * len(angles)
    for _ in range(nsamp):
        x = F(rng.random()); acc = F(0)
        for s in states:
            acc += st['mu'][s]
            if x < acc:
                break
        col = dict(zip((r1, r2, e1, e2), CANON[s]))
        sample(st, s, col, rng)
        uf = UF(); ufG = UF(); deg = [0] * nG
        for j, (u, v, g1, g2) in enumerate(angles):
            if col[u] == col[v]:
                assert uf.union(u, v), 'mono cycle'
            else:
                bichrom[j] += 1; deg[g1] += 1; deg[g2] += 1; ufG.union(g1, g2)
        assert all(d in (2, 4) for d in deg), 'degree'
        assert len({ufG.find(g) for g in range(nG)}) == 1, 'disconnected'
    return nG, max(bichrom) / nsamp


def rnd_tree(n, rng, kind=None):
    """random k-ary SP tree with n edges, alternating root kinds."""
    if n == 1:
        return 'e'
    kind = kind or rng.choice('SP')
    other = 'P' if kind == 'S' else 'S'
    k = rng.randint(2, min(n, 6))
    cuts = sorted(rng.sample(range(1, n), k - 1))
    parts = [b - a for a, b in zip([0] + cuts, cuts + [n])]
    return (kind, [rnd_tree(p, rng, other) for p in parts])


if __name__ == '__main__':
    from gp43_w16_opus_sp_exhaustive import blocks
    rng = random.Random(1818)
    t0 = time.time()
    rep = {}
    # (1) exact both-axes receipt
    for root_name, root_mu in (('sym', ROOT_SYM), ('nu', NU)):
        cnt = 0
        for n in range(2, 8):
            for t in blocks(n, None):
                r = exact_receipt(to_kary(t), root_mu)
                assert r['minmono'] >= T3
                if root_name == 'sym':
                    assert r['cH'] == (F(2, 3), F(2, 3)) and r['cV'] == (F(2, 3), F(2, 3)), r
                cnt += 1
        rep[f'exact receipt root={root_name}'] = cnt
        print(f'root {root_name}: {cnt} closed SP medials (n<=7): all angle loads <= 2/3'
              + (', every edge (incl. e0) has c_H = c_V = 2/3 exactly' if root_name == 'sym' else ''), flush=True)
    big = 0
    for _ in range(300):
        t = rnd_tree(rng.randint(8, 200), rng)
        for wm in ('uniform', 'random'):
            r = exact_receipt(t, ROOT_SYM, wm, rng)
            assert r['minmono'] >= T3 and r['cH'] == (F(2, 3), F(2, 3)) and r['cV'] == (F(2, 3), F(2, 3))
            big += 1
    for d in (3, 4, 5, 6):
        for wdt in (2, 3, 4):
            if wdt ** d > 1500:
                continue
            for kind in 'SP':
                r = exact_receipt(alt_tree(d, wdt, kind), ROOT_SYM)
                assert r['minmono'] >= T3 and r['cH'] == (F(2, 3), F(2, 3)) and r['cV'] == (F(2, 3), F(2, 3))
                big += 1
    rep['exact receipt large random + alternating'] = big
    print(f'exact both-axes receipt on {big} large random / alternating trees (up to 1296 edges): pass  ({time.time()-t0:.0f}s)', flush=True)
    # (2) Monte Carlo explicit-tour validity
    mc = 0; worst = 0
    for _ in range(150):
        t = rnd_tree(rng.randint(10, 120), rng)
        for root_mu in (ROOT_SYM, NU):
            nG, mx = mc_check(t, root_mu, 200, rng, 'random')
            mc += 200; worst = max(worst, mx)
    for d in (4, 5):
        for kind in 'SP':
            nG, mx = mc_check(alt_tree(d, 3 if d == 4 else 2, kind), NU, 300, rng)
            mc += 300
    rep['monte carlo samples'] = mc
    print(f'Monte Carlo: {mc} sampled colourings on random trees (10-120 edges) + alt d=4,5: every sample a valid'
          f' tour; worst empirical load {worst:.3f}  ({time.time()-t0:.0f}s)', flush=True)
    here = os.path.dirname(os.path.abspath(__file__))
    json.dump(rep, open(os.path.join(here, '..', 'notes', 'grand_prize_43', 'wave18_opus_spcl_global_big.json'), 'w'), indent=1)
