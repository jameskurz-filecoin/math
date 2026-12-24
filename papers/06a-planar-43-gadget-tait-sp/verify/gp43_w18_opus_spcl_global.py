#!/usr/bin/env python3
"""Wave 18D (Opus) -- END-TO-END exact check of the SP Closing-Law theorem, bypassing the 9-state calculus.

For a closed SP plane graph Gamma = e0 || X we build, from the k-ary SP tree of X:
  * the radial graph Q (vertices = V(Gamma) u F(Gamma); one edge per angle), as an explicit multigraph;
  * the medial graph G = M(Gamma) (one vertex per edge of Gamma, one edge per angle);
and we generate the EXPLICIT random 2-colouring of V(Q) produced top-down by the Chain Construction
(root demand nu; every lower demand is the child marginal, in G_p), with exact Fraction probabilities
(full support enumeration, conditional independence of children given their states).
For EVERY colouring in the support we check directly:
  (i)  the monochromatic subgraph of Q is a forest;
  (ii) T = {angles whose ends get different colours} is a tour of G: every vertex of G has T-degree 2 or 4
       and T is connected;
and we check that every edge of G lies in T with probability <= 2/3 (CPC(1/3)).
"""
import sys, os, time, json, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from itertools import product
from gp43_w18_opus_spcl_construct import outcomes, parent_state, child_state

T3 = F(1, 3)
NU = {'Eq1': T3, 'Eq2': T3, 'RJ': T3}
CANON = {  # uniform state -> canonical colours (r1, r2, e1, e2)
    'Eq1': (1, 0, 1, 1), 'Eq2': (1, 0, 0, 0), 'D=': (1, 0, 1, 0), 'Dx': (1, 0, 0, 1),
    'h1': (1, 1, 1, 0), 'h2': (1, 1, 0, 1), 'J': (1, 1, 0, 0), 'RJ': (1, 1, 0, 0), 'EJ': (1, 1, 0, 0)}


def to_kary(t):
    """Wave 16C binary tree ('H'/'V', A, B) -> k-ary ('S'|'P', [kids]) with same-type nesting flattened."""
    if t == 'e':
        return 'e'
    kind = 'S' if t[0] == 'H' else 'P'
    kids = []
    for c in (t[1], t[2]):
        kc = to_kary(c)
        if kc != 'e' and kc[0] == kind:
            kids.extend(kc[1])
        else:
            kids.append(kc)
    return (kind, kids)


class Builder:
    def __init__(self):
        self.n = 0
        self.angles = []        # (qv1, qv2, gamma_edge_1, gamma_edge_2)
        self.nedges = 0

    def fresh(self, p):
        self.n += 1
        return f'{p}{self.n}'

    def build(self, node, r1, r2, e1, e2, kind_hint):
        """Returns structure dict with ports {frozenset({end,rail}): gamma_edge}."""
        if node == 'e':
            eid = self.nedges; self.nedges += 1
            ports = {frozenset((e, r)): eid for e in (e1, e2) for r in (r1, r2)}
            return dict(leaf=True, ports=ports, names=(r1, r2, e1, e2))
        kind, kids = node
        k = len(kids)
        pre = 'v' if kind == 'S' else 'f'      # series interiors are vertices, parallel interiors faces
        xs = [e1] + [self.fresh(pre) for _ in range(k - 1)] + [e2]
        ch = [self.build(kids[i], xs[i], xs[i + 1], r1, r2, None) for i in range(k)]
        for i in range(1, k):
            for r in (r1, r2):
                key = frozenset((xs[i], r))
                self.angles.append((xs[i], r, ch[i - 1]['ports'][key], ch[i]['ports'][key]))
        ports = {}
        for r in (r1, r2):
            ports[frozenset((e1, r))] = ch[0]['ports'][frozenset((e1, r))]
            ports[frozenset((e2, r))] = ch[-1]['ports'][frozenset((e2, r))]
        return dict(leaf=False, kids=ch, xs=xs, ports=ports, names=(r1, r2, e1, e2), k=k)


def realize(st, mu):
    """Conditional colouring laws: dict uniform state -> dict(frozen internal colouring -> prob),
    colourings relative to the canonical boundary colouring of the state (r1 = 1)."""
    mu = {s: F(v) for s, v in mu.items() if v}
    if st['leaf']:
        return {s: {(): F(1)} for s in mu}
    k = st['k']; xs = st['xs']
    rho = mu.get('RJ', F(0))
    w = [rho / (k - 1)] * (k - 1)
    outs = outcomes(mu, k, w)
    edge = [c['leaf'] for c in st['kids']]
    claws = [dict() for _ in range(k)]
    for p, o in outs:
        for i in range(k):
            s = child_state(o, i + 1, edge[i])
            claws[i][s] = claws[i].get(s, F(0)) + p
    sub = [realize(st['kids'][i], claws[i]) for i in range(k)]
    res = {}
    for p, o in outs:
        ps = parent_state(o, k)
        kind, d = o
        if kind == 'RD':
            xcol = list(d)
        else:
            xcol = [1 if j == d else 0 for j in range(k + 1)]
        base = tuple((xs[j], xcol[j]) for j in range(1, k))
        lists = []
        for i in range(k):
            s = child_state(o, i + 1, edge[i])
            flip = 1 - xcol[i]           # child's canonical r1' (= x_{i-1}) has colour 1
            lists.append([(tuple((nm, c ^ flip) for nm, c in col), pc)
                          for col, pc in sub[i][s].items()])
        dd = res.setdefault(ps, {})
        for combo in product(*lists):
            col = base + tuple(x for cc, _ in combo for x in cc)
            pr = p / mu[ps]
            for _, pc in combo:
                pr *= pc
            key = tuple(sorted(col))
            dd[key] = dd.get(key, F(0)) + pr
    return res


class UF:
    def __init__(self):
        self.p = {}

    def find(self, x):
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return False
        self.p[ra] = rb
        return True


def check_closed(X, maxsupport=400000):
    """X: k-ary tree of the open block (root 'S' or 'P').  Returns dict of results."""
    B = Builder()
    if X[0] == 'S':
        r1, r2, e1, e2 = 'a', 'b', 's', 't'
    else:
        r1, r2, e1, e2 = 's', 't', 'a', 'b'
    st = B.build(X, r1, r2, e1, e2, None)
    e0 = B.nedges; B.nedges += 1
    angles = list(B.angles)
    for key, ge in st['ports'].items():
        u, v = tuple(key)
        angles.append((u, v, ge, e0))
    nG = B.nedges
    assert len(angles) == 2 * nG
    deg = [0] * nG
    for _, _, g1, g2 in angles:
        deg[g1] += 1; deg[g2] += 1
    assert all(d == 4 for d in deg), deg
    law = realize(st, NU)
    load = [F(0)] * len(angles)
    nsup = 0; total = F(0)
    for s, dd in law.items():
        bc = dict(zip((r1, r2, e1, e2), CANON[s]))
        for col, pr in dd.items():
            nsup += 1
            if nsup > maxsupport:
                raise RuntimeError('support too large')
            c = dict(col); c.update(bc)
            pr = pr * NU[s]
            total += pr
            uf = UF()
            Tdeg = [0] * nG
            ufG = UF()
            for j, (u, v, g1, g2) in enumerate(angles):
                if c[u] == c[v]:
                    assert uf.union(u, v), ('mono cycle', s)
                else:
                    load[j] += pr
                    Tdeg[g1] += 1; Tdeg[g2] += 1
                    ufG.union(g1, g2)
            assert all(d in (2, 4) for d in Tdeg), ('tour degree', Tdeg)
            assert len({ufG.find(g) for g in range(nG)}) == 1, 'tour disconnected'
    assert total == 1
    return dict(edges=nG, angles=len(angles), support=nsup, maxload=max(load), minload=min(load))


def alt_tree(depth, width, kind='S'):
    if depth == 0:
        return 'e'
    other = 'P' if kind == 'S' else 'S'
    return (kind, [alt_tree(depth - 1, width, other) for _ in range(width)])


def tstr(t):
    if t == 'e':
        return 'e'
    return t[0] + '(' + ','.join(tstr(c) for c in t[1]) + ')'


if __name__ == '__main__':
    from gp43_w16_opus_sp_exhaustive import blocks
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    t0 = time.time()
    rep = {}
    worst = F(0)
    for n in range(2, N + 1):
        cnt = 0; sup = 0
        for t in blocks(n, None):
            r = check_closed(to_kary(t))
            assert r['maxload'] <= F(2, 3)
            worst = max(worst, r['maxload']); cnt += 1; sup += r['support']
        rep[f'canonical n={n}'] = dict(graphs=cnt, colourings=sup)
        print(f'n={n}: {cnt} closed SP medials, {sup} support colourings, all valid tours, max load <= 2/3'
              f'  ({time.time()-t0:.0f}s)', flush=True)
    fam = []
    for d, wdt in ((3, 2), (3, 3), (4, 2), (5, 2)):     # alt(4,3) has 81 leaves: exact support too large
        for kind in 'SP':
            fam.append((f'alt(d={d},w={wdt},{kind})', alt_tree(d, wdt, kind)))
    fam.append(('S(P(S3,S3,S3) x2)', ('S', [('P', [('S', ['e'] * 3)] * 3)] * 2)))
    fam.append(('KM3hub S(P(e,e,e) x3)', ('S', [('P', ['e'] * 3)] * 3)))
    for name, t in fam:
        try:
            r = check_closed(t)
        except RuntimeError as e:
            print(f'{name}: skipped ({e})'); rep[name] = 'skipped'; continue
        assert r['maxload'] <= F(2, 3)
        rep[name] = {k: str(v) for k, v in r.items()}
        print(f'{name}: |E(Gamma)|={r["edges"]} support={r["support"]} maxload={r["maxload"]} '
              f'minload={r["minload"]}  ({time.time()-t0:.0f}s)', flush=True)
    here = os.path.dirname(os.path.abspath(__file__))
    json.dump(rep, open(os.path.join(here, '..', 'notes', 'grand_prize_43', 'wave18_opus_spcl_global.json'), 'w'), indent=1)
    print('worst max load', worst)
