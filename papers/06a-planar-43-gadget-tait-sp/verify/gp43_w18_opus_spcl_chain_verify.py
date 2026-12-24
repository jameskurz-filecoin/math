#!/usr/bin/env python3
"""Wave 18D (Opus) -- EXACT verification of the Chain Lemma through Wave 16C's transfer tables.

For every test instance (frame H or V, k children, demanded law mu, connector weights w, edge/non-edge
pattern of the children) we take the explicit outcome law of gp43_w18_opus_spcl_construct and check,
independently of the uniform-frame derivation:
  (1) folding the children's states left-to-right through the 9-state transfer table (T_H for a series
      parent, T_V for a parallel parent) never hits an invalid pair, and returns the intended parent state;
  (2) the middle-angle mono pattern from the table equals the predicted one; every interior angle is
      mono with probability >= 1/3 (load <= 2/3);
  (3) the parent law equals mu exactly;
  (4) every non-edge child's marginal law lies in G_p (J = EJ = 0, Eq = h, Eq + Diff = 2/3, all four
      port monos >= 1/3), and every edge child's law avoids RJ / EJ (it lies in Delta7);
  (5) each child's four port-mono probabilities (computed from its law) equal the mono probabilities of
      the corresponding parent angles (interior angles from (2), end angles from mu's port formula).
"""
import sys, os, random, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from gp43_w16_opus_sp_core import transfer
from gp43_w18_opus_spcl_family_census import SER, PAR
from gp43_w18_opus_spcl_lib import Gp_vertices, U7, in_Gp, port_monos
from gp43_w18_opus_spcl_construct import outcomes, parent_state, child_state, interior_mono

TH, TV = transfer('H'), transfer('V')
T3 = F(1, 3)
NU = {'Eq1': T3, 'Eq2': T3, 'RJ': T3}
ALL9 = ['Eq1', 'Eq2', 'D=', 'Dx', 'h1', 'h2', 'J', 'RJ', 'EJ']


def pmono_law(law):
    u = [law.get(s, F(0)) for s in U7]
    pm = port_monos(u)
    # J contributes to no port (all four ports bichromatic), exactly like RJ / EJ
    return pm


def verify(frame, mu, k, w, edges, recipe=None):
    T = TH if frame == 'H' else TV
    pmap, cmap = (SER, PAR) if frame == 'H' else (PAR, SER)
    outs = outcomes(mu, k, w, recipe)
    plaw = {}
    mono = {i: [F(0), F(0)] for i in range(1, k)}
    claws = [dict() for _ in range(k + 1)]
    for p, o in outs:
        ps = parent_state(o, k)
        plaw[ps] = plaw.get(ps, F(0)) + p
        cs = [None] + [child_state(o, i, edges[i - 1]) for i in range(1, k + 1)]
        for i in range(1, k + 1):
            claws[i][cs[i]] = claws[i].get(cs[i], F(0)) + p
        st = cmap[cs[1]]
        for i in range(2, k + 1):
            r = T.get((st, cmap[cs[i]]))
            assert r is not None, ('invalid fold', frame, k, o, i, cs)
            st, mid = r
            pm = interior_mono(o, i - 1)
            assert (not mid[0], not mid[1]) == pm, ('mid pattern', o, i, mid, pm)
            for b in range(2):
                if pm[b]:
                    mono[i - 1][b] += p
        assert st == pmap[ps], ('parent state', frame, o, st, ps)
    mu9 = {s: F(mu.get(s, 0)) for s in ALL9}
    assert all(plaw.get(s, F(0)) == mu9[s] for s in ALL9), ('parent law', plaw, mu)
    for i in range(1, k):
        assert min(mono[i]) >= T3, ('interior load', i, mono[i])
    # parent's end angles: (x_0, r1) = (e1, r1) etc.
    pm_par = pmono_law(mu9)
    ang = {}
    ang[(0, 1)] = pm_par[('e1', 'r1')]; ang[(0, 2)] = pm_par[('e1', 'r2')]
    ang[(k, 1)] = pm_par[('e2', 'r1')]; ang[(k, 2)] = pm_par[('e2', 'r2')]
    for i in range(1, k):
        ang[(i, 1)] = mono[i][0]; ang[(i, 2)] = mono[i][1]
    for i in range(1, k + 1):
        L = claws[i]
        if edges[i - 1]:
            assert 'RJ' not in L and 'EJ' not in L
        else:
            assert 'J' not in L
            u = [L.get(s, F(0)) for s in U7]
            assert in_Gp(u), ('child not in G_p', i, L)
        cp = pmono_law(L)
        # child frame: rails (x_{i-1}, x_i), ends (r1, r2)
        assert cp[('e1', 'r1')] == ang[(i - 1, 1)], ('port', i)
        assert cp[('e1', 'r2')] == ang[(i, 1)], ('port', i)
        assert cp[('e2', 'r1')] == ang[(i - 1, 2)], ('port', i)
        assert cp[('e2', 'r2')] == ang[(i, 2)], ('port', i)
    return claws, mono


def rand_point(rng, V):
    lam = [F(rng.randint(0, 6)) for _ in V]
    if sum(lam) == 0:
        lam[0] = F(1)
    tot = sum(lam)
    return {s: sum(l * v[j] for l, v in zip(lam, V)) / tot for j, s in enumerate(U7)}


def weights(kind, k, rho, rng):
    if k == 1:
        return []
    if kind == 'uniform':
        return [rho / (k - 1)] * (k - 1)
    if kind == 'first':
        return [rho] + [F(0)] * (k - 2)
    if kind == 'last':
        return [F(0)] * (k - 2) + [rho]
    r = [F(rng.randint(0, 5)) for _ in range(k - 1)]
    if sum(r) == 0:
        r[0] = F(1)
    return [rho * x / sum(r) for x in r]


if __name__ == '__main__':
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    NR = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    rng = random.Random(18)
    V = [dict(zip(U7, v)) for v in Gp_vertices()]
    laws = [('nu', NU)] + [(f'Gp-vertex{j}', v) for j, v in enumerate(V)]
    laws += [(f'Gp-random{j}', rand_point(rng, Gp_vertices())) for j in range(NR)]
    t0 = time.time()
    n = 0
    for k in range(2, K + 1):
        for name, mu in laws:
            for wk in ('uniform', 'first', 'last', 'random', 'random'):
                w = weights(wk, k, F(mu.get('RJ', 0)), rng)
                for pat in ('nonedge', 'edge', 'mixed'):
                    edges = [pat == 'edge' or (pat == 'mixed' and rng.random() < .5) for _ in range(k)]
                    for frame in 'HV':
                        recs = [None]
                        if mu.get('RJ', 0) == 0 and name != 'nu':
                            recs = ['single', 'canonical']        # h = 1/3: both recipes apply
                        for rc in recs:
                            verify(frame, mu, k, w, edges, rc)
                            n += 1
        print(f'k={k}: all instances pass  (cumulative {n}, {time.time()-t0:.1f}s)', flush=True)
    print(f'TOTAL {n} exact chain-lemma instances verified, 0 failures')
