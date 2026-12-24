#!/usr/bin/env python3
"""Wave 30A (Opus): independent check of the explicit Klein-triple construction (wheel U-targets) for all n.
Pairs p_i = (x_i, y_i) = (2i, 2i+1), i in Z_k, n = 2k.  Domino {i,i+1} = 2-edges x_i x_{i+1}, y_i y_{i+1};
monomer i = 1-edge x_i y_i; M_a = odd 1-edges y_i x_{i+1}.
  S0 (colour 0): domino {0,1}, monomers 2..k-1.
  k odd : M_b = dominoes {1,2},{3,4},...,{k-2,k-1} + monomer 0;  M_c = dominoes {2,3},...,{k-1,0} + monomer 1.
  k even: M_b = dominoes {1,2},{3,4},...,{k-1,0};                 M_c = dominoes {2,3},...,{k-2,k-1} + monomers 0, 1.
Tours: H_ab, H_ac, H_bc.  For each U-target the reference vertex e* is chosen so that its colour-0 edge sits at
the required offset: U1 (+2): e* = x_0;  U0 (-2): e* = x_1;  U2 (+1): e* = x_2;  U3 (-1): e* = y_2 (k >= 3).
Checks: proper 4-edge-colouring; the three tours are Hamiltonian; at every vertex != e* the three transitions are
one each of P, T, X; every edge used <= 2 times; at e* the frame-S states are exactly the U-target."""
import sys, os
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w30a_opus_circ as C   # noqa: E402

def construct(n):
    k = n // 2
    x = lambda i: (2 * i) % n            # noqa: E731
    y = lambda i: (2 * i + 1) % n        # noqa: E731
    dom = lambda i: [frozenset((x(i), x(i + 1))), frozenset((y(i), y(i + 1)))]   # noqa: E731
    mono = lambda i: [frozenset((x(i), y(i)))]                                    # noqa: E731
    S0 = dom(0) + sum((mono(i) for i in range(2, k)), [])
    Ma = [frozenset((y(i), x(i + 1))) for i in range(k)]
    if k % 2:
        Mb = sum((dom(i) for i in range(1, k - 1, 2)), []) + mono(0)
        Mc = sum((dom(i) for i in range(2, k, 2)), []) + mono(1)
    else:
        Mb = sum((dom(i) for i in range(1, k, 2)), [])
        Mc = sum((dom(i) for i in range(2, k - 1, 2)), []) + mono(0) + mono(1)
    return S0, Ma, Mb, Mc

def off(a, b, n):
    d = (b - a) % n
    return d if d <= 2 else d - n

def check(n):
    S0, Ma, Mb, Mc = construct(n)
    E = set()
    for j in range(n):
        E.add(frozenset((j, (j + 1) % n))); E.add(frozenset((j, (j + 2) % n)))
    allm = [S0, Ma, Mb, Mc]
    assert sorted(map(len, allm)) == [n // 2] * 4
    assert set().union(*map(set, allm)) == E and sum(map(len, allm)) == len(E), 'not a partition of E'
    for M in allm:
        assert Counter(v for e in M for v in e) == Counter({v: 1 for v in range(n)}), 'not a perfect matching'
    tours = [set(Ma) | set(Mb), set(Ma) | set(Mc), set(Mb) | set(Mc)]
    for T in tours:
        adj = {j: [] for j in range(n)}
        for e in T:
            a, b = tuple(e); adj[a].append(b); adj[b].append(a)
        assert all(len(adj[j]) == 2 for j in range(n))
        seen, prev, cur, steps = {0}, 0, adj[0][0], 1
        while cur != 0:
            seen.add(cur); nxt = [w for w in adj[cur] if w != prev][0]; prev, cur = cur, nxt; steps += 1
        assert steps == n and len(seen) == n, 'tour not Hamiltonian'
    k = n // 2
    res = {}
    for name, es in (('U1', 0), ('U0', 2), ('U2', 4), ('U3', 5)):
        # relabel so that e* = vertex 0 (rotation by -es)
        rot = lambda e: frozenset(((v - es) % n) for v in e)   # noqa: E731
        Ts = [{rot(e) for e in T} for T in tours]
        sts = []
        for T in Ts:
            adj = {j: [] for j in range(n)}
            for e in T:
                a, b = tuple(e); adj[a].append(b); adj[b].append(a)
            for j in range(1, n):
                pass
            sts.append(C.PAIR_STATE_S[frozenset(off(0, w, n) for w in adj[0])])
        cls = Counter()
        for j in range(1, n):
            cnt = Counter()
            for T in Ts:
                nb = [((list(e - {j}))[0]) for e in T if j in e]
                cnt[C.CLS[frozenset(off(j, w, n) for w in nb)]] += 1
            assert cnt == Counter({'P': 1, 'T': 1, 'X': 1}), (n, name, j, cnt)
        use = Counter(e for T in Ts for e in T)
        assert max(use.values()) <= 2
        want = sorted(s for s, v in C.U[name].items())
        assert sorted(sts) == want, (n, name, sts, want)
        res[name] = sts
    return res

if __name__ == '__main__':
    nmax = int(sys.argv[1])
    for n in range(6, nmax + 1, 2):
        check(n)
    print(f'explicit Klein triples verified for every n = 6, 8, ..., {nmax}: U0..U3 at e*, Z law elsewhere, '
          f'edge usage <= 2/3, three Hamiltonian tours', flush=True)
