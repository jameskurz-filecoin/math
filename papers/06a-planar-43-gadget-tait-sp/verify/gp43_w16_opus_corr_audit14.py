#!/usr/bin/env python3
"""Wave 16D (Opus): independent audit of the Wave 14D Main Theorem (gadget-Tait) on small triangulations.
No Wave 14D / Wave 10A code is used: only plantri I/O and colouring helpers from Wave 5D.

For every simple plane triangulation T with n_X <= NMAX vertices, every proper 4-colouring c of T
(up to colour permutation) and EVERY support pattern (each triangle: O, Y3, or Y2 choosing one of its
3 edges), compute the B2 excess directly in the primal:
    ex_B2 = 2|D| + 6 * sum_P [cyc(U cap T_P) + cyc(D cap T_P)] - 9|Y3| - 6|Y2|
and check the theorem:  empty -> 0;  Y3 empty, Y2 nonempty -> <= -6;  0 < |Y3| < v -> <= -8;
Y3 = everything -> = -12 - 12*eg  with  eg = n_X - 3 - sum_P cyc(T_P)  (Theorem G).
Records the exact maxima per case.  (B2 >= true expectation is checked separately by C++ enumeration.)
Usage: python3 gp43_w16_opus_corr_audit14.py NMAX
"""
import itertools, os, sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import gp43_w5_opus_4ct_lib as L

PAIRINGS = L.PAIRINGS


def cyc(n, edges):
    p = list(range(n))
    def f(a):
        while p[a] != a:
            p[a] = p[p[a]]; a = p[a]
        return a
    c = 0
    for u, v in edges:
        a, b = f(u), f(v)
        if a == b: c += 1
        else: p[a] = b
    return c


def main():
    nmax = int(sys.argv[1])
    agg = {"empty": None, "Y2only": None, "mixed": None, "full_ok": 0, "full_bad": 0}
    nlaw = 0; nsup = 0
    for nX in range(4, nmax + 1):
        for rot in L.plantri([], nX):
            tris = [tuple(f) for f in L.faces_of(rot)]
            assert all(len(t) == 3 for t in tris)
            v = len(tris)
            edges = sorted({tuple(sorted((u, w))) for u in range(nX) for w in rot[u]})
            for col in L.all_colourings(list(range(nX)), edges):
                nlaw += 1
                pair_of = {}
                for e in edges:
                    a, b = col[e[0]], col[e[1]]
                    for k, P in enumerate(PAIRINGS):
                        if ({a, b} == set(P[0])) or ({a, b} == set(P[1])):
                            pair_of[e] = k
                eg = nX - 3 - sum(cyc(nX, [e for e in edges if pair_of[e] == k]) for k in range(3))
                tri_edges = [[tuple(sorted((t[i], t[(i + 1) % 3]))) for i in range(3)] for t in tris]
                for st in itertools.product(range(5), repeat=v):   # 0=O, 1=Y3, 2..4 = Y2 on edge st-2
                    nsup += 1
                    sup = {}
                    n3 = n2 = 0
                    for ti, s in enumerate(st):
                        if s == 0: continue
                        if s == 1:
                            n3 += 1
                            for e in tri_edges[ti]: sup[e] = sup.get(e, 0) + 1
                        else:
                            n2 += 1
                            e = tri_edges[ti][s - 2]; sup[e] = sup.get(e, 0) + 1
                    U = [e for e in sup]; D = [e for e in sup if sup[e] == 2]
                    ex = 2 * len(D) - 9 * n3 - 6 * n2
                    for k in range(3):
                        ex += 6 * (cyc(nX, [e for e in U if pair_of[e] == k]) + cyc(nX, [e for e in D if pair_of[e] == k]))
                    if n3 == 0 and n2 == 0: key = "empty"
                    elif n3 == 0: key = "Y2only"
                    elif n3 == v: key = None
                    else: key = "mixed"
                    if key is None:
                        if ex == -12 - 12 * eg: agg["full_ok"] += 1
                        else: agg["full_bad"] += 1; print("FULL MISMATCH", nX, col, ex, eg)
                    else:
                        if agg[key] is None or ex > agg[key]: agg[key] = ex
        print(f"n_X<={nX}: laws={nlaw} supports={nsup} max ex: empty={agg['empty']} Y3-empty={agg['Y2only']} "
              f"0<|Y3|<v={agg['mixed']} | full-support Theorem-G identity ok={agg['full_ok']} bad={agg['full_bad']}", flush=True)
    ok = agg["empty"] == 0 and agg["Y2only"] <= -6 and agg["mixed"] <= -8 and agg["full_bad"] == 0
    print("AUDIT", "PASS" if ok else "FAIL", flush=True)


if __name__ == "__main__":
    main()
