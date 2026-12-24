"""Wave 22A (Opus): E2 base atoms.  For every plantri -qc4 atom Q (n_Q in [lo, hi]), every vertex v of
M = Q*, and both frames (SER, PAR) of the block A - v, decide whether A - v realises each of the 6 laws of
G_p U {nu} (Wave 18D) with every internal edge load <= 2/3.  Passes: exact rational witness, re-checked.
Failures: exact optimum t* (column generation, exact duals and reduced costs over all tours).

Vertices are reduced modulo Aut(M) (networkx isomorphism orbits) to save time; the orbit sizes are logged.
Usage: gp43_w22a_opus_e2.py <lo> <hi>
"""
import json
import os
import sys
import time

import networkx as nx

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gp43_w22a_opus_lib import (FRAMES, K1_NAMED, E1Instance, block_from_M, fat_tours,  # noqa: E402
                                frame_vec, plantri_atoms, M_of_quad)


def vertex_orbits(nG, edges):
    g = nx.MultiGraph(); g.add_nodes_from(range(nG)); g.add_edges_from(edges)
    h = nx.Graph(g)
    gm = nx.algorithms.isomorphism.GraphMatcher(h, h)
    orb = {v: v for v in range(nG)}
    for iso in gm.isomorphisms_iter():
        for a, b in iso.items():
            ra, rb = orb[a], orb[b]
            while orb[ra] != ra:
                ra = orb[ra]
            while orb[rb] != rb:
                rb = orb[rb]
            if ra != rb:
                orb[max(ra, rb)] = min(ra, rb)
    def root(v):
        while orb[v] != v:
            v = orb[v]
        return v
    reps = {}
    for v in range(nG):
        reps.setdefault(root(v), []).append(v)
    return reps


def main():
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    tot = {"blocks": 0, "SER": 0, "PAR": 0, "both": 0, "either": 0, "none": 0}
    t0 = time.time()
    for nQ in range(lo, hi + 1):
        for ai, rot in enumerate(plantri_atoms(nQ)):
            nG, edges, rotG = M_of_quad(rot)
            reps = vertex_orbits(nG, edges)
            for r, orbit in sorted(reps.items()):
                fb = block_from_M(nG, edges, rotG, r, f"A{nQ}_{ai}-v{r}")
                outs, use, loc = fat_tours(fb, fat=[])
                inst = E1Instance(outs, use, loc, [], {}, 'K1')
                rec = {"block": fb.name, "nM": nG, "orbit": len(orbit), "tours": len(outs)}
                for fname, fr in FRAMES.items():
                    res = {}
                    for ln, d in K1_NAMED.items():
                        mu = frame_vec(fr, d)
                        rr = inst.feasible_float(mu)
                        c = inst.certify_feasible(mu, rr) if rr is not None else None
                        if c is not None:
                            res[ln] = str(c[1])
                        else:
                            st, t, _ = inst.tstar_exact(mu)
                            res[ln] = f"FAIL t*={t}" if st == 'opt' else "FAIL infeasible"
                    rec[fname] = res
                    rec[fname + "_ok"] = all(not str(v).startswith("FAIL") for v in res.values())
                tot["blocks"] += len(orbit)
                s, p = rec["SER_ok"], rec["PAR_ok"]
                tot["SER"] += len(orbit) * s; tot["PAR"] += len(orbit) * p
                tot["both"] += len(orbit) * (s and p); tot["either"] += len(orbit) * (s or p)
                tot["none"] += len(orbit) * (not (s or p))
                print(json.dumps(rec), flush=True)
    tot["secs"] = round(time.time() - t0, 1)
    print("SUMMARY", json.dumps(tot), flush=True)


if __name__ == '__main__':
    main()
