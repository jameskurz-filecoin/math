"""Wave 22A (Opus): explicit exact Farkas certificates for E1 failures on W5.

For the feasibility system  Aeq lam = beq,  Aub lam <= bub,  lam >= 0  (fat-tour LP of E1Instance/E1G),
a Farkas certificate is (y_eq free, y_ub >= 0) with
      y_eq . Aeq[:, j] + y_ub . Aub[:, j] >= 0   for EVERY column j (every fat open tour), and
      y_eq . beq + y_ub . bub < 0.
We find a sparse one by float LP, rationalise, then verify exactly over all columns.  If rationalisation
fails we re-solve the dual exactly on its support.

Usage: gp43_w22a_opus_farkas.py <kind> <targetframe> <target_index> <frames e.g. SER,SER,PAR,PAR> [S]
"""
import json
import os
import sys
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gp43_w22a_opus_lib import (FRAMES, E1G, atom_block, fat_tours, kind_vertices,  # noqa: E402
                                plantri_atoms, rref_solve)

N = ['01', '02', '03', '12', '13', '23', 'J', 'P1', 'P2', 'PX']


def farkas(inst, mu, cap_rows=True):
    eq, req, ub, rub = inst.rows_for(mu)
    if not cap_rows:
        nl = inst.use.shape[1]; ub, rub = ub[:len(ub) - nl], rub[:len(rub) - nl]
    Aeq = np.array(eq, dtype=float); Aub = np.array(ub, dtype=float) if ub else np.zeros((0, inst.nt))
    ne, nu = len(eq), len(ub)
    # variables y_eq (free, as y+ - y-), y_ub >= 0 ; constraints  -(Aeq^T y + Aub^T z) <= 0 ; obj min b.y
    A = np.hstack([Aeq.T, -Aeq.T, Aub.T])
    c = np.r_[[float(x) for x in req], [-float(x) for x in req], [float(x) for x in rub]]
    r = linprog(c, A_ub=-A, b_ub=np.zeros(inst.nt), bounds=[(0, 1)] * (2 * ne + nu), method='highs-ds')
    assert r.status == 0 and r.fun < -1e-9, (r.status, r.fun)
    y = r.x[:ne] - r.x[ne:2 * ne]; z = r.x[2 * ne:]
    best = None
    for den in (1, 2, 3, 4, 6, 8, 12, 24, 36, 48, 72, 144, 720, 5040):
        ye = [F(round(v * den), den) for v in y]; zu = [max(F(0), F(round(v * den), den)) for v in z]
        if check(eq, req, ub, rub, ye, zu):
            best = (ye, zu); break
    if best is None:  # exact re-solve: tight columns define y on the support
        sup_e = [i for i in range(ne) if abs(y[i]) > 1e-9]; sup_u = [i for i in range(nu) if z[i] > 1e-9]
        red = A @ r.x[:0] if False else (Aeq.T @ y + Aub.T @ z)
        tight = [j for j in range(inst.nt) if abs(red[j]) < 1e-9]
        rows = [[F(int(eq[i][j])) for i in sup_e] + [F(int(ub[i][j])) for i in sup_u] for j in tight]
        val = F(r.fun).limit_denominator(10 ** 6)
        rows.append([F(req[i]) for i in sup_e] + [F(rub[i]) for i in sup_u])
        sol = rref_solve(rows, [F(0)] * len(tight) + [val])
        ye = [F(0)] * ne; zu = [F(0)] * nu
        for k, i in enumerate(sup_e):
            ye[i] = sol[k]
        for k, i in enumerate(sup_u):
            zu[i] = sol[len(sup_e) + k]
        if check(eq, req, ub, rub, ye, zu):
            best = (ye, zu)
    return best, (eq, req, ub, rub)


def check(eq, req, ub, rub, ye, zu):
    if any(v < 0 for v in zu):
        return False
    nt = len(eq[0])
    tot = np.zeros(nt, dtype=object)
    for i, v in enumerate(ye):
        if v:
            tot = tot + np.array(eq[i], dtype=object) * v
    for i, v in enumerate(zu):
        if v:
            tot = tot + np.array(ub[i], dtype=object) * v
    if any(t < 0 for t in tot):
        return False
    val = sum(v * F(b) for v, b in zip(ye, req)) + sum(v * F(b) for v, b in zip(zu, rub))
    return val < 0


def main():
    kind, tf, ti, fs = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4].split(',')
    S = [int(x) for x in sys.argv[5].split(',')] if len(sys.argv) > 5 else list(range(len(fs)))
    w5 = atom_block(plantri_atoms(8)[0], 0, 'W5')
    outs, use, loc = fat_tours(w5)
    fr_of = {u: FRAMES[f] for u, f in zip(S, fs)}
    inst = E1G(outs, use, loc, S, fr_of, kind)
    mu = kind_vertices(FRAMES[tf], kind)[ti]
    for cap in (False, True):
        best, (eq, req, ub, rub) = farkas(inst, mu, cap_rows=cap) if True else None
        if best is None:
            print(json.dumps({"cap_rows": cap, "certificate": None}))
            continue
        ye, zu = best
        val = sum(v * F(b) for v, b in zip(ye, req)) + sum(v * F(b) for v, b in zip(zu, rub))
        print(json.dumps({"kind": kind, "target_frame": tf, "target": {N[s]: str(x) for s, x in enumerate(mu) if x},
                          "S": S, "frames": fs, "cap_rows": cap, "columns_checked": inst.nt,
                          "nonzero_eq_multipliers": sum(1 for v in ye if v),
                          "nonzero_ub_multipliers": sum(1 for v in zu if v),
                          "certificate_value": str(val), "y_eq": [str(v) for v in ye],
                          "y_ub": [str(v) for v in zu], "VERIFIED_EXACT": True}))
        break


if __name__ == '__main__':
    main()
