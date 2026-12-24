#!/usr/bin/env python3
"""Wave 22D (Opus): fast exact LP certification.

min c.x  s.t.  Aub x <= bub,  Aeq x = beq,  x >= 0   (Aub, Aeq integer numpy; c, b Fractions/ints).
1. HiGHS (simplex) returns an optimal basis.
2. The basic solution and the duals are recomputed EXACTLY from that basis (python-flint fmpq_mat).
3. Exact checks: primal feasibility of every row and bound; dual feasibility (reduced cost >= 0 for every
   structural column, correct sign for every nonbasic row); equal primal and dual objective.
   Only if all checks pass is the value returned as exact; otherwise fall back to the Wave 13A-style
   exact simplex (gp43_w22d_opus_poly.exact_lp_min_slow).
"""
from fractions import Fraction as F
import math
import numpy as np
import highspy
import flint


def _fq(x):
    x = F(x)
    return flint.fmpq(x.numerator, x.denominator)


def _toF(q):
    return F(int(q.p), int(q.q))


def exact_lp_min(c, Aub, bub, Aeq, beq, fallback=None):
    mu, n = Aub.shape if Aub.size else (0, Aeq.shape[1])
    me = Aeq.shape[0] if Aeq.size else 0
    A = np.vstack([Aub, Aeq]) if (mu and me) else (Aub if mu else Aeq)
    m = A.shape[0]
    b = [F(v) for v in list(bub) + list(beq)]
    cF = [F(v) for v in c]
    h = highspy.Highs()
    h.setOptionValue('output_flag', False)
    h.setOptionValue('solver', 'simplex')
    lp = highspy.HighsLp()
    lp.num_col_ = n; lp.num_row_ = m
    lp.col_cost_ = np.array([float(v) for v in cF])
    lp.col_lower_ = np.zeros(n); lp.col_upper_ = np.full(n, highspy.kHighsInf)
    lo = np.array([-highspy.kHighsInf] * mu + [float(v) for v in beq], dtype=float)
    hi = np.array([float(v) for v in bub] + [float(v) for v in beq], dtype=float)
    lp.row_lower_ = lo; lp.row_upper_ = hi
    Acsc = __import__('scipy.sparse', fromlist=['csc_matrix']).csc_matrix(A.astype(float))
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    lp.a_matrix_.start_ = Acsc.indptr; lp.a_matrix_.index_ = Acsc.indices; lp.a_matrix_.value_ = Acsc.data
    h.passModel(lp)
    h.run()
    st = h.getModelStatus()
    if st == highspy.HighsModelStatus.kInfeasible:
        return 'infeasible', None, None
    if st != highspy.HighsModelStatus.kOptimal:
        return fallback(c, Aub, bub, Aeq, beq) if fallback else ('error', None, None)
    basis = h.getBasis()
    BS = highspy.HighsBasisStatus.kBasic
    bcols = [j for j in range(n) if basis.col_status[j] == BS]
    brows = [i for i in range(m) if basis.row_status[i] == BS]
    if len(bcols) + len(brows) != m:
        return fallback(c, Aub, bub, Aeq, beq) if fallback else ('error', None, None)
    # system [A, -I] [x; r] = 0, nonbasic x = 0, nonbasic r_i at its (finite) bound b_i
    try:
        Bm = flint.fmpq_mat(m, m)
        for k, j in enumerate(bcols):
            for i in range(m):
                if A[i, j]:
                    Bm[i, k] = int(A[i, j])
        for k, i in enumerate(brows):
            Bm[i, len(bcols) + k] = -1
        rhs = flint.fmpq_mat(m, 1)
        bset = set(brows)
        for i in range(m):
            if i not in bset:
                rhs[i, 0] = _fq(b[i])
        z = Bm.solve(rhs)
        cb = flint.fmpq_mat(m, 1)
        for k, j in enumerate(bcols):
            cb[k, 0] = _fq(cF[j])
        y = Bm.transpose().solve(cb)
    except (ZeroDivisionError, ValueError):
        return fallback(c, Aub, bub, Aeq, beq) if fallback else ('error', None, None)
    x = {}
    ok = True
    for k, j in enumerate(bcols):
        v = _toF(z[k, 0])
        if v < 0:
            ok = False; break
        if v:
            x[j] = v
    if ok:
        for k, i in enumerate(brows):
            r = _toF(z[len(bcols) + k, 0])
            if (i < mu and r > b[i]) or (i >= mu and r != b[i]):
                ok = False; break
    yF = [_toF(y[i, 0]) for i in range(m)]
    if ok:
        for i in range(m):
            if i not in bset and i < mu and yF[i] > 0:
                ok = False; break
    if ok:
        den = 1
        for v in yF + cF:
            den = den * v.denominator // math.gcd(den, v.denominator)
        yi = np.array([int(v * den) for v in yF], dtype=object)
        ci = np.array([int(v * den) for v in cF], dtype=object)
        red = ci - A.T.astype(object).dot(yi)
        if (red < 0).any():
            ok = False
    if not ok:
        return fallback(c, Aub, bub, Aeq, beq) if fallback else ('error', None, None)
    # independent exact primal re-check of every row
    for i in range(m):
        act = sum(int(A[i, j]) * v for j, v in x.items())
        if i < mu:
            assert act <= b[i]
        else:
            assert act == b[i]
    obj = sum(cF[j] * v for j, v in x.items())
    dual = sum(yv * bv for yv, bv in zip(yF, b))
    assert obj == dual, (obj, dual)
    return 'opt', obj, x
