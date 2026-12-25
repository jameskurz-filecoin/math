"""Adaptive reduction LP solver wrapper for girth >= 5 5-cycle certificates."""
import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
from scipy.optimize import linprog

from ad_adapt import cyc, mk, path, pats, pc

CC = [0.25]


class Conf:
    def __init__(s, r, E, bd, T, extra=2, maxcol=6000, oo=()):
        s.r, s.T, s.m = r, set(T), len(bd)
        m = s.m
        n = r + m
        N = [1 << v for v in range(n)]
        for a, b in list(E) + list(oo):
            N[a] |= 1 << b
            N[b] |= 1 << a
        for i, nb in enumerate(bd):
            for a in nb:
                N[r + i] |= 1 << a
                N[a] |= 1 << (r + i)
        s.N = N
        X = np.arange(1 << n, dtype=np.int64)
        ok = np.ones(len(X), bool)
        for v in T:
            ok &= (X & N[v]) != 0
        X = X[ok]
        z = pc(X)
        k = z <= z.min() + extra
        X = X[k]
        s.X = X
        J = s.J = len(X)
        s.s = pc(X)
        s.ch = np.array([(X >> (r + i)) & 1 for i in range(m)]).reshape(m, J).astype(float)
        s.ex = np.array([(X & N[r + i]) == 0 for i in range(m)]).reshape(m, J).astype(float)
        s.inc = np.array([[float(N[r + i] >> v & 1) for v in range(r)] for i in range(m)]).reshape(m, r)
        s.adj = np.array([[float((N[v] >> u & 1) and u != v) for u in range(r)] for v in range(r)])
        s.key = None

    def lp(s, modes, th=0.5, full=False):
        cc = CC[0]
        ka = cc / (1 - cc)
        r, m, J = s.r, s.m, s.J
        A = np.zeros((2 * m + 2 * r, J + r + m))
        b = np.zeros(2 * m + 2 * r)
        Y = np.zeros((m, J))
        L = np.zeros((m, J))
        sg = np.zeros(m)
        for i, c in enumerate(modes):
            y, l, g = {"A": ((1 - 2 * cc) / (1 - cc), 2, -1), "C": (1, 1, 1), "M": (1, 2, 0)}[c]
            Y[i] = s.ex[i] * y
            L[i] = (1 - s.ch[i]) * (2 - s.ex[i] * (2 - l))
            sg[i] = g
        A[:m, :J] = L
        A[:m, J : J + r] = s.inc
        A[:m, J + r :] = -np.diag(sg)
        b[:m] = 2
        A[m : 2 * m, :J] = (1 - cc) * Y + cc * L
        A[m : 2 * m, J : J + r] = s.inc * cc
        b[m : 2 * m] = 1
        o = np.einsum("mi,mj->ij", s.inc, Y)
        A[2 * m : 2 * m + r, :J] = o
        A[2 * m : 2 * m + r, J : J + r] = s.adj + np.eye(r)
        A[2 * m : 2 * m + r, J + r :] = s.inc.T * sg * ka
        b[2 * m : 2 * m + r] = 2
        A[2 * m + r :, :J] = o * cc
        A[2 * m + r :, J : J + r] = s.adj * cc + np.eye(r)
        A[2 * m + r :, J + r :] = s.inc.T * sg * ka * cc
        b[2 * m + r :] = 1
        ub = np.r_[np.full(J, np.inf), [1.0 if v in s.T else 0.0 for v in range(r)], [np.inf if g else 0.0 for g in sg]]
        q = linprog(
            np.r_[s.s, -np.ones(r), np.zeros(m)],
            A_ub=A,
            b_ub=b,
            A_eq=np.r_[np.ones(J), np.zeros(r + m)][None],
            b_eq=[1],
            bounds=np.c_[np.zeros(J + r + m), ub],
            method="highs-ds",
        )
        if q.status:
            return -9, None, None
        u = -q.ineqlin.marginals
        a = u[:m] + u[m : 2 * m] * cc
        w = (1 - cc) * u[m : 2 * m] + s.inc @ (u[2 * m : 2 * m + r] + u[2 * m + r :] * cc)
        s.last = np.minimum(a, w * ka) * ((s.ex * q.x[:J]).sum(1) + 0.05)
        return -q.fun, a - w * ka, q
