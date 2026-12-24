#!/usr/bin/env python3
"""Wave 16C (Opus) -- exact CPC value of a closed series-parallel medial graph via the 9-state transfer
calculus (tree LP), plus marking (MP) constraints.

A 2-terminal plane SP graph is a binary tree: leaf 'e' (one edge = one medial vertex V1) or
('H', A, B) (series, A left of B) or ('V', A, B) (parallel, A above B).  The closed graph is
Gamma = e0 || Gamma_Y (an extra edge e0 on the outer face), i.e. the block Y glued to one vertex.

LP (variables: lambda, and for each internal node a law pi_N on valid pairs; each leaf a law in Delta7):
    min lambda  s.t.  marg_left(pi_N) = mu_left, marg_right(pi_N) = mu_right, mu_N = push(pi_N),
                      middle-edge loads of every N <= lambda, root port loads <= lambda.
By Theorem 2 of Wave 13A (applied at every node) the optimum is exactly the CPC value
lambda*(G) = min over tour laws of the max edge load.  Marks: leaf v marked 'H' adds c_H(mu_v) >= m,
marked 'V' adds c_V(mu_v) >= m.
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from gp43_w16_opus_sp_core import transfer, NAMES, port_use

TH, TV = transfer('H'), transfer('V')
PH, PV = sorted(TH), sorted(TV)
CH_STATES = (0, 1, 4, 5)
CV_STATES = (1, 2, 3, 4)


def leaves(t):
    if t in ('e', 'D', 'B'):
        return 1
    return leaves(t[1]) + leaves(t[2])


class TreeLP:
    def __init__(self, tree, marks=None, closure='vertex'):
        """marks: dict leaf_index -> 'H'/'V' with threshold handled in solve."""
        self.tree = tree
        self.nvar = 1           # lambda = var 0
        self.eq = []            # (dict var->coef, rhs)
        self.ub = []            # (dict, rhs)   sum <= rhs ; lambda appears with coef
        self.leaf_mu = []
        self.marks = marks or {}
        self.root_mu = self.build(tree)
        mu = self.root_mu
        for p in range(4):
            d = {}
            for s in range(9):
                if p in port_use(s):
                    for v, c in mu[s].items():
                        d[v] = d.get(v, 0) + c
            d[0] = d.get(0, 0) - 1
            self.ub.append((d, 0))
        # normalisation at root
        d = {}
        for s in range(9):
            for v, c in mu[s].items():
                d[v] = d.get(v, 0) + c
        self.eq.append((d, 1))

    def newvars(self, k):
        r = list(range(self.nvar, self.nvar + k))
        self.nvar += k
        return r

    def build(self, t):
        """Returns mu as list of 9 linear forms (dict var->coef)."""
        if t == 'e':
            vs = self.newvars(7)
            idx = len(self.leaf_mu)
            mu = [{vs[s]: 1} for s in range(7)] + [{}, {}]
            self.leaf_mu.append(mu)
            return mu
        if t in ('D', 'B'):
            # limit leaves (Wave 13A Chain Law, k -> infinity): D = infinite series path
            # {c_H >= 2/3, P_TB = 0};  B = infinite parallel bundle {c_V >= 2/3, P_LR = 0}.
            vs = self.newvars(9)
            mu = [{vs[s]: 1} for s in range(9)]
            if t == 'D':
                mu[7] = {}
                d = {vs[s]: -1 for s in (0, 1, 4, 5)}
            else:
                mu[8] = {}
                d = {vs[s]: -1 for s in (1, 2, 3, 4)}
            self.ub.append((d, -2 / 3))
            self.leaf_mu.append(mu)
            return mu
        mode, A, B = t
        muA = self.build(A)
        muB = self.build(B)
        T, P = (TH, PH) if mode == 'H' else (TV, PV)
        vs = self.newvars(len(P))
        mu = [dict() for _ in range(9)]
        for s in range(9):
            for side, m in ((0, muA), (1, muB)):
                d = {vs[j]: 1 for j, p in enumerate(P) if p[side] == s}
                for v, c in m[s].items():
                    d[v] = d.get(v, 0) - c
                d = {k: v for k, v in d.items() if v != 0}
                if d:
                    self.eq.append((d, 0))
            for j, p in enumerate(P):
                if T[p][0] == s:
                    mu[s][vs[j]] = 1
        for k in range(2):
            d = {vs[j]: 1 for j, p in enumerate(P) if T[p][1][k]}
            d[0] = -1
            self.ub.append((d, 0))
        return mu

    def mark_rows(self, thr):
        rows = []
        for i, ax in self.marks.items():
            mu = self.leaf_mu[i]
            S = CH_STATES if ax == 'H' else CV_STATES
            d = {}
            for s in S:
                for v, c in mu[s].items():
                    d[v] = d.get(v, 0) - c
            rows.append((d, -thr))
        return rows

    def solve_float(self, mark_thr=None):
        ub = list(self.ub)
        if mark_thr is not None:
            ub += self.mark_rows(mark_thr)
        A = lil_matrix((len(ub), self.nvar)); b = np.zeros(len(ub))
        for i, (d, r) in enumerate(ub):
            for v, c in d.items():
                A[i, v] = c
            b[i] = r
        E = lil_matrix((len(self.eq), self.nvar)); be = np.zeros(len(self.eq))
        for i, (d, r) in enumerate(self.eq):
            for v, c in d.items():
                E[i, v] = c
            be[i] = r
        c = np.zeros(self.nvar); c[0] = 1
        res = linprog(c, A_ub=A.tocsr(), b_ub=b, A_eq=E.tocsr(), b_eq=be, bounds=(0, None), method='highs')
        return res

    def solve_mp(self):
        """Marked-parity value: max m s.t. loads <= 2/3 and every marked leaf crossed along its axis >= m."""
        ub = [(dict(d), r) for d, r in self.ub]
        # lambda fixed to 2/3: move to rhs
        ub2 = []
        for d, r in ub:
            d = dict(d); co = d.pop(0, 0)
            ub2.append((d, r - co * 2 / 3))
        # var 0 now plays m: rows  m - c(mu) <= 0
        for i, ax in self.marks.items():
            mu = self.leaf_mu[i]
            S = CH_STATES if ax == 'H' else CV_STATES
            d = {0: 1}
            for s in S:
                for v, c in mu[s].items():
                    d[v] = d.get(v, 0) - c
            ub2.append((d, 0))
        A = lil_matrix((len(ub2), self.nvar)); b = np.zeros(len(ub2))
        for i, (d, r) in enumerate(ub2):
            for v, c in d.items():
                A[i, v] = c
            b[i] = r
        E = lil_matrix((len(self.eq), self.nvar)); be = np.zeros(len(self.eq))
        for i, (d, r) in enumerate(self.eq):
            for v, c in d.items():
                E[i, v] = c
            be[i] = r
        c = np.zeros(self.nvar); c[0] = -1
        return linprog(c, A_ub=A.tocsr(), b_ub=b, A_eq=E.tocsr(), b_eq=be, bounds=[(0, 1)] + [(0, None)] * (self.nvar - 1), method='highs')


def tree_str(t):
    if t in ('e', 'D', 'B'):
        return t
    return f'{t[0]}({tree_str(t[1])},{tree_str(t[2])})'


def series_chain(blocks, mode):
    t = blocks[0]
    for b in blocks[1:]:
        t = (mode, t, b)
    return t


def path(k):
    return series_chain(['e'] * k, 'H')


def bundle(k):
    return series_chain(['e'] * k, 'V')


def theta_minus_edge(a, b, c):
    """Theta(a,b,c) (three s-t paths of lengths a,b,c) minus one edge of the first path; the closure adds it
    back.  Gamma - e = path(i) H (P_b V P_c) H path(a-1-i) with i = (a-1)//2."""
    i = (a - 1) // 2
    mid = ('V', path(b), path(c))
    parts = []
    if i > 0:
        parts.append(path(i))
    parts.append(mid)
    if a - 1 - i > 0:
        parts.append(path(a - 1 - i))
    return series_chain(parts, 'H')


def random_tree(n, rng, pH=0.5):
    if n == 1:
        return 'e'
    k = rng.randint(1, n - 1)
    return ('H' if rng.random() < pH else 'V', random_tree(k, rng, pH), random_tree(n - k, rng, pH))


def alt_tree(depth, width, mode='H'):
    """Alternating tree: mode-chain of `width` copies of the depth-1 alternating tree of the other mode."""
    if depth == 0:
        return 'e'
    other = 'V' if mode == 'H' else 'H'
    return series_chain([alt_tree(depth - 1, width, other) for _ in range(width)], mode)


if __name__ == '__main__':
    import time
    cases = []
    for k in range(1, 7):
        cases.append((f'path{k}', path(k)))
    for w in range(1, 6):
        L = w + 1
        cases.append((f'KM(3,{w})=Theta({L},{L},{L})-e', theta_minus_edge(L, L, L)))
    for d in range(1, 5):
        for wdt in (2, 3):
            cases.append((f'alt(depth={d},w={wdt},H)', alt_tree(d, wdt, 'H')))
            cases.append((f'alt(depth={d},w={wdt},V)', alt_tree(d, wdt, 'V')))
    worst = 0
    for name, t in cases:
        lp = TreeLP(t)
        t0 = time.time()
        r = lp.solve_float()
        worst = max(worst, r.fun)
        print(f'{name:36s} leaves={leaves(t):4d}  lambda*={r.fun:.9f}  ({time.time()-t0:.2f}s)')
    print('worst', worst)
