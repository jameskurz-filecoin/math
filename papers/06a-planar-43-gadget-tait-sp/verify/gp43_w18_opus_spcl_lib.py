#!/usr/bin/env python3
"""Wave 18D (Opus) -- shared helpers: uniform frame, family G_p, exact vertex enumeration.

Uniform states (see gp43_w18_opus_spcl_family_census.py):  Eq1 Eq2 D= Dx h1 h2 J RJ EJ.
Port mono-probabilities (an angle is 'mono' iff its two ends share a colour; load = 1 - mono):
    (e1,r1): Eq1 + D= + h1      (e1,r2): Eq2 + Dx + h1
    (e2,r1): Eq1 + Dx + h2      (e2,r2): Eq2 + D= + h2
Family  G_p = { J = EJ = 0, Eq1+Eq2 = h1+h2, Eq1+Eq2+D=+Dx = 2/3, all four port monos >= 1/3 }.
(RJ = 1/3 - h follows from normalisation.)
"""
from fractions import Fraction as F
from itertools import combinations

U7 = ['Eq1', 'Eq2', 'D=', 'Dx', 'h1', 'h2', 'RJ']
IDX = {n: i for i, n in enumerate(U7)}
T3 = F(1, 3)


def vec(d):
    v = [F(0)] * 7
    for k, x in d.items():
        v[IDX[k]] += F(x)
    return v


PORTS = {('e1', 'r1'): ['Eq1', 'D=', 'h1'], ('e1', 'r2'): ['Eq2', 'Dx', 'h1'],
         ('e2', 'r1'): ['Eq1', 'Dx', 'h2'], ('e2', 'r2'): ['Eq2', 'D=', 'h2']}


def port_monos(u):
    """u: list of 7 Fractions (U7 order)."""
    return {p: sum(u[IDX[s]] for s in ss) for p, ss in PORTS.items()}


def in_Gp(u, ports=True):
    if any(x < 0 for x in u) or sum(u) != 1:
        return False
    g = dict(zip(U7, u))
    if g['Eq1'] + g['Eq2'] != g['h1'] + g['h2']:
        return False
    if g['Eq1'] + g['Eq2'] + g['D='] + g['Dx'] != F(2, 3):
        return False
    if ports and any(m < T3 for m in port_monos(u).values()):
        return False
    return True


def solve_exact(A, b):
    """Solve square A x = b exactly; None if singular."""
    n = len(A)
    M = [list(map(F, A[i])) + [F(b[i])] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


def vertices(eqs, ineqs, nvar=7):
    """eqs: list of (row, rhs) equalities; ineqs: list of (row, rhs) meaning row.x >= rhs.
    Brute-force exact vertex enumeration."""
    k = nvar - len(eqs)
    out = set()
    for S in combinations(range(len(ineqs)), k):
        A = [r for r, _ in eqs] + [ineqs[i][0] for i in S]
        b = [r for _, r in eqs] + [ineqs[i][1] for i in S]
        x = solve_exact(A, b)
        if x is None:
            continue
        if all(sum(F(a) * xi for a, xi in zip(r, x)) >= rr for r, rr in ineqs):
            out.add(tuple(x))
    return sorted(out)


def Gp_constraints(ports=True):
    eqs = [([1] * 7, 1), (vec({'Eq1': 1, 'Eq2': 1, 'h1': -1, 'h2': -1}), 0),
           (vec({'Eq1': 1, 'Eq2': 1, 'D=': 1, 'Dx': 1}), F(2, 3))]
    ineqs = [(vec({n: 1}), 0) for n in U7]
    if ports:
        for p, ss in PORTS.items():
            ineqs.append((vec({s: 1 for s in ss}), T3))
    return eqs, ineqs


def Gp_vertices(ports=True):
    return vertices(*Gp_constraints(ports))


def show(u):
    return ' + '.join(f'{x}*{n}' for n, x in zip(U7, u) if x)


if __name__ == '__main__':
    V = Gp_vertices()
    print(len(V), 'vertices of G_p')
    for v in V:
        print('  ', show(v), '  ports', [str(m) for m in port_monos(list(v)).values()])
