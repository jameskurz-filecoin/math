#!/usr/bin/env python3
"""Wave 18D (Opus) -- the explicit Chain Construction (exact Fractions).

A non-edge block X = C_1 * C_2 * ... * C_k (k >= 2 children, each an edge or a block of the other root
type) in the uniform frame: rails (r1, r2) shared by all children, end-sequence x_0 = e1, x_1..x_{k-1}
(interior Q-vertices: middle vertices for series, middle faces for parallel), x_k = e2.  Child C_i has
rails (x_{i-1}, x_i) and ends (r1, r2).

Given a demanded law mu on X (mu in G_p, or the closing law nu) and connector weights w_1..w_{k-1} >= 0
with sum w = mu[RJ], `outcomes` returns an exact finite law on outcomes
    ('RD', y)   rails differ (r1 = 1, r2 = 0), x_i coloured y_i  (y_i = 1 iff x_i has r1's colour);
    ('RR', pi)  rails equal (= 1), x_pi = 1 and every other x_j = 0.
The 'phase' s_i = y_i xor (i mod 2); child i is a non-flip iff s_{i-1} != s_i.
"""
from fractions import Fraction as F

T3 = F(1, 3)
STATES = ['Eq1', 'Eq2', 'D=', 'Dx', 'h1', 'h2', 'RJ']


def y_type(y0, yk):
    return {(1, 1): 'Eq1', (0, 0): 'Eq2', (1, 0): 'D=', (0, 1): 'Dx'}[(y0, yk)]


def outcomes(mu, k, w, recipe=None):
    mu = {s: F(mu.get(s, 0)) for s in STATES}
    h1, h2, rho = mu['h1'], mu['h2'], mu['RJ']
    w = [F(x) for x in w]
    assert len(w) == k - 1 and all(x >= 0 for x in w) and sum(w) == rho, 'connector weights'
    P = [h1] + w + [h2]
    q = [None] + [P[i - 1] + P[i] for i in range(1, k + 1)]
    out = []
    # --- rails-equal part: connector / end-coloured outcomes
    if h1:
        out.append((h1, ('RR', 0)))
    if h2:
        out.append((h2, ('RR', k)))
    for j in range(1, k):
        if w[j - 1]:
            out.append((w[j - 1], ('RR', j)))
    # --- rails-differ part: phase sequences
    par = k % 2
    m = {(1, 1): F(0), (0, 0): F(0), (1, 0): F(0), (0, 1): F(0)}
    for s, (y0, yk) in (('Eq1', (1, 1)), ('Eq2', (0, 0)), ('D=', (1, 0)), ('Dx', (0, 1))):
        m[(y0, yk ^ par)] += mu[s]
    Mne = m[(1, 0)] + m[(0, 1)]
    Q = sum(q[1:])
    S0 = m[(1, 1)] + m[(1, 0)]
    seqs = []                                      # (mass, phase tuple s_0..s_k)
    if recipe is None:
        recipe = 'single' if Mne == Q else 'canonical'
    if recipe == 'single':
        assert Mne == Q
        Sk = m[(1, 1)] + m[(0, 1)]
        S = [S0] + [T3] * (k - 1) + [Sk]
        if m[(1, 1)]:
            seqs.append((m[(1, 1)], (1,) * (k + 1)))
        if m[(0, 0)]:
            seqs.append((m[(0, 0)], (0,) * (k + 1)))
        for n in range(1, k + 1):
            d = S[n] - S[n - 1]
            a, b = (q[n] - d) / 2, (q[n] + d) / 2
            assert a >= 0 and b >= 0, ('single recipe: step too large', n, d, q[n])
            if a:
                seqs.append((a, tuple(1 if i < n else 0 for i in range(k + 1))))
            if b:
                seqs.append((b, tuple(0 if i < n else 1 for i in range(k + 1))))
    else:
        assert Mne == h1 + h2, 'canonical recipe needs M_ne = h'
        u1 = (h1 + S0 - T3) / 2
        u2 = m[(1, 0)] - u1
        c1 = m[(1, 1)] - rho / 2
        c0 = m[(0, 0)] - rho / 2
        for name, v, lim in (('u1', u1, h1), ('u2', u2, h2)):
            assert 0 <= v <= lim, (name, v, lim)
        assert c1 >= 0 and c0 >= 0, ('constant masses', c1, c0)
        if u1:
            seqs.append((u1, tuple(1 if i == 0 else 0 for i in range(k + 1))))
        if h1 - u1:
            seqs.append((h1 - u1, tuple(0 if i == 0 else 1 for i in range(k + 1))))
        if u2:
            seqs.append((u2, tuple(1 if i < k else 0 for i in range(k + 1))))
        if h2 - u2:
            seqs.append((h2 - u2, tuple(0 if i < k else 1 for i in range(k + 1))))
        if c1:
            seqs.append((c1, (1,) * (k + 1)))
        if c0:
            seqs.append((c0, (0,) * (k + 1)))
        for j in range(1, k):
            if w[j - 1]:
                seqs.append((w[j - 1] / 2, tuple(0 if i == j else 1 for i in range(k + 1))))
                seqs.append((w[j - 1] / 2, tuple(1 if i == j else 0 for i in range(k + 1))))
    for p, s in seqs:
        y = tuple(s[i] ^ (i % 2) for i in range(k + 1))
        out.append((p, ('RD', y)))
    return out


def parent_state(o, k):
    kind, d = o
    if kind == 'RD':
        return y_type(d[0], d[k])
    if d == 0:
        return 'h1'
    if d == k:
        return 'h2'
    return 'RJ'


def child_state(o, i, edge):
    """uniform state of child i (1..k) in its own frame."""
    kind, d = o
    if kind == 'RD':
        return {(1, 0): 'D=', (0, 1): 'Dx', (1, 1): 'h1', (0, 0): 'h2'}[(d[i - 1], d[i])]
    if d == i - 1:
        return 'Eq1'
    if d == i:
        return 'Eq2'
    return 'J' if edge else 'RJ'


def interior_mono(o, i):
    """(mono with r1, mono with r2) for interior x_i."""
    kind, d = o
    if kind == 'RD':
        return (d[i] == 1, d[i] == 0)
    return (d == i, d == i)
