"""2-packing enumeration helper for girth >= 6 reducible configuration certificates."""
import itertools

import networkx as nx
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog


def packs(N, r, allsets=False):
    out = []
    if allsets:
        return list(range(1 << r))
    N2 = [0] * r
    for v in range(r):
        for u in range(r):
            if N[v] & N[u]:
                N2[v] |= 1 << u

    def rec(i, A, F):
        if i == r:
            out.append(A)
            return
        rec(i + 1, A, F)
        if not F >> i & 1:
            rec(i + 1, A | 1 << i, F | N2[i])

    rec(0, 0, 0)
    return out
