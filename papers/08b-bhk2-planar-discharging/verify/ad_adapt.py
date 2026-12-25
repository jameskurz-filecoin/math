"""Adaptive reduction helpers for girth >= 5 5-cycle exact Fraction certification."""
import itertools
import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np


def pc(X):
    if hasattr(np, "bitwise_count"):
        return np.bitwise_count(X).astype(int)
    return np.array([bin(int(x)).count("1") for x in X], dtype=int)


def mk(deg, E):
    d = [0] * len(deg)
    for a, b in E:
        d[a] += 1
        d[b] += 1
    return len(deg), E, [[v] for v in range(len(deg)) for _ in range(deg[v] - d[v])]


def pats(deg, E):
    big = [v for v in range(len(deg)) if deg[v] >= 3]
    ad = {frozenset(e) for e in E}
    for m in range(len(big) + 1):
        for X in itertools.combinations(big, m):
            if not any(frozenset(p) in ad for p in itertools.combinations(X, 2)):
                yield [v for v in range(len(deg)) if v not in X]


def cyc(n):
    return [(i, (i + 1) % n) for i in range(n)]


def path(n):
    return [(i, i + 1) for i in range(n - 1)]
