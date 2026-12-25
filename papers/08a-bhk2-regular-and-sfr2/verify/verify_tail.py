#!/usr/bin/env python3
"""Rigorous outward-rounded interval/ball verification of all 1,123 regular-tail certificates
(Theorem 5.4 Regime 2: all N >= max(700, G^{-1}(P)), P in [2, 18]).

Uses python-flint (arb, 80-bit ball arithmetic) when available, or mpmath.iv
(25 decimal digits ~ 83-bit rigorous outward-rounded interval arithmetic) otherwise.
"""
import argparse
import bisect
import os
import pickle
import time
from fractions import Fraction as Fr
from multiprocessing import Pool, cpu_count

from mpmath import iv

iv.dps = 25  # ~83-bit outward-rounded interval arithmetic

GP = [iv.mpf(0)]
for _m in range(1, 3000):
    GP.append(GP[-1] + (iv.mpf(1) if _m == 1 else iv.mpf(1) / 3 if _m == 2 else iv.mpf(1) / _m))
GPf = [float(g.a) for g in GP]


def iv_frac(f: Fr):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def iv_min(a, b):
    return iv.mpf([min(a.a, b.a), min(a.b, b.b)])


def G_at(N: int):
    if N < len(GP):
        return GP[N]
    return iv.log(iv.mpf(N)) + iv.euler + iv.mpf(1) / (2 * N) - iv.mpf(1) / 6


def GinvLB(y):
    """Rigorous lower bound on G^{-1}(y) as a point ivmpf."""
    if y.a >= GP[2998].b:
        return iv.exp(y - iv.euler - iv.mpf(1) / 5996 + iv.mpf(1) / 6).a
    j = max(0, min(bisect.bisect_right(GPf, float(y.a)) - 1, 2998))
    while j > 0 and not (GP[j].b <= y.a):
        j -= 1
    if j >= 2997:
        return iv.mpf(j)
    sl = iv.mpf(1) if j == 0 else iv.mpf(3) if j == 1 else iv.mpf(j + 1)
    v = (iv.mpf(j) + (y - GP[j]) * sl).a
    return v if v.a < j + 1 else iv.mpf(j + 1)


def check_cert(N0: int, p1: Fr, p2: Fr, St, RHO: Fr = Fr(1), maxbox: int = 20000):
    """Rigorous outward-rounded verification of a single tail certificate (N0, [p1, p2], St)."""
    one = iv.mpf(1)
    n0 = iv.mpf(N0)
    P1 = iv_frac(p1)
    P2 = iv_frac(p2)
    rR = iv_frac(RHO)

    if sum(q for *_, q in St) != 1 or min(q for *_, q in St) < 0:
        return False, 0, "qsum"
    if any(r < 0 for _, _, r, _ in St):
        return False, 0, "rneg"

    def mpow(S, W):
        if S[0] == "s":
            return ((one - W / n0) ** int(S[1])).a
        return iv.exp(iv.log(one - W / n0) * iv_frac(S[1]) * n0).a

    e0 = None
    for t in (Fr(1, 2), Fr(1, 4), Fr(1, 10)):
        v = iv.mpf(0)
        for S0, S1, r, q in St:
            v += iv_frac(q) / 2 * iv_min(one, (4 * iv_frac(r) * iv_frac(t)).a) * mpow((S0, S1), P2)
        if v.a >= (iv_frac(t) / P1).b:
            e0 = t
            break
    if e0 is None:
        return False, 0, "corner"

    w1 = None
    for t in (Fr(1), Fr(1, 2), Fr(1, 5), Fr(1, 10), Fr(1, 20)):
        v = iv.mpf(0)
        for S0, S1, r, q in St:
            s = iv_min(one, (2 * iv_frac(r) * n0 * (2 - iv_frac(RHO * t))).a)
            k = int(S1) if S0 == "s" else int(S1 * N0) - 1
            v += iv_frac(q) * (
                (iv_frac(S1) / n0 if S0 == "s" else iv_frac(S1))
                + iv_frac(r)
                + (one - s / 2) * (iv_frac(t) ** (k - 1)) * ((rR / 2) ** k)
            )
        if (P2 * v).b <= 1:
            w1 = t
            break
    if w1 is None:
        return False, 0, "tiny"

    st = [(e0, p2)]
    n = 0
    while st:
        a, b = st.pop()
        n += 1
        if n > maxbox:
            return False, n, ("max", float(a))
        if p2 - a <= w1:
            continue
        Wh = iv_frac(p2 - a)
        Wl = p1 - b
        U = GinvLB(iv_frac(a))
        ND = 2 * U
        if RHO * (p2 - a) < 2:
            c = (n0 * (2 - rR * Wh)).a
            if c.a > ND.a:
                ND = c
        C = iv.mpf(0)
        Wlo = iv_frac(max(Wl, Fr(0)))
        for S0, S1, r, q in St:
            s = iv_min(one, (2 * iv_frac(r) * ND).a)
            ch = iv_min(iv.mpf("0.5"), (iv_frac(r) * Wh).b)
            mk = mpow((S0, S1), Wh)
            h = iv_min(one, rR * Wh / 2)
            if S0 == "s":
                ok = (h ** int(S1)).b
            else:
                ok = iv.exp(-(iv_frac(S1) - one / n0) * (Wlo + U)).b
                if RHO * (p2 - a) < 2:
                    ok2 = iv.exp(iv.log(rR * Wh / 2) * (iv_frac(S1) * n0 - 1)).b
                    ok = iv_min(ok, ok2)
            ok = iv_min(ok, mk)
            C += iv_frac(q) * (one - mk * (one - ch) + (one - s / 2 - ch) * ok)
        if C.b <= (one - iv_frac(b) / P1).a:
            continue
        if b - a < Fr(1, 10**5):
            return False, n, ("pt", float(a))
        m = (a + b) / 2
        st += [(a, m), (m, b)]
    return True, n, None


def _worker(args):
    lo, hi, St, N0, RHO = args
    ok, n, why = check_cert(N0, lo, hi, St, RHO=RHO)
    return lo, hi, N0, ok, n, why


def verify_tail_archive(pkl_path: str, base_N: int, rho: Fr, p_lo: Fr, p_hi: Fr, expected_count: int, procs: int):
    t0 = time.time()
    with open(pkl_path, "rb") as fh:
        R = pickle.load(fh)
    R.sort(key=lambda r: r[0])

    assert len(R) == expected_count, f"Expected {expected_count} certs, found {len(R)}"
    assert R[0][0] <= p_lo and R[-1][1] >= p_hi, f"Range [{R[0][0]}, {R[-1][1]}] fails to cover [{p_lo}, {p_hi}]"
    assert all(R[i][1] == R[i + 1][0] for i in range(len(R) - 1)), "Gap detected in tail intervals"

    # Soundness check on N0: for every record with N0 > base_N, verify G(N0 - 1) < lo
    for lo, hi, _t, _nb, _St, N0 in R:
        if N0 > base_N:
            assert G_at(N0 - 1).b < iv_frac(lo).a, f"Unsound N0={N0} for lo={lo}"

    jobs = [(lo, hi, St, N0, rho) for lo, hi, _t, _nb, St, N0 in R]
    tot_boxes = 0
    with Pool(procs) as pool:
        for lo, hi, N0, ok, n, why in pool.imap_unordered(_worker, jobs, chunksize=8):
            assert ok, f"Tail cert FAIL at N0={N0} [{lo}, {hi}]: {why}"
            tot_boxes += n

    # Negative control: halving all server rates must be rejected!
    neg_tested = 0
    neg_rejected = 0
    for lo, hi, _t, _nb, St, N0 in R[:: max(1, len(R) // 20)]:
        bad_St = [(S0, S1, r / 2, q) for S0, S1, r, q in St]
        ok_bad, _, _ = check_cert(N0, lo, hi, bad_St, RHO=rho, maxbox=4000)
        neg_tested += 1
        if not ok_bad:
            neg_rejected += 1
    assert neg_rejected == neg_tested, f"Negative control failed: only {neg_rejected}/{neg_tested} rejected"

    dt = time.time() - t0
    print(
        f"verify_tail ({os.path.basename(pkl_path)}, rho={rho}): PASS — "
        f"{len(R)}/{len(R)} certificates verified in mpmath.iv ({iv.dps} dps outward-rounded intervals) | "
        f"covers [{R[0][0]}, {R[-1][1]}] >= [{p_lo}, {p_hi}] with 0 gaps | "
        f"total boxes: {tot_boxes} | negative control (halved r): {neg_rejected}/{neg_tested} rejected | {dt:.1f}s"
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert-dir", default="certs_unpacked", help="Directory containing unpacked tail700.pkl")
    ap.add_argument("--procs", type=int, default=max(1, min(cpu_count(), 10)))
    args = ap.parse_args()
    verify_tail_archive(
        os.path.join(args.cert_dir, "tail700.pkl"),
        base_N=700,
        rho=Fr(1),
        p_lo=Fr(2),
        p_hi=Fr(18),
        expected_count=1123,
        procs=args.procs,
    )


if __name__ == "__main__":
    main()
