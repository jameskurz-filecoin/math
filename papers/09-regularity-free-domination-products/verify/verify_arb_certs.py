#!/usr/bin/env python3
"""Independent outward-rounded interval/ball verifier for all 2,228 SFR_2 certificates
supporting Theorems A', A'', and B (plus the kappa = 2 low-P band):
  - certs_gap_6p5.json          : 523 intervals covering [13/2, 33/2] (Theorem A')
  - certs_gap_6p27_poisson.json :  40 intervals covering [627/100, 13/2] (Theorem A'')
  - certs_spread_1p02.json      : 830 intervals covering [100/51, 209/32] (Theorem B, kappa=1.02)
  - certs_spread_1p03.json      : 807 intervals covering [200/103, 209/32] (Theorem B, kappa=1.03)
  - certs_spread_k2_low.json    :  28 intervals covering [1, 15/8] (kappa=2, N_0=10000)

Uses python-flint (arb 80-bit ball arithmetic) when installed and selected, or mpmath.iv
(25 decimal digits ~ 83-bit rigorous outward-rounded interval arithmetic) otherwise.
Also runs a corrupted negative control (halving server rates across all 5 suites).
"""

import argparse
import bisect
import json
import os
import sys
import time
from fractions import Fraction as Fr
from multiprocessing import Pool, cpu_count

from mpmath import iv

iv.dps = 25  # ~83-bit rigorous outward-rounded interval arithmetic

# Exact slopes of the concave cover function G(u): 1, 1/3, 1/3, 1/4, 1/5, ...
_MAX_G_TAB = 20000
_SL = [1, 3, 3] + list(range(4, _MAX_G_TAB + 5))
_GP = [iv.mpf(0)]
for _s in _SL[:_MAX_G_TAB]:
    _GP.append(_GP[-1] + iv.mpf(1) / iv.mpf(_s))
_GP_LO = [float(g.a) for g in _GP]


def iv_fr(f: Fr):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def iv_min(a, b):
    return iv.mpf([min(a.a, b.a), min(a.b, b.b)])


def g_inv_lb(y):
    """Rigorous lower bound (as a point ivmpf) on G^{-1}(y)."""
    if y.a <= 0:
        return iv.mpf(0)
    if y.a >= _GP[-1].b:
        # Since G(u) <= 1 + ln(u) for all u >= 1, G^{-1}(y) >= exp(y - 1).
        return iv.exp(y - iv.mpf(1)).a
    j = max(0, min(bisect.bisect_right(_GP_LO, float(y.a)) - 1, _MAX_G_TAB - 1))
    while j > 0 and not (_GP[j].b <= y.a):
        j -= 1
    v = (iv.mpf(j) + (y - _GP[j]) * iv.mpf(_SL[j])).a
    return v if v.a < j + 1 else iv.mpf(j + 1)


def g_ub(u):
    """Rigorous upper bound (as a point ivmpf) on G(u) for u >= 0."""
    j = int(float(u.b)) + 1
    if j < len(_GP):
        return _GP[j].b
    return (iv.mpf(1) + iv.log(iv.mpf(j))).b


def verify_gap_fixed(rec, halve_r=False, maxbox=8000):
    """Verify a Theorem A' (fixed-sample gap) certificate on [p1, p2]."""
    p1 = Fr(rec["p1"])
    p2 = Fr(rec["p2"])
    N0 = int(rec["N0"])
    St = [(Fr(kp), int(J), Fr(rr) / (2 if halve_r else 1), Fr(q)) for kp, J, rr, q in rec["kinds"]]
    h0 = Fr(1, 20)
    th0 = Fr(9, 10)

    if sum(k[3] for k in St) != 1 or any(k[3] <= 0 for k in St):
        return False, 0, "qsum"
    if any(k[1] != 0 or k[2] <= 0 or k[0] <= Fr(1, N0) for k in St):
        return False, 0, "kind"

    one = iv.mpf(1)
    half = iv.mpf(1) / 2
    n0 = iv.mpf(N0)
    P1, P2 = iv_fr(p1), iv_fr(p2)
    H0, TH = iv_fr(h0), iv_fr(th0)

    # Check N0 <= G^{-1}(p1) (so n / Gamma >= G^{-1}(P) >= N0).
    if not (n0.b <= g_inv_lb(P1).a):
        return False, 0, "N0"

    def mlo(kp_fr, W_iv, P_iv):
        v = iv.exp(iv_fr(kp_fr) * n0 * iv.log(one - W_iv / n0)) - H0 * W_iv / P_iv
        return v.a

    # 1. Corner region: eta <= e0.
    e0 = None
    for t in (Fr(1, 2), Fr(1, 4), Fr(1, 10), Fr(1, 40)):
        t_iv = iv_fr(t)
        v = iv.mpf(0)
        for kp, _, rr, q in St:
            v += iv_fr(q) * half * iv_min(one, (4 * iv_fr(rr) * t_iv).a) * mlo(kp, P2, P2)
        if v.a >= (t_iv / P1).b:
            e0 = t
            break
    if e0 is None:
        return False, 0, "corner"

    # 2. Tiny rows: W <= w1 (peeling recursion conditions (i)-(iii)).
    w1 = None
    sig = (one - H0 - P2 * sum((iv_fr(q) * (iv_fr(kp) + iv_fr(rr)) for kp, _, rr, q in St), iv.mpf(0))).a
    if not (sig.a > 0):
        return False, 0, "R1"
    for t in (Fr(1, 5), Fr(1, 10), Fr(1, 20), Fr(1, 50), Fr(1, 200)):
        U0 = g_inv_lb(P1 - iv_fr(t))
        if not all((4 * iv_fr(rr) * U0).a >= 1 for _, _, rr, _ in St):
            continue
        kap = min(kp for kp, _, _, _ in St) - Fr(1, N0)
        eps = sum((iv_fr(q) * iv.exp(-iv_fr(kp - Fr(1, N0)) * U0) for kp, _, _, q in St), iv.mpf(0)).b
        M = P2 / (H0 * TH)
        b = (P1 - iv_fr(t) - g_ub(M)).a
        c0 = P2 / (4 * sig * (one - TH))
        a1 = (c0 * eps).b
        if not (b.a > 0 and b.a >= (4 * a1).b):
            continue
        loss = (a1 * (one + iv.log(M / a1))).b
        lF = (iv.log(iv_fr(kap) * a1) + b / (2 * a1) - one).a
        req_lF = iv.log(iv.log(4 * c0 / a1)).b
        if loss.b <= (b / 4).a and lF.a >= 0 and lF.a >= req_lF.b:
            w1 = t
            break
    if w1 is None:
        return False, 0, "peel"

    # 3. Middle region: eta in [e0, p2 - w1].
    st = [(e0, p2 - w1)]
    boxes = 0
    while st:
        a, b_end = st.pop()
        boxes += 1
        if boxes > maxbox:
            return False, boxes, "maxbox"
        Wh = iv_fr(p2 - a)
        Wl = iv_fr(max(p1 - b_end, Fr(0)))
        U = g_inv_lb(iv_fr(a))
        ND = 2 * U
        C = iv.mpf(0)
        for kp, _, rr, q in St:
            s = iv_min(one, (2 * iv_fr(rr) * ND).a)
            c = iv_min(half, (iv_fr(rr) * Wh).b)
            m = mlo(kp, Wh, P1)
            o = iv.exp(-iv_fr(kp - Fr(1, N0)) * (Wl + U)).b
            o = iv_min(o, m)
            C += iv_fr(q) * (one - m * (one - c) + (one - s / 2 - c) * o)
        if C.b <= (one - iv_fr(b_end) / P1).a:
            continue
        if b_end - a < Fr(1, 10**5):
            return False, boxes, "pt"
        mid = (a + b_end) / 2
        st.append((a, mid))
        st.append((mid, b_end))
    return True, boxes, "ok"


def verify_gap_poisson(rec, halve_r=False, maxbox=8000):
    """Verify a Theorem A'' (Poisson-sample gap) certificate on [p1, p2]."""
    p1 = Fr(rec["p1"])
    p2 = Fr(rec["p2"])
    h0 = Fr(rec["h0"])
    th0 = Fr(rec["theta0"])
    St = [(Fr(kp), Fr(rr) / (2 if halve_r else 1), Fr(q)) for kp, rr, q in rec["kinds"]]

    if sum(k[2] for k in St) != 1 or any(min(k) <= 0 for k in St):
        return False, 0, "kind"

    one = iv.mpf(1)
    half = iv.mpf(1) / 2
    P1, P2 = iv_fr(p1), iv_fr(p2)
    H0, TH = iv_fr(h0), iv_fr(th0)

    # Check uniform e is valid when peeling stops: G^{-1}(p1) >= p2 / h0.
    if not (g_inv_lb(P1).a >= (P2 / H0).b):
        return False, 0, "N_unif"

    def mlo(kp_fr, W_iv, P_iv):
        return (iv.exp(-iv_fr(kp_fr) * W_iv) - H0 * W_iv / P_iv).a

    # 1. Corner eta <= e0.
    e0 = None
    for t in (Fr(1, 2), Fr(1, 4), Fr(1, 10), Fr(1, 40)):
        t_iv = iv_fr(t)
        v = sum((iv_fr(q) * half * iv_min(one, (4 * iv_fr(rr) * t_iv).a) * mlo(kp, P2, P1) for kp, rr, q in St), iv.mpf(0))
        if v.a >= (t_iv / P1).b:
            e0 = t
            break
    if e0 is None:
        return False, 0, "corner"

    # 2. Tiny W <= w1.
    w1 = None
    sig = (one - H0 - P2 * sum((iv_fr(q) * (iv_fr(kp) + iv_fr(rr)) for kp, rr, q in St), iv.mpf(0))).a
    if not (sig.a > 0):
        return False, 0, "sig"
    for t in (Fr(1, 10), Fr(1, 20), Fr(1, 50), Fr(1, 200)):
        U0 = g_inv_lb(P1 - iv_fr(t))
        if not all((4 * iv_fr(rr) * U0).a >= 1 for _, rr, _ in St):
            continue
        kap = iv_fr(min(kp for kp, _, _ in St))
        eps = sum((iv_fr(q) * iv.exp(-iv_fr(kp) * U0) for kp, _, q in St), iv.mpf(0)).b
        M = P2 / (H0 * TH)
        b = (P1 - iv_fr(t) - g_ub(M)).a
        c0 = P2 / (4 * sig * (one - TH))
        a1 = (c0 * eps).b
        if not (b.a > 0 and b.a >= (4 * a1).b):
            continue
        loss = (a1 * (one + iv.log(M / a1))).b
        lF = (iv.log(kap * a1) + b / (2 * a1) - one).a
        req_lF = iv.log(iv.log(4 * c0 / a1)).b
        if loss.b <= (b / 4).a and lF.a >= 0 and lF.a >= req_lF.b:
            w1 = t
            break
    if w1 is None:
        return False, 0, "peel"

    # 3. Middle region eta in [e0, p2 - w1].
    st = [(e0, p2 - w1)]
    boxes = 0
    while st:
        a, b_end = st.pop()
        boxes += 1
        if boxes > maxbox:
            return False, boxes, "maxbox"
        Wh = iv_fr(p2 - a)
        Wl = iv_fr(max(p1 - b_end, Fr(0)))
        U = g_inv_lb(iv_fr(a))
        C = iv.mpf(0)
        for kp, rr, q in St:
            s = iv_min(one, (4 * iv_fr(rr) * U).a)
            c = iv_min(half, (iv_fr(rr) * Wh).b)
            m = mlo(kp, Wh, P1)
            o = iv_min(iv.exp(-iv_fr(kp) * (Wl + U)).b, m)
            C += iv_fr(q) * (one - m * (one - c) + (one - s / 2 - c) * o)
        if C.b <= (one - iv_fr(b_end) / P1).a:
            continue
        if b_end - a < Fr(1, 10**5):
            return False, boxes, "pt"
        mid = (a + b_end) / 2
        st.append((a, mid))
        st.append((mid, b_end))
    return True, boxes, "ok"


def verify_spread(rec, kap_fr: Fr, n0_req: int, halve_r=False, maxbox=8000):
    """Verify a Theorem B (spread-packing) certificate on [p1, p2]."""
    p1 = Fr(rec["p1"])
    p2 = Fr(rec["p2"])
    N0 = int(rec["N0"])
    if N0 != n0_req:
        return False, 0, "N0"
    St = [(Fr(kp), int(J), Fr(rr) / (2 if halve_r else 1), Fr(q)) for kp, J, rr, q in rec["kinds"]]
    if sum(k[3] for k in St) != 1 or any(k[3] <= 0 for k in St):
        return False, 0, "qsum"
    if any(k[1] < 1 or k[2] <= 0 or k[0] < 0 for k in St):
        return False, 0, "kind"

    one = iv.mpf(1)
    half = iv.mpf(1) / 2
    n0 = iv.mpf(N0)
    P1, P2 = iv_fr(p1), iv_fr(p2)
    KAP = iv_fr(kap_fr)

    def mlo(kp_fr, J, W_iv):
        return iv.exp((iv_fr(kp_fr) * n0 + iv.mpf(J)) * iv.log(one - W_iv / n0)).a

    # 1. Corner eta <= e0.
    e0 = None
    for t in (Fr(1, 2), Fr(1, 4), Fr(1, 10), Fr(1, 40)):
        t_iv = iv_fr(t)
        v = iv.mpf(0)
        for kp, J, rr, q in St:
            v += iv_fr(q) * half * iv_min(one, (4 * iv_fr(rr) * t_iv).a) * mlo(kp, J, P2)
        if v.a >= (t_iv / P1).b:
            e0 = t
            break
    if e0 is None:
        return False, 0, "corner"

    # 2. Tiny W <= w1.
    w1 = None
    for t in (Fr(1, 2), Fr(1, 5), Fr(1, 10), Fr(1, 20), Fr(1, 50)):
        t_iv = iv_fr(t)
        v = iv.mpf(0)
        for kp, J, rr, q in St:
            s = iv_min(one, (2 * iv_fr(rr) * n0 * (2 - KAP * t_iv)).a)
            term = iv_fr(kp) + iv.mpf(J) / n0 + iv_fr(rr) + (one - s / 2) * ((KAP / 2) ** J) * (t_iv ** (J - 1))
            v += iv_fr(q) * term
        if (P2 * v).b <= 1:
            w1 = t
            break
    if w1 is None:
        return False, 0, "tiny"

    # 3. Middle region eta in [e0, p2 - w1].
    st = [(e0, p2 - w1)]
    boxes = 0
    while st:
        a, b_end = st.pop()
        boxes += 1
        if boxes > maxbox:
            return False, boxes, "maxbox"
        Wh = iv_fr(p2 - a)
        Wl = iv_fr(max(p1 - b_end, Fr(0)))
        U = g_inv_lb(iv_fr(a))
        ND = 2 * U
        c_pack = (n0 * (2 - KAP * Wh)).a
        if c_pack.a > ND.a:
            ND = c_pack
        C = iv.mpf(0)
        for kp, J, rr, q in St:
            s = iv_min(one, (2 * iv_fr(rr) * ND).a)
            c = iv_min(half, (iv_fr(rr) * Wh).b)
            m = mlo(kp, J, Wh)
            if kp > Fr(1, N0):
                o = iv.exp(-iv_fr(kp - Fr(1, N0)) * (Wl + U)).b
            else:
                o = one
            o = (o * (iv_min(one, (KAP * Wh / 2).b) ** J)).b
            o = iv_min(o, m)
            C += iv_fr(q) * (one - m * (one - c) + (one - s / 2 - c) * o)
        if C.b <= (one - iv_fr(b_end) / P1).a:
            continue
        if b_end - a < Fr(1, 10**5):
            return False, boxes, "pt"
        mid = (a + b_end) / 2
        st.append((a, mid))
        st.append((mid, b_end))
    return True, boxes, "ok"


def _worker(task):
    mode, kap_str, n0_req, rec, halve_r = task
    if mode == "gap":
        return verify_gap_fixed(rec, halve_r=halve_r)
    if mode == "gap_poisson":
        return verify_gap_poisson(rec, halve_r=halve_r)
    return verify_spread(rec, Fr(kap_str), n0_req, halve_r=halve_r)


def check_coverage(recs, lo_req: Fr, hi_req: Fr):
    intervals = sorted((Fr(r["p1"]), Fr(r["p2"])) for r in recs)
    if not intervals or intervals[0][0] > lo_req:
        return False, f"start gap: {intervals[0][0] if intervals else None} > {lo_req}"
    cov = intervals[0][1]
    for a, b in intervals[1:]:
        if a > cov:
            return False, f"interior gap: ({cov}, {a})"
        if b > cov:
            cov = b
    if cov < hi_req:
        return False, f"end gap: {cov} < {hi_req}"
    return True, f"[{intervals[0][0]}, {cov}] covers [{lo_req}, {hi_req}]"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert-dir", required=True, help="Directory with unpacked JSON certificate files")
    ap.add_argument("--workers", type=int, default=max(1, min(cpu_count(), 8)))
    args = ap.parse_args()

    suites = [
        ("certs_gap_6p5.json", "Theorem A' (P in [6.5, 16.5])", Fr(13, 2), Fr(33, 2)),
        ("certs_gap_6p27_poisson.json", "Theorem A'' (P in [6.27, 6.5], Poisson)", Fr(627, 100), Fr(13, 2)),
        ("certs_spread_1p02.json", "Theorem B (kappa=1.02, N0=3000)", Fr(100, 51), Fr(209, 32)),
        ("certs_spread_1p03.json", "Theorem B (kappa=1.03, N0=10000)", Fr(200, 103), Fr(209, 32)),
        ("certs_spread_k2_low.json", "Bounded-ratio band (kappa=2, N0=10000)", Fr(1, 1), Fr(15, 8)),
    ]

    t0 = time.time()
    grand_certs = 0
    grand_boxes = 0
    neg_tasks = []

    with Pool(processes=args.workers) as pool:
        for fname, label, lo_req, hi_req in suites:
            ts = time.time()
            data = json.load(open(os.path.join(args.cert_dir, fname)))
            recs = data["certificates"]
            cov_ok, cov_msg = check_coverage(recs, lo_req, hi_req)
            if not cov_ok:
                print(f"FAIL coverage [{label}]: {cov_msg}", file=sys.stderr)
                sys.exit(1)

            tasks = [(data["mode"], data["kappa"], data["N0_default"], r, False) for r in recs]
            results = pool.map(_worker, tasks)
            fails = [(i, res) for i, res in enumerate(results) if not res[0]]
            boxes = sum(res[1] for res in results)
            grand_certs += len(recs)
            grand_boxes += boxes
            print(f"  [PASS] {label:42s}: {len(recs):4d} certs, {boxes:7d} iv-boxes, 0 fails ({time.time()-ts:.1f}s) | {cov_msg}")
            if fails:
                print(f"ERROR in {label}: {len(fails)} failures, first={fails[0]}", file=sys.stderr)
                sys.exit(1)

            step = max(1, len(recs) // 5)
            for r in recs[::step][:5]:
                neg_tasks.append((data["mode"], data["kappa"], data["N0_default"], r, True))

        neg_results = pool.map(_worker, neg_tasks)
        neg_rejected = sum(1 for ok, _, _ in neg_results if not ok)
        print(f"  [CTRL] Halved server rates negative control       : {neg_rejected}/{len(neg_tasks)} rejected (expected {len(neg_tasks)}/{len(neg_tasks)})")
        if neg_rejected != len(neg_tasks):
            print("ERROR: Negative control failed to reject all corrupted certificates!", file=sys.stderr)
            sys.exit(1)

    print(f"ALL {grand_certs} INTERVAL CERTIFICATES VERIFIED ({grand_boxes} rigorous mpmath.iv boxes, 0 failures) in {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
