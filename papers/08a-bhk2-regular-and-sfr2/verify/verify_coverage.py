#!/usr/bin/env python3
"""Verify gap-free interval coverage for all N in [6, 699] from P = 2 to min(N*phi_{N-1}^BK, G(N)),
and optionally emit the exact 73,212 certificate lines for re-verification by reg_cert.
"""
import argparse
import os
import re
from collections import defaultdict
from fractions import Fraction as F

from verify_bk import G_exact, bk

CERT_FILES = [
    "fin.5,60.out",
    "fin.60,150.out",
    "fin.150,300.out",
    "fin.300,500.out",
    "fin.500,700.out",
    "fix92.0.02.out",
]


def load_ok_certs(cert_dir: str):
    intervals = defaultdict(list)
    cert_lines = []
    for fn in CERT_FILES:
        path = os.path.join(cert_dir, fn)
        with open(path, "r") as fh:
            for line in fh:
                if " OK " not in line:
                    continue
                quoted = re.findall(r"'([^']*)'", line)
                assert quoted, f"Malformed OK line in {fn}: {line[:80]}"
                raw = quoted[-1]
                parts = raw.split()
                N = int(parts[0])
                lo = int(parts[1])
                hi = int(parts[2])
                den = int(parts[3])
                assert den == 100000, f"Unexpected denominator {den}"
                intervals[N].append((lo, hi))
                cert_lines.append(raw)
    return intervals, cert_lines


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert-dir", default="certs_unpacked", help="Directory containing unpacked finite .out files")
    ap.add_argument("--dump-certs", default=None, help="If set, write all 73,212 certificate input lines to this path")
    args = ap.parse_args()

    intervals, cert_lines = load_ok_certs(args.cert_dir)
    uncovered = []
    bk_used = 0
    for N in range(6, 700):
        g = G_exact(N)
        top = g
        if N <= 90:
            v, ok = bk(N - 1, F)
            assert ok, f"BK failed at d={N-1}"
            if v * N < g:
                top = v * N
                bk_used += 1
        x = 200000
        for lo, hi in sorted(intervals[N]):
            if lo <= x:
                x = max(x, hi)
        if F(x, 100000) < top:
            uncovered.append((N, x, float(top)))

    total_certs = len(cert_lines)
    assert not uncovered, f"Uncovered N values: {uncovered}"
    assert total_certs == 73212, f"Expected 73,212 certificates, got {total_certs}"
    assert bk_used == 69, f"Expected 69 degrees using BK (5 <= d <= 73), got {bk_used}"

    if args.dump_certs:
        with open(args.dump_certs, "w") as out:
            for line in cert_lines:
                out.write(line + "\n")

    print(
        f"verify_coverage: PASS — all 694 values N in [6, 699] covered with 0 gaps from P=2 to "
        f"min(N*phi_d^BK, G(N)) | degrees using BK: {bk_used} (5 <= d <= 73) | certificates: {total_certs}"
    )


if __name__ == "__main__":
    main()
