#!/usr/bin/env python3
"""Rigorous outward-rounded interval/ball verification of all 1,079 nearly-regular tail certificates
(Theorem 5.5: delta(H) >= 2999, Delta(H)+1 <= 1.02*(delta(H)+1), P in [2/1.02, 18]).
"""
import argparse
import os
from fractions import Fraction as Fr
from multiprocessing import cpu_count

from verify_tail import verify_tail_archive


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert-dir", default="certs_unpacked", help="Directory containing unpacked tailrho51_50_3000.pkl")
    ap.add_argument("--procs", type=int, default=max(1, min(cpu_count(), 10)))
    args = ap.parse_args()
    verify_tail_archive(
        os.path.join(args.cert_dir, "tailrho51_50_3000.pkl"),
        base_N=3000,
        rho=Fr(51, 50),
        p_lo=Fr(100, 51),
        p_hi=Fr(18),
        expected_count=1079,
        procs=args.procs,
    )


if __name__ == "__main__":
    main()
