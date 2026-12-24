#!/usr/bin/env bash
set -euo pipefail
DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

echo "=== [1/4] One-cell fixed-k exact rational certificates (bhk_w23b_opus_star_cert.py) ==="
python3 bhk_w23b_opus_star_cert.py -f wave23b_opus_star_tables.json

echo "=== [2/4] One-cell uniform real-k 51/20 certificate (bhk_w23b_opus_unif_cert.py) ==="
python3 bhk_w23b_opus_unif_cert.py

echo "=== [3/4] Two-sided Star-Swap k in {2,3,4,5,6,8} certificates (bhk_w27d_opus_cert.py) ==="
python3 bhk_w27d_opus_cert.py wave27d_opus_tables.json

echo "=== [4/4] Two-Draw Roman Vizing 1/2 certificate (bhk_w29b_opus_cert.py, 31 segments) ==="
python3 bhk_w29b_opus_cert.py wave29b_opus_tables.json

echo "ALL PAPER 05 EXACT CERTIFICATES PASSED."
