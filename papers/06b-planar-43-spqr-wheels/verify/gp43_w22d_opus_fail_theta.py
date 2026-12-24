#!/usr/bin/env python3
"""Wave 22D (Opus): for every failing (skeleton, e*, typing, frame) of the sampled HH census, exactly:
which of U0..U3, V0, Vsym, nu are realisable, the exact phase-1 certificate for V0, and the exact
realisable theta-interval of the bulk segment M(theta) = theta*Vsym + (1-theta)*V0 (Lemma I')."""
import os
import sys
import json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp43_w22d_opus_lib as D             # noqa: E402
import gp43_w22d_opus_verify_hh as VHH     # noqa: E402
import gp43_w22d_opus_verify_hp as VH      # noqa: E402
import gp43_w22d_opus_infeas_cert as IC    # noqa: E402
import gp43_w22d_opus_t6_probe as T6       # noqa: E402  (theta_range; module runs its own T6 report first)

src = sys.argv[1]
TG = dict(VHH.TARGETS); TG['Vsym'] = D.NAMED['Vsym']; TG['nu'] = D.NAMED['nu']
out = []
for l in open(src):
    r = json.loads(l)
    for f in r['fail_list']:
        tt = tuple(f[0].split()); fr = f[1]
        tp = VHH.make(r['line'], r['estar_id'], tt)
        got = sorted(nm for nm, v in TG.items() if D.test_fast(tp, fr, list(v))[0] == 'pass')
        ph = IC.phase1(*IC.target_mats(tp, fr, list(TG[f[2]])))
        th = T6.theta_range(tp, fr)
        rec = dict(skeleton=r['skeleton'], line=r['line'], estar=r['estar'], typing=f[0], frame=fr, failed=f[2],
                   phase1=str(ph), realisable=got, theta_interval=[str(x) if x is not None else None for x in th])
        out.append(rec)
        print(rec, flush=True)
json.dump(out, open(sys.argv[2], 'w'), indent=1)
