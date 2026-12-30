"""Reproduce the two exact coefficient profiles used by Cut.lean.

Pass a trusted checkout of problems/two-copy-cloning at the revision in
README.md. This invokes the cited short-word verifier in that checkout.
The earlier large Gram expansion and positivity proofs are inputs.
"""
import json
import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path
from runpy import run_path

if not __debug__ or len(sys.argv) != 2:
    raise SystemExit("usage: python3 -IB verify.py /path/to/problems/two-copy-cloning")
root = Path(sys.argv[1]).resolve()
short = run_path(str(root / "certificate/short/check.py"))
old = short["OLD"]
labels = short["SRC"]["recover"]()
tail = short["tail"](labels)
affine = old["affine"](old["load_data"](), old["original"](), old["table"]())
rules = short["adjustments"]()
net = short["combine"](labels, affine, rules)

# The two lists give the signed portions reserved in units of 10^-12.
c0 = [
    ((17, 50, 19), 8470),
    ((49, 18, 51), 3360),
    ((17, 50, 18, 49), 1137),
    ((17, 49, 18, 50), -1720),
    ((17, 49, 17, 49), -960),
]
c1 = [
    ((), (49,), 3623),
    ((1,), (49,), -3291),
    ((4,), (53,), -515),
    ((5,), (53,), 515),
    ((), (36, 49, 36), 134),
    ((1,), (36, 49, 36), -134),
    ((4,), (49,), 332),
    ((4,), (36,), -332),
]
pieces = {(0, 0, (), w): v for w, v in c0}
pieces.update({(1, 1, u, w): v for u, w, v in c1})
assert len(pieces) == 13
target = F("0.574889663993")
prior = F("0.57488966429732551")
assert prior == short["CUT"]
reference = json.loads((root / "checks/interval-short.json").read_text())
assert reference["signed_sha256"] == short["SIGNED"]
assert reference["tail_charges"] == tail
profiles = [
    [459911723165781,459911721930097,4097379,13173078,2540384,3920491,5099827],
    [459911723162738,459911721930878,4089626,13145469,2524786,3920595,5095513],
]
eta = F(10229, 10000)
for i, endpoint in enumerate([target, prior]):
    z = 4 * endpoint
    # row_at includes the upstream second expansion at this exact level.
    row = short["row_at"](z, labels, tail, affine, rules, net)
    if i == 1:
        assert row == reference["tables"][0]
    values, den = short["evaluate"](net, z)
    unit = den * short["SCALE"]
    assert unit == row["scale"]
    print("Trial", str(z))
    for key, part in pieces.items():
        coeff = F(values[key], unit)
        keep = F(part, 10**12)
        assert coeff * keep > 0 and abs(coeff) >= abs(keep)
        assert abs(coeff - keep) == abs(coeff) - abs(keep)
        print(key, part, "of", coeff)
    whole = [ceil(F(k, unit) * 10**14) for k in row["integers"]]
    assert whole == profiles[i]
    d0, d1, r00, r01, r03, r11, r12 = [F(t, 10**14) for t in whole]
    A = d0+r00+(eta*r01+r03)/4-F(741,10**12)
    B = d1+r11+r01/(4*eta)+r12/2-F(4272,10**12)
    assert max(A, B) < 2*z
    print("Rounding up to 10^-14", whole)
    print("Margins", 2*z-A, 2*z-B)
print("Strict upper comparison", target)
