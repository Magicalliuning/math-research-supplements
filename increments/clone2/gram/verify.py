"""Recompute the coefficient profiles for the additional Gram squares.

Supply a trusted checkout of problems/two-copy-cloning at the pinned revision.
This invokes upstream Python verifier modules. No solver is used here.
"""
import gzip
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
from runpy import run_path


HASH = 'b6f80e325c68a5fd93bf6ae37771813f3d15395037be4d3f8a390fc8251be03c'
LOWER = Q('0.57488965756')
UPPER = Q('0.57488966429732551')
DIM = [(256,165),(244,153),(198,107),(44,26),(26,11)]
PROFILES = [
    [459911725994675,459911725976278,19538,104163,21598,30983,33015],
    [459911725927320,459911725993570,199346,864867,401162,79543,203546],
]
D = 10**12

def translate(doc):
    equations = []
    for (kind, key, index), y in doc['extra']:
        assert type(y) is int and type(index) is int
        if kind == 'rot':
            equations.append((('diff', key, index), 4*y))
        elif kind == 'skew':
            x, _, a, b = key
            equations.append((('skew', x, a, b), y))
        else:
            assert kind == 'trial' and index in (-1, 1)
            equations.append((('trial', key, index), 64*y))
    return equations

def exact_equations(short, rules, z):
    """Check raw left/right insertions against the reversed-word convention."""
    out = short['REPLAY']['weights'](rules, z)
    other = Counter()
    short['INC']['vlin'](other, {'linear':[0]*5, 'eq':rules}, z*D)
    assert all(other[k] == 10**22*out[k] for k in set(other)|set(out))
    return {k:Q(t,64*D*10**9) for k,t in out.items() if t}

def gram(doc, core):
    out = Counter()
    for block,(n,m) in zip(doc['factors'], DIM, strict=True):
        rows, factor = block
        assert len(rows) == len(factor) == n and all(len(col) == m for col in factor)
        for (j,a,b),f,g in rows:
            assert 0 <= f <= 3 and 0 <= g <= 3 and len(a)+len(b) <= 2
        core['squares'](out, block)
        print('Expanded', n, m, flush=True)
    return {k:Q(t,4*10**31) for k,t in out.items() if t}

def row(short, net, tail, rules, squares, z):
    raw, denominator = short['evaluate'](net, z)
    old = {k:Q(v,denominator*short['SCALE']) for k,v in raw.items()}
    extra = exact_equations(short, rules, z)
    total = Counter({k: old.get(k,0) + extra.get(k,0) + squares.get(k,0)
                     for k in set(old)|set(extra)|set(squares)})
    assert all(len(a)+len(b) <= 4 for (_,_,a,b),t in total.items() if t)
    diag, fees, _ = short['INC']['totals'](total)
    return diag + [r + Q(t,10**60) for r,t in zip(fees,tail,strict=True)]

def d_positive(values):
    return min(values) > 0

def test(short, net, tail, doc, zs):
    assert doc['tangent'] == 10800
    eta = Q(27,25)
    rules = translate(doc)
    print('Equations', Counter(k[0] for k,y in rules))
    squares = gram(doc, short['INC']['C'])
    direct = run_path(str(Path(__file__).with_name("direct.py")))
    assert direct["collect"](doc,short['INC']['C']) == squares
    print('Orbit sums agree. Fraction digest', short['INC']['digest'](squares))
    for i,z in enumerate(zs):
        values = row(short, net, tail, rules, squares, z)
        profile = [ceil(10**14*t) for t in values]
        print('Trial', z, 'profile', profile)
        assert profile == PROFILES[i] and d_positive(values)
        d0,d1,r00,r01,r03,r11,r12 = [Q(t,10**14) for t in profile]
        A = d0+r00+(eta*r01+r03)/4
        B = d1+r11+r01/(4*eta)+r12/2
        print('Margins', 2*z-A, 2*z-B, flush=True)
        assert max(A,B) < 2*z

def main():
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("usage: python3 -IB verify.py /path/to/problems/two-copy-cloning")
    root = Path(sys.argv[1]).resolve()
    raw = Path(__file__).with_name('factor.json.gz').read_bytes()
    assert hashlib.sha256(raw).hexdigest() == HASH
    doc = json.loads(gzip.decompress(raw))
    short = run_path(str(root/'certificate/short/check.py'))
    old = short['OLD']
    labels = short['SRC']['recover']()
    tail = short['tail'](labels)
    affine = old['affine'](old['load_data'](),old['original'](),old['table']())
    rules = short['adjustments']()
    net = short['combine'](labels,affine,rules)
    ref = json.loads((root/'checks/interval-short.json').read_text())
    assert UPPER == short['CUT'] and ref['signed_sha256'] == short['SIGNED']
    assert tail == ref['tail_charges']
    for i,z in enumerate((4*LOWER,4*UPPER)):
        oldrow = short['row_at'](z, labels, tail, affine, rules, net)
        if i == 1:
            assert oldrow == ref['tables'][0]
    test(short,net,tail,doc,[4*LOWER,4*UPPER])
    print('Strict upper comparison',LOWER)

if __name__ == '__main__':
    main()
