"""13-vertex census by spherical cuts. Standard library. No floating point."""
from tree13 import Z, N, F, cost, code, cos_box, checked_levels, paths, lcas, top3
from collections import Counter
import sys

# Angles in multiples of pi/180.  90 denotes the absence of a cutoff.
ANGLES = (0, 2, 4, 6, 8, 10, 12, 15, 18, 21, 24, 27, 30, 35, 40, 45, 50, 55, 60, 65, 70, 75, 80, 85)


def table():
    out = {}
    for t in ANGLES:
        x = F(t,180)
        out[t] = (cos_box(x)[0], [cost(k,-x) for k in range(N)],
                  [cost(k,x) for k in range(N)],
                  {s: Z if s==90 else max(0,-cos_box(F(s+t,180))[0]) for s in ANGLES+(90,)})
    return out


DATA = table()


def classify(d):
    if top3(DATA[0][1][k] for k in d) < Z:
        return 'root', None
    ps = paths(d)
    common = lcas(ps)
    # (0,k) below cut. (1,k) outside, k = depth after last common vertex.
    patterns = [None] + [[(0,d[i]) if common[c][i] == d[c]
                          else (1,d[i]-common[c][i]) for i in range(1,N)] for c in range(1,N)]
    cap = [0]+[90]*(N-1)
    while True:
        old = tuple(cap)
        for t in ANGLES:
            h, inside, outside, trunc = DATA[t]
            if not t:
                if top3(inside[d[i]] for i in range(1,N) if cap[i]==90) < Z:
                    return 'sweep', None
                continue
            # If all S_i < t, the root inequality is already impossible.
            # At the first t crossing on a path, test its entire descendant cut.
            ok = [False]*N
            limits = [trunc[v] for v in cap[1:]]
            for c in range(1,N):
                if cap[c] <= t:
                    continue
                if ok[ps[c][-2]]:
                    ok[c] = True
                    continue
                bounds = (inside, outside)
                a = b = e = 0
                for (side,k), upper in zip(patterns[c],limits):
                    v = bounds[side][k]
                    if upper < v:
                        v = upper
                    if v > a:
                        a,b,e = v,a,b
                    elif v > b:
                        b,e = v,b
                    elif v > e:
                        e = v
                    if a+b+e >= h:
                        ok[c] = True
                        break
                if not ok[c]:
                    cap[c] = t
            if not any(ok):
                return 'sweep', None
        if tuple(cap)==old:
            return 'open', tuple(cap)


def census():
    for d in checked_levels():
        status, cap = classify(d)
        yield code(d), status, '-' if cap is None else ','.join(map(str,cap))


def main():
    if len(sys.argv)!=3 or sys.argv[1] not in ('build','replay'):
        raise SystemExit('usage: sweep13.py build|replay census.tsv')
    write = sys.argv[1]=='build'
    counts, hist = Counter(), Counter()
    with open(sys.argv[2], 'w' if write else 'r', encoding='ascii', newline='') as f:
        for index, (key, status, caps) in enumerate(census(),1):
            line = f'{key}\t{status}\t{caps}\n'
            if write:
                f.write(line)
            elif f.readline()!=line:
                raise ValueError(f'row {index} mismatch')
            counts[status]+=1
            hist[max(int(x,16) for x in key),status]+=1
        if not write and f.read(1):
            raise ValueError('extra bytes')
    print('all',sum(counts.values()),dict(counts))
    for h in range(1,N):
        print('height',h,*(hist[h,s] for s in ('root','sweep','open')))


if __name__ == '__main__':
    main()
