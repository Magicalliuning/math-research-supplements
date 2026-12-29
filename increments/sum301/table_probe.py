"""Finite checks only. Supply the OEIS A301743 and A303462 b-files, in that order."""
from hashlib import sha256
from pathlib import Path
from sys import argv


def load(data, digest):
    assert sha256(data).hexdigest() == digest
    rows = [tuple(map(int, line.split())) for line in data.splitlines() if line.strip()]
    assert all(i == j for j, (i, _) in enumerate(rows, 1))
    return [x for _, x in rows]


def sum_stream(data):
    a = load(data, 'bb1240ff0d54f0f38308b50e1648a86bb117afcbe7da97b1143682dd807ba74c')
    assert len(a) == 10000
    s = ''.join(map(str, a[:12]))
    sums = ''.join(str(x + y) for x, y in zip(a[:11], a[1:12]))
    assert sums == s + '9100'
    length, pending, used = len(s), '9100', set(a[:12])
    mex, pairs = 1, []
    for n in range(12, len(a)):
        while mex in used:
            mex += 1
        cuts = []
        for j in range(1, len(pending) + 1):
            if j == len(pending) or pending[j] != '0':
                candidate = int(pending[:j])
                cuts.append(candidate)
                if candidate not in used:
                    break
        assert candidate == a[n] and candidate not in used
        if n in (548, 606):
            head = pending[:6]
            choices = [int(head[:j]) for j in range(1, 6) if head[j] != '0']
            assert choices == [40, 407, 4075, 40751]
            occupancy = tuple(x in used for x in choices)
            rec = (head, length % 2, len(pending) % 2, mex)
            pairs.append((rec, occupancy, candidate))
            print("A301743", n, length, len(pending), rec, occupancy, candidate)
        used.add(candidate)
        pending = pending[len(str(candidate)):] + str(a[n - 1] + candidate)
        length += len(str(candidate))
    assert pairs == [(('407514', 1, 1, 53), (True, False, False, False), 407),
                     (('407514', 1, 1, 53), (True, True, False, False), 4075)]


def erase_stream(data):
    a = load(data, '470d8ffe5189af031f8b1322c1000c06fd8ad89e71a952ed0b8c1dc8d4b6d9a1')
    tape, used, hist, mex = '', set(), {}, 1
    assert len(a) == 1000
    best = None
    for n, x in enumerate(a):
        while mex in used:
            mex += 1
        L = len(tape)
        def fits(y):
            w = str(y)
            t = tape + w
            return (all(t[i] == t[i // 2] for i in range(L + L % 2, len(t), 2))
                    and (len(t) % 2 or t[len(t)//2] != '0'))
        assert x not in used and fits(x)
        assert all(not fits(y) for y in range(1, x) if y not in used)
        for w in range(len(str(x)), min(10, L)):
            projection = ''.join(tape[(L + j)//2] if (L + j) % 2 == 0 else '*'
                                 for j in range(w + 1))
            key = (L % 2, projection, mex)
            if key in hist:
                i, z, l = hist[key]
                if z != x:
                    assert z in used and fits(z) and z < x
                    if best is None or w > best[0]:
                        best = (w, key, i, l, z, n, L, x)
            else:
                hist[key] = (n, x, L)
        used.add(x)
        tape += str(x)
    assert best is not None
    print("A303462", best)


if __name__ == '__main__':
    sum_stream(Path(argv[1]).read_bytes())
    erase_stream(Path(argv[2]).read_bytes())
