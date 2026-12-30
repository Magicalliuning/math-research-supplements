"""Integer heuristic for choosing interior supports. Never evidence of exact equality."""
from pathlib import Path
from collections import Counter
import sys


def bins(k):
    data = {}
    src = iter(Path(f"logs/scope{k}.log").read_text().splitlines())
    for line in src:
        if not line.startswith("summary"):
            continue
        n, mode, m, nr, us, count, w, raw, mid = map(int, line.split()[1:])
        assert n == k
        hist = {16 + i: tuple(map(int, s.split(":"))) for i, s in enumerate(next(src).split()[1:])}
        by_spoke = list(map(int, next(src).split()[1:]))
        grid = {(37 + 2 * (j // 10), 2 + 4 * (j % 10)): int(v)
                for j, v in enumerate(next(src).split()[1:]) if int(v)}
        assert sum(grid.values()) == sum(by_spoke) == w
        data[mode, m] = dict(grid=grid, hist=hist, num=nr, us=us, count=count)
    return data


def correlation(left, right):
    # Centres in units of 1/64. Take each possible value of the terminal edge.
    return sum(x * y * (155 - abs(i*j - 2048 - d*e // t))
               for (i, d), x in left["grid"].items() for (j, e), y in right["grid"].items()
               for t in (1, 2) if abs(i*j - 2048 - d*e // t) < 155)


def main():
    x, y = map(int, sys.argv[1:3])
    a, b = bins(x), bins(y)
    groups = list(map(int, sys.argv[3:])) or [0, 1, 2, 3, 5]
    results = []
    for i, l in a.items():
        if i[0] not in groups:
            continue
        for j, r in b.items():
            if j[0] not in groups:
                continue
            weight = correlation(l, r)
            results.append((weight // (l["num"] * r["num"]), i, j))
    best = sorted(results, reverse=True)
    for row in best[:8]:
        print("pair", *row)
    for name, data, pos in (("left", a, 1), ("right", b, 2)):
        for mode in groups:
            rows = []
            for i, d in sorted(data.items()):
                if i[0] != mode:
                    continue
                candidates = [z for z in best if z[pos] == i]
                if candidates:
                    rows.append((i[1], 1000*candidates[0][0]//best[0][0]))
            print(name, mode, rows)
    for i in sorted({row[1] for row in best[:24]}):
        d = a[i]
        v = d["hist"]
        print("store", i, [(cap, sum(c for h, (c, _) in v.items() if h <= cap) // d["num"],
                            sum(w for h, (_, w) in v.items() if h <= cap) // (d["num"] * 1000000))
                           for cap in range(26, 32)])
    print("heuristic only")


if __name__ == "__main__":
    main()
