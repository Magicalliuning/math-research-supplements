"""Independent checks of the actual colourings extracted from the Lean certificate."""
from functools import lru_cache
from itertools import combinations, product
import random

from colour import check, colour, combine, parse, require, tables


def materialize(word, k):
    """Build an open fan. Retain three differently named dummy vertices."""
    states, steps = tables()
    children, leaves = parse(word)
    n = len(children)
    kind = [0] * n
    for i in reversed(range(n)):
        if children[i]:
            x, y = children[i]
            kind[i] = combine(kind[x], kind[y])
    ports = (0, leaves[0], leaves[-1])
    edges = []

    def walk(i, index, palette):
        rows = states[kind[i]][index]
        cols = [palette[m] for m, _, _ in rows]
        if children[i]:
            x, y = children[i]
            l, r, a, b = steps[kind[x], kind[y]][index]
            j, u, A = walk(x, l, [palette[z] for z in a])
            v, w, B = walk(y, r, [palette[z] for z in b])
            require(A[2] == B[1] and A[1] == cols[1] and B[2] == cols[2], 'splice')
            edges.extend([(i, x, A[0]), (i, y, B[0]), (u, v, A[2])])
            return j, w, cols
        return i, i, cols

    first, last, marks = walk(0, k, list(range(5)))
    require((first, last) == ports[1:], 'extremes')
    edges.extend((v, n + j, marks[j]) for j, v in enumerate(ports))
    expected = {(i, y) for i, sub in enumerate(children) for y in sub}
    expected.update(zip(leaves, leaves[1:]))
    expected.update((v, n + j) for j, v in enumerate(ports))
    require(len(expected) == len(edges) and expected == {(v, w) for v, w, _ in edges}, 'fan')
    nb = [{} for _ in range(n + 3)]
    for x, y, a in edges:
        require(a not in nb[x] and a not in nb[y], 'properness')
        nb[x][a] = y
        nb[y][a] = x
    for i, neighbours in enumerate(nb):
        require(len(neighbours) == (3 if i < n else 1), 'fan degree')
        for a, b in combinations(neighbours, 2):
            require(b not in nb[neighbours[a]] or a not in nb[neighbours[b]], 'turn')
    for v, (mark, seen, long) in zip(ports, states[kind[0]][k]):
        for d, y in nb[v].items():
            if mark != d:
                require(seen >> d & 1, 'missed first step')
                require(mark not in nb[y] or long >> d & 1, 'missed second step')


@lru_cache(maxsize=None)
def trees(n):
    if n == 1:
        return ('x',)
    return tuple('(' + a + b + ')' for k in range(1, n)
                 for a, b in product(trees(k), trees(n-k)))


def main():
    reps = ['x', '(xx)', '(x(xx))', '((xx)x)', '((xx)(xx))',
            '(x(x(xx)))', '((x(xx))x)', '(x((xx)x))', '(((xx)x)x)',
            '(x((xx)(xx)))', '(((xx)(xx))x)']
    states, steps = tables()
    print('Profiles:', sum(map(len, states)))
    checked = 0
    for (i, j), row in steps.items():
        sample = '(' + reps[i] + reps[j] + ')'
        for k in range(len(row)):
            materialize(sample, k)
            checked += 1
    print('Open fan tests:', checked)
    total = 0
    for n in range(2, 11):
        for tree in trees(n):
            result = colour(tree)
            require(result['order'] == 2*n, 'order')
            require(result['star_chromatic_index'] == (6 if n == 3 else 5), 'palette')
            total += 1
    print('Ordered trees up to ten unmarked leaves:', total)
    rng = random.Random(1642)
    for _ in range(200):
        t = ['x'] * rng.randint(15, 300)
        while len(t) > 1:
            i = rng.randrange(len(t) - 1)
            t[i:i+2] = ['(' + t[i] + t[i+1] + ')']
        colour(t[0])
    colour('(x' * 2047 + 'x' + ')' * 2047)
    colour('(' * 2047 + 'x' + 'x)' * 2047)
    print('Larger examples: 200 random and two combs of order 4096')
    for word in ['', 'x', '(x)', '(xxx)', '(xxxxx)', '((xx)', 'x(xx)', '(xx)z']:
        try:
            colour(word)
        except ValueError:
            continue
        raise ValueError('accepted malformed input')
    print('Malformed input rejected. OK')


if __name__ == '__main__':
    main()
