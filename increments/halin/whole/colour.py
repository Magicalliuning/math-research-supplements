#!/usr/bin/env python3
"""Read the proof tables and exhibit a checked colouring of a plane Halin graph.

Input: x for an unmarked leaf and (LR) for an ordered branch. Number the
vertices of this tree from 0 in preorder. Append the marked leaf, joined to
the root and the two extreme leaves. Output colours start at 1.
"""
import argparse
import itertools
import json
import re
from pathlib import Path
from functools import lru_cache


def require(condition, message):
    if not condition:
        raise ValueError(message)


def combine(i, j):
    if i == 0:
        return [1, 2, 5, 7][j] if j < 4 else 9
    if j == 0:
        return [1, 3, 6, 8][i] if i < 4 else 10
    return 4


def unpack(n):
    """Read rows in order root, first leaf, last leaf."""
    return tuple(((n >> (t + 10)) & 7, (n >> (t + 5)) & 31, (n >> t) & 31)
                 for t in [26, 13, 0])


def closing(rows):
    for ((a, m, l), (b, n, k)) in itertools.combinations(rows, 2):
        if a == b or l & (1 << b) or k & (1 << a):
            return False
        if m & (1 << b) and n & (1 << a):
            return False
    return True


def permutation(n):
    p = tuple(n // 5**j % 5 for j in range(5))
    require(all(n // 5**(5 + p[j]) % 5 == j for j in range(5)), 'bad inverse')
    return p


def read_instruction(n):
    n, right = divmod(n, 128)
    n, left = divmod(n, 128)
    lp, rp = divmod(n, 10**7)
    return left, right, permutation(lp), permutation(rp)


@lru_cache(maxsize=1)
def tables():
    path = Path(__file__).resolve().parent
    src = (path / 'Forms.lean').read_text().split('def states :')[1].split('def Accept')[0]
    states = [[unpack(int(x)) for x in numbers.split(',')]
              for numbers in re.findall(r'=>\s*\[([0-9,\s]+)\]', src)]
    require(len(states) == 11, 'expected eleven forms')
    steps = {}
    for i in range(11):
        src = (path / f'Row{i}.lean').read_text()
        for j, numbers in enumerate(re.findall(r'check_ok\s*\[([0-9,\s]+)\]', src)):
            codes = [read_instruction(int(x)) for x in numbers.split(',')]
            require(len(codes) == len(states[combine(i, j)]), 'bad parent list length')
            steps[i, j] = codes
    require(len(steps) == 121, 'missing rule')
    return states, steps


def parse(word):
    children, leaves, stack = [], [], []
    for token in word:
        if token.isspace():
            continue
        if token == ')':
            require(stack and len(children[stack[-1]]) == 2, 'expected two subtrees')
            stack.pop()
            continue
        require(token in '(x', 'only x and parentheses are allowed')
        v = len(children)
        if stack:
            require(len(children[stack[-1]]) < 2, 'too many children')
            children[stack[-1]].append(v)
        else:
            require(v == 0, 'extra tree')
        children.append([])
        if token == '(':
            stack.append(v)
        else:
            leaves.append(v)
    require(not stack and len(leaves) >= 2, 'expected a nontrivial ordered full binary tree')
    return children, leaves


def check(children, leaves, edges, palette):
    """Independent test using the tree plus the entire leaf cycle.

    In a proper simple edge colouring the two-colour components are paths
    or even cycles. Four or more edges in any one of them violate the rule.
    """
    old = len(children)
    cycle = [old] + leaves + [old]
    expected = {(0, old)}
    expected.update((v, w) for v, sub in enumerate(children) for w in sub)
    expected.update(tuple(sorted(e)) for e in zip(cycle, cycle[1:]))
    require(len(edges) == len(expected) == 3 * len(leaves), 'edge count mismatch')
    require({(v, w) for v, w, _ in edges} == expected, 'wrong support')
    incidence = [{} for _ in range(old + 1)]
    for v, w, a in edges:
        require(1 <= a <= palette, 'unknown colour')
        require(a not in incidence[v] and a not in incidence[w], 'improper')
        incidence[v][a] = w
        incidence[w][a] = v
    require(all(len(e) == 3 for e in incidence), 'wrong degree')
    for a, b in itertools.combinations(range(1, palette + 1), 2):
        seen = set()
        for v in range(old + 1):
            if v in seen:
                continue
            seen.add(v)
            stack, total = [v], 0
            while stack:
                y = stack.pop()
                for colour in (a, b):
                    z = incidence[y].get(colour)
                    if z is not None:
                        total += 1
                        if z not in seen:
                            seen.add(z)
                            stack.append(z)
            require(total <= 6, f'bad component on colours {a}, {b}')


def colour(word):
    children, leaves = parse(word)
    old = len(children)
    edges = []

    def add(v, w, a):
        edges.append((min(v, w), max(v, w), a + 1))

    if len(leaves) == 3:
        left, right = children[0]
        if left == leaves[0]:
            tri, other = [0, left, old], [right, *children[right]]
        else:
            tri, other = [0, right, old], [left, *reversed(children[left])]
        for i in range(3):
            for vs in (tri, other):
                add(vs[i], vs[(i + 1) % 3], i)
            add(tri[i], other[i], i + 3)
        palette = 6
    else:
        palette = 5
        states, steps = tables()
        kind = [0] * old
        first = list(range(old))
        last = list(range(old))
        for v in reversed(range(old)):
            if children[v]:
                x, y = children[v]
                kind[v] = combine(kind[x], kind[y])
                first[v], last[v] = first[x], last[y]
        root_index = next(i for i, rows in enumerate(states[kind[0]]) if closing(rows))
        for v, row in zip((0, first[0], last[0]), states[kind[0]][root_index]):
            add(v, old, row[0])
        todo = [(0, root_index, tuple(range(5)))]
        while todo:
            v, k, perm = todo.pop()
            if not children[v]:
                continue
            x, y = children[v]
            l, r = kind[x], kind[y]
            u, w, p, q = steps[l, r][k]
            pl = tuple(perm[i] for i in p)
            pr = tuple(perm[i] for i in q)
            a, b = states[l][u], states[r][w]
            require(pl[a[2][0]] == pr[b[1][0]], 'link colours do not agree')
            add(v, x, pl[a[0][0]])
            add(v, y, pr[b[0][0]])
            add(last[x], first[y], pl[a[2][0]])
            todo.extend([(x, u, pl), (y, w, pr)])
    check(children, leaves, edges, palette)
    return {'order': old + 1, 'marked_leaf': old, 'star_chromatic_index': palette,
            'edges_uv_colour': sorted(edges)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tree', help='For example ((xx)(xx))')
    print(json.dumps(colour(parser.parse_args().tree), indent=2))
