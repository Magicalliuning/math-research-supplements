"""Exact graph certificate builder and separate checks. Uses only Python integers.
Usage: python3 verify_exact_rational.py --build < hits.log > examples.json
       python3 verify_exact_rational.py examples.json [--test]
"""
import argparse
import json
import sys
from copy import deepcopy
from math import comb


def require(test, reason):
    if not test:
        raise ValueError(reason)


def shape(n, edges):
    require(type(n) is int and 2 <= n <= 18, 'order')
    require(type(edges) is list and edges, 'edge list')
    for e in edges:
        require(type(e) is list and len(e) == 2 and all(type(v) is int for v in e)
                and 0 <= e[0] < e[1] < n, 'edge')
    require(all(x < y for x, y in zip(edges, edges[1:])), 'edge order/duplicate')


def component_count(n, edges):
    # On a set S containing 0, subtract the possibilities with proper root component T.
    adj = [0] * n
    for x, y in edges:
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    cnt = [0] * (1 << n)
    internal = [0] * (1 << n)
    for s in range(1, 1 << n):
        r = s & (s - 1)
        internal[s] = internal[r] + (r & adj[(s ^ r).bit_length() - 1]).bit_count()
        if s & 1:
            q = 1 << internal[s]
            b = s - 1
            while b:
                q -= cnt[s ^ b] << internal[b]
                b = (b - 1) & (s - 1)
            cnt[s] = q
    return cnt[-1]


def edge_order(n, edges):
    # Greedy elimination is a heuristic for memory consumption only.
    left = [tuple(e) for e in edges]
    used = set()
    while left:
        vertices = set().union(*left)
        def key(v):
            near = {w for e in left if v in e for w in e}
            return (len(near - used), len(near), v)
        v = min(vertices, key=key)
        for e in [e for e in left if v in e]:
            left.remove(e)
            used.update(e)
            yield e


def size_polynomial(n, edges):
    # Edge-by-edge connectivity partitions. A block with no future endpoint
    # can never be connected to another block. Coefficients are packed base 2^(m+1).
    m = len(edges)
    todo = list(edge_order(n, edges))
    future = [0] * (m + 1)
    for i in range(m - 1, -1, -1):
        x, y = todo[i]
        future[i] = future[i+1] | (1 << x) | (1 << y)
    if future[0] != (1 << n) - 1:
        return [0] * (m + 1)
    states = {tuple(1 << v for v in range(n)): 1}
    for i, (x, y) in enumerate(todo):
        nxt = {}
        for parts, poly in states.items():
            l = next(p for p in parts if p & (1 << x))
            r = next(p for p in parts if p & (1 << y))
            joined = parts if l == r else tuple(p for p in parts if p != l and p != r) + (l | r,)
            for blocks, val in [(parts, poly), (joined, poly << (m+1))]:
                if i + 1 == m:
                    if len(blocks) != 1:
                        continue
                    key = ()
                else:
                    key = tuple(sorted(p & future[i+1] for p in blocks))
                    if key[0] == 0:
                        continue
                nxt[key] = nxt.get(key, 0) + val
        states = nxt
    p = states.get((), 0)
    return [(p >> ((m+1)*i)) & ((1 << (m+1))-1) for i in range(m+1)]


def build(n, edges):
    shape(n, edges)
    profile = size_polynomial(n, edges)
    return dict(n=n, m=len(edges), edges=edges, connected=sum(profile), by_size=profile)


def verify(t):
    require(type(t) is dict and set(t) == {'n','m','edges','connected','by_size'}, 'schema')
    n, m, e, c, p = (t[k] for k in ('n','m','edges','connected','by_size'))
    shape(n, e)
    require(type(m) is int and m == len(e), 'm')
    require(type(c) is int and c > 0 and 2*c == 1 << m, 'half')
    require(type(p) is list and len(p) == m+1 and all(type(v) is int and
            0 <= v <= comb(m, i) for i, v in enumerate(p)), 'profile')
    require(sum(p) == c and not any(p[:n-1]) and p[-1] == 1, 'profile sum/support')
    require(size_polynomial(n, e) == p, 'partition polynomial')
    require(component_count(n, e) == c, 'root recurrence')


def negative_tests(t):
    for name in ('n','m','connected','duplicate','edit','profile','bool','extra'):
        s = deepcopy(t)
        if name in ('n','m','connected'):
            s[name] += 1
        elif name == 'duplicate':
            s['edges'][1] = s['edges'][0]
        elif name == 'edit':
            e = s['edges']
            e[0] = next([i,j] for i in range(s['n']) for j in range(i+1,s['n']) if [i,j] not in e)
            e.sort()
        elif name == 'profile':
            s['by_size'][s['n']-1] -= 1
            s['by_size'][s['n']] += 1
        elif name == 'bool':
            s['by_size'][-1] = True
        elif name == 'extra':
            s['junk'] = 0
        try:
            verify(s)
        except ValueError:
            continue
        raise RuntimeError('tamper accepted: ' + name)
    print('eight alterations rejected')
    for n, edges, expect in ((4, [[0,1],[1,2],[2,3]], 1),
                             (4, [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]], 38),
                             (4, [[0,1],[2,3]], 0)):
        v = build(n, edges)
        require(component_count(n, edges) == v['connected'] == expect, 'control count')
        try:
            verify(v)
        except ValueError:
            continue
        raise RuntimeError('negative control accepted')
    for n, edges in [(2, [[0,1]]), (3, [[0,1],[0,2],[1,2]])]:
        verify(build(n, edges))
    print('controls: path, K4, disjoint edges rejected; K2, K3 accepted')


def unique_pairs(pairs):
    d = dict(pairs)
    require(len(d) == len(pairs), 'duplicate JSON key')
    return d


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--build', action='store_true')
    parser.add_argument('--test', action='store_true')
    parser.add_argument('file', nargs='?')
    a = parser.parse_args()
    if a.build:
        out = []
        for line in sys.stdin:
            if not line.startswith('hit '):
                continue
            _, nv, me, cv, _, *es = line.split()
            rec = build(int(nv), sorted([int(v) for v in e.split('-')] for e in es))
            require(rec['m'] == int(me) and rec['connected'] == int(cv), 'search mismatch')
            verify(rec)
            out.append(rec)
        require(out, 'no hits')
        print('[\n' + ',\n'.join(json.dumps(r) for r in out) + '\n]')
        return
    with open(a.file, encoding='utf-8') as f:
        data = json.load(f, object_pairs_hook=unique_pairs)
    require(type(data) is list and len(data)>0, 'empty certificate')
    for i, ex in enumerate(data):
        verify(ex)
        print('example', i+1, 'n', ex['n'], 'm', ex['m'], 'c', ex['connected'],
              'trees', ex['by_size'][ex['n']-1])
    if a.test:
        negative_tests(data[0])


if __name__ == '__main__':
    main()
