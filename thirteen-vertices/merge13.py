"""Intersect the certified survivor lists. No inference of realizability."""
from collections import Counter
from tree13 import checked_levels,code,N,lcas,paths
import sys


def intersect(names):
    inputs=[open(k,encoding='ascii') for k in names]
    stats=Counter()
    try:
        for d in checked_levels():
            key=code(d)
            tags=[]
            for a in inputs:
                k,v,*_=a.readline().split()
                if k!=key:raise ValueError('tree order')
                tags.append(v)
            accepted=tuple(v=='open' for v in tags)
            stats[accepted]+=1
            if all(accepted):
                L=lcas(paths(d))
                diameter=max(d[i]+d[j]-2*L[i][j] for i in range(N) for j in range(i))
                yield key,max(d),diameter
        if any(f.read(1) for f in inputs):raise ValueError('extra rows')
        print('intersection',sorted(stats.items()))
    finally:
        for f in inputs:f.close()


def main():
    if len(sys.argv)<5 or sys.argv[1] not in ('build','replay'):
        raise SystemExit('merge13.py build|replay open.tsv census.tsv pivot.tsv [other.tsv ...]')
    new=sys.argv[1]=='build'
    heights=Counter();diam=Counter()
    with open(sys.argv[2], 'w' if new else 'r',encoding='ascii',newline='') as out:
        for key,h,w in intersect(sys.argv[3:]):
            heights[h]+=1
            diam[w]+=1
            line=f'{key}\t{h}\t{w}\n'
            if new:out.write(line)
            elif out.readline()!=line:raise ValueError('survivor mismatch')
        if not new and out.read(1):raise ValueError('extra survivors')
    print('open',sum(heights.values()))
    print('height',sorted(heights.items()))
    print('diameter',sorted(diam.items()))


if __name__=='__main__':
    main()
