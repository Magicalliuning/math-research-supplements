"""仅检查新证明中的局部状态、充分事件和势函数。不搜索半数图。"""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter

def require(value):
    if not value:
        raise ArithmeticError("核对失败")

def blocks(vertices, edges):
    sets = [{v} for v in vertices]
    for u, v in edges:
        U = next(s for s in sets if u in s)
        V = next(s for s in sets if v in s)
        if U is not V:
            sets.remove(V)
            U.update(V)
    return sets

def subsets(edges):
    for bits in product((0,1), repeat=len(edges)):
        yield [e for e,b in zip(edges,bits) if b]

# 一个副本的 a 是 A，b,c 是 B；s,t 是两个核心点。
local=[('a','b'),('b','c'),('c','s'),('a','t')]
counts=Counter()
for sel in subsets(local):
    parts=blocks('abcst',sel)
    ok=all(part & set('ast') for part in parts)
    require(ok == (len(set(local[:3]) - set(sel)) <= 1))
    if ok:
        counts[(any({'a','s'}<=p for p in parts), ('a','t') in sel)]+=1
require(counts=={(True,True):1,(True,False):1,(False,True):3,(False,False):3})
print("单副本边界状态",dict(counts),"p =",F(sum(counts.values()),16))

# 不对整图枚举。只按 A 点间的随机分量划分和局部边界状态求和。
def connected_counts(n):
    from math import comb
    result=[0,1]
    for k in range(2,n+1):
        result.append(2**comb(k,2)-sum(comb(k-1,j-1)*result[j]*2**comb(k-j,2)
                                           for j in range(1,k)))
    return result

# s,t 在商图中合并；s-z 和 t-z 留下两条平行边。
for L in (3,4,5):
    vertices=list(range(L))+['s','t','z']
    a_edges=list(combinations(range(L),2))
    states=Counter()
    for E in subsets(a_edges):
        groups=blocks(range(L),E)
        states[tuple(sorted(map(len,groups)))]+=1
    require(states[(L,)]==connected_counts(L)[L])
    good=real=upper=loss=0
    for sizes,weight in states.items():
        # 每个 A 分量只需知道其是否至少一次连到 s，是否至少一次连到 t。
        def options(k):
            for S,T in product((False,True),repeat=2):
                ways=((4**k-3**k) if S else 3**k)*((2**k-1) if T else 1)
                yield S,T,ways
        for choices in product(*(options(k) for k in sizes)):
            edges=[]; w=weight
            for i,(S,T,ways) in enumerate(choices):
                if S: edges.append((i,'s'))
                if T: edges.append((i,'t'))
                w*=ways
            for core in subsets([('s','z'),('t','z')]):
                connected=len(blocks(list(range(len(sizes)))+['s','t','z'],edges+core))==1
                sufficient=(len(sizes)==1 and len(edges)==2 and bool(core))
                require(not connected or core)
                require(not sufficient or connected)
                good+=w*sufficient
                real+=w*connected
                upper+=w*bool(core)
                loss+=w*(bool(core) and not connected)
    total=2**(len(a_edges)+4*L+2)
    require(F(upper,total)==F(3,4)*F(1,2)**L)
    require(0<good<=real<upper and upper-real==loss)
    print("L =",L,"R =",F(real,total),"P =",F(upper,total),"严格损失 =",F(loss,total))

# 将第六节不等式两边立方，ρ³=22，完全有理核对。
trials=0
for b in range(1,13):
    for r in range(b+1):
        for e in range(65):
            if r==b and e: continue
            tight=(r==b or (b==1 and e>0))
            need=max(F(2),F(3 if tight else 5,2)+2*e)
            bound3=8**r*22**(b-r)*F(22,8)**e
            require(need**3<=bound3)
            trials+=1
require(F(15,11)**3 < F(22,8))
print("势函数逐类有理比较",trials,"项；e≥2 后的比值上界通过。")
