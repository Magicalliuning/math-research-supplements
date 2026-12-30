import subprocess, random, time, sys

KISSAT = "/nas/CodexData/agy-math/counterex-fin/tools/kissat/build/kissat"
N = 14
V = N * N
SQUARES = [(y*N+x, y*N+x+d, (y+d)*N+x, (y+d)*N+x+d)
           for d in range(1, N) for x in range(N-d) for y in range(N-d)]

A_r = [13941, 990, 14995, 5561, 13453, 11851, 14398, 5699, 3537, 14699, 11069, 6886, 14002, 9694]
B_r = [15787, 6010, 13009, 10934, 13541, 6223, 4033, 10617, 15383, 10013, 8755, 15244, 3770, 13806]
K_r = [5566, 11627, 7117, 13895, 7409, 12627, 10814, 7957, 12967, 9162, 14483, 9426, 9661, 8042]

def r2b(rows): return [(rows[y] >> x) & 1 for y in range(N) for x in range(N)]
def d4_sym(b, sym):
    o = [0]*V
    for y in range(N):
        for x in range(N):
            tx, ty = x, y
            if sym & 1: tx = N-1-tx
            if sym & 2: ty = N-1-ty
            if sym & 4: tx, ty = ty, tx
            o[ty*N+tx] = b[y*N+x]
    return o

seeds = [r2b(A_r), r2b(B_r), r2b(K_r)]

class CNF:
    def __init__(self, nv): self.nv = nv; self.cls = []
    def new_var(self): self.nv += 1; return self.nv
    def add(self, c): self.cls.append(c)
    def totalizer(self, lits, bound):
        m = len(lits)
        if m == 0: return []
        if m == 1: return [lits[0]]
        mid = m // 2
        L = self.totalizer(lits[:mid], bound)
        R = self.totalizer(lits[mid:], bound)
        cap = min(m, bound + 1)
        out = [self.new_var() for _ in range(cap)]
        for a in range(len(L) + 1):
            for b in range(len(R) + 1):
                s = a + b
                if 1 <= s <= cap:
                    cl = []
                    if a > 0: cl.append(-L[a-1])
                    if b > 0: cl.append(-R[b-1])
                    cl.append(out[s-1])
                    self.add(cl)
        return out

def solve_partial(fixed_map, target_pts=113, timeout_s=2.0):
    # fixed_map: dict v -> 0/1; all other cells are FREE!
    free_list = [v for v in range(V) if v not in fixed_map]
    vmap = {v: i + 1 for i, v in enumerate(free_list)}
    fixed_holes = sum(1 for val in fixed_map.values() if val == 0)
    max_free_holes = (V - target_pts) - fixed_holes
    if max_free_holes < 0: return "UNSAT_TRIV", None
    cnf = CNF(len(free_list))
    for sq in SQUARES:
        hit = False; cl = []
        for u in sq:
            if u in fixed_map:
                if fixed_map[u] == 0: hit = True; break
            else: cl.append(vmap[u])
        if hit: continue
        if not cl: return "UNSAT_SQ", None
        cnf.add(cl)
    if max_free_holes < len(free_list):
        out = cnf.totalizer(list(range(1, len(free_list)+1)), max_free_holes)
        if len(out) > max_free_holes: cnf.add([-out[max_free_holes]])
    path = "/nas/CodexData/agy-math/counterex-fin/tmp/xover.cnf"
    with open(path, 'w') as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cls)}\n")
        for c in cnf.cls: f.write(" ".join(map(str, c)) + " 0\n")
    try:
        p = subprocess.run([KISSAT, path], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", None
    if p.returncode == 10:
        sol = [0]*V
        for v, val in fixed_map.items(): sol[v] = val
        for line in p.stdout.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    lit = int(tok)
                    if lit == 0: continue
                    var = abs(lit)
                    if 1 <= var <= len(free_list):
                        sol[free_list[var - 1]] = 0 if lit > 0 else 1
        return "SAT", sol
    return "UNSAT", None

rng = random.Random(20261230999)
stats = {}
t0 = time.time()
trials = 0
while time.time() - t0 < 50.0:
    i, j = rng.randrange(3), rng.randrange(3)
    s1 = d4_sym(seeds[i], rng.randrange(8))
    s2 = d4_sym(seeds[j], rng.randrange(8))
    mode = trials % 4
    fixed = {}
    if mode == 0:
        # Left 4 cols of s1 + Right 4 cols of s2 (112 cells fixed, middle 6 cols = 84 cells FREE!)
        # Actually drop 20 random cells from the fixed wings so ~104 cells are FREE!
        for y in range(N):
            for x in range(N):
                if x < 4: fixed[y*N+x] = s1[y*N+x]
                elif x >= 10: fixed[y*N+x] = s2[y*N+x]
        for k in rng.sample(list(fixed.keys()), 20): del fixed[k]
    elif mode == 1:
        # Agreement subset of s1 and s2, randomly subsample 85-95 agreement cells!
        agree = [v for v in range(V) if s1[v] == s2[v]]
        keep_k = min(len(agree), rng.randint(80, 92))
        for v in rng.sample(agree, keep_k): fixed[v] = s1[v]
    elif mode == 2:
        # One parity class from s1 (49 cells) + one parity class from s2 (49 cells) -> other 98 cells FREE!
        p1, p2 = rng.sample([(0,0),(0,1),(1,0),(1,1)], 2)
        for y in range(N):
            for x in range(N):
                if (x%2, y%2) == p1: fixed[y*N+x] = s1[y*N+x]
                elif (x%2, y%2) == p2: fixed[y*N+x] = s2[y*N+x]
    else:
        # 5x5 top-left from s1 + 5x5 bottom-right from s2 + 35 random from s1 -> 111 cells FREE!
        for y in range(5):
            for x in range(5): fixed[y*N+x] = s1[y*N+x]
        for y in range(9, 14):
            for x in range(9, 14): fixed[y*N+x] = s2[y*N+x]
        rem = [v for v in range(V) if v not in fixed]
        for v in rng.sample(rem, 35): fixed[v] = s1[v]

    trials += 1
    st, sol = solve_partial(fixed, 113, timeout_s=2.0)
    stats[st] = stats.get(st, 0) + 1
    if st == "SAT":
        sz = sum(sol)
        vsq = sum(1 for sq in SQUARES if all(sol[u] == 1 for u in sq))
        rows = [sum((sol[y*N+x] << x) for x in range(N)) for y in range(N)]
        print(f"!!! CROSSOVER-SAT FOUND 113: sz={sz} viol={vsq} rows={rows} !!!", flush=True)
        with open("/nas/CodexData/agy-math/counterex-fin/grid14/SOLUTION_113.txt", "w") as out:
            out.write(f"sz={sz} squares={vsq} rows={' '.join(map(str, rows))}\n")
        sys.exit(0)
print(f"Crossover-SAT finished {trials} trials in {time.time()-t0:.1f}s: {stats}", flush=True)
