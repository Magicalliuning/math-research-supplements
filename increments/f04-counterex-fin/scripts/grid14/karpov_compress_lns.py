import subprocess, random, time, sys

KISSAT = "/nas/CodexData/agy-math/counterex-fin/tools/kissat/build/kissat"
N15 = [22366, 32053, 19047, 19385, 29419, 11422, 26179, 21732, 22919, 26717, 15403, 10030, 26003, 15158, 5853]
N16 = [4026, 47849, 27740, 51339, 30181, 54301, 47894, 57403, 10156, 51814, 30773, 55119, 40434, 58963, 44094, 31435]

N = 14
V = N * N
SQUARES = [(y*N+x, y*N+x+d, (y+d)*N+x, (y+d)*N+x+d)
           for d in range(1, N) for x in range(N-d) for y in range(N-d)]

def compress(rows_src, src_n, drop_rows, drop_cols):
    keep_r = [r for r in range(src_n) if r not in drop_rows]
    keep_c = [c for c in range(src_n) if c not in drop_cols]
    bits = [0] * V
    for y, r in enumerate(keep_r):
        m = rows_src[r]
        for x, c in enumerate(keep_c):
            if (m >> c) & 1:
                bits[y*N + x] = 1
    return bits

def eval_board(bits):
    sz = sum(bits)
    vsq = [sq for sq in SQUARES if all(bits[u] == 1 for u in sq)]
    return sz, vsq

cands = []
# All 225 compressions of N15
for dr in range(15):
    for dc in range(15):
        b = compress(N15, 15, {dr}, {dc})
        sz, vsq = eval_board(b)
        if sz >= 112:
            cands.append((sz - len(vsq), sz, len(vsq), b, vsq, f"15({dr},{dc})"))
# Sample / all 14400 compressions of N16 keeping top ones
for r1 in range(16):
    for r2 in range(r1+1, 16):
        for c1 in range(16):
            for c2 in range(c1+1, 16):
                b = compress(N16, 16, {r1, r2}, {c1, c2})
                sz = sum(b)
                if sz >= 114:
                    sz, vsq = eval_board(b)
                    cands.append((sz - len(vsq), sz, len(vsq), b, vsq, f"16({r1},{r2};{c1},{c2})"))

cands.sort(key=lambda t: (-t[0], t[2], -t[1]))
print(f"Found {len(cands)} dense compressions. Top 5:")
for c in cands[:5]:
    print(f"  {c[5]}: sz={c[1]} viol={c[2]} score={c[0]}")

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

def solve_lns(base_bits, free_set, target_pts=113, timeout_s=2.0):
    free_list = sorted(free_set)
    vmap = {v: i + 1 for i, v in enumerate(free_list)}
    fixed_holes = sum(1 for v in range(V) if v not in free_set and base_bits[v] == 0)
    max_free_holes = (V - target_pts) - fixed_holes
    if max_free_holes < 0: return "UNSAT_TRIV", None
    cnf = CNF(len(free_list))
    for sq in SQUARES:
        hit = False; cl = []
        for u in sq:
            if u not in free_set:
                if base_bits[u] == 0: hit = True; break
            else: cl.append(vmap[u])
        if hit: continue
        if not cl: return "UNSAT_SQ", None
        cnf.add(cl)
    if max_free_holes < len(free_list):
        out = cnf.totalizer(list(range(1, len(free_list)+1)), max_free_holes)
        if len(out) > max_free_holes: cnf.add([-out[max_free_holes]])
    path = "/nas/CodexData/agy-math/counterex-fin/tmp/klns.cnf"
    with open(path, 'w') as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.cls)}\n")
        for c in cnf.cls: f.write(" ".join(map(str, c)) + " 0\n")
    try:
        p = subprocess.run([KISSAT, path], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", None
    if p.returncode == 10:
        sol = base_bits[:]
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

rng = random.Random(20261230)
stats = {}
t0 = time.time()
for _, sz, nv, b, vsq, tag in cands[:40]:
    if time.time() - t0 > 45: break
    vset = {u for sq in vsq for u in sq}
    for trial in range(3):
        free = set(vset)
        if trial == 0:
            # All rows/cols touching violated squares + random to 105
            rows = {u // N for u in vset}
            cols = {u % N for u in vset}
            for r in rows:
                for x in range(N): free.add(r*N + x)
            for c in cols:
                for y in range(N): free.add(y*N + c)
            while len(free) < 105: free.add(rng.randrange(V))
            if len(free) > 118:
                keep = list(free - vset)
                free = set(vset) | set(rng.sample(keep, max(0, 112 - len(vset))))
        else:
            while len(free) < 108: free.add(rng.randrange(V))
        st, sol = solve_lns(b, free, 113, timeout_s=2.0)
        stats[st] = stats.get(st, 0) + 1
        if st == "SAT":
            szs, vsqs = eval_board(sol)
            rows = [sum((sol[y*N+x] << x) for x in range(N)) for y in range(N)]
            print(f"!!! KARPOV-COMPRESS SAT-LNS FOUND 113 from {tag}: sz={szs} viol={len(vsqs)} rows={rows} !!!", flush=True)
            with open("/nas/CodexData/agy-math/counterex-fin/grid14/SOLUTION_113.txt", "w") as out:
                out.write(f"sz={szs} squares={len(vsqs)} rows={' '.join(map(str, rows))}\n")
            sys.exit(0)
print(f"Karpov-compress SAT-LNS done in {time.time()-t0:.1f}s: {stats}", flush=True)
