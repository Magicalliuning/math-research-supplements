import sys, os, subprocess, time

# Known exact a(n) for n=1..13: 1,3,7,12,17,24,32,41,51,61,73,85,98
# Complementary min hitting set B(n) = n^2 - a(n):
# n=7: 49-32=17; n=8: 64-41=23; n=9: 81-51=30; n=10: 100-61=39; n=11: 121-73=48; n=12: 144-85=59; n=13: 169-98=71
KNOWN_A = {1:1, 2:3, 3:7, 4:12, 5:17, 6:24, 7:32, 8:41, 9:51, 10:61, 11:73, 12:85, 13:98}

class CNF:
    def __init__(self, nvars):
        self.nvars = nvars
        self.clauses = []
    def new_var(self):
        self.nvars += 1
        return self.nvars
    def add(self, lits):
        self.clauses.append(lits)
    def totalizer(self, lits, bound):
        # Returns list out[0..min(len, bound+1)-1] where out[k] is TRUE if sum(lits) >= k+1
        # Only tracks up to bound+1 (so out[bound] means sum >= bound+1, which we can forbid)
        m = len(lits)
        if m == 0:
            return []
        if m == 1:
            return [lits[0]]
        mid = m // 2
        L = self.totalizer(lits[:mid], bound)
        R = self.totalizer(lits[mid:], bound)
        cap = min(m, bound + 1)
        out = [self.new_var() for _ in range(cap)]
        # Enforce: if L >= a and R >= b then out >= a+b (1-indexed: a in 0..len(L), b in 0..len(R), 1 <= a+b <= cap)
        # Specifically: for a in 0..len(L), b in 0..len(R) with 1 <= a+b <= cap:
        # (-L[a-1] if a>0) v (-R[b-1] if b>0) v out[a+b-1]
        for a in range(len(L) + 1):
            for b in range(len(R) + 1):
                s = a + b
                if 1 <= s <= cap:
                    cl = []
                    if a > 0: cl.append(-L[a - 1])
                    if b > 0: cl.append(-R[b - 1])
                    cl.append(out[s - 1])
                    self.add(cl)
        # Also if we need lower bounds on sums (for parity classes), we'd need the reverse direction too!
        return out
    def totalizer_both(self, lits, bound):
        # Bidirectional totalizer: out[k] <-> (sum(lits) >= k+1), up to cap = min(len, bound+1)
        m = len(lits)
        if m == 0:
            return []
        if m == 1:
            return [lits[0]]
        mid = m // 2
        L = self.totalizer_both(lits[:mid], bound)
        R = self.totalizer_both(lits[mid:], bound)
        cap = min(m, bound + 1)
        out = [self.new_var() for _ in range(cap)]
        # Forward: L>=a & R>=b -> out>=a+b
        for a in range(len(L) + 1):
            for b in range(len(R) + 1):
                s = a + b
                if 1 <= s <= cap:
                    cl = []
                    if a > 0: cl.append(-L[a - 1])
                    if b > 0: cl.append(-R[b - 1])
                    cl.append(out[s - 1])
                    self.add(cl)
        # Backward: L<=a & R<=b -> out<=a+b  (i.e. if a<len(L) -> L[a] true OR if b<len(R) -> R[b] true OR -out[a+b])
        for a in range(len(L) + 1):
            for b in range(len(R) + 1):
                s = a + b
                if s < cap:
                    cl = [-out[s]]
                    if a < len(L): cl.append(L[a])
                    if b < len(R): cl.append(R[b])
                    self.add(cl)
        return out

    def write(self, path):
        with open(path, 'w') as f:
            f.write(f"p cnf {self.nvars} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")

def build_cnf(n, max_holes, mode="parity_sym"):
    # Var (x, y) = y*n + x + 1, value True means HOLE (deleted/not in S)
    cnf = CNF(n * n)
    def var(x, y): return y * n + x + 1

    # All axis-parallel squares must contain at least one hole
    for d in range(1, n):
        for x in range(n - d):
            for y in range(n - d):
                cnf.add([var(x, y), var(x + d, y), var(x, y + d), var(x + d, y + d)])

    if mode == "plain":
        all_vars = [var(x, y) for y in range(n) for x in range(n)]
        out = cnf.totalizer(all_vars, max_holes)
        if len(out) > max_holes:
            cnf.add([-out[max_holes]])
    elif mode == "parity_sym":
        # Group by (x%2, y%2): 4 parity subgrids!
        groups = [[], [], [], []] # 0:ee, 1:eo, 2:oe, 3:oo
        for y in range(n):
            for x in range(n):
                groups[(x % 2) * 2 + (y % 2)].append(var(x, y))
        # Build totalizer for each group (with reverse if we do symmetry breaking or subgrid bounds)
        outs = []
        for g in groups:
            # Cap each group's sum at max_holes + 1
            outs.append(cnf.totalizer_both(g, max_holes))
        # Combine (g0 + g1) and (g2 + g3) -> total <= max_holes
        def merge(L, R, bound):
            cap = min(len(L) + len(R), bound + 1)
            out = [cnf.new_var() for _ in range(cap)]
            for a in range(len(L) + 1):
                for b in range(len(R) + 1):
                    s = a + b
                    if 1 <= s <= cap:
                        cl = []
                        if a > 0: cl.append(-L[a - 1])
                        if b > 0: cl.append(-R[b - 1])
                        cl.append(out[s - 1])
                        cnf.add(cl)
            return out
        o01 = merge(outs[0], outs[1], max_holes)
        o23 = merge(outs[2], outs[3], max_holes)
        otot = merge(o01, o23, max_holes)
        if len(otot) > max_holes:
            cnf.add([-otot[max_holes]])

        # Add known subgrid lower bounds on each parity class!
        # For parity class (px, py), its dimensions are ((n - px + 1)//2) x ((n - py + 1)//2)
        # If square subgrid of size m x m, known min holes = m^2 - KNOWN_A[m]
        for idx, (px, py) in enumerate([(0,0), (0,1), (1,0), (1,1)]):
            w = (n - px + 1) // 2
            h = (n - py + 1) // 2
            if w == h and w in KNOWN_A:
                min_h = w * w - KNOWN_A[w]
                if min_h >= 1 and min_h <= len(outs[idx]):
                    cnf.add([outs[idx][min_h - 1]]) # sum >= min_h

        # D4 symmetry breaking on parity counts when n is even!
        if n % 2 == 0:
            # All 4 groups are (n/2)x(n/2). D4 allows:
            # c0 <= c1, c0 <= c2, c0 <= c3, AND c1 <= c2 (transpose swaps eo <-> oe while fixing ee, oo!)
            # cA <= cB means: for all k, if cA >= k+1 then cB >= k+1 -> (-outA[k] v outB[k])
            for A, B in [(0,1), (0,2), (0,3), (1,2)]:
                for k in range(min(len(outs[A]), len(outs[B]))):
                    cnf.add([-outs[A][k], outs[B][k]])
        else:
            # When n is odd: ee is (m+1)x(m+1), oo is m x m, eo and oe are (m+1)x m and m x (m+1)
            # Transpose swaps eo <-> oe: force c1 <= c2
            for k in range(min(len(outs[1]), len(outs[2]))):
                cnf.add([-outs[1][k], outs[2][k]])

    return cnf

if __name__ == "__main__":
    n = int(sys.argv[1])
    max_holes = int(sys.argv[2])
    mode = sys.argv[3]
    out_path = sys.argv[4]
    cnf = build_cnf(n, max_holes, mode)
    cnf.write(out_path)
    print(f"Wrote {out_path}: n={n} max_holes={max_holes} (|S|>={n*n-max_holes}) mode={mode} vars={cnf.nvars} clauses={len(cnf.clauses)}")
