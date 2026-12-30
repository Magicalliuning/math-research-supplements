import math

# Discretize [0,1] into m bins (m=20). A doubly stochastic matrix P[i][j] (sum_j P=1/m, sum_i P=1/m -> m*P is doubly stochastic)
# Let rho[t][u] be density on m x m grid (average = 1), so row_avg = 1, col_avg = 1.
# u_bar[t] = (1/m) sum_u rho[t][u] * ((u+0.5)/m)
# For symmetric Toeplitz kernel K(x, y) = u_bar(|x-y|), Sinkhorn scaling approximates log(per(K)/n!) / n!
# Actually Sinkhorn gives the Bethe/permanent upper bound:
# Wait: for a smooth positive kernel K(x,y) on [0,1]^2, what is lim (1/n) log( per(K(i/n, j/n)) / n! )?
# By Gurvits / Barvinok / matrix scaling:
# per(A) ~ (n!/n^n) * exp( -min_{x,y} ... ) NO! Wait:
# For a dense positive kernel K(x,y) with entries Theta(1), let's check what per(K) / n! actually converges to!
# Let's test directly with exact Glynn at n=4..16 for asc and min!
def perm_glynn_float(K):
    n = len(K)
    rs = [sum(row) for row in K]
    total = math.prod(rs)
    gray = 0
    sign = 1
    for step in range(1, 1 << (n - 1)):
        g = step ^ (step >> 1)
        diff = g ^ gray
        col = diff.bit_length() # 1..n-1
        if g & diff:
            for r in range(n): rs[r] -= 2 * K[r][col]
        else:
            for r in range(n): rs[r] += 2 * K[r][col]
        gray = g
        sign = -sign
        total += sign * math.prod(rs)
    return total / (2 ** (n - 1))

# Test actual c_eff = (per(T) / n!)^(1/n) / n for:
# 1) ascending: c_d = d+1
# 2) optimal small order: c_d sorted by frequency!
# Frequency of d in n x n matrix: d=0 has n, d>=1 has 2*(n-d).
# So frequency order (descending) is: d=1 (2n-2), d=2 (2n-4), ..., d=floor(n/2) (n), d=0 (n), ...
for n in [8, 10, 12, 14]:
    freqs = [(n if d == 0 else 2*(n-d), d) for d in range(n)]
    freqs.sort(reverse=True)
    c_min = [0]*n
    for rank, (_, d) in enumerate(freqs):
        c_min[d] = rank + 1
    c_asc = list(range(1, n+1))
    K_asc = [[c_asc[abs(i-j)]/n for j in range(n)] for i in range(n)]
    K_min = [[c_min[abs(i-j)]/n for j in range(n)] for i in range(n)]
    nf = math.factorial(n)
    p_asc = perm_glynn_float(K_asc) / nf
    p_min = perm_glynn_float(K_min) / nf
    # Also check Sinkhorn permanent approximation: (1/n) sum_i log(row_sum_i / n)
    print(f"n={n:2d}: asc (per/n!)^(1/n)={p_asc**(1/n):.5f} (*e={p_asc**(1/n)*math.e:.5f}) | "
          f"freq_min (per/n!)^(1/n)={p_min**(1/n):.5f} (*e={p_min**(1/n)*math.e:.5f})")

# Now test tilted Gibbs distribution on permuton rho(t, u) ~ exp(-beta * w(t) * u) (Sinkhorn-scaled to doubly stochastic!)
# where w(t) = 2*(1-t) is the frequency weight!
m = 12
def sinkhorn(A, iters=200):
    M = [row[:] for row in A]
    for _ in range(iters):
        for i in range(m):
            s = sum(M[i])
            M[i] = [x * m / s for x in M[i]]
        for j in range(m):
            s = sum(M[i][j] for i in range(m))
            for i in range(m):
                M[i][j] *= m / s
    return M

print("\n=== Variational G(rho) = -1 - 2*D_KL - Phi(u_bar) (m=12 exact Phi) ===")
nf = math.factorial(m)
for beta in [0.0, 0.2, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 10.0]:
    # Weight of diagonal t = d/m is (1 if d==0 else 2*(1-d/m))
    A = [[math.exp(-beta * (1.0 if d == 0 else 2.0*(1.0 - d/m)) * ((u+0.5)/m)) for u in range(m)] for d in range(m)]
    rho = sinkhorn(A)
    dkl = sum(rho[d][u] * math.log(max(rho[d][u], 1e-30)) for d in range(m) for u in range(m)) / (m * m)
    ubar = [sum(rho[d][u] * ((u+0.5)/m) for u in range(m)) / m for d in range(m)]
    K = [[ubar[abs(i-j)] for j in range(m)] for i in range(m)]
    phi = math.log(perm_glynn_float(K) / nf) / m
    G = -1.0 - 2.0 * dkl - phi
    print(f"beta={beta:4.1f}: D_KL={dkl:.4f} Phi={phi:.4f} -> G(rho)={G:+.4f} (e^G={math.exp(G):.4f})")
