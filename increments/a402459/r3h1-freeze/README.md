# Exact freeze families and carry-valuation locks for OEIS A402459 R3.H1

Liuning Peng (@Magicalliuning), 29 December 2026.

The target [oeis-a402459.R3.H1](https://lefttosolve.com/p/oeis-a402459.R3.H1) asserts
there are no natural numbers $n > 0$, $u, c, b, y$ with $4u < 3^n$, $u$ odd,
$3 \mid u$, $u^2 = b + 3^n c$, $2b < 3^n$, $2(2u + c) < 3^n$,
$3^k \mid u \implies 3^k \le c$, all ternary digits of $b$ and $2u + c$ in $\{0, 1\}$,
and $2y^2 + 1 = 5 \cdot 3^{2n} + 2(b + 3^n(2u + c))$.

## Results (pure Mathlib, Lean 4.33.1, zero ABC)

1. **Unified integer freeze theorem (`freeze_general`, `freeze_mod`).**
   For any integer seed $s \equiv 2 \pmod{3}$ such that all base-$3$ digits of
   $s^2$ below $n$ lie in $\{0, 1\}$, and any $k \equiv s^2 - 2s \pmod{3^n}$:
   if $3 \nmid u_0$, $2u_0 + k \in \{0, 1\}^*$, and all base-$3$ digits of $u_0^2$
   below $n$ lie in $\{0, 1\}$, then $3^n \mid (u_0 - s)$ in $\mathbb{Z}$.
   This unifies `R3.up`'s `rigidity` seed ($s = 2, k = 0$), the $k = 3$ freeze
   ($s = -1$), the $k = 99$ freeze ($s = 11$), and two infinite families below.

2. **Mod-3 carry exclusion (`c_mod3_ne_two`).** $c \bmod 3 \ne 2$.

3. **Exact exclusion of $c = 3^{v+1}$ for $n \ge 3v + 1$ (`kill_c_3_pow_v_succ`, `kill_v1_c9`).**
   If $u = 3^v u_0$ ($3 \nmid u_0$) and $c = 3^{v+1}$, then $n \le 3v$. In particular,
   $v = 1, c = 9$ is excluded for every $n \ge 1$.

4. **Infinite positive freeze family (`kill_c_family_pos`).**
   For all $m \ge 2$, $u = 3^v u_0$ ($3 \nmid u_0$) and $c = 3^v(3^{2m} + 2 \cdot 3^m)$
   force $n \le 3v + 2m$ (specializing at $m = 2$ to $k = 99, u_0 \equiv 11$).

5. **Infinite negative freeze family (`freeze_family_neg`).**
   For all $m \ge 2$, $u = 3^v u_0$ ($3 \nmid u_0$) and $c = 3^v(4 \cdot 3^{2m} + 8 \cdot 3^m + 3)$
   with $2v \le n$ force $3^{n-2v} \mid (u_0 + 2 \cdot 3^m + 1)$.

6. **High-valuation carry locks (`high_val_carry_lock`, `v3c_eq_v_plus_one_mod`).**
   - If $3^{v+j} \mid c$ ($j \ge 2$, $2v + j \le n$), then $3^j \mid (u_0 - 2)$ and $u_0 \ge 3^j + 2$.
   - If $c \equiv 3^{v+1} \pmod{3^{v+s}}$ ($s \ge 2$, $2v + s \le n$), then $3^s \mid (u_0 + 1)$.

## Scope and replay

These are partial necessary conditions on `oeis-a402459.R3.H1`; they do not settle
`R3.H1` or A402459. Run `bash replay.sh` with Lean 4.33.1 and Mathlib on `LEAN_PATH`.
