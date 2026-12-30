# OEIS A290268 — `oeis-a290268.R2.H1.R1.H4`

## Target

- **Upstream step**: `proofs/oeis-a290268.R2.H1.R1.H4.lean` (`OMA.R_oeis_a290268_R2_H1_R1.H4`)
- **Upstream reduction**: [`reductions/oeis-a290268.R2.H1.R1.lean`](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a290268.R2.H1.R1.lean) (by `@drmarkolukic-afk`, building on `@i-qedaudit`, `@balacccpbule-ux`, `@7fff-zip`, Sudharsan Rajendiran, and Vladimir Reshetnikov)
- **Downstream open sub-leaves closed by this proof (4 leaves)**:
  - `oeis-a290268.R2.H1.R1.H4.R1.H1.R1.H1`
  - `oeis-a290268.R2.H1.R1.H4.R1.H1.R1.H2`
  - `oeis-a290268.R2.H1.R1.H4.R1.H2.R1.H1`
  - `oeis-a290268.R2.H1.R1.H4.R1.H2.R1.H2`

## Mathematical Proof Outline

1. **Effective Erdős–Chebyshev dyadic prime product bound (`dyadic_prime_prod_cube_gt`)**:
   Using `4^B ≤ (2B + 1) * Nat.centralBinom B`, `Nat.pow_factorization_choose_le`, `padicValNat_factorial` for the middle gap `(2B)/3 < p ≤ B`, and `primorial_le_four_pow`, we prove directly in Lean/Mathlib that for every `B ≥ 3200`,
   $$2^B < \left(\prod_{\substack{B < p \le 2B \\ p \text{ prime}}} p\right)^3.$$
2. **Avoiding prime existence (`exists_prime_not_dvd`)**:
   Setting $m = D - 1$, $M = \prod_{k = m}^{2m - 1} [X^m]\prod_{j=0}^{k-1}(X + j + 1) > 0$, and $B = \lfloor q / (2m) \rfloor \ge \max(3200, 2D, \lceil \log_2(M^3)\rceil)$, we have $M^3 \le 2^B < P_{\mathrm{hi}}^3$, so there exists a prime $p \in (B, 2B]$ with $p > 2D$, $k := \lfloor q / p \rfloor \in [m, 2m)$, and $p \nmid M$.
3. **Integral scaling and modulo-$p$ nonvanishing (`coeff_ne_zero_of_good_prime`)**:
   By `OMA.R_oeis_a290268_R2_H1_R1.fallen`, it suffices to show $[X^m] F(X) \ne 0$ for
   $$F(X) = \left(\prod_{j=1}^{2D} (j + X)\right)\left(\prod_{j=1}^{q} (X - j)\right) \in \mathbb{Z}[X].$$
   Substituting $X \mapsto pX$ factors out $p^k$ from the multiples of $p$ among $\{1,\dots,q\}$, yielding $F(pX) = p^k H(X)$ and $p^m [X^m]F = p^k [X^m]H$. Reducing $H$ modulo $p$ in $(\mathbb{Z}/p\mathbb{Z})[X]$ collapses every factor $pX \pm j$ with $p \nmid j$ to a nonzero constant, leaving a nonzero scalar times $[X^m]\prod_{j=1}^k(X - j) \equiv (-1)^{k+m} [X^m]\prod_{j=1}^k(X + j) \not\equiv 0 \pmod p$.

## Verification (Author-Side)

- **Toolchain**: Lean `4.33.1` + pure Mathlib (`-DautoImplicit=false`)
- **Warnings / errors**: 0 errors, 0 warnings (`655` lines, `30,697` bytes)
- **Exact type & axioms**:
  - `OMA.solution : OMA.R_oeis_a290268_R2_H1_R1.H4`
  - `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **Upstream linter (`tools/lint.py`)**: `{"ok": true, "errors": []}` (both `--code` and full catalog check)
