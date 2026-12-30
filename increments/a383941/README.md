# OEIS A383941 — `oeis-a383941.R3.H1`

## Target

- **Upstream step**: `proofs/oeis-a383941.R3.H1.lean` (`OMA.R_oeis_a383941_R3.H1`)
- **Upstream reduction**: [`reductions/oeis-a383941.R3.lean`](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a383941.R3.lean) (by `@kkvirani`, statement by `@jarrettbranch`)
- **Statement**: Every prime `p` occurs in the greedy coprime-to-last-and-running-sum sequence OEIS A383941 (`∀ p : ℕ, p.Prime → ∃ n : ℕ, a n = p`).

## Proof Outline

Suppose for contradiction that a prime $p$ never occurs in $a$.
1. Because $a$ is injective, only finitely many indices have $a(n) < p$, so there exists $N$ such that $p < a(n)$ for all $n \ge N$.
2. By minimality of $a(n+1) = \inf \{m \ge 1 : m \notin \mathrm{terms}(n) \land \gcd(m, a(n)) = 1 \land \gcd(m, S(n)) = 1\}$, every $n \ge N$ satisfies $p \mid a(n) \lor p \mid S(n)$, where $S(n) = \sum_{k=0}^n a(k)$.
3. If $p \mid S(n)$ for some $n \ge N$, then $\gcd(a(n+1), S(n)) = 1$ implies $p \nmid a(n+1)$, hence $p \nmid S(n) + a(n+1) = S(n+1)$, contradicting step (2) at $n+1$.
4. Thus $p \nmid S(n)$ for all $n \ge N$, forcing $p \mid a(N)$ and $p \mid a(N+1)$, contradicting $\gcd(a(N+1), a(N)) = 1$.

## Verification (Author-Side)

- Toolchain: Lean `4.33.1` + pure Mathlib (`-DautoImplicit=false`)
- Zero `sorry`, zero warnings, `#print axioms OMA.solution` = `[propext, Classical.choice, Quot.sound]`, upstream `tools/lint.py` green.
