# One square-suffix test at each decoder width

Liuning Peng (@Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, implementation, checks and exposition.

This is an exact compression of one family of necessary tests in [OEIS A402459](https://oeis.org/A402459), proposed by Himesh Neupane. It also gives an explicit obstruction to solving the problem by these tests alone. See [States.lean](States.lean), especially `exact_test`, `no_three`, `regions`, `reduction`, `infinite_local` and `zero_loop`.

## The state and what it remembers

Take the digitwise increment $Y$ of a ternary word over 0 and 1. All trits of $Y$ are 1 or 2. At a width $k$, look at the squares among $Y\bmod 3^a$, $1\le a\le k$. We are screening proposed final lengths $L\ge2k+2$. The [square-suffix bound](../square-blocks/) requires $3a\le L+2$ for each of these squares, since $L=2a$ is impossible here.

* Discard every $a$ with $3a\le2k+4$. Its inequality holds automatically.
* At most one remaining $a$ gives a square. If $a<b$ were two, applying the same suffix theorem to the square of length $b$ gives $3a\le b+2$ or $b=2a$. Both contradict $b\le k$ and $3a>2k+4$.
* The executable function `flag Y k` stores that $a$ or zero if none remains. All old inequalities are equivalent to $3\,\mathrm{flag}(Y,k)\le L+2$. Thus a nonzero flag discards the whole interval $2k+2\le L\le3a-3$ for every continuation of the low $k$ trits.

The flag depends only on the low $k$ trits. Its transition uses the extended word. There is no assertion that the flag determines the next flag without the new square tests.

## Transitions and coverage

Use $k_j=8\cdot2^j-2$, so $k_{j+1}=2k_j+2$, as in [closed-suffix](../closed-suffix/). If consecutive flags are positive, say $a,b$, then $b=2a$ and the two square roots add to $3^a$. Indeed $b>k_j$ and $3a>k_{j+1}+2$. The only possibility in the square-suffix bound is reflection.

Three consecutive positive flags are impossible. Two reflections would give successive roots $u,v,w$ with $u+v=3^a$ and $v+w=3^{2a}$. Since $a\ge5$ and $u^2<3^a$, the roots $v,w$ are each between 90 percent and 100 percent of the corresponding powers. The reflection lemma forces a zero trit of $w^2$ at $3a-1$, a contradiction. Two positive flags can occur. For instance $Y=102945566284285$ gives flags $6,12,0$ at widths $6,14,30$.

Consequently, for $L\ge62$, one of the last three widths strictly before the length band of $L$ has flag zero. The final band can be reached from this zero with zero, one or two intervening positive flags. The latter must satisfy the old inequalities. The predicate `Region` keeps these cases and the entire initial range $L<62$. The theorem `reduction` preserves the quantifiers of [the long primitive problem](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2) including the bound 10, last digit 1 and the exclusion of repetitions by a prime number of copies. It says that checking the region suffices. It does not prove rejection there.

## Why the zero case needs more information

For every $k\ge6$ put
$$Y_k=3^k-86,\qquad X_k=9(3^{k-2}-19)/2.$$
The low five trits of $Y_k$ read $12211$ from high to low, and every higher trit is 2. These words are compatible under truncation. The Lean proofs give the digit restrictions, canonical size, $2Y_k+1=2X_k+3^k$ and square residues for both integers modulo $3^k$. The last assertion uses that $Y_k$ and $X_k/9$ are 1 modulo 3.

Every truncation of $Y_k$ of width $i\ge5$ is $3^i-86$. Its residue modulo 16 is one of $11,13,3,5$, so none is an integer square. Thus the zero flag can persist through infinitely many scales, even with both modular square tests. The family fails the actual shifted-square equation and is **not a counterexample**. In particular, the proof of recurrence to zero does not justify treating zero as a rejecting state.

## Sources and replay

The separation and reflection lemmas come from [square-blocks](../square-blocks/). The modular cube argument is adapted from [closed-suffix](../closed-suffix/). The separation of uniform inequalities from exceptional transitions was inspired by [jleguina's A315907 proof](https://github.com/lefttosolve2/open-math-agents/blob/b50de886f4a29458aff1e64e9a6e8232d35e28b6/proofs/oeis-a315907.lean). The mathematical tests here concern ternary squares. No tiling assertions are used.

Keep the adjacent square-blocks folder. In a Lean 4.33.1 project with Mathlib, run `lake env bash /absolute/path/to/replay.sh`. This rebuilds Blocks and States and checks 45 axiom reports for the latter.
