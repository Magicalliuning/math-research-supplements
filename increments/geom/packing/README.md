# Integer words of a common sum

Liuning Peng · Lean 4 · Developed with OpenAI Codex

This is a reduction of [Wang's Open Problem 5](https://sas.uwaterloo.ca/~wang/papers/2015Wang-PS.pdf#page=14). It leaves a universal packing assertion open. For each individual input the certificate uses only a bounded list of integer vectors and multiplicities. One table works before any test function is specified.

## The finite problem

Fix $d\ge 1$ and $n\ge 2$. Let $A$ be a finite nonempty subset of $\mathbb Z^d$ such that

$$\forall a,b\in A\quad\exists c\in A\quad\|a+b-2c\|_\infty\le 1.$$

Put $L=1+\lceil\log_2(d+1)\rceil$, let $B$ be all lattice points within $\ell_\infty$ distance $L$ of $A$, and put $m=|B|+1$.

Choose $m$ words $x_j=(x_{j1},\dots,x_{jn})\in B^n$ and nonnegative integer multiplicities $c_j$. Repetitions and zero multiplicities are allowed. Require

1. All $m$ word sums $\sum_i x_{ji}$ are the **same integer vector**. Its value is free.
2. $2m|A|\le \sum_j c_j\le (2|A|+1)m$.
3. At each $b\in B$ the load $\sum_j c_j\#\{i:x_{ji}=b\}$ is at most $2mn$.

The assertion that this is possible for every $A$ is [EqualPacking](EqualPacking.lean). It is equivalent, at each fixed $d,n$ in the above range, to complete mixability of normalized volume on every convex body in dimension $d$ at count $n$. See [packing_iff and packing_to_exact](PackingCriterion.lean). In particular Wang's question is equivalent to this integer assertion for $d\ge2$ and $n=d+1$.

[TableSearch](TableSearch.lean) proves correctness of a finite Boolean test and identifies a specific convex body whenever the test fails on a valid input. The exhaustive test can be very large. There is no bound here on the size of the inputs one must consider. No failure is exhibited.

[DensePacking](DensePacking.lean) allows a further restriction. For each dimension prescribe any natural number $Q$ in advance. It suffices to consider inputs with $B$ in the nonnegative orthant and $Q|B|\le(Q+1)|A|$. Thus for $Q>0$ one can require the added layer to contain at most $|A|/Q$ sites. The size of $A$ remains unrestricted.

## Why every coupling gives a table

In ordinary product coordinates form

$$K=\operatorname{conv}(A)+[-1/2,1]^d.$$

The disjoint cells $a+[0,1)^d$ contribute $|A|$ to its volume. At an extreme cell in one coordinate there is another half-cell disjoint from this union. Thus $V=|K|\ge |A|+1/2$. The [earlier logarithmic hull estimate](../src/LogRoundedHull.lean) puts every point of $\operatorname{conv}(A)$ within $L-1$ of a site of $A$. See [PaddedHull](../layers/PaddedHull.lean).

Let $(X_1,\ldots,X_n)$ be an exact realization on $K$, of common total $s$. Give each row the shift $\delta=(\lfloor s\rfloor-s)/n$ and set $S_i=\sum_{j\le i}(X_j+\delta)$, $S_0=0$. For one independent uniform vector $U\in[0,1)^d$, take

$$Z_i=\lfloor U+S_i\rfloor-\lfloor U+S_{i-1}\rfloor.$$

The sum telescopes to $\lfloor s\rfloor$. Since $-1/2\le\delta_k\le0$, the strict rounding errors put every $Z_i$ in $B$. The proof uses integer-valuedness at the endpoints.

For any fixed input tuple, the shared phase in each row can be translated by its prefix sum without changing that row's distribution. This follows by integrating a periodic indicator over a unit interval in each coordinate. Thus, for each site, the row probability equals the probability of hitting that site by flooring $U+X_i+\delta$. After fixing $U$, the preimage is a translate of a unit cell intersected with $K$, of volume at most one. Each row therefore uses each site with probability at most $1/V$. See [ShiftDigits](ShiftDigits.lean) and [PhaseWords](PhaseWords.lean).

The expected vector of site counts lies in the convex hull of integer histograms of words with the prescribed sum. In $\mathbb R^B$, Carathéodory gives $m$ words and weights $w_j$ attaining it. Every expected count is at most $n/V$. Put

$$c_j=\lfloor(2|A|+1)m w_j\rfloor.$$

Rounding loses at most $m$ in total and can only reduce site loads. This gives all three bounds. See [WordCounts](WordCounts.lean) and [EqualPacking](EqualPacking.lean).

[PackingColumns](PackingColumns.lean) expands a table by repeating each word according to its multiplicity and taking every cyclic shift. The resulting rectangular table has one common sum across rows and exactly the same histogram in every column. It gives a single discrete joint law. Its marginal mass at any site is bounded by $1/|A|$ and its support may extend into $B$. Exact volume marginals are recovered in the limiting continuum argument.

[TableCaps](TableCaps.lean), [SimplexSites](SimplexSites.lean) and [SimplexCaps](SimplexCaps.lean) give a negative test for every $1\le n\le d$. These explicit lattice simplices illustrate the sharpness of the proposed lower cutoff. They are outside Wang's range.

## Why one table suffices for all prices

Take any nonnegative integer price $f$ on $B$. The load bound shows that some word has total price at most $n\sum_B f/|A|$. This uses only the lower bound on the total multiplicity. For an affine price every word in the table has identical total price. Applying the bound to both signs of each coordinate, shifted up by an integer bounding the coordinates, imposes all coordinate bounds on the **same** word selected for $f$.

This gives the [earlier grid criterion](../src/IntegerWords.lean) with room to spare, since $B$ lies in the old larger neighbourhood. Our [compactness and duality argument](../src/GridLimit.lean) then yields one joint law with every exact marginal and the prescribed almost sure sum. The critical-count equivalence uses the [dimension lift](../src/Reduction.lean).

## Related work and verification

For related discrete mixing questions see [Haus on matrix mixability](https://arxiv.org/abs/1407.6475). The shared uniform shift is the cumulative rounding idea familiar from systematic sampling. Here the shift is vector-valued and is used with a volume estimate and compression of histograms. Earlier work in this repository established the [integer price and cut formulations](../Grid.md) with assistance from OpenAI Codex and Google Antigravity. No priority claim is intended.

Use Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Set `LEAN_PATH` to absolute paths of the compiled Mathlib and its dependencies and run `bash replay.sh` here. The script verifies the [hashes](SHA256SUMS), rebuilds the [dependency closure](modules.txt) in an empty directory, then compares the [axiom reports](AuditPacking.lean) with [the expected output](axioms.txt). Only the three standard Lean axioms are allowed.

The 2026-12-30 clean replay covered 104 modules including the audit and 58 transitive axiom reports. Each report gave exactly `propext`, `Classical.choice` and `Quot.sound`. The step below [the earlier integer reduction](https://github.com/lefttosolve2/open-math-agents/pull/402652) uses only the direction from tables to prices for dimensions 3 to 8999. The converse and the full equivalence above are proved here independently of any acceptance of that step.
