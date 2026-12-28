# Simultaneous score symmetries for symmetric quadratic assignment

Liuning Peng (@Magicalliuning), with OpenAI Codex assistance in mathematical research and Lean formalization. Author-side verification, 29 December 2026 (UTC+8).

[Theorem statements](Public.lean) · [type and axiom checks](Audit.lean) · [build output](verification.txt)

For a bijection p from labels to sites, Q(p) is the sum over i < j of A(i,j) B(p(i),p(j)). Both tables are real, symmetric and zero on the diagonal. The property tested is Q(h ∘ p ∘ g⁻¹) = Q(p) for **every** p, with g and h fixed. The equivalence e witnesses equal finite cardinalities. The arbitrary linear order on the labels only chooses each unordered pair once.

1. **Paired.theorem1** (N ≥ 4). The centered row effects and the zero-row-sum residuals each have to transform by a common sign on the two sides. Each test is vacuous if either component in it vanishes. The signs are independent. See [Split](Split.lean), [Outer](Outer.lean) and [Score](Score.lean).
2. **Paired.theorem2** (N ≥ 4). Suppose A is nonnegative, has a positive edge and has at least two zero rows. Their class is strictly larger than every other class under constant difference on external columns. For every nonadditive B, simultaneous preservation is equivalent to separate preservation. [Anchors](Anchors.lean) spells out the class-size hypothesis as a cardinality inequality.
3. **Paired.theorem3** (N = 5 or N ≥ 7). Set A(i,j) = f(gcd(i,j)) off the diagonal on labels 1 through N. Assume f is injective on 1 through floor(N/2), with f(1) a strict maximum or strict minimum on that interval. For every nonadditive B the exact criterion is preservation of each off-diagonal gcd by g and of B by h. Nonadditivity means there is no z with B(i,j) = z(i) + z(j) for all distinct i,j.

## Arithmetic proof

[Counting](Counting.lean) and [GcdCore](GcdCore.lean) use only one prime above N/2, from Mathlib's Bertrand theorem. Normalize the weights so f(1) = 0 and the other values are positive. Take the zero rows 1 and that prime. If they move to nonzero twins of gcd d, the inverse images of the original zero rows are also nonzero twins. For the latter pair let m be the larger label divided by their gcd. Then m ≥ 2 and every nontrivial divisor of the larger label is divisible by m. Each label k either is a multiple of m or has image divisible by d, by the rectangle identity. Thus N ≤ floor(N/m) + floor(N/d). This forces N even and d = 2. The only possible target pair is 2 and 4, distinguished by column 8. This includes N = 10 without a separate enumeration.

## Scope and sources

These results concern the score function, leaving the maxima of [OEIS A261177](https://oeis.org/A261177) outside their scope. Our [earlier all-orders square-grid theorem](../../delacorte) used a different geometric argument. [Swap](Swap.lean) adapts its exchange identities. The seven-by-seven label calculation by [JinkaiLiu](https://github.com/JinkaiLiu/delacorte-seven/blob/main/research/LabelSymmetry.lean) concerns 49 labels. Background includes [Kondor, Proposition 3.2](https://people.cs.uchicago.edu/~risi/papers/KondorSODA10.pdf) and the Bookhold criterion in [Punnen and Kabadi, Theorems 13–14](https://optimization-online.org/wp-content/uploads/2011/11/3255.pdf). No priority claim is made. This increment covers the three displayed equivalences. Sharpness examples and the geometric theorem are separate.

## Replay

Use Lean 4.33.1 with a prepared matching Mathlib environment (source archive commit 0df444a360eaa60ab8c11dca51a86af692955474). From that workspace run `lake env bash /absolute/path/to/increments/qa/replay.sh`. The module order is in [modules.txt](modules.txt). The recorded clean build used the installed compiler with an explicit dependency search path, a fresh output directory and warnings as errors. The reported transitive axioms are propext, Classical.choice and Quot.sound. No independent review is implied.

## Euclidean sites and the original square grid

[Rank](Rank.lean) proves that N distinct points in a d-dimensional real inner product space have nonadditive squared distances if N > d + 2. Two extra scalar coordinates turn an additive representation into a family with a diagonal pairing. At most one diagonal coefficient can be zero. The constant coordinate handles that case. The same lifting also gives a bound for signed sums of two squared distance tables.

[Grid](Grid.lean) instantiates Theorem 3 for those sites (Paired.euclidean), then proves GridR1.allOrders directly. It reproduces the original [R1 definitions](../../delacorte/src/R1Defs.lean) under a fresh namespace, matches the integer sum on i < j by a real cast and derives the all-orders theorem without importing its earlier proof. The site count on an n by n grid is N = n². The threshold in Theorem 3 counts individual sites.
