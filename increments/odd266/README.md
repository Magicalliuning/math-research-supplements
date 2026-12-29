# Odd parts, recurrence and forbidden transitions in OEIS A266191

Liuning Peng (@Magicalliuning) · 29 December 2026 · OpenAI Codex (GPT-6) contributed to the mathematics, Lean proofs and exposition.

## A conditional midpoint criterion

[OEIS A266191](https://oeis.org/A266191) asks for a permutation of the positive integers. Both estimates below remain open. The Lean theorem proves their implication for [R2.H3](https://github.com/lefttosolve2/open-math-agents/pull/344571). Its single-multiplier version needs no previous visit.

For an odd multiplier $u$, take the index window of [PR 392646 by @MonMothma1ABY](https://github.com/lefttosolve2/open-math-agents/pull/392646). Use $0\le i<16^d$ and let $P_i$ be the odd part of $a(i+2)a(i+3)$. Retain $P_i<256^d$ and $P_i\equiv u\pmod4$. Put $k=\lfloor d/2\rfloor$, $D=d-k$, $L=1+\lfloor\log_{256}u\rfloor$. Let $f_j$ count retained indices for which $uP_i$ modulo $4\cdot256^{k+j}$ has no adjacent set bits.

1. Require $f_0/10^D$ to be unbounded as $d$ varies. This tests one modulus between $16^d/4$ and $4\cdot16^d$.
2. For some $C=C(u)$ and every $d$, require
   $$2\sum_{j=0}^{D+L-1}10^j\max(f_j-10 f_{j+1},0)\le f_0+C10^D.$$

The second test charges only losses beyond tenfold attrition. It allows a poor individual byte. Later gains never erase past charges. If the final count is at most $B$, telescoping bounds $f_0/10^D$ by $2B10^L+C$. At the final depth there is no truncation, so a count above $B$ supplies an index at least $B$. This proves arbitrarily late compatibility. The greedy fairness lemma in R2 then forces every $2^e u$, including $u$ itself. For the R2.H3 application only, both estimates are restricted to odd values already seen.

[Midpoint.lean](Midpoint.lean) imports R2. R2 credits @JensFred ([#138224](https://github.com/lefttosolve2/open-math-agents/pull/138224)) and @AtTheGallows ([#240814](https://github.com/lefttosolve2/open-math-agents/pull/240814)). The new proof uses the product windows of #392646 and replaces its comparisons among 256 multipliers by a single weighted sum for the given multiplier.

## What the earlier hypotheses imply

[Compare.lean](Compare.lean) proves that the two hypotheses of #392646 imply both hypotheses of [#400074](https://github.com/lefttosolve2/open-math-agents/pull/400074). The implication holds at every odd multiplier, including those yet to appear. The supply proof works with any starting depth $k(d)\le d$. The loss estimate works for every suffix. A sufficient uniform constant in the second test is $8C_{\rm old}10^L$. No converse for this sequence is asserted.

Indeed, the earlier 34-lift lower bound and 340-fold comparison give $g_j\le 10g_{j+1}+C_{\rm old}8^{d-j}$ before full truncation, where $g$ counts from depth zero. After full truncation the count stays fixed. For any interval of $m$ steps reaching depth at least $d$, total weighted losses from the start of that interval are bounded by $4C_{\rm old}(10^m-8^m)$. This follows by an exact geometric sum. For the supply proof the first $k$ charges are bounded by the full first $d$ charges. This preserves unbounded normalized mass at depth $k$.

## An exact test after excluding copies

Write $R(i,u)$ for $a(i)=2^e u$ for some $e\ge0$. At the choice of $a(m+4)$ the two preceding terms have indices $m+2,m+3$. Call $m$ a cross-ray test for an odd $u$ when

* $u a(m+2)a(m+3)$ has no adjacent set bits, and
* $R(m+1,u)$ fails.

**The original permutation conjecture holds if and only if every odd positive integer has arbitrarily late cross-ray tests.** [Switch.lean](Switch.lean) proves this statement with the literal quantifiers of the upstream conjecture. [Bridges.lean](Bridges.lean) also proves the equivalence with R2.H3 if we restrict the test to previously seen odd values. These are equivalences. We have no proof that all the required tests occur.

The necessity uses a stronger unconditional statement. If two distinct odd parts recur infinitely often, each must enter infinitely often from a different odd part three positions earlier. In fact, suppose $u$ recurs but has only finitely many such entries. From a fixed cutoff $B$ onward every visit must copy a visit three steps earlier. Greedy order along a ray forces at least a doubling at every copy, hence $2^i\le a(i)^3 2^B$ at every such visit. The backwards chains from arbitrarily late visits meet every late interval of length three.

[Growth.lean](Growth.lean) gives the opposing estimate. Whenever the odd parts at positions $n,n+1$ are both at most $(n+4)^3$, the R2 subset-sum bound propagates to all of the following three positions. If $m=\lfloor\log_4(n+4)\rfloor$ and $n$ is sufficiently large, then for $n+2\le i\le n+4$,
$$a(i)\le 4^{4000^7(6m)^8},\qquad a(i)^3 2^B < 2^i.$$
This contradicts the compulsory visit to $u$ in that interval. Consequently all late adjacent pairs must have a core exceeding $(n+4)^3$. A late visit to any second fixed odd part would be adjacent to $u$ and would violate this condition.

A genuine entry into $u$ gives a cross-ray test by stripping the incoming power of two. Conversely, arbitrarily late such tests force the whole ray by R2 fairness. This proof uses no equidistribution, density or byte-extension hypothesis. The backward argument is essential because an ordinary matching pair can come from the outgoing term itself.

## An infinite family of impossible transitions

For $k\ge0$ put
$$u=(112\cdot4^k-1)/3,\qquad v=56\cdot4^k+1.$$
The first three pairs are $(37,57),(149,225),(597,897)$. Both entries are 1 modulo 4, and $3/2<v/u<8/3$. **There are no positive fibbinary integers $X,Y$ with $vX=uY$.** In particular $um,vm$ cannot both be fibbinary for any positive integer $m$.

For A266191 this excludes a move between rays $du,dv$ in either direction, for every positive odd $d$ and every outgoing index $i\ge2$. Both the departing term $a(i)$ and the incoming term $a(i+3)$ pass the product test with $a(i+1)a(i+2)$. Factoring out the powers of two would give a common multiplier. The same exclusion applies to any alternative candidate tested on this pair. Individual forbidden moves leave open the possibility of reaching both rays by different routes.

[Related work](https://hdl.handle.net/10012/18952) includes J. V. F. Meleshko's *Automata and Ratio Sets* (Waterloo, 2022), especially Observation 39 and Conjecture 41, and [OEIS A396006](https://oeis.org/A396006). Those integer membership questions differ from the nonintegral ratios above. The bounds on $v/u$ put it strictly inside the admissible leading-bit interval around 2.

[Proof of the exclusion](Ratios.lean). Set $t=4^{k+2}$, $U=14t-2=6u$, $V=21t+6=6v$. For prefixes $x,y$ read at the same depth with leading zeros permitted, keep $s=Vx-Uy$. Appending bits $p,q$ sends $s$ to $2s+Vp-Uq$. Let $b_x,b_y$ be the low bits of the current prefixes. A prefix of an exact solution must satisfy
$$-(2-b_x)V<3s<(2-b_y)U.$$
This holds at the end and propagates backwards using nonadjacency. From the first nonzero bit on, the only possible states lie in three families.

| Discrepancy | Required low bit |
| --- | --- |
| $6r-14t-4$ | $b_x=0$ |
| $12r-7t-2$ | $b_x=1$ |
| $-4t-2$ | $b_y=1$ |

Here $r$ ranges over powers of 4 from 1 through $t$. The first row leads to the second with unchanged $r$. For $r<t$, the second returns to the first with $4r$. At $r=t$ it goes to the third, which returns to the first at $r=t$. None has discrepancy zero. [Forbidden.lean](Forbidden.lean) specializes this invariant to the indexed family and proves the consequences for the greedy sequence.

## How many actual odd terms must a small-product window produce?

Put $N=16^d$. Let $M_d$ count all $i<N$ with $P_i<256^d$, regardless of residue. Let $A_{d,r}$ count **distinct actual odd values** congruent to $r$ modulo 4 among the first $N+5$ terms. For $r=1$ and $r=3$, [Count.lean](Count.lean) proves the unconditional inequality
$$M_d\le 3(2H_d+1)A_{d,r},\qquad H_d=4000^7(4d+3)^8.$$

From each small product, the next three terms are at most $4^{H_d}$ by the three-step bound in Growth. Choose one of those three slots whose odd part is in class $r$ using the residue law of R2. Its exponent of 2 is at most $2H_d$. Downward closure puts its odd part itself in the prefix. The offset in the triple, exponent and odd part determine the initial index by injectivity. This gives the finite bound even for $d=0$.

[Supply.lean](Supply.lean) deduces that if $M_d\ge 10^d$ for arbitrarily large $d$, then for **every** $K$ there are arbitrarily large common $d$ with both $A_{d,1}>K9^d$ and $A_{d,3}>K9^d$. Even a single residue in the supply hypothesis of #392646 implies this premise. Its separate byte-extension hypothesis is unnecessary here. The premise remains open and the conclusion alone gives no specified odd target.

## A sufficient condition on individual terms for the old supply hypothesis

[Tails.lean](Tails.lean) targets [R1.H1.R1.H1](https://lefttosolve.com/p/oeis-a266191.R1.H1.R1.H1), the small-product estimate in #392646. It is independent of our midpoint reduction and assumes two open estimates.

* For arbitrarily large $d$, at most $5^d$ distinct odd numbers among the first $11^d+3$ terms are at least $16^d$.
* For every sufficiently large $d$, at most $10^d$ positions from 2 through $11^d+3$ have two-adic valuation at least $2^d$ in their value.

These conditions do not refer to adjacent pairs. The first counts new large odd values and the second counts extremely high powers of two. At a common scale, every term with odd part at least $16^d$ and valuation below $2^d$ is encoded injectively by its odd part and valuation. Its odd part appears as an actual term by greedy halving. This costs at most $5^d 2^d=10^d$ positions. The second estimate adds at most another $10^d$. Each deleted position spoils at most two adjacent pairs. In either residue class at least $\lfloor11^d/3\rfloor-4\cdot10^d$ pairs remain below the required product threshold $256^d$. Dividing by $10^d$ gives an unbounded lower bound.

## Verification

Use Lean 4.33.1 with Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on an absolute LEAN_PATH. Run `python3 replay.py`. The script fetches four hash-pinned upstream sources, keeps the original definitions, removes the conjecture declaration and substitutes its literal type into R1 and R2. It builds in a fresh temporary directory. [Audit.lean](Audit.lean), [CheckComparison.lean](CheckComparison.lean), [CheckSwitch.lean](CheckSwitch.lean), [CheckRatio.lean](CheckRatio.lean), [CheckCount.lean](CheckCount.lean) and [CheckTails.lean](CheckTails.lean) print the axiom dependencies. The expected set is propext, Classical.choice and Quot.sound.
