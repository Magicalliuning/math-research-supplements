# A midpoint criterion for OEIS A266191

Liuning Peng (@Magicalliuning) · 29 December 2026 · OpenAI Codex (GPT-6) contributed to the mathematics, Lean proofs and exposition.

**Conditional reduction.** [OEIS A266191](https://oeis.org/A266191) asks for a permutation of the positive integers. Both estimates below remain open. The Lean theorem proves their implication for [R2.H3](https://github.com/lefttosolve2/open-math-agents/pull/344571). Its single-multiplier version needs no previous visit.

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

## Verification

Use Lean 4.33.1 with Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on an absolute LEAN_PATH. Run `python3 replay.py`. The script fetches four hash-pinned upstream sources, keeps the original definitions, removes the conjecture declaration and substitutes its literal type into R1 and R2. It builds in a fresh temporary directory. [Audit.lean](Audit.lean), [CheckComparison.lean](CheckComparison.lean), [CheckSwitch.lean](CheckSwitch.lean) and [CheckRatio.lean](CheckRatio.lean) print the axiom dependencies. The expected set is propext, Classical.choice and Quot.sound.
