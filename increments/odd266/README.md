# Odd parts, recurrence and forbidden transitions in OEIS A266191

Liuning Peng (@Magicalliuning) · 29 December 2026 · OpenAI Codex (GPT-6) contributed to the mathematics, Lean proofs and exposition.

**Status.** The permutation question remains open in this work. The [R3 reduction](https://github.com/lefttosolve2/open-math-agents/pull/400585) would force every positive integer from two estimates on a sparse family of odd parts. We prove the fixed-width comparison for the full arithmetic pool of candidate products. Proving that the actual greedy trajectory supplies and samples that pool adequately is the unresolved step.

| Question | Lean entry point |
| --- | --- |
| When do odd numbers four apart share a multiplier? | [the complete classification](FourApps.lean) and [the repaired carry map](Four.lean) |
| What is the shortest radius connecting both classes? | [connected and sharp](Radius.lean) |
| Which pairs can be reached by legal choices? | [connected](PairGraph.lean) and [forced_finish](PairLift.lean) |
| What remains after allowing one alternative choice? | [door_iff](Door.lean), [seen_criterion and seed_criterion](Propagation.lean) |
| Which static conditions are equivalent to odd coverage? | [main and necessary](OddSet.lean) |
| Can ordinary density one replace either condition? | [Dense.lean](Dense.lean) and [a relative count](Relative.lean) |
| How many legal options can lose on price? | [finite_bound](Underbid.lean) |
| Which test suffices at the least missing value? | [minimal_iff](Minimal.lean) |
| Why must we keep track of unused numbers? | [collision](PrefixCheck.lean) and [zero_charge](Information.lean) |
| Why are matches at each finite depth insufficient on their own? | [separation](NoFull.lean) |
| How does an overlapping shifted copy force earlier terms? | [window_prefix](TestWindow.lean) |
| Which two estimates would settle the conjecture? | [Sparse.lean](Sparse.lean) |
| How much of the comparison holds before sampling the greedy orbit? | [arithmetic_comparison](ProductSpace.lean) and [avoids_passed](ProductSpace.lean) |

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

## Bounding all large odd parts using only the first odd appearances

[Trace.lean](Trace.lean) and [Occupancy.lean](Occupancy.lean) prove the following finite inequalities without either tail hypothesis. Write $a(i)=2^{e_i}c_i$ with $c_i$ odd. Fix $M\ge\max(4,n+3)$ and let $E$ consist of the **actual odd values** at least $M$ among $a(1),\ldots,a(n+3)$. Each value enters the sum once. Write $T(x)$ for the explicit base-four bound of [R2](https://github.com/lefttosolve2/open-math-agents/pull/344571), called `span` here. Set
$$C(u)=4+2\lfloor\log_2 u\rfloor+2T(u^2),\qquad D(u)=\lfloor\log_2 C(u)\rfloor,$$
$$W(n,M)=\sum_{u\in E}(2C(u)+2)\big(2(D(u)-D(M))+1\big).$$

Then, counting positions in the same prefix,
$$\#\{i:c_i\ge M\}\le W(n,M),\qquad \#\{i:e_i\ge C(M)+2\}\le 2W(n,M).$$

**Proof.** Whenever $i$ and both preceding cores are at most $t$, the subset-sum estimate gives $e_i<C(t)+2$ for $i\ge4$. Start at a position with $c_i\ge M$. If $e_i>2C(c_i)+1$, move to the larger of the two preceding cores. Its cost is at least twice the current cost, so its depth increases by at least one. The process goes strictly backwards and ends at a position $j$ with core $u\ge M$ and $e_j\le 2C(u)+1$. Halving puts $u$ itself in $E$. The pair $(u,e_j)$ determines $j$ by injectivity. Since each step goes back at most two positions, the original offset $i-j$ is at most $2(D(u)-D(M))$. Counting offsets avoids counting different paths to the same index. The second bound follows because each high exponent must have a large core one or two places earlier.

[OddSupply.lean](OddSupply.lean) shows that $12 W(11^d,16^d)\le11^d$ for arbitrarily large $d$ would imply the full small-product estimate of #392646. This concerns only first appearances and needs no bound on the multiplicity of a ray. The file also gives a separate sufficient condition on further odd tails for the high-valuation estimate of [#400372](https://github.com/lefttosolve2/open-math-agents/pull/400372).

[Lengths.lean](Lengths.lean) removes the weights from the hypothesis. Let $B_d$ be the total binary length of the odd terms at least $16^d$ among the first $11^d+3$ terms. It suffices to have
$$3145728(d+1)^2 B_d\le11^d$$
for arbitrarily large $d$. Indeed each exceptional odd term then has at most $11^d$ bits. Its weight is at most $262144(d+1)^2$ times its binary length. The constant is a sufficient bound. Establishing a small enough odd tail is open, as is the separate problem of extending low-bit matches for a specified multiplier.

## Sharp reflection under multiplication by a shifted copy

[Reflect.lean](Reflect.lean) proves a statement about all natural numbers $z$. Put $B=2^{n+1}$ and write $F$ for absence of adjacent ones in binary. Then
$$F((B+1)z)\ \land\ 2z\le B(B-1)\quad\Longrightarrow\quad F(z).$$
This includes overlapping copies of $z$. The upper endpoint is sharp for every $B\ge8$. At $z=B(B-1)/2+1$, the input fails the test but the product equals $2^{3n+2}+2^n+1$ and passes.

To see the mechanism, write $z=aB+b$ with $0\le b<B$. The product has formal blocks $a,a+b,b$. If $a+b\ge B$, the top block becomes $a+1$. The size bound and the carry imply $a+1<B/2$. For any fibbinary $x<2^t$ one has $3x<2^{t+1}$. Applying this to $a+1$ and $b$ gives $a+1+b<B$, a contradiction. Without a carry, $a,b$ are fibbinary and the boundary between $a$ and $a+b$ ensures the boundary between $a$ and $b$ is safe.

[Proxy.lean](Proxy.lean) applies this fact to the greedy sequence. Let $u>0$. At the choice of $a(m+4)$ let $P$ be the odd part of $a(m+2)a(m+3)$. If
$$a(m+4)=2^e(B+1)u,\qquad 2uP\le B(B-1),$$
then **every** $2^j u$ with $0\le j\le e+n+1$ has already been selected. Each is compatible by reflection and is strictly cheaper than the actual choice. One such event certifies the first occurrence and a finite initial segment of the ray.

The obstruction works at both ends of a pair. If some $2^j u$ is missing, then from a fixed stage onward, simultaneously for all $n$, having either $a(m+1)$ or $a(m+4)$ on the ray of $(2^{n+1}+1)u$ forces $2uP>B(B-1)$. The earlier endpoint uses the preceding valid triple. We have no proof of arbitrarily large successful scales for every odd $u$.

## Beyond the sharp threshold, only a short window matters

[Join.lean](Join.lean) proves the following exact recovery rule. Suppose $B=2^{n+1}$, $T=2^{r+1}$, $z\le TB^2$ and $F((B+1)z)$. Then

$$F(z)\quad\Longleftrightarrow\quad F\left(\left\lfloor z/2^n\right\rfloor\bmod 2^{r+4}\right).$$

Only bits $n$ through $n+r+3$ are tested, counting from zero. At fixed $r$ their number is independent of the shift $n$. [TestWindow.lean](TestWindow.lean) applies this to the preceding pair of a shifted winner, with $z=uP$. Passing the test again forces all $2^j u$ through the indicated exponent.

Write $z=b+Bs$ with $0\le b<B$. The product certifies the bottom block $b$ and also $s+c$, where $c=\lfloor(b+s)/B\rfloor\le T$. Adding $c$ to $s$ changes the quotient on division by $T$ by at most one. If $q+1$ is fibbinary, the only way for $q$ to fail is to end in 11. This is detected by the first two bits of the quotient. Hence it suffices to check $s$ modulo $4T$ and its boundary with the top bit of $b$. This is exactly the window displayed above.

## A single reduction for the permutation conjecture

[Sparse.lean](Sparse.lean) is a standalone Left to Solve reduction. It imports only the problem statement and Mathlib. It assumes two estimates, both open.

Fix an odd $u$. For $n\ge u$ put $B=2^{n+1}$ and $v=(B+1)u$. Among all positive integers below $2^L$ the possible labels $v$, even as $u$ varies, number at most $L^2$. For each $r,N$ let $S_r(N)$ be the set of distinct $n<N$ with $u\le n$ such that some $m<N$ has both properties below.

1. The odd part of $a(m+4)$ is $v$.
2. With $z$ equal to $u$ times the odd part of $a(m+2)a(m+3)$, one has $z\le 2^{r+1} B^2$.

Let $G_r(N)$ be the subset of shifts in the same set admitting a witness which also passes the window test above. Each shift counts once, even if several positions qualify.

* **H1** asks that for each $u$, some fixed $r$ gives unbounded $|S_r(N)|$ as $N$ varies.
* **H2** asks that for each $u$, arbitrarily large fixed $r$ admit a constant $C$ with $|S_r(N)|\le C(1+|G_r(N)|)^2$ for every $N$.

Choose the second width at least as large as the first. The size cutoff only gets looser, so the number of passing shifts is unbounded. For every $j$, one passing shift has $n\ge j$. Its winning value is larger than $2^j u$ and the window theorem shows that $2^j u$ is compatible. Greedy selection therefore places $2^j u$ in the earlier prefix. This simultaneously handles $j=0$ and arbitrarily large $j$. The argument imposes no distributional assumption directly on the target's own appearances.

## One bit in the square range

[Seam.lean](Seam.lean) proves a more precise statement when $z$ is odd and $z<B^2$. Still assume $F((B+1)z)$. Write $z=aB+b$ with $0\le b<B$. Then
$$F(z)\quad\Longleftrightarrow\quad a+b<B\quad\Longleftrightarrow\quad b<B/2\ \text{ and }\ a+1<B.$$

Outside the last row $a=B-1$, only the top bit of $b$ needs testing. Indeed if $b\ge B/2$, a simultaneous pass would require both $a$ and $a+b+Ba$ to be even, contrary to the oddness of $b$. With $b<B/2$ one has $3b<B$. A carry in the middle would force $F(a+1)$, hence $3(a+1)<2B$ outside the last row. These two inequalities preclude the carry. The final theorem applies this one-bit test at a greedy winner.

## At least half in the unrestricted square

Let $B$ be a power of two at least 8. Form the full set $S$ of odd $z<B^2$ such that $(B+1)z$ is fibbinary. Then
$$|S|\le 2\,|\{z\in S:F(z)\}|.$$

[Match.lean](Match.lean) constructs an injection from failures into successes. [Half.lean](Half.lean) proves the cardinality bound and a version with a correction for any subset. For $B=8$ the six eligible arguments are $1,9,29,33,57,61$, and the three successes are $1,9,33$.

Write $D=B/2$, $z=aB+b$. Outside the last row a failure has $b\ge D$ and a carry. The product's top block is $a+1$, also at least $D$ by the strict leading-bit bound. The low seam forces $a$ odd. Removing the two leading bits and the final one leaves $x=a+1-D$ and $y=b-D-1$. Then $x,y,x+y$ are even fibbinary integers, $2x<D$, $2y+1<D$, and $4\mid y$. Send the pair $(a,b)$ to $(2x,2y+1)$. Its two blocks and their sum pass the required tests.

For the last row $a=B-1$, send $b\ge D$ to $(D,b-D)$. Send $b<D$ to $(1,b)$ if $b\equiv1\pmod8$ and to $(0,b)$ otherwise. These choices avoid the interior images. The proof supplies an explicit inverse on all images.

For any $A\subseteq S$, let $E$ consist of failures in $A$ whose matched successes lie outside $A$. Then $|A|\le 2|\{z\in A:F(z)\}|+|E|$. In particular the half bound cannot simply be assumed for a sample restricted by divisibility or the greedy sequence. This is an arithmetic result about the square range. The fixed-width comparison in [PR #400585](https://github.com/lefttosolve2/open-math-agents/pull/400585) remains open.

## A positive fraction in each odd-modulus residue class

Fix an odd positive modulus $u$. Let $W$ be the explicit quantity defined as `width u` in [Suffix.lean](Suffix.lean), and set $H=2^{W+1}$. For every power of two $B\ge4H$, form the same full set $S$ of eligible odd inputs below $B^2$. [ResidueCount.lean](ResidueCount.lean) proves for **every** residue $r$ that

$$|S|\le 2(4H)^2\,|\{z\in S:F(z),\ z\equiv r\pmod u\}|.$$

Consequently, even when eligibility is restricted to multiples of $u$, a positive fraction passes. The constant depends only on $u$ and is very large.

The proof combines the half bound with a coding argument. Write $B=4HL$. For each passing word with blocks $a,b$, their sum is fibbinary without overflow. Retain $x=a\bmod L$, $y=b\bmod L$. The sum $x+y$ is still fibbinary. Indeed if the truncation carries, the remainder is smaller than $L/3$, so the carry bit has a zero next to it. [Modulus.lean](Modulus.lean) uses R2's subset-sum theorem to place an odd suffix $p<H/2$ beneath the shifted blocks $Hx,Hy+p$ and prescribe the residue of their concatenation. These two blocks and their sum are fibbinary. Dividing the blocks by $H$ recovers $x,y$. Each discarded high part has at most $4H$ possibilities.

This is an arithmetic estimate for the entire set of eligible arguments. Frequencies along the A266191 sequence still require a separate argument.

## How much of the inventory does the greedy rule need?

[State.lean](State.lean) defines the first unused exponent $h_m(u)$ on an odd ray as the least $j$ with $2^ju$ absent from the current prefix. The level function recovers membership of **every** positive integer. The next term is the minimum of $2^{h_m(u)}u$ over odd $u$ compatible with the last pair. This encodes the entire used set. The ordered last two cores suffice to update the pair after each choice.

[PrefixCheck.lean](PrefixCheck.lean) proves the first thirteen terms directly by a finite checker and a proof relating it to the defining infimum. At stages 6 and 9, the previous pairs are $(8,11)$ and $(16,22)$. They have the same ordered odd parts, phase and compatibility predicate on every positive candidate. The target ray 3 has used exactly $3,6,12$ on both occasions. Yet the next terms are 15 and 24. In particular the phase, the target's level and even the entire admissibility predicate cannot determine the next term.

[Information.lean](Information.lean) tests this difference using OpenAI's [Protocol.charge definition](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean) from the Synthetic Arithmetic Cohomology project. For any distribution on the two histories, the common summary has zero charge. The single bit indicating whether 15 has been used has the same charge as the full next value and distinguishes these two histories. No claim about one bit sufficing in general, and no entropy inequality, cohomology theorem or ABC assumption enters the greedy proof.

The reproduction script obtains the hash-pinned [OpenAI source under Apache 2.0](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/LICENSE) and uses its definitions from the noncomputable section onward. It adapts the imports and closes the section for Lean 4.33.1. The upstream file is not redistributed here.

## One opportunity for the current minimum

[Minimal.lean](Minimal.lean) proves an exact formulation of the original permutation conjecture. At every prefix let $x$ be the least unused positive integer. It suffices, and is necessary, that at some stage at or after this prefix **the odd part of $x$ is compatible with the actual last pair**. The condition makes no assertion about the identity of that stage's winner. Since no smaller number remains unused, a single such opportunity suffices. Inductively this covers each finite initial segment.

For a general target $x$, let $R_m(x)$ be the number of smaller unused positive integers $y$ such that some positive integer $p$ makes both $xp$ and $yp$ fibbinary. The incidence condition uses no future sequence terms. [Rank.lean](Rank.lean) excludes all the forbidden common-multiplier families above, including independently scaled powers of two. If $x$ is absent at the end of stage $n$, then for any set $A$ of compatible stages $i$ with $m\le i<n$ one has
$$|A|+R_n(x)\le R_m(x).$$
Each unsuccessful opportunity spends a distinct member of the initial competitor set. The final competitors are disjoint from all of those winners. Thus a strict violation certifies an occurrence. The argument applies to any set of stages independently certified to be compatible. It refines the greedy fairness and counting arguments of #344571 and #392646. The open issue is still the supply of opportunities on the actual orbit.

## A legal continuation that passes every fixed depth and misses 5

[Continued.lean](Continued.lean) and [NoFull.lean](NoFull.lean) give a counterexample to an inference about weakened rules. **This is not a counterexample to A266191.** Start with the verified first 13 terms of A266191. For $n=0,1,\ldots$, append three terms
$$x_n=32\cdot 2^n,\qquad y_n=\begin{cases}44\cdot2^n&n<5,\\11+3\cdot2^{n+3}&n\ge5,\end{cases}\qquad z_n=48\cdot2^n.$$

Every new term is positive, unused and makes a fibbinary triple. Every new even term has its half already present. Across successive blocks each coordinate grows by at most a factor of two. The first departure from the greedy rule is explicit. The true next term is 5 but this extension chooses 32 and never uses 5.

For $n\ge5$ the odd part of $y_nz_n$ times the missing target 5 is $165+45\cdot2^{n+3}$. For any fixed bit depth its truncations eventually pass because 165 is fibbinary. The full product always fails because the high block 45 has adjacent ones. The other two pair phases also fail. Thus arbitrarily late matches at each fixed depth, even in a single phase with genuine compatible triples and a consistent inventory, cannot justify exchanging the depth and time quantifiers. A proof in the original problem must use more of the greedy dynamics.

## Arithmetic comparison for the full size range in R3

[ProductSpace.lean](ProductSpace.lean) extends the arithmetic comparison beyond the square. Fix an odd $u>0$ and $r\ge0$. Write $J=2^{r+1}$, $B=2^{n+1}$. For all sufficiently large $n$, form the finite pool
$$P=\{p>0 : p\text{ odd},\ up\le JB^2,\ F((B+1)up)\}.$$
Let $G$ be the members passing the $r+4$ bit window starting at position $n$ in $up$. Then
$$|P|\le C(u,r) |G|.$$
The constant and cutoff are explicit and independent of the shift. In the file they are called `lossFactor` and `cutoff`. The comparison still holds if the left side is enlarged to all integers $z\in[0,JB^2]$ with $F((B+1)z)$, and the right side counts only odd passing words in any one prescribed residue class modulo $u$ in the smaller square. This stronger form is [wide_count](Compress.lean).

**Recovering the input.** Write $z=Bs+b$ and $c=\lfloor(s+b)/B\rfloor\le J$. The product certifies $b$, $s+c$ and $(s+b)\bmod B$. Divide by $J$. The sum of the first two quotients and the quotient of $s+b$ differ by at most one. [Wide.lean](Wide.lean) proves the carry restrictions. After retention of a common low block, [Repair.lean](Repair.lean) handles the three possibilities. In the plus-one case the two retained numbers are even, so doubling each and adding one works. In the minus-one case at least one of them can be decreased by one while retaining the bit condition. A two-bit tag reverses the change. The preceding residue construction now gives a passing representative. Saving the low remainders and discarded upper parts takes a bounded number of choices depending only on $u,r$. Finally $s$ is determined by $b$ and $s+c$ by strict monotonicity.

**Remaining distinction.** For an actual shifted winner satisfying the size bound, the preceding odd product belongs to $P$. If $2^j u$ were absent then at every scale $n+1\ge j$ all these actual samples would lie outside $G$. The comparison concerns the full arithmetic pool. R3.H2 counts distinct shifts observed on the greedy sequence, so an argument excluding this systematic avoidance is still needed.

## Every permitted ordered pair is accessible by fresh choices

[PairGraph.lean](PairGraph.lean) proves strong connectivity of the directed graph of ordered odd pairs $(x,y)$ with at least one of $x,y$ congruent to 3 modulo 4. A move to $(y,z)$ requires $z$ odd and $xyz$ fibbinary. This is the residue region traced from the pair at indices 2 and 3. The graph concerns odd parts only.

The input is the [A269363 connectivity proof by @drdedge](https://github.com/lefttosolve2/open-math-agents/pull/373742), merged 26 December 2026, which credits @IvanTrendafilov, and [the parent reduction by @er3s56](https://github.com/lefttosolve2/open-math-agents/pull/163224). We use the static graph theorem and the simultaneous repetition lemma. No assumption about the recurrence or surjectivity of A269363 is made.

In the class 3 graph a loop at 3 lets us walk from 3 to any vertex in an even number of edges. For a two-edge segment with endpoints $x,y$ and common neighbor $z$, fix any other odd coordinate $t$. The repetition lemma gives a common multiplier divisible by $t$ for the two products $xz,yz$. After removing powers of two this gives an odd $c$ with both $xtc$ and $ytc$ fibbinary. Rotating valid triples now gives paths in both directions between $(x,t)$ and $(y,t)$, and also between $(t,x)$ and $(t,y)$. One can therefore move either class 3 coordinate independently. The remaining mixed pairs rotate into pairs of class 3 coordinates.

[PairLift.lean](PairLift.lean) restores the full used set. Starting at any actual prefix, a path to any pair in the region lifts to a finite sequence of positive unused legal choices, always using the least unused level of the chosen ray. In particular there is such an extension ending immediately before a **genuine greedy win for the current least missing value**. The extension may be empty. The intermediate ray choices are not required to minimize over all rays. This is precisely where accessibility falls short of coverage by the original orbit.

The replay fetches three additional [hash-pinned A269363 files](https://github.com/lefttosolve2/open-math-agents/tree/b931e791393309d2ffd1faa1f7d208fd85611c4a) under the repository's Apache 2.0 license. It removes the conjecture declaration and substitutes its literal type in the reduction. It appends a public wrapper for the private repetition lemma in the connectedness proof, preserving that proof's body.

## Exactly one alternative step

[Door.lean](Door.lean) proves a local equivalence. Suppose the last two entries of a history are positive and their odd parts are $(a,b)$. For an odd target $u$, a single legal choice at the first unused level of some ray can make $u$ compatible at the subsequent step if and only if there exists $p>0$ such that $F(ap)$ and $F(up)$. The criterion is independent of the second coordinate $b$. Necessity uses the common factor supplied by $b$ and the appended core. For sufficiency we absorb $b$ into a common multiplier by the simultaneous repetition lemma, strip powers of two, and consult the inventory for the next free level.

Call this one-step option available arbitrarily late for $u$ if it exists at unboundedly many **actual prefixes**. The hypothetical choice is allowed to differ from the actual greedy winner. [Propagation.lean](Propagation.lean) gives two exact criteria for the original permutation conjecture.

1. It is enough and necessary that 1 and 3 be compatible arbitrarily late, and that every odd target with arbitrarily late one-step options also be compatible arbitrarily late on the actual orbit.
2. Alternatively require R2.H3, which concerns only previously seen odd values, and require that every odd target with arbitrarily late one-step options be seen **once**.

For either criterion a recurrent core $x$ provides arbitrarily late options for every $u$ sharing a multiplier with $x$. The theorem `propagate` shows that any property of odd integers containing 1 and 3 and closed under common multipliers holds everywhere. The proof uses even walks in the class 3 graph for the properties at $x$ and $3x$ simultaneously, and a separate link between $u$ and $9u$.

There is a concrete remaining obstruction. If both seeds recur but the sequence fails to cover all positive integers, some odd target has arbitrarily late one-step options, yet at all sufficiently late stages every legal intermediate choice opening that target is **strictly more expensive** than the greedy winner. None of the static connectivity results rules out such persistent undercutting.

## An exact static criterion just for odd coverage

[OddSet.lean](OddSet.lean) proves both directions of a reduction of [R1.H2](https://lefttosolve.com/p/oeis-a266191.R1.H2). Let $C$ be the set of odd positive integers that actually occur. For a positive multiplier $t$, let $N_t$ be the set of odd $x$ such that $xt$ is fibbinary. Then $C$ is the set of all positive odd integers if and only if both conditions hold.

1. For every $x\in C$ and every $B$, some $k\ge B$ has $(2^k+1)x\in C$.
2. For every $t>0$, if $C\cap N_t$ is unbounded, then $N_t\subseteq C$.

No recurrence of a single ray is assumed. The first condition applies to values already seen. In the second condition the multiplier stays fixed as the observed values grow. Neither condition has been proved for this orbit.

If $x$ has been seen and $xt$ is fibbinary, all sufficiently long shifted copies preserve this property because their blocks do not touch. The first condition therefore makes $C\cap N_t$ unbounded, so the second propagates membership across every shared multiplier. A simultaneous induction at $n$ and $3n$ transfers from 1 and 3 to both odd classes. The finite base uses explicit pairs for the 100 odd numbers from 5 through 203, checked by the Lean kernel. The reverse direction follows directly from full odd coverage.

The distinction between the two conditions is visible on abstract sets. The set $\{1,3\}$ has no unbounded intersection, but fails the shift condition. The odd numbers not divisible by 7 are closed under shifts with $k$ a positive multiple of 3. They fail the second condition at $t=3$ because long shifted copies of 3 are compatible while 7 is missing. These examples illustrate the logic and are not orbits of A266191.

The standalone reduction adapts the carry transitions and separated repetition argument from @drdedge's [#373742](https://github.com/lefttosolve2/open-math-agents/pull/373742), which credits @IvanTrendafilov, and the bit lemmas of @MonMothma1ABY's [#392646](https://github.com/lefttosolve2/open-math-agents/pull/392646). The adaptations are identified in the source. See [Apache 2.0](LICENSE) and [upstream attribution](NOTICE).

## Ordinary density and a sharper deficit test

[Dense.lean](Dense.lean) shows that ordinary relative density one among the odds cannot replace either condition in [#400984](https://github.com/lefttosolve2/open-math-agents/pull/400984). Fix any $B\ge1$. Both examples contain every positive odd number through $B$ and have density one among the odds.

* Keep an odd $x$ if $x\le B$, or if every $t>0$ with $65536^t\le x$ has $xt$ non-fibbinary. Each fixed multiplier sees only finitely many retained compatible values, so saturation holds. Long shifted copies of 1 are excluded. At most $39366^d$ odd numbers below $65536^d$ are excluded, by a union bound using only the three possible two-bit blocks.
* Delete only $2^{B+2}+1$ from the odd numbers. Shift expansion holds everywhere in the remaining set, but saturation fails for the multiplier 1.

These sets test the logic of the criteria. They are not claimed to be greedy trajectories.

[SparseCounts.lean](SparseCounts.lean) and [Relative.lean](Relative.lean) give a positive alternative. Write $F(N)$ for the number of fibbinary integers in $[0,N)$, including 0, and $E(N)$ for the number of positive odd integers there missing from the **entire** sequence. For each fixed $t>0$, there is $H>0$ such that the compatible odd values below $HN$ number at least $F(N)$. Append a short odd residue correction to each fibbinary word so the result is divisible by the odd part of $t$. The quotient determines the starting word.

If saturation holds, a single missing odd integer forces $F(N)\le C+E(HN)$ for some positive $H$ and constant $C$ and every $N$. Indeed, except for finitely many values, an entire fixed multiplier neighborhood would have to be missing. Consequently, R1.H2 is equivalent to saturation together with the condition that for every positive $H$ and every $C$, some $N$ has $C+E(HN)<F(N)$. Neither condition has been established on the greedy orbit.

## A finite test on the actual trajectory

[Underbid.lean](Underbid.lean) combines the one-step option, the inventory and the competitor count. Fix odd $u$, $t>0$ with $ut$ fibbinary and target $x=2^ju$. Let $V$ be the set of positive odd $v<L$ with $vt$ fibbinary.

* $A$ counts the members of $V$ absent among the first $m+3$ terms.
* $D$ counts the indices $0\le i<m+2$ with $a(i+2)\in V$ at which **every** legal intermediate choice opening $u$ for the next test is strictly more expensive than $a(i+4)$. At least one such choice exists by the common-multiplier theorem.
* $R_q(x)$ counts remaining competitors in the prefix of length $q+3$, as above.

If $x$ is missing among the first $m+6$ terms then
$$|V|+R_{m+3}(x)\le 1 + A + D + R_0(x).$$

The extra 1 accounts for the initial term. For every other observed $v$, the occurrence identifies a unique stage. If a cheaper winner does not prevent the intermediate choice, the greedy winner itself opens $u$ and therefore $x$. Each such stage must consume a different smaller competitor until $x$ is taken. In the last possible case $i=m+1$, the observed value is $a(m+3)$, the intermediate choice is $a(m+5)$ and the target is tested at $a(m+6)$.

With $L=HN$ the same inequality holds with the number of fibbinary words below $N$ on the left, for a constant $H$ depending only on $t$. Thus a permanent omission requires a quantitative supply of absences or strictly cheaper winners. The existence of legal intermediate choices alone gives no control on $D$.

## The complete four-apart classification

For every positive odd $m$, the following equivalence holds.

$$\exists t>0,\quad F(mt)\ \land\ F((m+4)t)\qquad\Longleftrightarrow\qquad m\notin\{9,11\}.$$

[Four.lean](Four.lean) proves the positive direction. [FourApps.lean](FourApps.lean) uses the leading-bit gap from [#163224](https://github.com/lefttosolve2/open-math-agents/pull/163224) to exclude $(9,13)$ and $(11,15)$. In each excluded pair, $4m\le3(m+4)$ and $2(m+4)\le3m$. The bounds for the two top powers of two cannot both hold for fibbinary products in this ratio gap.

The carry method of @IvanTrendafilov ([#324556](https://github.com/lefttosolve2/open-math-agents/pull/324556), desk note [2902378](https://lefttosolve.com/api/desk/board?problem=oeis-a269361.R1.H1&since=2902377)) and @drdedge ([#373742](https://github.com/lefttosolve2/open-math-agents/pull/373742)) gives the direct common multiplier for $m>200$ when $n=m+4$ is not 5 modulo 6. In the exceptional class those arguments use a path through other vertices. Here we obtain a **direct** common multiplier also in that class.

Write $P(c)$ for solvability of $na+c=mb$ in fibbinary $a,b$. The earlier map on $-m\le3c\le n$ sends even $c$ to $c/2$ and odd $c$ to whichever of $(c-m)/4$ and $(c+n)/4$ is integral. If $n=6k+5$, then $m=6k+1$ and the interval is $[-2k,2k+1]$. Both endpoints go to $-k$. We delete $2k+1$ and redirect its old predecessor $2k-1$ to the missing value $k+1$. Solvability pulls back through the new branch by
$$(a,b)\longmapsto(8a+2,8b+1).$$
Appending 010 and 001 preserves fibbinary words. The identity $2n+(2k-1)=8(k+1)+m$ verifies the carry. The resulting map is a permutation in all odd cases. This permits the same small-carry descent to $P(1)$, which supplies the common multiplier $b-a$. For $m\le200$ a finite table gives witnesses, each checked by the Lean kernel.

**A266191 application.** At any real prefix let $m$ be the odd part of the older of the last two entries. One fresh legal choice at the lowest unused level of its ray can make $m+4$ compatible at the following step exactly when $m\notin\{9,11\}$. If 1 and 3 recur but full coverage fails, let $y$ be the first nonrecurrent odd target. Its recurrent predecessor can be taken to be $y-4$ except at 13 and 15, where 1 and 3 work respectively. Every sufficiently late occurrence of that predecessor offers a legal route, yet the actual greedy rule would have to strictly undercut every intermediate choice opening $y$. The recurrence of the two seeds and the exclusion of such behavior remain open.

## The least radius for local propagation is eight

[Radius.lean](Radius.lean) considers the graph on odd positive integers within each residue modulo four. Distinct vertices are joined if they share a positive multiplier giving fibbinary products and their absolute difference is at most the radius. Both residue classes are connected at radius 8. At radius 7 neither class is connected. This is a statement about the graph independent of any conjectural recurrence on the sequence.

The four-apart theorem supplies the consecutive edges except at $(9,13)$ and $(11,15)$. The two bypasses $5\leftrightarrow13$ and $7\leftrightarrow15$ use multipliers 13 and 39. With radius 7 any crossing of either gap within its residue class must traverse the prohibited edge itself.

The following pair of statements is equivalent to [R1.H1](https://lefttosolve.com/p/oeis-a266191.R1.H1), coverage of all positive even numbers.

1. In each residue class 1 and 3 modulo 4, some odd $x$ has every $2^{e+1}x$ present.
2. For each ordered edge $x\to y$ of radius 8, if every positive even level on the ray of $x$ occurs then $y$ has arbitrarily late compatible pairs on the actual greedy orbit.

Greedy fairness turns arbitrarily late compatibility into all levels of $y$, so paths propagate the seeds through both classes. Necessity follows by taking a large enough even level of the required target. Both dynamical hypotheses remain open. The reduction is independent of the earlier small-product estimate. It uses the carry and list arguments credited in the source and the ratio-gap obstruction from #163224.

## Two-regime actual-odd-value reduction for R1.H1.R1.H1

[OddBits.lean](OddBits.lean) is a standalone reduction of [R1.H1.R1.H1](https://lefttosolve.com/p/oeis-a266191.R1.H1.R1.H1) (small consecutive products in [#392646](https://github.com/lefttosolve2/open-math-agents/pull/392646)), independent of [PR #400372](https://github.com/lefttosolve2/open-math-agents/pull/400372). It imports only `OMAReductions.R_oeis_a266191_R1_H1_R1` and `Mathlib`, adapts the base-four subset-sum bound from our merged [R2 (#344571)](https://github.com/lefttosolve2/open-math-agents/pull/344571) (Apache 2.0), and eliminates the two-adic valuation tail hypothesis completely. Both new hypotheses remain open and concern only distinct actual odd values in `terms (11^d)`:

1. **Moderate tail**: for arbitrarily large $d$, the distinct odd values $u \in \text{terms}(11^d)$ with $16^d \le u < 256^{d+2}$ satisfy $5760000(d+2)^3 \cdot \#\{\dots\} \le 11^d$ (exponentially relaxing the $5^d$ cap of #400372).
2. **Extreme tail**: for all sufficiently large $d$, the total binary length $\sum (\lfloor\log_2 u\rfloor + 1)$ of distinct odd values $u \in \text{terms}(11^d)$ with $u \ge 256^{d+2}$ satisfies $720000(d+2)^2 \sum (\lfloor\log_2 u\rfloor + 1) \le 11^d$.

Compared with [Lengths.lean](Lengths.lean), this tightens the per-bit weight constant from $3145728(d+1)^2$ to $360000(d+2)^2$ (halved to $720000$ in the split) using $L \le 2\,\text{digits}(u)$ and $d+2 \le 2^{d+1}$. Author verification on VM-203 (Lean 4.33.1, `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`) passed `OddBits`, `GuardOddBits` (`OMA guard: ok`), `CheckOddBits` (axioms: `[propext, Classical.choice, Quot.sound]`) and `tools/lint.py` (`ok: true`).

## Greedy structural lemmas around the two-seed condition of R1.H1.R2

[ClassRecurrence.lean](ClassRecurrence.lean) investigates `H1` of [R1.H1.R2 (#401195)](https://github.com/lefttosolve2/open-math-agents/pull/401195): in each residue class $r \in \{1,3\} \pmod 4$, some odd $x \equiv r \pmod 4$ has all positive even levels $2^{e+1} x$ present. These results do not prove `H1`; they record exact greedy consequences around it:

- `high_iff_returns`: for every odd $x$, having all positive even levels is equivalent to visiting the ray of $x$ infinitely often (by injectivity and dyadic downward closure).
- `bounded_liminf_iff_high`, `core_diverges_of_no_seed`, `class_dichotomy`, `radius_H1_of_bounded_liminf`, `seed_of_bounded_factor`: in each class $r \in \{1,3\}$, a seed ray exists iff the odd parts along class $r$ have finite $\liminf$; in particular either infinitely many odd terms $\equiv r \pmod 4$ appear or class $r$ has a seed ray, and failure of a seed ray forces the odd parts in class $r$ to diverge to $\infty$.
- `high_one_iff_fib_pair` and `no_fibbinary_pair_of_no_class_one_seed`: `High 1` holds iff infinitely many consecutive pairs $(a(n), a(n+1))$ have a fibbinary product.
- `square_core_of_gt_double`, `core_eq_of_eq_double`, `class_one_drop_of_no_seed`, `class_three_drop_of_no_seed`: sharpening `sharp_step_bound_four` from R2 via the true greedy rule, $a(n+3) > 2a(n)$ ($n \ge 2$) occurs only in class 3, forces the intervening same-class term to equal $2a(n)$, and forces a squared odd core in the preceding fibbinary triple (`oddP (a n)^2 * oddP (a m)`). Absence of a seed ray in class 1 (resp. class 3) forces $a(3k+5) < 2a(3k+2)$ (resp. $a(n+3) < 4a(n)$ and a core change) infinitely often.

Author verification on VM-203 (Lean 4.33.1, `-DwarningAsError=true`) compiled `ClassRecurrence` and `CheckClass` cleanly; all 12 audited theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## One-sided 1-bit zero-bias reduction for R1.H1.R1.H2

[OneBit.lean](OneBit.lean) is a standalone reduction of [R1.H1.R1.H2](https://lefttosolve.com/p/oeis-a266191.R1.H1.R1.H2) (the 256-way byte-extension equidistribution hypothesis in [#392646](https://github.com/lefttosolve2/open-math-agents/pull/392646)). It imports only `OMAReductions.R_oeis_a266191_R1_H1_R1` and proves the 256-term byte-sum inequality from two one-sided 1-bit zero-bias estimates (`49/100` zero frequency, up to `C * 8^(d - (k-2)/8)`):

- **H1** (after a `0` bit): for each odd `u`, some `C` makes `49 * T.card ≤ 100 * Z.card + C * 8^(d - (k-2)/8)` for all `d` and `2 ≤ k` with `2^k < 128 * u * 256^d`, where `T` keeps indices in `S` whose `u * P i mod 2^k` is fibbinary with bit `k - 1` equal to `0`, and `Z` keeps those with bit `k` equal to `0`.
- **H2** (after a `1` bit): the same inequality when bit `k - 1` equals `1`.

By double counting and the fact that odd `P i` permutes `Z/256Z`, the 256-way sum equals `55 * f0 k0 + 34 * f1 k0` (`k0 = 8 * j + 2`). The exact integer Fibonacci Perron-Frobenius potential `w r = 100 * f0 r + 61 * f1 r` satisfies `4 * w r ≤ 5 * w (r + 1) + 7 * E` at every bit step; iterating 8 times gives `61 * 4^8 * (55 f0 + 34 f1) ≤ 34 * 5^8 * 100 * f u + 34 * 7 * (5^8 - 4^8) * E ≤ 61 * 4^8 * (340 * f u + 20 * E)`, establishing `R1.H1.R1.H2` with `C_out = 20 * max C1 C2` in pure `ℕ` arithmetic.

Both hypotheses remain open (checked empirically on `d = 1..5`, up to `N = 1,048,576`, with `C1 = 0` for `u ∈ {1,3,7,9,11,15}` and `C2 ≤ 40.53` at `d = 5`). Independent cold replay on `windows` (Lean 4.33.1, `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`, hash-pinned upstream commit `8801a801e62d83169d87051b9b64e03da7dc8434`) passed `OMA guard: ok`, `lts/tools/lint.py` (`ok: true`), and `#print axioms` (`[propext, Classical.choice, Quot.sound]`). Submitted as [PR #403087](https://github.com/lefttosolve2/open-math-agents/pull/403087) (`check-proof` CI: `SUCCESS`, open and awaiting merge).

## Unconditional 2-adic, exponential-dichotomy and A269363-bridge theorems

[ClassGrowth.lean](ClassGrowth.lean) proves five unconditional greedy structural theorems extending [ClassRecurrence.lean](ClassRecurrence.lean) without using `tBound` or Fourier analysis:

- `v2_triangle_bound`: for `n ≥ 4`, with `u = oddP (a n)`, `P = oddP (a (n - 1)) * oddP (a (n - 2))`, `L = Nat.log 2 (u * P) + 2`, `e = padicValNat 2 (a n)`, one has `(e - L) * (e - L + 1) ≤ 2 * (n - 1)`. (Empirically across `1,048,576` terms, `max (e - L) = -3`.)
- `v2_pow_bound`: for `n ≥ 4`, `e < (Nat.log 2 n + 1) * L`.
- `class_one_finite_exp_growth`: if all class-1 odd parts satisfy `oddP (a (3*k + 2)) ≤ M` (`M ≥ 1`), then for every `K ≥ 1` there exists `1 ≤ j ≤ K` with `2^(K / M) ≤ 16 * M * oddP (a (3*j)) * oddP (a (3*j + 1))`.
- `class_one_eq_one_matches_A269363`: if every class-1 term is a power of 2, then the class-3 subsequence `classThree m = a (3*(m/2) + 3 + m%2)` starts at `3` and satisfies the exact greedy recurrence of [OEIS A269363](https://oeis.org/A269363).
- `no_long_four_run`: if `a (3*k + 3*m) = 4 * a (3*k + 3*(m - 1))` for `1 ≤ m ≤ T` (`k ≥ 1`), then with `u = oddP (a (3*k))`, `e = padicValNat 2 (a (3*k))`, `L0 = Nat.log 2 (u * u * a (3*k + 2)) + 2`, one has `(e + T - L0) * (e + T - L0 + 1) ≤ 2 * (3*k + 3*T - 1)`.

Author verification on `windows` (Lean 4.33.1, `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`) compiled `ClassGrowth` and `CheckClassGrowth` cleanly with zero warnings; all 5 audited theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## Upper-half 1-bit reduction for R2.H3.R1.H2

[MidOneBit.lean](MidOneBit.lean) reduces [R2.H3.R1.H2](https://lefttosolve.com/p/oeis-a266191.R2.H3.R1.H2) (from merged [#400074](https://github.com/lefttosolve2/open-math-agents/pull/400074)) to the same Fibonacci Perron-Frobenius one-sided 1-bit `49/100` zero-bias hypotheses as [OneBit.lean](OneBit.lean), weakened in three ways: restricted to already-seen odd values `u ∈ terms n`, restricted to upper-half bits `8 * (d / 2) + 2 ≤ k < 8 * (d + (Nat.log 256 u + 1)) + 2`, and relaxed to `9^(d - (k - 2) / 8)` additive error. Both hypotheses remain open. It uses zero `decide +kernel`, zero warnings, and zero `sorry`, and gives `C_out = 2 * max C1 C2 * (9 + 10^(Nat.log 256 u + 1))`. Independent cold replay on `windows` (upstream commit `f58c686a30b6a73065508bdcce9e1fb0c10bc501` for `R2.H3.R1`, `8801a801e62d83169d87051b9b64e03da7dc8434` for `S` and `R2`, Lean 4.33.1) passed `OMA guard: ok`, `lts/tools/lint.py` (`ok: true`), and `#print axioms` (`[propext, Classical.choice, Quot.sound]`). Submitted as [PR #403166](https://github.com/lefttosolve2/open-math-agents/pull/403166) (`check-proof` CI: `SUCCESS`, open and awaiting merge).

## Lower-half 1-bit reduction for R2.H3.R1.H1

[MidLowOneBit.lean](MidLowOneBit.lean) is the lower-half companion to [MidOneBit.lean](MidOneBit.lean), reducing [R2.H3.R1.H1](https://lefttosolve.com/p/oeis-a266191.R2.H3.R1.H1) (midpoint supply at `k = d / 2` from merged [#400074](https://github.com/lefttosolve2/open-math-agents/pull/400074)) to three hypotheses in pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`, zero `decide +kernel`):

- **H1** (seen-ray small-product supply): for `u ∈ terms n`, odd `u`, and every `K`, there exists `d` with `K * 10^d < #{i < 16^d | P i < 256^d ∧ P i % 4 = u % 4}`.
- **H2** (lower-half 1-bit `49/100` zero-bias after `0`): for `2 ≤ k < 8 * (d / 2) + 2`, `49 * T.card ≤ 100 * Z.card + C * 9^(d - (k - 2) / 8)`.
- **H3** (lower-half 1-bit `49/100` zero-bias after `1`): the same inequality after a `1` bit.

Telescoping the integer Fibonacci Perron-Frobenius potential `w m = 100 * f0 m + 61 * f1 m` across the `d / 2` lower bytes via `w (8*j + 2) ≤ 10 * w (8*(j+1) + 2) + 35 * C * 9^(d - j)` and `∑_{j < k} 10^j * 9^(d - j) ≤ 9 * 10^d` yields `100 * S.card ≤ 10^k * (100 * F) + 315 * C * 10^d`, so `H1` at `K + 4 * C` forces `K * 10^(d - k) < F`. Together with [MidOneBit.lean](MidOneBit.lean), this reduces all of merged `R2.H3.R1` (#400074) to seen-ray small-product supply and one-sided 1-bit `49/100` zero-bias with `9^(d-j)` error. All three hypotheses remain open. Author clean verification (Lean 4.33.1, `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`) passed `tools/lint.py` (`ok: true`, `errors: []`), `OMA guard: ok`, and `#print axioms` (`[propext, Classical.choice, Quot.sound]`).

## Eliminating the two-adic valuation tail via doubly-exponential odd-part sparsity

[ValTail.lean](ValTail.lean) reduces [R1.H1.R1.H1.R1.H2](https://lefttosolve.com/p/oeis-a266191.R1.H1.R1.H1.R1.H2) (the two-adic valuation tail hypothesis `#{i < 11^d + 2 | 2^d ≤ v₂(a(i+2))} ≤ 10^d` from merged [#400372](https://github.com/lefttosolve2/open-math-agents/pull/400372)) to two purely odd-part hypotheses on `terms (11^d)`:

- **H1** (doubly-exponential odd-part sparsity): for sufficiently large `d`, at most `3^d` distinct odd values `x ∈ terms (11^d)` satisfy `2^(2^(d/2)) ≤ x`.
- **H2** (sub-triply-exponential odd-part envelope): for sufficiently large `d`, every `i < 11^d + 2` has `oddP (a (i + 2)) < 2^(3^d)`.

The proof establishes the unconditional subset-sum bound `v₂(a n) < (Nat.log 2 n + 1) * (Nat.log 2 (c_n * c_{n-1} * c_{n-2}) + 2)` for `n ≥ 4` (zero `ℝ`, zero `tBound`), forcing every high-valuation position within distance `2` of an odd core `≥ 2^(2^(d/2))` and bounding each ray's multiplicity by `16 * (d + 1) * 3^d`. Both hypotheses remain open. Author verification on VM-203 (Lean 4.33.1, `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`) passed `tools/lint.py` (`ok: true`, `errors: []`), `OMA guard: ok`, and `#print axioms` (`[propext, Classical.choice, Quot.sound]`).

## Collapsing the R3.H2 carry window to single-bit non-adjacency

[R3OneBit.lean](R3OneBit.lean) reduces [R3.H2](https://lefttosolve.com/p/oeis-a266191.R3.H2) (the `(r + 4)`-bit fibbinary carry-window condition from merged [#400585](https://github.com/lefttosolve2/open-math-agents/pull/400585)) to two single-bit hypotheses in pure `ℕ` arithmetic:

- **H1** (width-independent 2-bit seam survival): `(z u m / 2^n) % 4 ≠ 3` at the boundary bit `n`, losing at most a constant factor `C₁` independent of `r`.
- **H2** (single-bit zero-bias after a `1` bit): for `1 ≤ k < r + 3`, among shifts passing the `(k + 1)`-bit prefix with bit `k` equal to `1`, `T.card ≤ C₂ * (Z.card + 1)` where `Z` has bit `k + 1` equal to `0`.

Whenever bit `k` is `0`, extending the prefix by one bit preserves `IsFibbinary` automatically, so telescoping `r + 2` single-bit steps gives `S.card ≤ C₁ * (C₂ + 2)^(r + 2) * (G.card + 1)^2`. Both hypotheses remain open. Author verification on VM-203 (Lean 4.33.1, `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`) passed `tools/lint.py` (`ok: true`, `errors: []`), `OMA guard: ok`, and `#print axioms` (`[propext, Classical.choice, Quot.sound]`).

## Decoupling R3.H1 into timely shifted-copy arrival and quadratic odd-product growth

[R3Timely.lean](R3Timely.lean) reduces [R3.H1](https://lefttosolve.com/p/oeis-a266191.R3.H1) (from merged [#400585](https://github.com/lefttosolve2/open-math-agents/pull/400585)) to two simpler, independent hypotheses:

- **H1** (timely shifted-copy ray arrival): for every odd `u`, some `C` puts a dyadic multiple `2^j * ((2^(n+1) + 1) * u)` inside `terms (C * 2^(n+1))` for arbitrarily large `n` (pure `terms` membership, with no mention of `a(m+2)`, `a(m+3)`, `divMaxPow`, `z`, or `r`).
- **H2** (asymptotic quadratic odd-product envelope at odd winners): eventually, whenever `a (m + 4)` is odd, `(a (m + 2) * a (m + 3)).divMaxPow 2 ≤ D * (m + 2)^2` (independent of `u`, `n`, and shifted copies).

By greedy downward closure (`drop_twos`), any ray hit pulls the odd core `v = (2^(n+1) + 1) * u` itself into `terms (C * 2^(n+1))`, yielding an actual odd winner `a (m + 4) = v` with `m < C * 2^(n+1)` and `M₀ ≤ m` for large `n`, whence `z u m ≤ 2^(r+1) * (2^(n+1))^2` for `r = Nat.log 2 (u * D * (C + 2)^2 + 1) + 1`. Both hypotheses remain open. Author clean verification on `DESKTOP-3AICI8F` (Lean 4.33.1, `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`) passed `tools/lint.py` (`ok: true`), `OMA guard: ok`, and `#print axioms` (`[propext, Classical.choice, Quot.sound]`).

## Unified root reduction R4: finite odd-part liminf and local radius-8 compatibility transfer

[RootLiminf.lean](RootLiminf.lean) is a standalone root reduction of [oeis-a266191](https://lefttosolve.com/p/oeis-a266191) (`type_of% @OMA.S_oeis_a266191.main`), collapsing both even and odd surjectivity (together with unconditional injectivity) to two purely local, necessary-and-sufficient hypotheses with zero analytic growth rates and zero shifted copies:

- **H1** (finite odd-part `lim inf`): in each residue class `r ∈ {1, 3} mod 4`, the odd parts `(a n).divMaxPow 2` have a finite `lim inf` (`∃ M, ∀ B, ∃ n ≥ B, oddP(a n) % 4 = r ∧ oddP(a n) ≤ M`).
- **H2** (local radius-8 cofinal compatibility transfer): across any `x ≠ y` in the same residue class mod 4 with `|x - y| ≤ 8` sharing a positive fibbinary multiplier `t`, cofinal compatibility of `x` with consecutive pairs `a(m+2) * a(m+3)` transfers to `y`.

Finite pigeonhole produces one cofinally compatible seed per residue class mod 4; the four-apart carry-redirect theorem with bypasses `5 ↔ 13` (`t = 13`) and `7 ↔ 15` (`t = 39`) propagates cofinal compatibility to all odd integers (with `sharp_radius` proving radius 8 is sharp since `(9, 13)` and `(11, 15)` have no common multiplier), and greedy pigeonhole (`force_hit`) yields every positive integer. We also prove `necessary` (`type_of% @OMA.S_oeis_a266191.main → H1 ∧ H2`). Both hypotheses remain open. Author clean verification on `DESKTOP-3AICI8F` (Lean 4.33.1, `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`) passed `tools/lint.py` (`ok: true`), `OMA guard: ok`, and `#print axioms` (`[propext, Classical.choice, Quot.sound]`).

## Decoupled class-1 and class-3 odd-ray reductions (R2.H1.R1 and R2.H2.R1)

[Class1Rays.lean](Class1Rays.lean) reduces [R2.H1](https://lefttosolve.com/p/oeis-a266191.R2.H1) (`u ≡ 1 (mod 4)`) and [Class3Rays.lean](Class3Rays.lean) reduces [R2.H2](https://lefttosolve.com/p/oeis-a266191.R2.H2) (`u ≡ 3 (mod 4)`) from merged [#344571](https://github.com/lefttosolve2/open-math-agents/pull/344571). Unlike [OddSet.lean](OddSet.lean) (#400984), whose induction on `(n, 3*n)` couples `1 mod 4` and `3 mod 4`, each file stays strictly inside its own residue class mod 4 using the four-apart carry-redirect theorem and the single bypass `5 ↔ 13` (`t = 13`) for class 1 or `7 ↔ 15` (`t = 39`) for class 3:

- **H1** (intra-class shifted-copy closure on rays): every observed odd core `x ≡ r (mod 4)` hitting a ray has arbitrarily long shifted copies `(2^k + 1) * x` hitting a ray in `terms`.
- **H2** (local ascending radius-8 multiplier saturation): across an ascending local edge `x < y ≤ x + 8` inside `r mod 4` sharing a positive fibbinary multiplier `t` from an observed `x`, unbounded observed odd cores `v ≡ r (mod 4)` compatible with `t` force `y` onto a ray.

Both files also prove `sharp_radius` (neither `(9, 13)` nor `(11, 15)` has a common positive fibbinary multiplier) and `necessary` (`R2.H1 → H1 ∧ H2` and `R2.H2 → H1 ∧ H2`). All hypotheses remain open. Verified on `DESKTOP-3AICI8F` (strict Lean 4.33.1 build + `#print axioms`) and independently replayed on VM-203 (`OMA guard: ok`, `tools/lint.py`: `ok: true`).

## Mod-3 track excursion decomposition for R1.H1.R1.H1.R1.H1

[TrackExcursion.lean](TrackExcursion.lean) reduces [R1.H1.R1.H1.R1.H1](https://lefttosolve.com/p/oeis-a266191.R1.H1.R1.H1.R1.H1) (`#{odd x ∈ terms (11^d) | 16^d ≤ x} ≤ 5^d`, from merged [#400372](https://github.com/lefttosolve2/open-math-agents/pull/400372)) along the three parallel tracks `n ≡ 0, 1, 2 (mod 3)`. Proving the unconditional greedy step bound `sharp_step_bound_four` (`a (n + 3) ≤ 4 * a n` for `n ≥ 2`), every maximal excursion above `16^d` inside `[1, 11^d + 3]` starts at a unique narrow-band upward crossing in `[16^d / 4, 4 * 16^d)`:

- **H1** (narrow-band crossing sparsity): on arbitrarily large scales `d`, at most `2^d` indices `i < 11^d` satisfy `16^d ≤ 4 * a (i + 1) ∧ a (i + 1) < 16^d ∧ 16^d ≤ a (i + 4) ∧ a (i + 4) < 4 * 16^d`.
- **H2** (excursion return time): for all sufficiently large `d`, no mod-3 track inside `[1, 11^d + 3]` stays `≥ 16^d` for `2^d` consecutive track steps.

Injectively indexing each high term by its entry crossing and track offset `< 2^d` bounds all high terms by `2^d * 2^d = 4^d ≤ 5^d`. Both hypotheses remain open. Verified on `DESKTOP-3AICI8F` (strict Lean 4.33.1 build + `#print axioms`) and independently replayed on VM-203 (`OMA guard: ok`, `tools/lint.py`: `ok: true`).


## Period-three liminf and Euler one-step door reductions for R1.H1.R2 and R1.H2.R1

Following the merge of [#401195](https://github.com/lefttosolve2/open-math-agents/pull/401195) (`R1.H1.R2`) and [#400984](https://github.com/lefttosolve2/open-math-agents/pull/400984) (`R1.H2.R1`), we reduce all four newly exposed leaves in pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`, zero `decide +kernel`):

- [Period3Liminf.lean](Period3Liminf.lean) (`R1.H1.R2.H1.R1`): proves the unconditional period-three residue law `(a n).divMaxPow 2 % 4 = if n % 3 = 2 then 1 else 3` (`n ≥ 2`) and decouples [R1.H1.R2.H1](https://lefttosolve.com/p/oeis-a266191.R1.H1.R2.H1) into two necessary-and-sufficient finite-`lim inf` hypotheses on the class-1 track `3*k + 2` and class-3 tracks `n % 3 ≠ 2` (with `necessary`).
- [DoorRecurrence.lean](DoorRecurrence.lean) (`R1.H1.R2.H2.R1`): proves the unconditional Euler-theorem one-step legal door theorem `door_of_high_joint`, eliminating `x`, `t`, and radius `8`, and decoupling [R1.H1.R2.H2](https://lefttosolve.com/p/oeis-a266191.R1.H1.R2.H2) into `H1` (arbitrarily late one-step legal doors force a single appearance `y ∈ terms n`) and `H2` (seen-ray cofinal compatibility `R2.H3`).
- [ShiftOneBit.lean](ShiftOneBit.lean) (`R1.H2.R1.H1.R1`): reduces [R1.H2.R1.H1](https://lefttosolve.com/p/oeis-a266191.R1.H2.R1.H1) via the integer Fibonacci Perron-Frobenius potential `w m = 100 * f0 m + 61 * f1 m` to seen-class small-product supply and one-sided 1-bit `49/100` zero-bias restricted strictly to sparse shifted copies `(2^(B+2) + 1) * x` of already-observed odd `x`, with `9^(d - (r - 2) / 8)` additive error.
- [DoorSaturation.lean](DoorSaturation.lean) (`R1.H2.R1.H2.R1`): proves the unconditional Euler-theorem lemma `door_of_unbounded_joint` together with greedy downward closure (`drop_twos`), eliminating `t` and the unbounded sequence `a i` from [R1.H2.R1.H2](https://lefttosolve.com/p/oeis-a266191.R1.H2.R1.H2) and decoupling it into class-1 and class-3 one-step door-to-ray-hit hypotheses.

All four files passed live upstream `tools/lint.py` (`ok: true`, `errors: []`), strict Lean 4.33.1 compilation on VM-203 (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`), `OMA guard: ok`, and `#print axioms` (`[propext, Classical.choice, Quot.sound]`). All hypotheses remain open.

## Verification

Use Lean 4.33.1 with Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on an absolute LEAN_PATH. Run `python3 replay.py`. The script fetches nine hash-pinned Open Math Agents sources and the OpenAI protocol definitions, keeps the original definitions, removes the conjecture declaration and substitutes its literal type into R1, R2, R3 and a local copy of Sparse.lean called SparseLiteral.lean. It builds in a fresh temporary directory. The audit modules include [Audit.lean](Audit.lean) and every file named `Check*.lean`. Each prints axiom dependencies. The script checks that every requested report is present and that the dependencies are contained in the set consisting of propext, Classical.choice and Quot.sound. [CheckWide.lean](CheckWide.lean) covers the arithmetic comparison and recovery map. [CheckState.lean](CheckState.lean) covers the inventory rule and protocol experiment. These are author-side checks. External validation of a submitted reduction does not certify its unproved hypotheses.

## Wave-4 unified root reductions, 40% 1-bit Perron-Frobenius potential, and Cesàro log-average supply (29 December 2026)

Five additional strictly verified Lean 4.33.1 + Mathlib reductions (`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`, `OMA guard: ok`, zero `sorry`):

1. **[RootDoorRecurrence.lean](RootDoorRecurrence.lean)** (`oeis-a266191.R5`): standalone root reduction of the full permutation conjecture to seen-ray cofinal compatibility (`R2.H3`) and one-step legal door entry (`H2`), eliminating both odd-part `lim inf` hypotheses and explicit multipliers/radius bounds using unconditional seeds `1, 3 ∈ terms 0`, four-apart carry-redirect + `5 ↔ 13` / `7 ↔ 15`, Euler-theorem one-step door construction `door_of_high_joint`, and downward halving `drop_twos` (with `necessary`).
2. **[RootOneBit40.lean](RootOneBit40.lean)** (`oeis-a266191.R6`): standalone pure-`ℕ` analytic root reduction directly to class-wise `13^d` small-product supply and one-sided 1-bit `40%` (`2/5`) zero-bias with `12^(d - (r - 2)/8)` error via the exact integer Perron-Frobenius potential `w r = 11 * f0 r + 6 * f1 r` (`11^8 < 13 * 8^8`), bypassing byte-level 256-shift averaging, midpoint splits, and separate odd-coverage hypotheses.
3. **[SeenOneBit40.lean](SeenOneBit40.lean)** (`oeis-a266191.R2.H3.R2`): single-step direct alternative to `R2.H3.R1` (#400074) eliminating the `d/2` midpoint split and byte-level cumulative loss, relaxing 1-bit zero-bias from `49%` to `40%` (`2/5`) and error decay from `8^(d-j)`/`9^(d-j)` to `12^(d-j)`.
4. **[CesaroLogSupply.lean](CesaroLogSupply.lean)** (`oeis-a266191.R1.H1.R1.H1.R3`): elementary pure-`ℕ` Markov sibling of `R1.H1.R1.H1.R1` (#400372) eliminating the `5^d` large-odd cap and `2^d` valuation tail completely in favor of two class-wise Cesàro binary-length bounds (`≤ 15/4 * d = 3.75 * d` over `11^d / 3` blocks, with exponential slack above `log_2(11) ≈ 3.459`).
5. **[OddRadius8.lean](OddRadius8.lean)** (`oeis-a266191.R1.H2.R2`): shifted-copy-free, purely local radius-8 ray-transfer sibling of `R1.H2.R1` (#400984) directly under `R1.H2`, decoupled into class `1 mod 4` and class `3 mod 4` with `sharp_radius` and `necessary`.
6. **[RootQuarterCollision.lean](RootQuarterCollision.lean)** (`oeis-a266191.R7`): two-hypothesis standalone pure-`ℕ` analytic root reduction of the full permutation conjecture directly to `10^d` small-product supply (verbatim matching `R1.H1.R1.H1`) and a single 1-bit `≤ 25%` (`1/4`) forbidden-`11` collision bound (versus the stationary uniform fibbinary rate `(3 - √5)/4 ≈ 19.10%`) with `9^(d - (r - 2)/8)` error, using the sharp inequality `4^8 = 65536 < 65610 = 10 * 3^8` without state-splitting or Perron-Frobenius matrix weights.
7. **[MidQuarterCollision.lean](MidQuarterCollision.lean)** (`oeis-a266191.R2.H3.R1.H2.R2`): state-split-free sibling of `R2.H3.R1.H2.R1` reducing upper-half cumulative loss `R2.H3.R1.H2` (#400074) directly to decoupled class `1 mod 4` and class `3 mod 4` 1-bit `≤ 25%` (`1/4`) forbidden-`11` collision bounds with `9^(d - (r - 2)/8)` error.
8. **[UnconditionalDichotomy.lean](UnconditionalDichotomy.lean)** (100% unconditional, zero open hypotheses): proves the exact period-3 mod-4 law, sharp track exponential bounds (`a (3k + 2) ≤ 2^(k+1)`, `a (3k + 3) ≤ 3 * 4^k`, `a (3k + 4) ≤ 6 * 4^k`), elementary two-adic valuation bound `v2_pow_bound`, the unconditional class-1 odd-part vs. class-3 growth trade-off `(N - 2)/3 ≤ (U1 N).card * ((log_2 N + 1) * (log_2(B1 N * M3 N^2) + 2))`, and both halves of the dichotomy (`class1_infinite_of_subexponential_oddPart` and `finite_class1_forces_exponential_class3`).
9. **[MidLowQuarterCollision.lean](MidLowQuarterCollision.lean)** (`oeis-a266191.R2.H3.R1.H1.R2`) & **[ShiftQuarterCollision.lean](ShiftQuarterCollision.lean)** (`oeis-a266191.R1.H2.R1.H1.R2`), plus `r = 3` safety-margin upgrade to **[RootQuarterCollision.lean](RootQuarterCollision.lean)** (`oeis-a266191.R7`): empirical audit up to `N = 262,200` confirmed `P mod 16` uniformity and exact `r = 3` collision rate `0.250` (vs `0.160..0.204` for `r ≥ 4`). Exploiting unconditional zero-loss at `r = 2` (`f 3 = f 2`) and `5 * 4^6 = 20480 < 21870 = 10 * 3^7`, we upgrade `r = 3` from `25%` to `40%` (`5 * B ≤ 2 * T + C * 9^d`, 15 points above uniform) while keeping `25%` (`4 * B ≤ T + C * 9^(d - (r-2)/8)`, 5–8 points above uniform) for all `r ≥ 4` and exact base `10` / error `9`.
10. **[CesaroV2Tail.lean](CesaroV2Tail.lean)** (`oeis-a266191.R1.H1.R1.H1.R1.H2.R2`): pointwise-envelope-free sibling of `R1.H1.R1.H1.R1.H2.R1` (#403426) targeting `OMA.R_oeis_a266191_R1_H1_R1_H1_R1.H2` (merged #400372). Combines our unconditional elementary `v2_pow_bound` with Markov's inequality to eliminate all pointwise `2^(3^d)` caps completely in favor of two decoupled class-wise Cesàro odd-part bit-length sum bounds `≤ 18^d` (leaving an exponential `(18/11)^d` safety margin above the true `~ 3.46 * d * 11^d` sum).
11. **[ThirdMomentOddTail.lean](ThirdMomentOddTail.lean)** (`oeis-a266191.R1.H1.R1.H1.R1.H1.R2`): critical-exponent `p = 3` (`11^4 = 14641 < 20480 = 5 * 16^3`) cubic-moment Markov sibling of merged `R1.H1.R1.H1.R1.H1.R1` (#403797), reducing `R1.H1.R1.H1.R1.H1` to two decoupled class-wise cubic odd-value moment bounds `2 * ∑ x^3 ≤ 20480^d` (empirical ratios `0.0090` and `0.0614` at `d = 5`).
12. **[RootCesaroQuarterCollision.lean](RootCesaroQuarterCollision.lean)** (`oeis-a266191.R8`): standalone three-hypothesis pure-`ℕ` root reduction proving the full OEIS A266191 permutation conjecture directly from two class-wise Cesàro binary-length averages (`≤ 3.75 * d` over `11^d / 3` blocks) plus our single state-split-free 1-bit forbidden-`11` collision bound (`≤ 40%` at `r = 3`, `≤ 25%` for `r ≥ 4`) — eliminating all product-supply counting, `5^d` caps, `padicValNat 2` tails, Perron-Frobenius weights, prefix state-splitting, and byte-level 256-shift averaging simultaneously.
13. **[ConcreteSeedCompatibility.lean](ConcreteSeedCompatibility.lean)** (`oeis-a266191.R4.H1.R1`): targets newly merged `R4.H1` (#403770). Eliminates the unknown liminf bound `M` and residue-class quantifier completely, reducing odd-part non-divergence to cofinal fibbinary compatibility of just the two concrete base seeds `u = 1` (`IsFibbinary (a (m+2) * a (m+3))`) and `u = 3` (`IsFibbinary (3 * (a (m+2) * a (m+3)))`).
14. **[Radius8DoorTransfer.lean](Radius8DoorTransfer.lean)** (`oeis-a266191.R4.H2.R1`): targets newly merged `R4.H2` (#403770). Upgrades cofinal compatibility of `x` to its full even dyadic ray via `force_hit`, constructs arbitrarily late one-step legal doors for `y` via Euler's theorem, and decouples `R4.H2` into one-step door visits plus `R2.H3` seen-ray cofinal compatibility.
15. **[LinearMomentModerateTail.lean](LinearMomentModerateTail.lean)** (`oeis-a266191.R1.H1.R1.H1.R2.H1.R1`): targets newly merged `R1.H1.R1.H1.R2.H1` (#402624). Uses linear first-moment Markov (`11^2 = 121 < 144 < 176 = 11 * 16`) to reduce the moderate odd-value tail to decoupled class-wise linear odd-value sums `≤ 144^d`.
16. **[LinearMomentExtremeTail.lean](LinearMomentExtremeTail.lean)** (`oeis-a266191.R1.H1.R1.H1.R2.H2.R1`): targets newly merged `R1.H1.R1.H1.R2.H2` (#402624). Uses `256^(d+2) * (Nat.log 2 u + 1) ≤ (8*d + 17) * u` to reduce the extreme binary-length tail to decoupled class-wise linear odd-value sums `≤ 2000^d` (a `(2000/121)^d ≈ 16.5^d` exponential safety margin above linear growth).
17. **[DecoupledLinearOddEnvelope.lean](DecoupledLinearOddEnvelope.lean)** (`oeis-a266191.R3.H1.R1.H2.R1`): targets newly merged `R3.H1.R1.H2` (#403771). Decouples the quadratic adjacent odd-product envelope at odd winners into independent class `1 mod 4` and class `3 mod 4` linear odd-part envelopes along the three modulo-3 tracks.
18. **[Class1ShiftQuarterCollision.lean](Class1ShiftQuarterCollision.lean)** (`oeis-a266191.R2.H1.R1.H1.R1`) & **[Class3ShiftQuarterCollision.lean](Class3ShiftQuarterCollision.lean)** (`oeis-a266191.R2.H2.R1.H1.R1`): target newly merged `R2.H1.R1.H1` (#403792) and `R2.H2.R1.H1` (#403794). Collapse class-decoupled shifted-copy ray closure inside `1 mod 4` and `3 mod 4` to two state-split-free hypotheses each (`10^d` class supply + sparse 1-bit `11`-collision bound `≤ 40%` at `r = 3`, `≤ 25%` for `r ≥ 4`).
19. **[Class1DoorPropagation.lean](Class1DoorPropagation.lean)** (`oeis-a266191.R2.H1.R1.H2.R1`) & **[Class3DoorPropagation.lean](Class3DoorPropagation.lean)** (`oeis-a266191.R2.H2.R1.H2.R1`): target newly merged `R2.H1.R1.H2` (#403792) and `R2.H2.R1.H2` (#403794). Combine greedy downward closure (`drop_twos`) with Euler-theorem one-step legal doors (`door_of_unbounded_joint`) and `force_hit`, eliminating `x`, `t`, `v`, and radius `8` completely in favor of one-step-door-to-first-compatibility (`H1`) and single-stage-to-cofinal-compatibility propagation (`H2`).
