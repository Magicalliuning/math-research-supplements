# Actual shadows of antichains of bounded VC dimension

Liuning Peng · 29 December 2026 · AI-assisted research and Lean formalization.

We study [Zhao and Ge, Conjecture 4.1](https://arxiv.org/pdf/2611.24505#page=7). Write $r=d+1$, let $Q$ contain the union of the family, and let $H_j$ denote its actual shadow of order $j$. The family is a nonempty antichain of VC dimension at most $d$ and minimum size at least $r$, with $d\ge1$. Equality in the question allows the complete layer on a proper subset of the ambient ground set. The full question remains open here.

## Alternating paths forced by the two sides of a point cut

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Consider the [matching reduction](WidthMatch.lean) of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) at $x$ in dimension $d=k+1$. Write $L$ for the positive tails and $N$ for the negative members. Match $U\in R\subseteq L$ to distinct $f(U)\in N$ containing $U$. Say that a row is represented by a family if its trace on every test of at most $d$ points occurs in that family. The witness may vary with the test.

[**Least.path**](MatchPath.lean) proves that every used point of a least failure has an oversized matching with the following obstruction. Start at a tail not represented by $N$. After visiting $U$, a legal next step is any matched tail $V\subseteq f(U)$. One can reach a tail whose target is not represented by $L$. The path can have length zero. The same conclusion holds for every matching still over budget after deleting any of its pairs, assuming the lower-dimensional theorem.

Indeed an antichain of representatives available on both sides [has VC dimension at most $k$](TwoSidedTrace.lean) and its $k$-shadow lies in the point budget. Select the negative targets at a collection of matching indices and the positive tails elsewhere. [Matching.ac_iff](MatchChoice.lean) proves that the selection is an antichain exactly when the selected indices are closed under the indicated steps. In the absence of the path, the indices reachable from all possible starts would give such an antichain over budget.

[MatchEnds](MatchEnds.lean) bounds both ends explicitly. At the start, a set of at most $d$ points hits the gains of every negative extension. At the terminal target, a set of at most $d$ points hits every loss to a contained positive tail. In particular there are at most $d$ ordinary single-element exchange options at each of those ends. These restrictions are on the two indicated ends, which need not be one matched pair.

**Related source for the earlier block argument.** The implication from shattering among the outside labels of fibers shattering a fixed test to shattering their union, used in [BlockShatter](BlockShatter.lean), is also the slice observation in [Bai, §2](https://zenodo.org/records/25558364). The proof here is formalized for the charged families of the block criterion.

## Every point forces an excess with distinct negative extensions

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

This strengthens the necessary structure of a least failure in the [matching reduction](WidthMatch.lean) of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7). Fix any used $x$ and put $k=d-1$. Select the positive tails of a matching larger than the shadow budget at $x$, and pass to an [inclusion-minimal subfamily](CriticalTails.lean) $R$ with $|R|>|H_k(R)|$. Each $U\in R$ still has its own distinct negative target $f(U)$ strictly containing $U$, with both $U\cup\{x\}$ and $f(U)$ actual members.

* The excess is exactly one. After leaving out **any** one matched pair, [CriticalFaces](CriticalFaces.lean) matches all $k$-faces bijectively to the remaining tails containing them. Their distinct negative targets contain those same faces.
* For every $s$-set $P$ contained in some tail, $0\le s\le k$, the [link in $R$](CriticalStar.lean) is strictly larger than its own $(k-s)$-shadow. It must therefore shatter $d-s$ points by lower-dimensional induction (with order zero handled directly). At least $2^{d-s}$ distinct negative targets contain $P$.
* Take a shattered $d$-set $T$ of $R$. [CriticalTrace](CriticalTrace.lean) finds a proper trace $P\subsetneq T$ absent from all members avoiding $x$. All possible negative extensions of a tail with this trace must gain a point of $T$. At least $2^{d-|P|}$ distinct negative targets have traces strictly above $P$.
* [**Least.paired_test**](CriticalCollision.lean) forces a collision. Take a trace containing $P$ of maximum size among those enlarged by a matched extension. The enlarged trace already occurs on another positive tail. By maximality its own target keeps that trace. Thus two distinct negative targets agree on $T$ while their matched positive traces are strictly ordered. The positive tails have a reverse difference outside $T$, and both negative differences are outside $T$.

These conditions apply simultaneously at each used point. The matching can differ with the point.

## Subtracting lost shadow faces from the joint Hall test

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**Descent.conjecture_iff_corrected**](CutLossSum.lean) improves the numerical test below for [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7). For any candidate selection $G\subseteq F$ the new allowance is at least as large. The choice of a successful selection for every tight family is still open.

At $x$ let $S$ consist of the tails of members of $G$ containing $x$. Keep those tails and every negative row not containing one of them. Call the resulting projected antichain $C_x$. Write $\ell_x$ for the number of $d$-faces avoiding $x$ that no member of $C_x$ covers.

The [exact identity](CutAccount.lean) for a tight family gives

$$\text{cut capacity at }x-b_x=\ell_x+|H_d(C_x)|-|C_x|.$$

In a least failure the [last difference is nonnegative](CutResidue.lean). It is positive whenever $C_x$ contains a member larger than $d$, except possibly when $S$ is the whole positive link and $C_x$ is a complete extremal layer. Put $a_x=1$ in the certified positive case and $a_x=0$ otherwise. This handles the projected members of size exactly $d$ separately.

In the joint test, replace the allowance $n$ by $\sum_x\max(1,\ell_x+a_x)$. [CutCorrection](CutCorrection.lean) proves the resulting lower bound at a least failure. The sum of the losses has a [direct expression using original incidences](CutLoss.lean). A face $T$ contributes for $x\notin T$ exactly when **all** original members $B$ containing $T$ are rejected at $x$. A positive $B$ is rejected if $B\notin G$, a negative one if $x\in J_G(B)$. This accounts for overlap. The earlier equitable quotient preserves the uncorrected capacity. The face loss must be checked on the actual selected cut.

## Exact aggregation of the Hall cuts and a joint numerical test

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**Descent.conjecture_iff_joint**](ClassGlobal.lean) reduces both parts of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) to one aggregate bound. Let $n=|\bigcup F|$ and $d\ge3$. For a selected subfamily $G\subseteq F$ define
$$J_G(B)=\{x:\exists A\in G,\ A\setminus B=\{x\}\}.$$
It suffices, and is necessary, that each minimal tight admissible family admit a selection with
$$\sum_{A\in F\setminus G}|A|+\sum_{B\in F}|J_G(B)|<d|H_d(F)|+n.$$

In a layer take $G=F$. At a least failure the [reverse weak inequality](ClassSum.lean) holds for every $G$. At each point $x$ the positive tails of $G$ give a Hall cut. The sum counts a negative row once per distinct point $x$ through which it is reached. Multiple witnesses for the same $(B,x)$ contribute just once. The matchings at different points may overlap. Establishing the required selection in general remains open.

### Merging classes without losing the cut obstruction

The transfer-class idea was prompted by [ivillar's A224168 proof](https://github.com/lefttosolve2/open-math-agents/blob/36cbb3baebc6a86367ea94a1370d1c741461e5f4/proofs/oeis-a224168.lean). For general linear-program reduction by equitable partitions see [Grohe, Kersting, Mladenov and Selman](https://arxiv.org/abs/1307.5697). We give a separate finite counting proof for Hall cuts.

Require every vertex of a class to have the same number of neighbors in each opposite class, on **both** sides. Replace a chosen left set and its right neighborhood by their within-class densities. [Counting edges](ClassEdges.lean) shows the left density never exceeds the right density across an edge. [Thresholding at a common level](ClassAverages.lean) and summing proves that some whole-class cut has at most the original capacity. Thus [minimum capacity and maximum deficiency](ClassCapacity.lean) are preserved exactly. [ClassQuotient](ClassQuotient.lean) computes them with class multiplicities and class adjacencies alone.

[ClassPoint](ClassPoint.lean) specializes the result to the singleton-difference graphs, and [ClassProfile](ClassProfile.lean) gives a canonical choice of labels from the actual neighborhoods and point budgets. The total budget is exactly $d|H_d(F)|$. A least failure forces **each** point's cut to exceed its own budget by at least one.

## A single matching bound is equivalent to the full conjecture

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

At a used point $x$ form the bipartite graph from members containing $x$ to those avoiding $x$. Join $A$ to $B$ exactly when $A\setminus B=\{x\}$. Let $b_x$ count the actual $d$-faces containing $x$.

[**Descent.conjecture_iff_matching**](WidthMatch.lean) proves that [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7), with the full equality case, is equivalent to finding **one used point** where the maximum matching size is at most $b_x$ in every minimal tight admissible family of dimension parameter $d\ge3$. In a complete layer the bound holds at every point by complementation. Proving existence in general remains open here.

### Why a least failure needs more than the budget at every point

Delete $x$ from every member, obtaining the family $P$ of distinct projections. By incomparability its cardinality has not changed. The [equivalent width test](WidthSharp.lean) asks for a single point where $P$ contains an antichain of size at least $|H_d(P)|$. In a least failure **every** such antichain at **every** used point is strictly smaller.

To prove this, let $C$ be an antichain meeting the threshold. Remove its members of size exactly $d$. They use disjoint shadow faces, so a nonempty remainder must be a layer by [the smaller total size](WidthSupport.lean). That layer would force the original support to be too small for two interior ranks. Thus [the whole projected shadow occurs in $P$](WidthFloor.lean). All these $d$-sets must be positive tails. Every $d$-set shattered by the negative side would now also be shattered by the positive side, violating the VC bound. The negative side therefore [drops one dimension](WidthLift.lean) and is itself forced to be a layer, again contradicting the two interior ranks.

Given any selection $S$ of positive tails, take those tails and all negative rows that are not their neighbors. They form an antichain in $P$. The strict width bound gives [the strict Hall inequalities](WidthCut.lean)
$$|S|+b_x<|L_x|+|N(S)|,$$
where $L_x$ is the full positive link. Adding $|L_x|-b_x-1$ dummy targets to the graph and applying [Mathlib's finite Hall theorem](WidthHall.lean) produces at least $b_x+1$ disjoint pairs. The matchings for different points need not be disjoint from one another.

## Simultaneous shortening and all singleton differences at a least failure

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**Descent.conjecture_iff_no_barrier**](LeastAnchor.lean) is an equivalent reduction of the full [Zhao–Ge Conjecture 4.1](https://arxiv.org/pdf/2611.24505#page=7). The new conditions below hold together in one reduced family. They are necessary constraints in the descent, not an exclusion of that family.

Minimize the dimension of a failure, the number of used points, then the sum of member sizes among the minimal tight failures. [LeastFailure](LeastFailure.lean) proves existence of this choice in the original finite ambient type. At a point $x$ call $A\ni x$ free if $A\setminus\{x\}$ is contained in no other member. Shorten any nonempty selection of free members at $x$. [DropRows](DropRows.lean) preserves the count, minimum size and antichain condition, and the shadow can only shrink. [DropSupport](DropSupport.lean) rules out a complete layer after shortening. Indeed the shadow would be unchanged, and another layer member through $x$ would be contained in a shortened member's original set.

Thus the VC bound must fail after **every** such simultaneous shortening. [DropCube](DropCube.lean) gives the exact certificate. There is a $d$-set $T$ away from $x$, shattered both by the untouched positive tails and by the union of the old negative members and the moved tails. [DropRelays](DropRelays.lean) extracts a trace missing on the old negative side that is shared by a moved row and an untouched positive row.

In particular, at **each used point** $x$, the family
$$\{A\setminus\{x\}: A,B\in F,\ A\setminus B=\{x\}\}$$
[shatters a set of size $d$](DropBlocked.lean). This follows by moving every free member. If there are no free members, strictness on the subfamily avoiding $x$ and the lower-dimensional conjecture force the same conclusion. The singleton differences here may join equal or unequal ranks. At some proper trace $P\subsetneq T$, all corresponding alternative extensions must introduce a point of $T\setminus P$.

Finally, in every member there is a nontrivial cut with strict projection excess on **every** cross pair. The earlier simultaneous-pattern obstruction can avoid both endpoints, including on the double coordinates. This uses induction in dimension and the connected-member theorem. The remaining task is to contradict the joint conditions or exhibit a genuine failure.

## Reducing to antichains with no suitable proper projection

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**High.conjecture_iff_no_core**](BlockScope.lean) gives an equivalent form of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7). It suffices to exclude minimal tight residual families having the hitting-set obstruction above and no cut of the following kind.

* Take a nonempty proper subset $E$ of the actual support. The distinct traces on $E$ must form an antichain.
* For any such trace $U$ with $|U|+2<d$, require only that the family $\{A\setminus E:A\in F,\ A\cap E=U\}$ have VC dimension at most $d-|U|$.

There is no restriction on distances between trace sizes. The [proof](BlockMixed.lean) descends on the number of used points, possibly reducing the dimension. The outside fibers and the families of inside traces attached to each outside test occupy strictly smaller supports. Thus the required numerical bounds follow in that descent. The original ambient type never changes.

In dimension three the second condition is vacuous. [**solves_three_iff_no_projection_core**](BlockScope.lean) reduces the whole dimension-three problem, including equality, to excluding residual families whose projection onto **every nonempty proper subset** of the support contains a strictly comparable pair.

Equivalently, for every nonempty proper deletion set $D$ there must be members $A,B$ with $A\setminus B\subseteq D$ but $B\setminus A\not\subseteq D$. [**Core.crossing**](BlockSimple.lean) proves the same obstruction in all dimensions whenever $|D|\le7$. Indeed, a trace with remaining target $j=d-|U|\ge3$ has outside fiber of minimum size $j+1$ on at most seven points, so every complement has size at most $j$. These are necessary conditions on the reduced family.

## A fixed number of points in a block forces strictness

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Assume the hypotheses of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7). Suppose each member meets $E$ in exactly $k$ points, with $k\ge1$ and $k\ge d-2$. If any member also uses a point outside $E$, [**High.fixed_intersection_strict**](BlockLayer.lean) proves $|F|<|H_d(F)|$. There is no symmetry assumption on either block. In dimension three this includes any set meeting every member exactly once.

More generally let the distinct traces $U=A\cap E$ form an antichain with $|U|\ge d-2$. If $|U|<|V|$ assume $|U\setminus V|\ge\min(d-1,|U|-2)$, with natural subtraction. [**High.projected_antichain_strict**](BlockLayer.lean) proves strictness if some member meets both sides. In particular at $d=3$ the separation requirement is automatic when all traces have size at most four.

### Counting in two directions

For each trace $U$ put $G_U=\{A\setminus E:A\cap E=U,\ A\in F\}$ and $s=\max(0,d-|U|)$. The [fiber bound](BlockSection.lean) uses $H_s(G_U)$ and all the shattered sets of $G_U$ of order greater than $s$, with strict slack if any of the latter occur.

Fix an outside test $T$ and put $j=d-|T|$. Every contributing $U$ has size at least $j$. At size greater than $j$, its fiber shatters $T$. If this collection of larger traces shatters $S$, then $F$ shatters $S\cup T$, so the collection [has VC dimension at most $j$](BlockShatter.lean). By cross-rank separation at least $j-1$ its cardinality is bounded by its $j$-shadow. The smaller contributing traces of size $j$ are disjoint from that shadow by incomparability. Adjoining $T$ [pays for all the contributions](BlockCount.lean) with distinct actual $d$-faces.

If there is no higher shattered test in any fiber, take a member crossing the cut and retain one more of its outside points than the fiber order. Its resulting $d$-face has a proper subset of its original inside trace. [This face was unused](BlockStrict.lean), proving strictness in the remaining case.

## Correcting the order-two shadow bound by high shattered sets

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Let $s=0,1,2$. For an antichain $G$ of minimum size at least $s+1$ put $D_s(G)=\{T:G\text{ shatters }T,\ |T|>s\}$. [**High.avoid_point**](HighPairs.lean) gives, for any used point $i$,

$$|G|\le |H_s(G)|+|\{T\in D_s(G):i\notin T\}|.$$

There is **no VC hypothesis**. The simpler bound using all of $D_s(G)$ is strict when this family is nonempty. We extend the low-dimensional section proof in [Zhao–Ge, Appendix A](https://arxiv.org/pdf/2611.24505#page=9). [The high terms split](HighSets.lean) between projection and the double section. [The marked pair argument](HighMarked.lean) keeps these terms at each recursion. Projecting first at $i$ preserves the number of antichain members and discards all shattered sets through $i$.

For a family in the original problem with $d=3$, let $L_x$ be the link of $x$ and $N_x$ the family of members avoiding $x$. [**High.collision_budget**](HighLink.lean) bounds the increase of the excess $|F|-|H_3(F)|$ from $N_x$ to $F$ by the number of triples avoiding a prescribed point $i$ that are shattered by $L_x$ and contained in a member of $N_x$. In a minimal tight family every used $x$ therefore has such a triple for **each** $i$. The opposite section $N_x$ cannot shatter that triple, since adjoining $x$ would violate the original VC bound.

## Hitting only the differences below d-1, in every dimension

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.retained_shadow**](LocalInduction.lean) proves both parts of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) under the following sufficient condition. There is a set $Z$ with

* $|A\setminus Z|\ge d-1$ for every $A\in F$,
* $Z\cap(A\setminus B)\ne\varnothing$ whenever $A,B\in F$, $|A|<|B|$ and $|A\setminus B|<d-1$.

The bound uses the actual $d$-shadow and equality gives a full layer on its own support. The number of ranks and the size of $Z$ are unrestricted. In particular one may meet all such differences with two points. By [necessary_concentration](LocalInduction.lean) a nonlayer failure forces **every** such hitting set to contain all but at most $d-2$ points of some member, hence at least three of its points.

Under the stronger hitting condition with threshold $d$ and the same outside requirement, [**protected_gap_one**](LocalInduction.lean) proves that $d\ge2$ and $|H_d(F)|\le |F|+1$ force a complete layer on the actual support with at most one omission. This proves the induction hypothesis needed by [Retained.step](LocalLower.lean) at all dimensions.

### Expansion used to close the induction

For any antichain with sizes $r$ or at least $r+m$, $m\ge1$, with a member larger than $r$, suppose every $r$-face has link width at most $w\le r+m$. Width counts points outside the face occurring in any member containing it. Then [upper_expansion](TopExpansion.lean) proves

$$|F|+\binom{r+m}m\le |H_r(F)|+\binom{w}m.$$

Indeed on the larger members $G$ the [local Lubell estimate](TopRatio.lean) gives $|G|\binom{r+m}m\le |H_r(G)|\binom wm$ by factoring off $m$ elements in the binomial weights. Also $|H_r(G)|\ge\binom{r+m}m$. Incomparability permits restoring the $r$-members on both sides. These estimates need no VC bound.

For $r>d\ge1$ and support of size at most $r+d$, take $m=1,w=d$. The $r$-shadow has VC dimension at most $d$ by the empty trace, so the uniform theorem gives [**top_expansion**](TopGap.lean), $|H_d(F)|\ge |F|+r+1-d$ if any member is larger than the minimum rank $r$. In the local induction step [the support bound](LocalLower.lean) now excludes all mixed ranks at gap at most one. Uniform stability completes that step.

## Dimension three with a hitting condition only on singleton differences

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

For an antichain $F$ write
$$Z=\{x:\exists A,B\in F,\ |A|<|B|,\ A\setminus B=\{x\}\}.$$
If every member contains at least two points outside $Z$, [**singleton_hit_three**](LocalLower.lean) proves the actual-shadow inequality and the full equality classification of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) for $d=3$. One can also take any larger $Z$ with the same two-point condition. Differences of size two need no restriction. There is no bound on the support, the number of layers or the cardinality of $Z$.

### Joining local supports

For the general induction step put $d=k+1$, $k\ge2$. Consider an exchange layer of rank $s>k$ on $s+k$ points with at most one omission. [NearComplete.window](LocalWindow.lean) gives, among any $k+2$ points of that support, a set of $k+1$ points carrying every nonempty trace. If a set is missing, include two of its points and exclude another. This makes its trace replaceable by a single exchange.

Consequently [near_swap_cover](LocalBridge.lean) bounds the number of points of that support missed by a pair of members taking opposite values at the same endpoint by $k+1$. Otherwise those members also give the two empty traces and the VC bound fails. A second near-complete exchange sharing the endpoint has a lift missing two of any three additional points. Thus if the new endpoint lies outside the first exchange support, fewer than $k$ points of the first support can be absent from the second. See [overlap_exchanges](LocalSupport.lean).

Since the first support has at least $k$ ordinary points, one can now rotate through a shared ordinary point. [LocalFrame.global](LocalGlobal.lean) propagates this identification across every shared shadow face, including faces without ordinary points. A member below the predicted rank would differ on its smaller side from a larger exchange lift by a single ordinary point. This gives [LocalFrame.lower](LocalLower.lean), the bound $|\bigcup F|\le |A|+d$ for every member in the local induction step. The earlier one-middle-rank theorem finishes the minimal tight case. The step uses the protected one-unit stability theorem one dimension below, available unconditionally at dimension two.

## When two exchanges in the shadow force a joint member

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

In dimension three consider a minimal tight family for [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7). Let $Z$ contain every singleton difference point on the smaller side of a cross-rank pair. Assume each member has at least two points outside $Z$. Call these points ordinary.

[**three_shadow_pair**](LocalFaces.lean) proves the following implication. If two distinct ordinary points $x,y$ have two distinct common pairs in their triple-shadow links, a member contains $x,y$ and a third ordinary point. The converse follows from [two_swaps](LocalFrame.lean). The statement concerns the actual shadow, so observed triples through $x$ and through $y$ may initially have unrelated witnesses.

For $d=k+1$, $k\ge2$, the same result holds in the [local induction step](LocalFrame.lean) with a one-unit exchange allowance, under the dimension-$k$ stability hypothesis for protected families. The [exchange support](AvailablePair.lean) has at least $k$ ordinary points. Otherwise at least two sets of the near-complete exchange layer would be entirely inside $Z$, and no lift of either would have enough ordinary points.

Choose two ordinary points $u,v$ in that support. The near-complete layer gives members containing $x,u,v$ and $y,u,v$. The [exclusion of outside points](LocalOutside.lean) now puts both $x,y$ in the exchange support of $u,v$. [Lifting back](LocalTurn.lean) proves the claim. [LocalFrame.move](LocalMove.lean) shows the union of all members through a pair stays the same after moving to any other ordinary pair in this union. This is local propagation within one support. Comparing different supports that share just one ordinary point requires a further argument.

## Hitting short differences while leaving enough points in every member

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.protected_shadow**](ShieldedEquality.lean) proves both conclusions of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) when some set $Z$ satisfies the following two conditions.

* Every member has at least $d-1$ points outside $Z$.
* If $|A|<|B|$ and $|A\setminus B|<d$, then $Z$ meets $A\setminus B$.

There is no bound on $|Z|$. In particular any two-point hitting set suffices under the original minimum-size assumption. These conditions allow one-point differences, so they cover cases beyond a uniform distance bound.

Keep the points of $Z$ until the end of the section recursion. [ShieldedTraces](ShieldedTraces.lean) checks that a retained set containing $Z$ cannot display an offending rank increase. Once only points of $Z$ are retained, an offending smaller row would have lost both its $d-1$ outside points and a point of $Z$. This is too many. Thus all pairs of points outside $Z$ satisfy the projection bound, and the hypothesis descends on their exchange families.

In a minimal tight family any such pair with a common shadow exchange has a complete exchange layer by induction. [ShieldedPairs](ShieldedPairs.lean) first fixes the rank of all members containing that pair. To compare ranks across a common $d$-face, use a pair of outside points, one in each member. Exchange lifts over a common $(d-1)$-face link the two members even if the pair itself does not co-occur. This yields [uniformity by tightness](ShieldedEquality.lean).

The further [**Retained.bound**](ShieldedLast.lean) needs the hitting property only for differences of size below $d-1$. It gives the one-unit estimate on projections retaining $Z$.

## Both conclusions at cross-rank distance d-1 in every dimension

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.last_distance_shadow**](LastAll.lean) proves both parts of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) under the sole extra hypothesis

$$|A|<|B|\quad\Longrightarrow\quad |A\setminus B|\ge d-1.$$

There are no bounds on support size, the number of ranks or intersections within one rank. Equality gives the full layer of some rank $r>d$ on $r+d$ used points. Any nonlayer failure must have unequal sizes with $1\le |A\setminus B|\le d-2$ on the smaller side. Those closer pairs remain open here.

### One-unit stability

[**FieldProof.gap_one_full_distance**](GapOneInduction.lean) proves that, for $d\ge2$, under the stronger separation $d$ the condition $|H_d(F)|\le |F|+1$ forces a complete layer on the actual support with at most one omission. In particular [**uniform_gap_one**](GapOneInduction.lean) applies to uniform families, for which the separation condition is vacuous. Compare the exact equality classification of [Zhao and Ge](https://arxiv.org/abs/2611.24505).

### Common proof

Write $d=k+1$ with $k\ge2$. Use the earlier dimension-two gap-one classification to start the induction. [NearCutGeneral](NearCutGeneral.lean) treats two settings together. In the stability theorem the original gap is at most one and projection has no extra allowance. In the main theorem pass to a minimal tight family with gap zero and use the one-unit projection estimate below. In either setting every nonempty proper subfamily is strictly smaller than its shadow. The number of exchange faces in the shadow at a pair exceeds the number of member exchanges by at most one.

At each co-occurring pair there are two shadow exchanges, at least, since deleting one member can remove at most one shadow face. The [exchange family](NearSupportGeneral.lean) inherits full separation for dimension $k$ and is therefore a complete layer with at most one omission by induction.

[NearOutside](NearOutside.lean) excludes points of a joint member outside this exchange support. Such a point would spend the entire one-unit allowance and force the exchange family to be complete. The unique extra exchange face gives two shadow faces by adjoining either endpoint. At least one of these has a second containing member. It cannot contain both endpoints by uniqueness and incomparability, and the [crossed trace bound](TwoGapLayer.lean) excludes the other possibility.

Two points of the exchange support still occur on a common exchange lift. This [propagates the support](NearPropagation.lean) across every pair within it. Since every nontrivial split of the family has a shared shadow face, this support with the endpoints restored is [the entire set of used points](NearGlobal.lean). Each member is within one point, on the smaller side, of a lift of the common exchange rank. Separation forces the sizes to agree. All shadow faces on the support are present, so cardinality gives the required number of omissions.

## The empty trace pays the entire projection excess at separation d-1

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Let all sizes be at least $d\ge1$ and suppose $|A\setminus B|\ge d-1$ for every two members with $|A|<|B|$. For **any** set of retained coordinates $Q$, [**FieldProof.single_credit**](AllTraceGap.lean) proves

$$\#(F|_Q)\le \#\big((H_d(F)|_Q)\cup\{\varnothing\}\big)$$

provided only the projected family has VC dimension at most $d$. This estimate does not require incomparability. In particular when the shadow already has the empty trace on $Q$ there is no extra unit.

At $z\in Q$ restrict the positive link to the rows projecting to traces also realized without $z$. Its distinct traces give exactly the double section, of VC dimension at most $d-1$. This link retains separation $d-1$, so the full-distance projection theorem applies at that smaller dimension. Every projected $(d-1)$-face of the link lifts with $z$ in the original shadow. For the other lift choose a negative witness. If it is at least as large as the positive witness, it has one more available point outside $Q$. If it is smaller, it has at least $d-1$ points outside $Q$ by separation, enough for any nonempty trace. See [TraceLink](TraceLink.lean). Adjoin the empty trace once. Ordinary projection preserves this enlarged target, and summing the two section bounds proves the claim.

## Dimension three with any number of ranks at cross-rank distance two

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.far_three_shadow**](NearExchangeRanks.lean) proves both parts of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) in dimension three under the single additional condition

$$|A|<|B|\quad\Longrightarrow\quad |A\setminus B|\ge2.$$

There is no restriction on support size, number of ranks, number of larger members or intersections within a rank. In particular any failure in dimension three must have two members of different sizes with exactly one point of the smaller outside the larger. The case allowing such pairs remains open here.

### Proof

[FarMarked](FarMarked.lean) proves that on **any** retained coordinate set $Q$ the number of distinct member traces exceeds the number of shadow traces by at most one. When every used singleton is a shadow trace, mark the missing pairs. Above a marked pair the rows are still an antichain since they must already be original members. The marked Sauer bound pays for everything except the empty set.

Otherwise let $z$ be a missing singleton and let $D$ consist of traces admitting both values of $z$, with $z$ removed. Each member through $z$ loses at most one point under projection. [FarProjection](FarProjection.lean) shows that two strict inclusions of such projected members would violate cross-rank distance two. Hence $D$ has no square. Its members have size at least two and each of its pairs is paid for by the corresponding double section of the shadow.

For any strict inclusion $X\subsetneq Y$ in $D$, every point of $X$ is paid for as a singleton in that shadow section. Indeed a lift of $X$ loses at least two points along the chain $X,Y,Y+z$, and a lift of $X+z$ loses at least one. If $D$ is an antichain the dimension-two bound applies. Otherwise, equality at one above the required bound would strongly shatter a paid pair inside $X$, producing a square. Thus [MissingSingleton](MissingSingleton.lean) allows deleting $z$ without increasing the required allowance. Induct on $|Q|$.

In a minimal tight family, apply this estimate after deleting any co-occurring pair. The [gap-one classification](AllGapOne.lean) gives a complete exchange layer, possibly with one omission. Each other point of a joint member is on two distinct exchange edges of the shadow by tightness, so [all such points lie in the exchange support](FarThreeBound.lean). A lift of the layer can be chosen to miss at most one point of the smaller of it and the joint member. Their sizes must therefore agree. Tightness connects the members across every rank cut by a shared triple. This gives uniformity, and the uniform theorem and saturation finish the proof.

## Two smaller members with exponentially many common larger neighbors

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Put $k=d-1$ and suppose $|A\setminus B|\ge k$ whenever $|A|<|B|$. With all sizes at least $m>d$, [**FieldProof.few_close_lower**](LastDistance.lean) proves both conclusions of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) if at most $m-k$ members $A$ have a strictly larger neighbor $B$ with $|A\setminus B|=k$. There is no limit on the number of other members.

A separate [**partner_shadow**](LastDistance.lean) criterion is the contrapositive of the following necessary condition. A nonlayer failure requires distinct $A,B$ with $|A|\le|B|$ and $|A\setminus B|\le d$, and at least $2^k$ different members $C$ of size greater than $|B|$ such that

$$|A\setminus C|=|B\setminus C|=k,\qquad |(A\cap C)\setminus(B\cap C)|=1.$$

Indeed the earlier pattern has exactly $k$ double coordinates $I$. Inside a negative trace $X$, the negative witnesses belonging to different points must be distinct. Otherwise those two coordinates together with $I$ would be shattered. [PatternLow](PatternLow.lean) counts these witnesses together with the row supplying $X$.

Now choose a smallest such negative row $A$ with trace $X$. Among the points of $X$, choose $i$ maximizing the number of traces missing it that support all patterns on $I$. Its negative trace $Y$ must contain $X\setminus\{i\}$. Otherwise a further missing point $j\in X$ gives a strictly larger class of omitted traces, since shattering $I\cup\{i,j\}$ is forbidden. See [ModePair](ModePair.lean). Take the corresponding row $B$. The positive traces $Y\cup\{i\}$ supply the $2^k$ larger rows. The separation bound [forces their intersections](ClosePartners.lean) with $A,B$ to be exactly $X,Y$.

## Exponentially many larger members under cross-rank separation

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Suppose all members have size at least $m>d$ and $|A\setminus B|\ge r$ whenever $|A|<|B|$. [**FieldProof.distance_cost**](DistanceCost.lean) proves both conclusions of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) if the number $u$ of members larger than $m$ satisfies

$$u<2^r+(2^r-1)(m+1-r).$$

For instance, separation two allows $u\le 3m$ for any number of ranks. For $r\ge d$ the earlier difference theorem needs no count hypothesis.

Use a simultaneous pattern $Q,I$ as below and write $t=|I|$. Then $r\le t<d$ and $|Q|+t\ge m+1$. Each of the $2^t$ traces on $I$ occurs among the larger members. If $J\subseteq I$ omits fewer than $r$ points, the negative witnesses for every $x\in Q$ must also be larger members. Otherwise a positive witness with the same $J$ would violate the separation. On this one slice, every coordinate of $Q$ can therefore be varied on its own. The constant and the coordinates are independent, giving at least $|Q|+1$ larger members in the slice. See [PatternSlices](PatternSlices.lean).

[PatternSum](PatternSum.lean) counts at least $2^r-1$ such slices, giving $u\ge 2^t+(2^r-1)|Q|$. The stated threshold follows by $2^t-2^r\ge(2^r-1)(t-r)$.

## Local exchange and extension tests for all ranks

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

For each pair of members $A,B$ with $n=|A|<|B|$, put $u=|A\setminus B|$. Only pairs with $u<d$ enter the following tests. Each of these three conditions, imposed separately, suffices for both conclusions of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7).

* [**extension_test**](ModeCriteria.lean) requires each $(|A\cap B|+1)$-subset of $B$ to lie in fewer than $2^u$ members of size greater than $n$.
* [**overlap_test**](ModeCriteria.lean) requires at most $u$ other members of size greater than $n$ to share at least $n$ points with $B$.
* [**local_moves_shadow**](ModeCriteria.lean) allows a fixed exempt point $z$. On each $(n+1)$-set $D\subseteq B$ avoiding $z$, at most $u$ points $i\in D$ can have $D\setminus\{i\}$ contained in a member of size greater than $n$ missing $i$. For adjacent sizes $m,m+1$, $D=B$ and these are exactly the points that can be exchanged for a different upper member.

The proof uses [the simultaneous pattern](ModeState.lean). At its negative trace of minimum guaranteed size take $A$, and at the positive trace with all earlier bits present take $B$. With $t$ earlier bits there is a set $D\subseteq B$ of size $n+1$ supporting $t+1$ distinct moves, where $u\le t<d$. Dropping any one earlier bit uses a positive witness, and dropping the current bit uses a negative witness that must have more than $n$ points by incomparability. See [ActivePattern](ActivePattern.lean). Distinct moves require distinct neighbors. Varying just $u$ of the earlier bits gives the $2^u$ distinct extensions in [ModeCounts](ModeCounts.lean).

## Simultaneous patterns on the earlier double coordinates

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.failure_pattern**](ModeShadow.lean) strengthens the rank-increase obstruction below. In any nonlayer failure, after excluding any one specified point there are disjoint sets $Q,I$ in the remaining support, $Q$ nonempty and $1\le t=|I|<d$. For each $x\in Q$ there is an $X\subseteq Q\setminus\{x\}$, possibly depending on $x$. Write $n=|X|+t$.

* Some original member of size exactly $n$ has trace $X$ on $Q$.
* For **every** $J\subseteq I$, there is a member of size at least $n$ with traces $X,J$ on $Q,I$, respectively, and a member of size at least $n+1$ with traces $X\cup\{x\},J$.

All $2^{t+1}$ choices are witnessed by actual members for the same $X$. This is necessary, with no restriction on the occupied sizes. A [strict projection excess](ModeExcess.lean) gives the same pattern entirely inside the retained coordinates. In proving the original classification one must also treat exchange families. [ModeLift](ModeLift.lean) puts a restored endpoint into $I$ and avoids the other endpoint.

The [section invariant](ModeState.lean) keeps the smallest guaranteed rank, a witness attaining it, and witnesses of all patterns on the earlier double coordinates at that rank or above. An ordinary projection keeps this information. A double section takes the lower guarantee of its two sides and adjoins the new coordinate to the pattern set. At a point where this fails the lower guarantee on the negative side is already attained with no spare point.

## A difference condition only between ranks

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.cross_distance_shadow**](RiseShadow.lean) proves both conclusions of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) if

$$|A|<|B|\quad\Longrightarrow\quad |A\setminus B|\ge d$$

for members $A,B$. No condition is required on intersections within any one rank. This allows arbitrarily large members and an arbitrary number of occupied ranks. Under this difference condition, [**cross_distance_traces**](RiseShadow.lean) bounds the number of distinct traces on **every** coordinate set by the number for the actual shadow, even without incomparability and with minimum size $d$.

Here is a more local obstruction. For a nonempty set $Q$ of retained coordinates consider an integer $t<d$ such that for **each** $x\in Q$ there are original members $A,B$ satisfying

$$x\notin A,\quad Q\cap B=(Q\cap A)\cup\{x\},\quad |A\setminus Q|=t,\quad |A|<|B|.$$

The witnesses can depend on $x$. [RiseCriterion](RiseCriterion.lean) shows that any strict projection excess requires such a configuration inside the retained set. This is impossible under the displayed difference bound, since $A\setminus B\subseteq A\setminus Q$.

[Reservoir](Reservoir.lean) tracks the available points through repeated ordinary projections and double sections. After $t$ double sections, each remaining trace $X$ has a witness $A$ with $|X|+t\le |A|$. Every $Y\subseteq X$ of size at most $d-t$ is accounted for in the current shadow section whenever $d-|Y|\le |A|-|X|$. Projection preserves the rule. A double section can keep the smaller of its two witnesses unless the negative witness has no spare point. Precisely then the offending increase above can occur. The recursion terminates at VC dimension zero or an empty coordinate set.

[**failure_rises**](RiseShadow.lean) also handles equality. For $d\ge2$, in any nonlayer family at weak overflow every member admits a nontrivial split such that each cross pair can be avoided by such a $Q$. This needs no conjectural input. The same configuration in an exchange family [lifts](RiseLifting.lean) on the same coordinates at the next value of $t$.

## Two different losses at large overlaps in an arbitrary mixed family

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Fix a lower bound $m>d$ on member size. [**FieldProof.fixed_drop_shadow**](MobilePair.lean) proves both conclusions of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) if, for each member $A$, all other members $B$ with $|A\cap B|\ge m$ give the **same difference** $A\setminus B$. This difference may depend on $A$. The condition allows arbitrarily many large overlaps. At adjacent ranks $m,m+1$, it suffices to impose it only on members avoiding a fixed point. Equivalently, every upper member avoiding that point has at most one of its own points that can be exchanged to give another upper member.

More generally, in any nonlayer failure, for every specified point there is a nonempty coordinate set $Q$ avoiding it with the following property at **every** $x\in Q$. Three members have traces $U$, $U\setminus\{x\}$ and $V$ on $Q$, where $x\in U\cap V$, $V\ne U$, $|U|>m$ and $|U\cap V|\ge m$. This strengthens the two-trace obstruction below. [LiftObstruction](LiftObstruction.lean) proves that it lifts from an exchange family by adjoining either endpoint.

For the proof, [TracedRank](TracedRank.lean) retains the highest $s$ points in a common order and keeps all shorter rows unchanged. The distinct outputs remain independent for inclusion tests through order $d$ when the source has VC dimension at most $d$. Indeed a dependence using a long row would have an active row with largest minimum retained point. Its intersections with all the other active rows are recorded in the source, so the low moments determine its own coefficient. [ClipTransfer](ClipTransfer.lean) transfers this independence to a projected shadow by lifting all shortened rows to size $s$. In the application $s=m-1$ and the source is a one-coordinate double section in a minimal overfull projection. [ClipDouble](ClipDouble.lean) supplies the lifts, so two different double rows must collide in **every** common order. [SecondExchange](SecondExchange.lean) recovers the two distinct differences on actual members.

## An equivalent condition using intervals of lift sizes

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

On retaining the coordinates $Q$, each trace $X$ has an interval of permissible sizes, from $\max(d,|X|)$ to the largest size of an original member with trace $X$. A pair of deleted coordinates passes the test if the following process can reduce the projected family to at most the empty trace. At a used coordinate where the intervals of all incident traces have a common integer, remove those traces. Repeat with the remaining traces.

[**FieldProof.conjecture_iff_intervals**](IntervalBridge.lean) proves an equivalence for the original problem. For every minimal tight candidate in dimension at least three it suffices, and is necessary, that some member be connected by pairs passing this test. Finding this member in general is open here. The formal test excludes a subsystem in which every used point sees two conflicting intervals. This is equivalent to the deletion process by the interval intersection property and finiteness.

[IntervalPeel](IntervalPeel.lean) chooses a common size separately at each deletion. [IntervalTransfer](IntervalTransfer.lean) lifts each trace to the chosen size inside a preimage, and projects the inclusion row of that lift onto the actual projected shadow. The earlier successive deletion argument proves independence. Thus each passing pair has the projection bound. A complete layer passes at every pair.

For adjacent ranks $m,m+1$, [IntervalOverlap](IntervalOverlap.lean) gives the following necessary obstruction to strict projection excess. There is a nonempty $R\subseteq Q$ covered by upper members contained entirely in $R$. The same $R$ is the union of lower traces with no upper preimage. In dimension three, [**three_split_common**](IntervalBridge.lean) requires a split of every member of a nonlayer failure with this obstruction for every cross pair.

## An exponential restriction from distinct two-point covers

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Let $m>d\ge2$ and suppose all sizes belong to $\{m,m+1\}$. An unordered pair is a cover if every upper member meets it. Let $t$ count any collection of distinct such pairs and let $u$ count the upper members. [**FieldProof.Covers.failure**](CoverPacking.lean) proves that a nonlayer family with $|F|\ge |H_d|$ must satisfy both

$$t+3\le d,\qquad u\ge 2^t(2(m-t)+3).$$

Thus $d-2$ distinct covers suffice for both conclusions in every dimension $d\ge2$. A single cover suffices whenever $u\le4m+1$. In addition, [**two_covers_shadow**](CoverChain.lean) proves both conclusions when two distinct covers have a common endpoint, with no count assumption. One cover suffices if at most $2m$ upper members avoid one of its endpoints.

Indeed any nonlayer failure [descends](CoverLifts.lean) to a nonlayer failure of the exchange family at the first pair. Each upper exchange uses two distinct upper rows and has a lift avoiding either specified endpoint. Any other pair cover is inherited by using a lift at a point outside it. When the two covers meet, one of the remaining points covers the entire upper exchange rank, so the single-point theorem applies. Otherwise iterate and use the $2m+2$ theorem at the last step.

## Successively deleting all members through a point of one rank

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.peel_shadow**](RankPeeling.lean) proves both conclusions of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) whenever, until only one rank remains, one can repeatedly find a used point occurring in just one of the **current** ranks and delete every member containing it. The points need not have been restricted to one rank in the original family. [**Peel.rank**](RankPeeling.lean) also proves ordinary rational inclusion rank, allowing minimum size $d$ and requiring no antichain for this rank conclusion.

Equivalently, a nonlayer failure must contain a nonempty subfamily in which **each used point lies in two members of different sizes within the subfamily**. For two ranks this requires nonempty subfamilies, one of each size, with identical unions. See [MixedCore](MixedCore.lean). These are necessary conditions. The subfamily need not itself be a failure.

Here is the key change to the linear argument. It suffices to test the inclusion moments only at **shattered sets**, with arbitrary nonzero multipliers depending on rank and test. Let $x$ be a point used at one size and let $G$ be the remaining family. For $S$ shattered by $G$, the unweighted moment at $S+x$ must vanish. Otherwise take a smallest such $S$. All proper subtests containing $x$ have zero moment, so inclusion-exclusion supplies every trace on $S+x$ containing $x$. The other traces come from $G$. Thus $S+x$ is shattered and its weighted equation gives a contradiction since the rows through $x$ have a common multiplier. This transfers the required equations to $G$. See [PeelTests](PeelTests.lean) and [PeelInduction](PeelInduction.lean).

For equality choose a member $B$ of the last rank surviving this process. The chosen deletion points avoid $B$. Thus [the test argument still works](PeelTransfer.lean) on projections deleting any two coordinates in $B$, and [the exchange families inherit the deletion property](PeelTerminal.lean). Induction and the connected-member theorem finish the proof.

## Arbitrarily many ranks with one exceptional size

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.many_ranks_shadow**](ColorShadow.lean) proves both conclusions of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) under this sufficient condition. Except for the members of one chosen size, **each member contains a point that occurs only in members of its own size**. That point may occur in arbitrarily many members and may be chosen separately for every member. There is no restriction on the number of occupied ranks.

Equivalently call a point mixed if it lies in two members of different sizes. A nonlayer failure must have two members of different sizes each consisting entirely of mixed points. These are necessary conditions on the family itself.

Let $Q$ be the mixed points. Each point outside $Q$ determines a rank. [ColorMoments](ColorMoments.lean) allows a separate nonzero multiplier at each low test for every rank, or more generally for each color determined in this way. In a dependence, every low test using a point outside $Q$ vanishes even after an arbitrary reweighting by color. At a test $S$ inside $Q$, proceed by induction on its size and freeze the multipliers at $S$. The reweighted moments vanish on $S\cup Q^c$ by the VC bound. Separating the rows according to the first point outside $Q$ now gives zero trace sums on each part, including the single color remaining inside $Q$. This proves vanishing for every reweighting at $S$.

[ColorTransfer](ColorTransfer.lean) preserves these conclusions whenever all exterior coordinates are retained. With the usual binomial multipliers, [**RankCut.independent**](ColorRanks.lean) gives full row rank of ordinary rational incidence on the actual shadow. To classify equality, enlarge $Q$ by one member if necessary to obtain a member inside $Q$. Every exchange on it inherits the rank condition. Apply induction in dimension and the connected-member criterion below.

## Two arbitrary ranks separated in either direction, and a field-valued criterion

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.separate_supports**](SeparatedLevels.lean) proves both parts of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) for two arbitrary member sizes $a,b$ if every $a$-member uses some point outside the union of the $b$-members. Neither order of the two ranks is required. The exterior point need not be common. [**separated_rank**](SeparatedLevels.lean) proves full row rank of the ordinary rational inclusion matrix in this setting, even without the antichain hypothesis when the two sizes are at least $d$. This extends the earlier inequality for $a=d+1<b$.

More generally split the family at a set $Q$ into the rows contained in $Q$ and the rows meeting its complement. Assume each part has its own coherent weights over a common field, as defined in [FaceTransfer](FaceTransfer.lean). The two systems can disagree on their overlap. [**TwoSystems.classify**](TwoSystems.lean) proves the full conclusion. For ordinary uniform parts the low multipliers are $\binom{a-s}{d-s}$ and $\binom{b-s}{d-s}$ at order $s$.

For the linear argument let a dependence give row weights $\mu$. At each low test $S$ the sum of the two inclusion moments, multiplied by their respective nonzero coefficients, vanishes. Outside $Q$ only one group contributes. Inside $Q$ use induction on $|S|$ and freeze the two coefficients at $S$. All low moments of this reweighted family on $S\cup Q^c$ vanish. The VC bound implies vanishing at every order there. The trace sum containing $S$ and avoiding $Q^c$ isolates the interior contribution, so both contributions vanish separately. See [CutMoments](CutMoments.lean).

[SplitTransfer](SplitTransfer.lean) preserves this argument on any projection that keeps all exterior points. Pairs in any interior member therefore satisfy the projection bound. Their exchange families inherit the two systems by fixing an interior endpoint. Induction and [connectivity on that member](ConnectedMember.lean) give equality rigidity.

## Testing connectivity on one member is equivalent to the full conjecture

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.conjecture_iff_connected**](ConnectedReduction.lean) gives the following equivalence. For a minimal tight family in dimension at least three, draw an edge $xy$ whenever projecting off $x,y$ leaves no more distinct traces of the family than of its actual shadow. It is necessary and sufficient to show that **some member induces a connected graph**. Only the edges of a spanning tree on that member need to be certified. Establishing this existence in general remains open here.

In particular, in the least failing dimension, **each** member of a nonlayer family with $|F|\ge|H_d(F)|$ splits into two nonempty parts with strict projection excess for every cross pair. This consequence does not require minimality of the family.

To prove sufficiency let $B$ be a member with connected graph. By induction in dimension each positive test in $B$ gives an exact exchange layer. Two such layers on incident edges have the same support after their endpoints are put back, by [ExchangeSpace](ExchangeSpace.lean). Connectivity propagates a common support $Q$ with $|Q|=r+d$ and $d<|B|\le r$. Every $r$-subset of $Q$ not containing $B$ splits $B$ nontrivially. An edge across that split [lifts the set](ConnectedMember.lean) to a genuine member of the family.

[TruncatedLayer](TruncatedLayer.lean) proves that these sets together with $B$ exhaust the family. Any $(d+1)$-subset of $Q$ meeting $B$ has all nonempty traces. Indeed, if a trace from the complete layer comes from a removed superset of $B$, use $B$ itself when it gives the same trace. Otherwise the trace has size at least two, leaving space to exchange a point of $B$ outside the test for an unused point outside the test. An additional member missing a point of $B$ would now either shatter such a test or contain an already present $r$-set. The earlier one-middle-rank theorem finishes the classification on $Q$.

## A weighted count doubling the adjacent-rank range

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Write $U_j=\{A\in F: |A|>j\}$. Suppose every member has size at least $m>d$. [**FieldProof.weighted_upper_shadow**](WeightedUpper.lean) proves both the inequality and the full equality criterion of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) under the sufficient condition

$$|U_m|+|U_{m+1}|\le 2m+2.$$

In particular, for adjacent ranks $m,m+1$ there can be up to $2m+2$ upper members, with no bound on the number of lower members or on the support. This theorem and the previous $|U_m|\le m+2$ result are complementary for general mixtures.

### Proof of the weighted bound

Let $c=|U_m|+|U_{m+1}|$. By the earlier results it suffices to treat $d\ge3$ and $|U_m|>m+2$. Suppose $|F|\ge |H_d|$. The two lifts of each exchange allow the $m+2$ theorem to be applied one dimension down. By [SparseMinimum](SparseMinimum.lean), the cost of an exact exchange now forces a strict projection excess at every pair in an upper member.

Choose a smallest nonempty coordinate set $Q$ satisfying the double-trace condition below and write $q=|Q|>m$. Let $W(Q)$ consist of the members of $U_m$ retaining at least $m$ points on $Q$. The column argument [applies inside this subfamily](CoreRows.lean), giving $|W(Q)|\ge q+1$. For any pair in an upper member, a second configuration $P$ avoids the pair. Any row through that pair in $W(P)$ has size at least $m+2$, so the number of upper members through the pair is at most $c-q-1$.

[Counting pairs](CoreCounting.lean) on $Q$ gives

$$(q+1)\binom{m}{2}+m\le(c-q-1)\binom{q}{2}.$$

The extra $m$ comes from a member retaining at least $m+1$ points. Under the assumed budget, this forces $q=m+1$ and $c=2m+2$. The central row and the $m+1$ rows omitting one point each already supply $m$ upper members through every pair of $Q$. Thus [every upper member meeting $Q$ in at least two points](CrowdedPair.lean) belongs to these $m+2$ rows.

Choose a pair in $Q$. Some upper member of size exactly $m+1$ contains it since $|U_{m+1}|<m$. The second configuration $P$ avoiding the pair must also have size $m+1$. Its family $W(P)$ and $W(Q)$ have a common row of size $m+1$ by the budget, so $|P\cap Q|\ge m-1$. Every member of $W(P)$ therefore retains at least $m-2\ge2$ points of $Q$. These at least $m+2$ rows must all come from the $m+2$ rows just identified, although the chosen row of size $m+1$ cannot occur in $W(P)$. This gives the contradiction.

## At most m+2 members above any lower size bound m

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.few_above_two**](SmallUpper.lean) proves both conclusions of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) whenever all sizes are at least $m>d$ and at most $m+2$ members are larger than $m$. Their sizes and the ambient size are unrestricted. This extends the earlier $d+3$ theorem at $m=d+1$ to every minimum size. If a larger member occurs and $d\ge2$, the inequality is strict.

Write $U$ for the larger members. At weak overflow, each pair of points in a member of $U$ forces a strictly overfull projection avoiding the pair, by the exchange cost below. Take a minimal such projection on $Q$. Independence of the coordinate columns forces $|Q|=m+1$ and $|U|=m+2$. Each coordinate of $Q$ has a witnessing trace missing just that coordinate, and one further member $A$ contains all of $Q$. The traces exhaust $U$ by [SmallCoreLabels](SmallCoreLabels.lean).

Fewer than $d$ points of $A$ lie outside $Q$, since otherwise every subset of $Q$ of size at most $d$ would be a shadow trace and Sauer's bound would suffice. Each coordinate of $Q$ is omitted by a unique larger member. Any alternative coordinate with the same unique omission must be in $A\setminus Q$. Hence at least two coordinates have no alternative. Any second minimal overfull projection must use at least one of these two by [UniqueLabels](UniqueLabels.lean), contradicting the required projection avoiding both.

## A linear bound on the size of an obstruction and a cost for exact exchanges

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Fix $m>d$ as a lower bound on member sizes and let $U$ be the members strictly larger than $m$. For every coordinate set $Q$ satisfying the double-trace condition below, [CoreRank](CoreRank.lean) proves that the constant column and the $|Q|$ coordinate columns are linearly independent **on $U$**. Subtracting two witnessing rows reads one coefficient. Thus $m+1\le |Q|\le |U|-1$. In particular the inequality and equality classification hold for $|U|\le m+1$ in every dimension.

Suppose $d=k+1\ge2$ and $x,y$ occur together in $A\in U$. In an exact exchange the full exchange layer must have rank at least $|A|-1$. Otherwise its support contains the rest of $A$ and the layer would yield a proper submember of $A$. [ExactUpper](ExactUpper.lean) and [UpperLiftCount](UpperLiftCount.lean) therefore force

$$2\binom{|A|-1+k}{k}\le |U|.$$

If $|U|<2(m+1)$, every exchange family satisfies the lower-dimensional conjecture by the column bound and the two disjoint lifts of each larger exchange. Hence whenever $|F|\ge |H_d(F)|$, [SmallUpperCuts](SmallUpperCuts.lean) forces **every** pair inside any one larger member to have strictly more projected family traces than projected shadow traces. A minimal such projection gives a double-trace obstruction avoiding both points. No minimality of $F$ is required.

## Testing only larger members on faces of one fixed size

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Fix a lower bound $m>d$ on the member sizes. [**FieldProof.fixed_size_obstruction**](MovingFaces.lean) gives a necessary condition for any nonlayer failure. After excluding **any** specified point, some actual $(m+1)$-face $R$ remains such that each $z\in R$ can be changed separately. That is, some two members of size greater than $m$ share at least $m$ points and have traces on $R$ differing exactly at $z$. They may depend on $z$. Only members larger than $m$ enter this test. It follows by selecting $m+1$ retained points from a large trace in the configuration below.

For adjacent sizes $m,m+1$, join two ground points when two upper members differ precisely by exchanging them. The necessary condition becomes the existence, away from any specified point, of an upper member **every** vertex of which has a neighbor outside that member. Indeed two distinct upper members sharing $m$ points differ by a single exchange. [**closed_vertex_shadow**](ExchangeCore.lean) proves both conclusions if every upper member avoiding one fixed point contains a vertex whose neighbors all stay in that member. The vertex can vary with the member and can have positive degree.

## A necessary trace configuration on arbitrary mixed ranks

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Fix $m>d$ with every member of size at least $m$. For a nonempty coordinate set $Q$ consider the following condition. For **each** $z\in Q$ there are two actual traces on $Q$ of the form $T$ and $T\cup\{z\}$, with $z\notin T$ and $|T|\ge m$. The pair and $T$ may depend on $z$. This is the predicate [TallCore](TraceCoreObstruction.lean).

[**FieldProof.shared_core_shadow**](CorePoint.lean) proves both conclusions of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) whenever all coordinate sets with that condition contain a common point. The [empty collection case](CoreCriterion.lean) is sufficient as well. Equivalently, any nonlayer family with at least as many members as actual $d$-faces must have, **for every specified point**, such a configuration on a subset of its support avoiding the specified point. There is no minimality hypothesis on the family and no restriction on the number of ranks. The condition is necessary for failure. It does not give a counterexample.

To prove this, take an inclusion-minimal projection where the member traces outnumber the shadow traces. Every one-coordinate double section must have the same strict excess, so every coordinate admits a pair of traces as above by [DoubleStep](DoubleStep.lean). Hence all projections without such a subset obey the required inequality. Moreover an obstruction at threshold $m-1$ in an exchange family lifts to **two** obstructions at threshold $m$ in the original family by adjoining either endpoint. See [CoreLift](CoreLift.lean). This proves the empty collection case by induction. If all obstructions contain $x$, every pair through $x$ has the desired projection bound and its exchange family has no obstruction, since one lift would avoid $x$. The [one-point rigidity theorem](Anchor.lean) concludes the proof.

## Two points covering the upper rank in dimension three

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.pair_cover_three**](CoveredThree.lean) proves both parts of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) for VC dimension at most three, ranks $m,m+1$ with $m\ge4$, and an arbitrary support, if every upper member meets a fixed pair $x,y$. No restriction is placed on the lower members. Whenever both sizes occur the inequality is strict.

For every $d\ge2$ the same conclusion follows if the conjecture holds for the adjacent ranks $m-1,m$ in dimension $d-1$. The only instance needed is the exchange family at $x,y$. In dimension three this uses [Zhao–Ge, Theorem 4.4](https://arxiv.org/pdf/2611.24505#page=7).

Here are the two steps. An upper exchange means that both $T+x$ and $T+y$ are members for some $m$-set $T$ avoiding the pair.

* If there is no upper exchange, the proof is unconditional in every dimension. For another point $z$, first delete $x,z,y$. All retained sets then have size at most $m$. When restoring $y$, every trace having both lifts is shorter than $m$. Otherwise the two original members must be $T+y$ and $T+x$ by the cover and incomparability. [DoubleStep](DoubleStep.lean) and [CoveredPair](CoveredPair.lean) therefore give the projection bound for every pair through $x$. Each of these exchange families has its upper rank covered by $y$, so the one-point theorem applies. See [**PairCover.no_upper_swap**](CoveredStar.lean).
* If an upper exchange occurs and the original inequality is not strict, deleting $x,y$ gives the projection bound directly. The lower-dimensional instance then forces equality in both the projection and the exchange family. The latter must be a complete $m$-layer, which is impossible by [the projection ceiling theorem](FullTwinExcluded.lean).

## An exchange layer cannot reach the largest projected size

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.TopExchange.impossible**](FullTwinExcluded.lean) gives a necessary restriction on equality in a two-coordinate projection. Let $d=k+1\ge2$, $m\ge d+1$, and let an antichain of VC dimension at most $d$ have member sizes at least $m$ and retained sizes at most $m$ after deleting $x,y$. If its projected size equals the projected size of its actual $d$-shadow, the exchange family at $x,y$ cannot even contain a complete $m$-layer on $m+k$ points.

Suppose that layer has support $Q$. The earlier projection estimate gives equality on $Q$. The shadow already realizes every $k$-set and $(k+1)$-set on $Q$. By the avoidance lemma these exhaust all its traces. Thus no member has two points outside $Q$. See [FullTwinTrace](FullTwinTrace.lean). Incomparability against the two lifts of the layer now forces every member through either endpoint to retain $m$ points. So the projected family is uniform of rank $m$. Its own $d$-shadow already pays for every projected member, and the projected original shadow has a further $k$-face. This contradicts equality.

## Recovering a trace from a small set of avoided points

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.two_layer_trace_bound**](LayerTraces.lean) is a counting lemma for any family of VC dimension at most $k+1$. Suppose $|Q|=m+k$, $m\ge k+2$, the traces on $Q$ include every $m$-subset and no trace has size above $m$. The number of distinct traces is at most

$$\binom{m+k}{k}+\binom{m+k}{k+1}.$$

In fact each trace $X$ is the largest trace avoiding a specified set of just $k$ or $k+1$ points. Start with $D=Q\setminus X$. If $|D|\ge k+2$, take any $U\subseteq D$ of size $k+2$. Every pattern of size at least two on $U$ is realized by an $m$-set. The empty pattern is realized by $X$. Hence some singleton is missing by the VC bound. Delete that point from $D$, since any member avoiding the other points of $D$ already avoids it. Iteration preserves the entire class of members avoiding $D$.

## A mixed adjacent-rank theorem and a projection estimate for arbitrary ranks

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.adjacent_shadow**](AnchorRanks.lean) proves both conclusions of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) for ranks $m,m+1$ if all members of size $m+1$ share a point $x$. The $m$-members may contain $x$ or avoid it freely. If both ranks occur the inequality is strict. [**edited_prime_power_shadow**](AnchorRanks.lean) also allows arbitrary ranks when each member either has size congruent to $d$ modulo a fixed prime power greater than $d$, or can attain that congruence by deleting $x$.

For the adjacent ranks delete $x$ from the larger members. The auxiliary family is uniform, has the same projection off $x$, includes every unchanged member avoiding $x$, and has shadow contained in the original shadow. These properties and coherent face weights suffice by [AnchorTransfer](AnchorTransfer.lean). The auxiliary family needs no VC or antichain hypothesis. At equality, each exchange with $x$ inherits the smaller-order weight equations from the lift avoiding $x$. The one-point rigidity theorem below applies.

For arbitrary ranks write $F|_Q$ for the distinct intersections with $Q$. Suppose $d\le m\le\min_{A\in F}|A|$ and $|Q\cap A|\le m$ for every $A$. Then for every $R\subseteq Q$,

$$0\le \#(H_d(F)|_R)-\#(F|_R)\le \#(H_d(F)|_Q)-\#(F|_Q).$$

The deficit is the number of shadow traces minus the number of member traces. [FittedTrace](FittedTrace.lean) lifts the traces to $m$-sets. [FittedDouble](FittedDouble.lean) does the same for both sides of a coordinate using $(m-1)$-sets. These estimates require only the VC bound and the size conditions.

Without an upper bound on the traces, [FittedCut](FittedCut.lean) bounds the excess of the projected family by the number of its traces larger than $m$. For adjacent ranks and two deleted coordinates only the upper members avoiding both can contribute. For a minimal tight family and a two-coordinate projection meeting the size condition, the two trace counts agree on every further projection if the conjecture holds in the preceding dimension.

## Both conclusions for every common residue, and a prime-power extension

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.all_residues_shadow**](AllResidues.lean) proves the inequality and both directions of equality in [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) if all member sizes are congruent modulo a prime $p>d$. The residue is arbitrary. The newly covered equality case has residue $d$. In that case [**prime_power_shadow**](PrimePowerTransfer.lean) allows any prime power $p^e>d$, even with $p\le d$. For instance, when $d=3$ any choices from $7,11,15,19,\ldots$ are covered. These are sufficient hypotheses. General mixed ranks remain open here.

The following transfer works in any field. Give each subset $S$ of size at most $d$ a nonzero weight $c_S$. For each member $A$ and each $S\subseteq A$ of size at most $d$, require

$$\sum_{S\subseteq T\subseteq A,\ |T|=d} c_T = c_S.$$

[TraceTransfer](TraceTransfer.lean) shows that the number of distinct traces on **every** coordinate set is at most the corresponding number for the actual shadow. Indeed a member maps to the weighting $c_T 1_{T\subseteq A}$. Its low moments are the inclusion tests scaled by $c_S$. Pushing the weighting forward to projected faces preserves all retained tests, and low moments distinguish every weighting of a family of VC dimension at most $d$. This last argument works without an antichain assumption.

[FaceTransfer](FaceTransfer.lean) restricts the equations to exchanges at a pair $x,y$ using the weights $c_{S\cup\{x\}}$. At equality, projecting off the pair and applying the lower-dimensional bound forces exact equality for the exchange family, including every exchange face. [TransferRigidity](TransferRigidity.lean) iterates this argument down to dimension one and applies the previous swap rigidity theorem.

When $|A|\equiv d\pmod{p^e}$ and $d<p^e$, take all weights equal to one in characteristic $p$. The number of intervening $d$-sets is $\binom{|A|-|S|}{d-|S|}\equiv1\pmod p$ by [Lucas's theorem in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Lucas.html). Other residues for prime moduli above $d$ follow from the signed trades and the separated weights below.

## A single used point suffices in the projection reduction

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**Sections.conjecture_iff_one_point**](AnchorReduction.lean) is an equivalence for the full question. For every minimal tight candidate in dimension $d\ge3$, find **one** point $x$ of the actual support such that for each $y$ occurring with $x$,

$$ |\pi_{xy} F| \le |\pi_{xy} H_d(F)| . $$

Here $\pi_{xy}$ deletes both coordinates and keeps only distinct images. There is no requirement on pairs avoiding the chosen point. The existence of such a point in general is open here.

Indeed in a least failing dimension, the lower-dimensional theorem gives the opposite inequality at every pair. At the specified pairs this forces complete exchange layers, with all exchange faces accounted for. [**ExactAt.layer**](Anchor.lean) propagates these layers using only pairs through $x$. Starting from a pair $xy$, its joint support is unchanged on replacing $y$ by any point of that support other than $x$. Every set of the required size can then be lifted using one such pair, choosing the second endpoint outside the set when it contains $x$ and inside otherwise. Saturation gives the whole family. The converse uses the complement map on the support of a complete layer.

## Equality for every common residue other than d

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.congruent_shadow**](TradeRigidity.lean) proves both parts of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) when the sizes have a common residue $r\ne d$ modulo a prime $p>d$. There can be arbitrarily many occupied ranks. Equality means the complete layer of some rank $k>d$ on a support of size $k+d$, allowing unused ground points. The result below already supplies the inequality for $r=d$. The prime-power argument above supplies equality for that residue. Arbitrary mixtures remain open here.

Here is the argument for $r<d$. Assume equality and suppose a $(d+1)$-face $E$ misses a nonempty trace $B$. Pick $i\in B$ and $j\in E\setminus B$. Set $T=E\setminus\{j\}$. Pair $i$ with $j$ and another $r$ points of $T$ with $r$ points outside $E$ in a single member containing it. Such a member has at least $d+r+1$ points. Take the alternating sum over all choices of one endpoint per pair, keeping the other points of $T$ fixed. Its starting coefficient at $T$ is one. Its $r$-moments vanish, since an $r$-set misses at least one pair. See [TradeRule](TradeRule.lean), [TradeCube](TradeCube.lean) and [TradeFacet](TradeFacet.lean).

Let $P$ be the union of $B$ with the $r+1$ starting endpoints. Use the split map below to [lift the sum](TradeLift.lean) to a weighting of the family with zero $r$-moments. The moment at $T$ is one. Every member containing $E$ has weight zero by the empty trace on its complement, since at most $r$ points of the construction are outside $E$. Among subsets of $E$ containing $B$, a nonzero moment must contain $P$ and avoid $j$. Moreover, every moment through order $d$ containing $P$ and going outside $T$ vanishes.

[TraceMovement](TraceMovement.lean) now transfers the zero trace sum at $B$ on $E$ to the zero trace sum at $P$ on $T$. The normalized link equation at $P$ must therefore sum to one on $T\setminus P$. With constant weights $1/(r-|P|)$ this says $d=r$ in the field, impossible since $r<|P|\le d<p$. Thus every $(d+1)$-face misses only the empty trace. The earlier [difference criterion](../../partial-results-20261228/shadows/ShadowReduction.lean) finishes the proof.

## The shadow inequality for every common residue

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.congruent_bound**](ResonantBound.lean) proves the cardinality inequality of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) if all member sizes have one common residue modulo some prime $p>d$. There is no restriction on the residue, the number of occupied ranks or the ambient size. The new cases here have residue $0<r<d$. For example, at $d=3$ this includes every choice of ranks among $6,11,16,21,\ldots$.

For $r<d$, write $M_j$ for the map from member weights to inclusion moments of order $j$ on the actual $j$-shadow. Work over the prime field. Let $D$ send weights on $H_d$ to their moments on $H_r$. Summing over one-point extensions of an $s$-face multiplies its moment by $r-s$ on the family and by $d-s$ on the upper shadow. Hence $DM_d=0$. Knowing $M_d$ determines all moments above order $r$ through $d$, and knowing $M_r$ determines all lower moments. See [ResonantStep](ResonantStep.lean).

[FaceDown](FaceDown.lean) proves $D$ surjective whenever each member has size at least $d+r$, which holds here. On the $r$-faces, lift the indicator of $P\subseteq R\subseteq X$ for any $X$ in a member with $d+|P|\le |X|\le d+r$. For empty $P$ the normalizing divisor is $\binom{|X|-r}{d-r}$, nonzero in this field. A difference of two such interval indicators adds one condition to $P$. Taking $|P|=r$ gives every unit vector.

Choose a right inverse $J$ to $D$. Then $M_d+JM_r$ is injective by the VC bound since applying $D$ recovers $M_r$. [SplitMap](SplitMap.lean) also proves that at equality every vector in the kernel of $D$ comes from a member weighting with zero $r$-moments. The injectivity assertion is for the modified map. The calculation here does not settle equality in all residue classes or handle arbitrary mixtures of ranks.

## The constant can replace any one shadow coordinate

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.PositiveSystem.bound**](PivotIncidence.lean) removes the equation at the empty face from the field-valued criterion below. For each nonempty subset $S$ of a member with $|S|<d$, require an equation over a common field, with weights allowed to depend on $S$, summing to one on $A\setminus S$ whenever $S\subseteq A\in F$. Then $|F|\le |H_d(F)|$.

Take any $U\in H_d(F)$. Replace the moment at $U$ by the constant moment. If the resulting map annihilates a weighting, downward propagation kills all low moments whose indices are not contained in $U$. For any member containing $U$, the empty trace outside that member isolates it by incomparability. The weight there must therefore equal the constant moment, which is zero. This recovers the lost coordinate and proves injectivity even if the original incidence map is singular over that field.

At equality, prescribe one on a second facet $T$ of the same $(d+1)$-face $E$, zero on the constant and all retained coordinates other than $T$. Every member containing $E$ has zero weight. [PivotFaces](PivotFaces.lean) uses this to show that any nonempty missing trace $B$ on $E$ has $|B|<d$ and every normalized equation at $B$ retains total one on every containing facet after deleting $B$.

[**zero_or_high_shadow**](PivotResidues.lean) proves both conclusions when $p>d$ is prime and all sizes are congruent to zero modulo $p$, or all have the same residue greater than $d$. For common residue $d$ the [cardinality bound](PivotResidues.lean) also follows. The characteristic-zero version of the inequality with local equations was established in [ShadowLocal](../../partial-results-20261228/shadows/ShadowLocal.lean). No statement of full rank for the unmodified matrix follows from the pivot argument alone.

## Any number of occupied ranks in a residue class

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**FieldProof.residue_shadow**](ModularRanks.lean) proves both parts of [Zhao–Ge 4.1](https://arxiv.org/pdf/2611.24505#page=7) if every member has size congruent to the same $r$ modulo a prime $p$, with $d<r<p$. This permits arbitrary finite supports and arbitrarily many occupied levels. The layer in the conclusion uses its own rank and support. For example, at $d=3$ all member sizes can be drawn from $4,9,14,19,\ldots$.

More generally assign weights to the points in any field. Suppose the total on every member is $c$ and no subset of a member of size at most $d$, including the empty set, has total $c$. [**separated_shadow**](ModularRanks.lean) proves both conclusions. Equal weights in the prime field give the residue-class theorem.

For the linear argument, [FieldMoments](FieldMoments.lean) adapts the earlier rational calculation in this repository. [FieldLinks](FieldLinks.lean) allows a different equation at each face $S$ of size below $d$. A normalized equation consists of weights summing to one on $A\setminus S$ for every member $A$ containing $S$. These equations, including one at the empty face, imply full row rank on the actual shadow over the chosen field.

The characteristic matters for equality. If $E$ is a $(d+1)$-face and $B$ is a missing nonempty trace on it, [FieldRigidity](FieldRigidity.lean) shows that the number of members containing $E$ vanishes in the field. Also $|B|<d$ and every normalized equation at $B$ must already sum to one on $T\setminus B$ for *each* $d$-face $B\subseteq T\subset E$. This follows by comparing dual rows at facets containing and omitting $B$ using [FieldDual](FieldDual.lean). The separating weights violate this last condition. Thus every $(d+1)$-face misses the empty trace, and the earlier difference criterion applies.

The full rank conjecture in [Bai, §19](https://zenodo.org/records/25558364) is broader than the hypotheses used here. This argument does not assume it.

## Two outside extensions in every dimension, and overlap across a point in dimension three

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**Lubell.fresh_pair**](FreshExtensions.lean) holds without a VC hypothesis. In a minimal tight antichain of shadow order $d\ge1$, let $B$ be a member with at least two support points outside it. Some $(d-1)$-subset of $B$ extends in the shadow by at least two distinct points outside $B$. In particular, for a family with at least two members, if $|B|\ge d$ and every $(d-1)$-subset of this one member misses at least $m\ge1$ support points, then

$$|B|+m+2\le |\mathrm{supp}(F)|.$$

Indeed suppose every such subset has at most one outside extension. A cut at the members with at most one point outside $B$ forces every member to have that property. After deleting $B$, the remaining family is still connected by common $d$-faces, since a disjoint split would cost at least two units of shadow slack. No shared $d$-face can connect two members with different outside points, which gives a contradiction. See [TightCut](TightCut.lean).

Write $L_x$ for the member section at $x$, $G_x$ for the subfamily avoiding it and $L_{xy}$ for the iterated member section. [**Sections.point_surplus**](MixedPoint.lean) gives a necessary bound for any dimension-three family in the question with $|F|\ge |H_3(F)|$:

$$|H_2(L_{xy})|+|H_3(G_x)\setminus H_3(L_x)|\le |G_x|+1.$$

This follows by using point marks on the projection of $L_x$ off $y$. In particular, the inequality in the original question is strict whenever every member contains the same point. In a minimal tight failure every used point varies, and the number of triples common to both section shadows is at least $|H_2(L_{xy})|$. Each occurring pair has from four to $|\mathrm{supp}(F)|-4$ third points. See [TripleOverlap](TripleOverlap.lean).

## Zhao–Ge 4.1 on at most ten used points, in every dimension

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**Sections.ten_all_shadow**](TenSupport.lean) proves both the inequality and the equivalence for equality whenever the union of the antichain has size at most ten. The ambient finite type can be larger. For $d\le2$ this uses [Zhao and Ge, Theorem 4.4](https://arxiv.org/pdf/2611.24505#page=7). For $d\ge4$ a failure needs at least $2d+3$ used points by the [one-middle-rank theorem](../../partial-results-20261228/shadows/ShadowOneMiddle.lean). The new case is $d=3$ on ten points. [**dimension_three_iff_windows_eleven**](TenSupport.lean) raises the minimum support size in the finite tests for each fixed missing-degree cap from ten to eleven.

### The ten-point argument

Use a minimal tight subfamily. The earlier fan theorem gives three core points $t,x,y$, two common missing extensions $z,w$, and five ordinary vertices $W$. All five core-plus-petal sets are actual members. The [trace obstruction](FanTrace.lean) allows us to choose $t$ occurring with $z$.

Let $D$ be the exchange family at $t,x$. Its pair shadow is exactly the corresponding exchange graph of the triple shadow and has two more edges than $D$ has members. In $D$, the neighbors of $y$ are precisely $W$, and some edge inside $W$ is absent. At least five members contain $y$. Remove $y$ from these members to get $A$. Write $m$ for the number of ordinary edges of the exchange graph and $p,q$ for the numbers of ordinary neighbors of $z,w$. Partition the members avoiding $y$ by which of $z,w$ occur, deleting those points. Let $B,C,R,J$ be the parts for $z$ alone, $w$ alone, neither and both, respectively. With $\varepsilon=1$ if $zw$ is an edge and zero otherwise,

$$m+p+q+\varepsilon+3\le |A|+|B|+|C|+|R|+|J|,\qquad |A|\le m.$$

See [ExchangeAccounting](ExchangeAccounting.lean) and [OrdinaryCost](OrdinaryCost.lean). Graph edges among the five vertices are controlled by the graph $E$ of pairs extending $t$ in the original triple shadow. Let $U,V$ be the ordinary third points of $tz,tw$. [PetalGraph](PetalGraph.lean), [PetalDegrees](PetalDegrees.lean) and [ContactCount](ContactCount.lean) verify the hypotheses of the five-vertex lemma below. Each point pair occurring in some but not all members has more members through it than third points. Applied at $tz$, those members yield at least as many shadow edges as members by the local degree bound. Counting them within $U$ and through $w$ gives the required lower bound.

* If $tzw$ is absent, $w$ cannot meet $t$, so $C,J$ are empty. The graph has at most seven edges and two triangles, hence $|R|\le2$. This forces $|B|$ above its support size. Its shattered pairs are disjoint from those of $A$ by the VC bound on $D$. If $|A|\ge6$, each part shatters at least four pairs. If $|A|=5$, $B$ must use just four points and cover every ordinary edge, although those edges cover all five points. See [OneAttachment](OneAttachment.lean).
* Otherwise the [joint bound](ContactShape.lean) applies. It gives $|R|\le c(U)+c(V)\le2$, $|B|\le p$ and $|C|\le q$, forcing $J$ nonempty. Both $p,q$ are then positive and the sharper bounds $|B|+c(U)\le p$, $|C|+c(V)\le q$ force $|J|\ge4$. The same argument exchanging $t,y$ ensures that all three core points extend $zw$. As each pair has at most six third points, $J$ lives on at most three ordinary points. This contradicts Sperner's bound. See [TwinAttachment](TwinAttachment.lean).

The kernel check on graphs is part of this proof. No enumeration of ten-point antichains is assumed.

## A five-vertex graph lemma for the petal analysis

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Let $E$ be a simple graph on five vertices $W$ with at least five edges and no isolated vertices. For $A,B\subseteq W$ assume $\deg_E(i)+1_A(i)+1_B(i)\le 4$ everywhere. Write $e(S)$ for the number of edges within $S$, and $t$ for the number of triangles in $E$.

* If $|A|\ge 4$ and $e(A)\ge |A|+1$, then $|E|\le7$, $t\le2$ and $|B|\le3$.
* Suppose both sets have size at least three, and $e(S)+|A\cap B|\ge |S|+2$ for each of $S=A,B$. Then $|E|\le6$. Put $c(S)=1$ if $e(S)<|S|$ and $S$ induces no triangle, and zero otherwise. Then $t\le c(A)+c(B)$. Every nonempty $X\subseteq S$ satisfies $e(X)+c(S)\le |X|$.

The two bounds are [Admissible.free and Admissible.joint](GraphMap.lean), with the final subset estimate in [GraphBound](GraphBound.lean). They are intended for the five ordinary points in a ten-point fan. This finite check concerns graphs with two specified vertex sets, not the full ten-point antichain problem.

[TruthColumns](TruthColumns.lean) gives every assignment a position in a natural number. The ten edge bits and ten membership bits give $2^{20}$ positions. The [threshold and comparison lemmas](ColumnCounts.lean) and [interpretation of positions](GraphRead.lean) connect the operations to ordinary cardinalities. The Lean kernel reduces [two closed columns of violations](FiveGraph.lean) to zero. [GraphProof](GraphProof.lean) converts those equalities to the graph theorems on five labels. No external search results are used as proof.

## Every exceptional point must meet the three-point core

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

The ten-point case admits a necessary restriction on the original members. In the forced configuration, $T$ is the three-point core, $Z$ consists of the two common missing extensions and $W$ consists of the five petals. Every $T+i$ for $i\in W$ is an actual member. [**TenFan.meets_core**](FanTrace.lean) proves that each point of $Z$ must occur in a member with some point of $T$. More precisely, [**TenFan.off_core**](FanTrace.lean) shows that at least one petal coordinate cannot take both values among members avoiding $T$. The precise passage to a tight subfamily is [ten_fan_obstruction](PetalBounds.lean).

Write $T=\{x,y,t\}$. In the exchange family at $x,y$, point $t$ has neighborhood $W$, and the pair shadow has gap two and misses an edge within $W$. The following two lemmas use only these facts and the VC-two antichain and minimum-size hypotheses on the exchange family.

* [FiveSpokes](FiveSpokes.lean) shows that at least five members contain $t$, and every coordinate in $W$ varies among them. A fixed coordinate would have zero exchanges with $t$ despite four common neighbors.
* [FivePetalVariation](FivePetalVariation.lean) shows that if there are at most two other coordinates, at least three coordinates in $W$ vary among members avoiding $t$. The section through $t$ costs no more than its pair shadow on five points. If an outside point occurs, erasing it loses at least two edges but no rows of the antichain avoiding $t$. Erasing the second outside point loses no more rows than edges. At least five projected rows remain, requiring three varying coordinates. Without outside points three incomparable rows already suffice.

Apply this to two pairs of the core sharing an endpoint. Their two subsets of at least three petals intersect. At a common coordinate the exchange lifts produce all twelve traces meeting exactly one or two core points. The petals themselves give both traces containing the whole core. If an exceptional point avoided the core entirely, the six-neighbor result would supply the last two traces, contradicting VC dimension three.

## Point and pair sections in a minimal tight family

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

For an antichain of sets of size at least two, [**link_pairs_bound**](LocalPairLoad.lean) gives $|F|\le |H_2(F)|$ if every edge of the actual pair shadow has an endpoint of degree at most four. This holds without any VC assumption. First set aside the two-element members, which are private edges. For the rest, the union of extension points at every edge has size at most three, so local Lubell weights suffice.

In a minimal tight antichain at shadow order three, with all sets of size at least four, every point $x$ present in some but not all members has a section strictly larger than its pair shadow. Applying the preceding estimate contrapositively gives a triple $xij$ for which both $xi$ and $xj$ each have at least five third points. If $x$ has at most six neighbors, it has exactly six, and each is present in some and missing from some member containing $x$. Each pair occurring in some but not all members has at least four third points. See [NarrowSections](NarrowSections.lean). Again these necessary conditions do not use VC dimension.

## A nine-point structure theorem for VC dimension one

Liuning Peng · 30 December 2026 · AI-assisted work using Antigravity and OpenAI Codex.

[**Sections.vc1_eight_nine_struct**](VC1NineDeg.lean) determines the actual pair shadow of eight incomparable sets of size at least three on nine points, under VC dimension at most one and a pair-shadow upper bound of 19. Exactly 16 pairs occur. Four points form a clique and the other five connect only to the same two vertices of this clique, with both connections present. The two vertices have degrees eight, the other two clique vertices have degrees three and the five remaining vertices have degrees two.

The proof first finds a coordinate present and absent at least twice each. The two sections use disjoint sets of varying coordinates and attain their cardinality bounds. Separating out the coordinates constant in either section and counting the resulting edges forces the partition. [**Sections.vc1_eight_nine_deg_bounds**](VC1NineDeg.lean) also bounds degrees and cliques after adding up to three edges. These statements concern a structural subproblem, independent of the unrestricted gap-one classification below.

## A missing exchange even among the third points of a two-hole pair

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

In the notation of the exact-gap theorem below, [**TwoHole.missing_exchange**](TwoHoleExchange.lean) shows that some distinct $i,j\in W$ fail to occur together in a member of the exchange family $D$. By the equality $H_2(D)=K$, at least one of $xij,yij$ must be absent from the original shadow. The missing edge is internal to $W$.

If all these exchanges were present, a point $i\in W$ would occur with $x$ and each of the other ordinary points, and with $x,y$. Each pair must miss at least two third points. Hence $x,i$ misses exactly the same two points as $x,y$. The same holds for $y,i$. Since every member has size at least four, neither exceptional point can occur with either endpoint.

Two additional results give the counting argument.

* [**projected_pair_bound**](ProjectedLink.lean) applies to any antichain $L$ of minimum size three, with no VC assumption on $L$. Every VC-two subfamily $G$ of its projection deleting one point has $|G|\le |H_2(L)|$. In the marked counting bound, equality at one above this target would force a square through an unmarked pair. A projection of an antichain contains no strict three-term inclusion chain.
* [**two_omissions**](DoubleOmission.lean) applies to any VC-three family $P$ and distinct $z,w$ whose member sections are antichains of minimum size three. Forgetting both points loses at most $|H_3(P)|-|H_3(P|_{-z,-w})|$ rows. The first double section at $z$ avoids $w$ and pays with triples containing $z$ but avoiding $w$. The second pays with triples containing $w$ by the preceding result.

Apply this to the projection of $F$ off $x,y$. After both exceptional points are removed, every singleton and pair on $W$ is already in the projected shadow. The [remaining budget](CutBudget.lean) permits an excess of at most one, contradicting the required excess of two.

## A two-hole pair forces exact gap two in the exchange family

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

Let $F$ be a minimal tight failure in dimension three. Suppose exactly two support points outside a pair $xy$ fail to extend it to a shadow triple. Write $W$ for the third points that do extend it. Let $D$ be the exchange family at $xy$, consisting of $R$ avoiding both endpoints with $R+x,R+y\in F$. Define $K$ by the same exchange operation on $H_3(F)$.

[**TwoHole.exact_gap**](NoShortExchange.lean) proves on arbitrary supports that

$$D\ne\varnothing,\qquad H_2(D)=K,\qquad |K|=|D|+2.$$

The two-point projection of $F$ therefore has exactly two more rows than that of its actual shadow. The strict projection allowance gives the upper bound. The [gap-one classification](AllGapOne.lean) reduces the opposite bound to excluding two types of exchange layers.

* If $D$ is a layer on $U$ with one omission, the pair shadow is still complete on $U$. Only one edge of $K$ can lie outside that clique. Any $v\in W\setminus U$ would already require two distinct such edges, since the triple $xyv$ must be covered at least twice. See [TriplePool](TriplePool.lean).
* For a full layer, at most two edges can lie outside the clique. If $v\in W\setminus U$, these edges are both incident to $v$ and $W\setminus\{v\}\subseteq U$. One gets an actual member $A=\{x,y,v,i\}$ with $i\in U$. Another member $B$ covers $xvi$ without $y$. See [OutsideVertex](OutsideVertex.lean). The [crossed trace bound](TwoGapLayer.lean) forces $A\cup B$ to cover at least $|U|-2$ points of $U$, all of them in $B$. Hence $B$ contains an exchange lift properly, violating incomparability.
* In both cases $W\subseteq U$ would give a complete triple shadow on $W\cup\{x,y\}$. Each pair there has to miss both outside points. A member using one of those points could have size at most three, a contradiction. See [MissingCross](MissingCross.lean).

The crossed trace bound works in every dimension $k+1$. If $D$ contains a complete $r$-layer on $r+k$ points $U$, $r>k$, any two members of $F$ on opposite sides of endpoint $y$ must cover at least $r$ points of $U$ between them. Otherwise a missed $(k+1)$-set in $U$ has all nonempty traces on both sides from the layer and the empty trace on both sides from the two members. Together with $y$ that set would be shattered.

## A sharp pair-shadow bound with at most two shattered pairs

Liuning Peng · 30 December 2026 · AI-assisted work using Antigravity and OpenAI Codex.

Let $C$ be an antichain whose members have size at least three. If at most two pairs are shattered, then

$$2|C|\le |H_2(C)|+2.$$

[**Sections.at_most_two_shattered**](FewShattered.lean) needs no separate VC hypothesis, since a shattered triple would shatter its three pairs. With exactly two shattered pairs this improves the earlier additive constant of three. The bound is attained by the four triples on $\{0,1,2,3\}$ together with $\{0,1,4\}$ and $\{0,2,5\}$. The Lean kernel verifies six members, ten shadow edges and two shattered pairs.

The proof in [PhiShadowSharp](PhiShadowSharp.lean) splits at a vertex in exactly one shattered pair. The two sections then have at most one shattered pair each. At the previous extremal value with exactly one shattered pair, a complete triple layer on four points is necessary. Its traces supply an extra constraint on the other section. These are bounds for actual shadows of arbitrary finite families satisfying the stated antichain and size conditions.

## Degree restrictions at the quadratic bound

Liuning Peng · 30 December 2026 · AI-assisted work using Antigravity and OpenAI Codex.

For an antichain $A$ of VC dimension at most two, take the graph on the coordinates that vary in $A$, with the shattered pairs as its edges. Let $e$ be the number of members minus the number of varying coordinates. [TightShatDegree](TightShatDegree.lean) proves the following necessary conditions on arbitrary finite ground sets. The graph may have isolated vertices.

| Minimum $e$ | Number of edges | Consequence |
|---:|---:|---|
| 4 | 9 | At least five vertices have degree at least three. |
| 5 | 10 | The edges form a complete graph on five vertices. |
| 6 | 12 | There is a five-clique or at least six vertices have degree at least three. |
| 7 | 13 | At least six vertices have degree at least three. |
| 8 | 14 | At least six vertices have degree at least four. |
| 9 | 15 | The edges form a complete graph on six vertices. |

When $e>0$ and $|A|\ge 2$, passing to the larger section of any coordinate occurring or missing just once does not decrease $e$. This produces a family whose varying coordinates split it into parts of size at least two, with the graph contained in the original one. The proof then applies the [quadratic deficit bound](QuadraticDeficit.lean) to the two sections and counts the degrees. The graph here records shattered pairs, which can be a proper subset of the pair shadow.

## Gap-one classification for all finite supports and the single-hole case in dimension three

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**Sections.all_gap_one_classify**](AllGapOne.lean) proves the following statement with **no bound on the support size**. Let $F$ be a nonempty antichain of VC dimension at most two with all sets of size at least three. If

$$|H_2(F)|\le |F|+1,$$

then $F$ is either a full layer on a support of size $r+2$, or this layer with a single member removed, where $r\ge 3$. In particular the pair shadow is complete on the used points. The gap-zero case is due to [Zhao and Ge, Theorem 4.4](https://arxiv.org/pdf/2611.24505#page=7).

[**Sections.tight_all_pairs_miss_two**](AlwaysTwoHoles.lean) applies this classification to dimension three. In any minimal tight failure, **every pair** of used points is absent from the triple shadow with at least two distinct third points, and each member omits at least four used points. Any failure at all contains such a subfamily. We make the claim about the subfamily because the missing links can change under passage to a subfamily. The case of two or more missing extensions remains open.

### Proof

Take a nonuniversal vertex $y$ of the pair shadow. Suppose that for every edge $xy$ the exchanges at $xy$ are at least as numerous as the common neighbors. The VC-one equality case gives the entire codimension-one layer on the common neighborhood for each exchange family. Choose a largest clique containing $y$. Its edges incident to $y$ all have their common neighborhoods exactly inside that clique, since these neighborhoods are cliques themselves. Lifting the exchanges at those edges gives a full codimension-two layer in $F$. Saturation forces $F$ to equal this layer, contradicting the choice of $y$. See [GapNeighborhood](GapNeighborhood.lean).

So some edge at $y$ has too few exchanges. The deletion argument below finds a nonneighbor $z$ of $y$ belonging to at most $\deg(z)$ members. The nonempty family of members avoiding $z$ still satisfies the gap-one bound. By induction it is a layer or a layer with one omission. [NoAttach](NoAttach.lean) rules out either attachment at that degree. This proves completeness. The [previous classification step](QuadraticDeficit.lean) now closes the induction from [six points](SixClassify.lean). In dimension three a pair missing one extension would have a nonempty exchange family of gap at most one by the strict projection allowance. [TightOneHole](TightOneHole.lean) excludes both possible layers. The rank bound then follows from [TwoHoleRank](TwoHoleRank.lean).

The argument replaces the earlier support-by-support induction beyond six points. It requires no finite search or external certificate.

## Deletion at an edge with too few exchanges, on arbitrary support

[**NearTwo.deficit_deletion**](GapBoundary.lean) concerns a VC-dimension at most two antichain with minimum size three and $|H_2(F)|\le |F|+1$. Put an edge between points occurring together. Suppose $xy$ is an edge, $y$ has a nonneighbor among the used points, and there are fewer exchanges at $xy$ than common neighbors. Then some nonneighbor $z$ of $y$ belongs to at most $\deg(z)$ members. Deleting all members through $z$ preserves the gap bound. This is a necessary condition, with no upper bound on the support.

Here an exchange is a set $R$ avoiding both endpoints with $R+x,R+y\in F$. In the projection $P$ deleting $x,y$, use $U=(N(x)\cup N(y))\setminus\{x,y\}$. Counting the losses under projection as in [Zhao–Ge, Appendix A](https://arxiv.org/pdf/2611.24505#page=9) forces equality $|P|=1+|U|+|H_2(P)|$. The marked points are those outside $U$ in the projection.

* With no marked points, $P$ is shattering-extremal. At any nonneighbor of $y$ the member section is a one-point projection of an antichain. This section remains extremal and has no three-term inclusion chain, so it has VC dimension at most one.
* Otherwise, the shadow graph is connected by strictness on every nonempty proper subfamily. Choose a marked point $z$ adjacent to $U$. Its double section consists of the sets $R$ for which both $R$ and $R+z$ occur in $P$. Equality forces this section to be the entire codimension-one layer on $Q=U\cap N(z)$. Every pair from $Q$ is shattered without $z$, by [the equality case for point marks](BoundaryMark.lean). Any additional member through $z$ would miss two points of $Q$ by incomparability. Together with the layer, it would shatter that pair also with $z$, violating the VC bound. Thus all members through $z$ are accounted for. See [**marked_saturation**](MarkedSaturation.lean).

This argument uses the earlier Lean proofs of the dimension-one and dimension-two results and marked Sauer equality in this repository. Work by Liuning Peng with OpenAI Codex, 30 December 2026. No priority or platform acceptance is claimed.

## Saturation at a marked point in dimension two

Liuning Peng · 30 December 2026 · AI-assisted work with OpenAI Codex.

[**Sections.marked_saturation**](MarkedSaturation.lean) is a rigidity result on arbitrary finite supports for the equality case in the marked counting argument of [Zhao–Ge, Appendix A](https://arxiv.org/pdf/2611.24505#page=9). Let $P$ have VC dimension at most two and let $U$ be the unmarked points. At every point outside $U$, the members through it form an antichain of sets of size at least two. Suppose

$$|P|=1+|U|+|H_2(P)|.$$

Fix $z$ outside $U$ occurring with some point of $U$, and assume every member through $z$ has size at least three. **Deleting $z$ from any such member produces another member of $P$.** In particular there are at most $\deg(z)$ members through $z$, with degrees in the actual pair shadow.

Write $Q=U\cap N(z)$. The double section consists of those $R$ avoiding $z$ for which both $R$ and $R+z$ occur. The marked projection inequality forces this section to have $|Q|$ members. It is a VC-one antichain of minimum size two on $Q$, so it is the entire codimension-one layer there. By [marked equality](BoundaryMark.lean), every pair of $Q$ is shattered by members avoiding $z$. Any extra member through $z$ would miss two points of $Q$ by incomparability. Together with the layer it would shatter those two points also with $z$, contradicting the VC bound.

This lemma concerns equality in an auxiliary bound. It does not require $P$ itself to be an antichain.

## All-$m$ gap-one nonedge exclusion (`|shat C| ≤ 6`), VC-1 extremal layer rigidity, and 10-point two-hole double-section bounds

* [**Sections.vc1_card_eq_used_shadow_complete**](GapOneUniversal.lean) proves an all-$m$ rigidity theorem for VC-1 antichains: every VC-1, `Large 1` antichain `A` with `3 ≤ A.card` and `A.card = (usedPoints A).card` is uniquely the complete layer `(usedPoints A).powersetCard (A.card - 1)` and has complete pair shadow `(shadow 2 A).card = A.card.choose 2`.
* [**Sections.nonedge_shat_le_six_forces_excess_ge_four**](GapOneUniversal.lean) proves an all-$m$ universal gap-one nonedge exclusion theorem (combining `PhiShadowSix`, `UniversalDeficit`, and `QuadraticDeficit`): in **any** finite VC-2, `Large 2` antichain `F` on an arbitrary ground set with `(shadow 2 F).card ≤ F.card + 1` and a non-deletable nonedge `v ∉ nbr u F`, whenever `C := (F.nonMemberSubfamily u).nonMemberSubfamily v` satisfies `(shatteredPairs C).card ≤ 6`, we have `5 ≤ C.card`, `sA + sB ≤ 2 * eA + 2 * eB + 3`, and `4 ≤ eA ∨ 4 ≤ eB` — simultaneously ruling out all six low-excess cells `(eA, eB) ∈ {1, 2, 3}²` on every ground-set size $m$ (together with the reusable excess-to-shattering table [**Sections.vc2_ac_excess_shat_bounds**](GapOneUniversal.lean)).
* [**Sections.two_hole_allowance**](TenTwoHoleTwins.lean) generalizes `SingleHole.single_allowance` to arbitrary two-hole pairs (`(missingLink F x y).card = 2 → (allowance 3 F x y).card ≤ 3`). Combined with `TenOneHole.ten_tight_five_petals`, `TwoHoleRank.twelve_tight_max_size`, and `EightClassify.eight_gap_one_classify`, [**Sections.ten_petal_pair_twins**](TenTwoHoleTwins.lean) proves that at every pair `{x, y} ⊂ T` of the 10-point 2-hole 5-petal fan `(T = {x, y, t}, Z, W)`, the double section `D := twins x y F` satisfies `3 ≤ D.card`, `K.card ≤ D.card + 2`, `{t, z} ∉ K` for all `z ∈ Z`, `t ∈ usedPoints D`, `3 ≤ deg_{shadow 2 D}(t, W)`, and `3 ≤ |A| ≤ 5` for all `A ∈ D`; moreover [**Sections.ten_petal_pair_twins_gap_one_sub_tW**](TenTwoHoleTwins.lean) shows that any gap-one petal-pair double section avoids `Z` completely (`usedPoints D ⊆ insert t W`, `|usedPoints D| ≤ 6`) and is a complete or single-omission layer of rank `r ∈ {3, 4}`.

Both modules (`GapOneUniversal.lean`, `TenTwoHoleTwins.lean`) passed clean independent Lean 4.33.1 verification with `-DautoImplicit=false -DwarningAsError=true` (zero `sorry`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]`, reusing verified same-source ancestor `.olean` artifacts). No claim is made here regarding the full conjecture (the general dimension-three residual window remains `10 ≤ n ≤ limit3 t`).

## Universal shadow-two floors up to six shattered pairs and general-$d$ maximum member size under 2-gap lower bounds

* [**Sections.shat_le_one_large2_shadow**](PhiShadow.lean), [**Sections.shat_le_two_large2_shadow**](PhiShadowTwo.lean), and [**Sections.shat_le_six_large2_shadow**](PhiShadowSix.lean) prove universal (arbitrary finite ground set, arbitrary cardinality) pair-shadow floors for VC-2 antichains with `Large 2 C` ($|A|\ge 3$) and at most six shattered pairs:
  - for $|{\rm shat}(C)|\le 1$ (without even requiring `C.vcDim ≤ 2`): `2 * |C| ≤ |shadow 2 C| + 2` (via [**Sections.vc1_card_le_shat1**](PhiShadow.lean), [**Sections.vc1_large1_used_add_eq**](PhiShadow.lean), and [**Sections.vc1_common_inter_shadow_surplus**](PhiShadow.lean));
  - for $|{\rm shat}(C)|\le 2$: `2 * |C| ≤ |shadow 2 C| + 3` (via [**Sections.vc2_le3_card_le_shat1**](PhiShadowTwo.lean) and zero-excess edge charging [**Sections.vc2_shat_eq_one_large1_used_add_eq**](PhiShadowTwo.lean));
  - for $|{\rm shat}(C)|\le 6$: `2 * |C| ≤ |shadow 2 C| + |shatteredPairs C| + 2`, and `2 * |C| ≤ |shadow 2 C| + |shatteredPairs C| + 1` whenever `1 ≤ |shatteredPairs C|` or `|C| ≠ 4` (via minimum-shattered-degree splitting [**Sections.vc2_le5_large1_used_add_eq**](PhiShadowSix.lean), [**Sections.vc2_le10_double_card_le**](PhiShadowSix.lean), and [**Sections.vc2_le10_common_inter_shadow_surplus**](PhiShadowSix.lean)).
* [**Lubell.tight_gap_max_size_ge**](TwoHoleRank.lean), [**Lubell.tight_gap_max_size_one**](TwoHoleRank.lean), and [**Lubell.tight_gap_max_size_two**](TwoHoleRank.lean) prove general-dimension ($d\ge 2$) maximum member-size bounds for every minimal tight family `Tight d F` (`|F| ≥ 2`) under universal $(d-1)$-subset gap lower bounds: if every $(d-1)$-subset of `usedPoints F` misses at least $m$ extensions in `shadow d F`, then `|B| + m + 1 ≤ |usedPoints F|`, sharpened to `|B| + 3 ≤ |usedPoints F|` for $m=1$ and `|B| + 4 ≤ |usedPoints F|` for $m=2$ via Johnson-graph connectedness and `TightOneHole.tight_no_private_face`. Consequently, [**Lubell.twelve_tight_max_size**](TwoHoleRank.lean) shows every minimal tight `Failure3` family on $\le 12$ points has `|B| + 4 ≤ |usedPoints F|` (forcing all member sizes into `{4, 5, 6}` on $n=10$), and [**Lubell.ten_tight_zt_width_le_three**](TwoHoleRank.lean) forces `width F {z, t, w} ≤ 3` across the 10-point 2-hole 5-petal fan.

All four modules (`PhiShadow.lean`, `PhiShadowTwo.lean`, `PhiShadowSix.lean`, `TwoHoleRank.lean`) passed clean independent Lean 4.33.1 verification with `-DautoImplicit=false -DwarningAsError=true` (zero `sorry`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]`, reusing verified same-source ancestor `.olean` artifacts). No claim is made here regarding the full conjecture (the general dimension-three residual window remains `10 ≤ n ≤ limit3 t`).

## Ten-point gap-one completeness/classification and 12-point single-hole exclusion

* [**Sections.ten_complete**](TenGap.lean) proves gap-one pair-shadow completeness on at most ten used points: every VC-2 antichain $F$ with `Large 2 F` ($|A|\ge 3$), $|H_2(F)|\le |F|+1$, and $|\mathrm{usedPoints}(F)|\le 10$ has complete pair shadow on $\mathrm{usedPoints}(F)$.
* [**Sections.ten_gap_one_classify**](TenClassify.lean) immediately classifies all nonempty gap-one VC-2 antichains on at most ten used points (`Layer 2 F` or a single-omission layer `U.powersetCard r \ {X}`) via `QuadraticDeficit.gap_one_classify_step`.
* [**Sections.tight_one_hole_twins_ge_eleven**](TwelveOneHole.lean) proves that for **every** minimal tight dimension-three failure `Tight 3 F` (`Failure3 F`) of arbitrary support size $n$, every single-hole pair `missingLink F x y = {z}` satisfies $11 \le |\mathrm{usedPoints}(\mathrm{twins}\ x\ y\ F)|$. Consequently, [**Sections.twelve_tight_all_pairs_miss_two**](TwelveOneHole.lean) and [**Sections.twelve_failure_has_tight_all_pairs_miss_two**](TwelveOneHole.lean) exclude all single-hole pairs on at most twelve used points: every minimal tight `Failure3` family on $\le 12$ points has every distinct pair missing at least two third points (`2 ≤ (missingLink F x y).card`).

## Universal quadratic VC-2 deficit, all-m gap-one classification step, VC-1 shadow floor, 9-point classification, and 11-point single-hole exclusion

* [**Sections.vc2_ac_shat_deficit_le**](UniversalDeficit.lean) and [**Sections.vc2_ac_shat_deficit_le_four**](UniversalDeficit.lean) establish universal (arbitrary ground set, no minimum-size assumption) shattered-pair lower bounds for VC-2 antichains (`|shat1 A| + 1 ≤ |A| → |A| + 3 ≤ |shat1 A| + |shatteredPairs A|`, and `+4` at `+2`), yielding the universal gap-one nonedge laws [**Sections.nonedge_endpoint_degree_le_sub_four**](UniversalDeficit.lean) (`d(u) + 4 ≤ n`, `d(v) + 4 ≤ n`), [**Sections.nonedge_triple_disjoint_deficit**](UniversalDeficit.lean) (`shat(F_u) ⊔ shat(F_v) ⊔ shat(F_{-u,-v}) ⊆ shadow 2 (cut u v F)`), and [**Sections.nonedge_rest_deficit_ge_five**](UniversalDeficit.lean) (`|shatteredPairs C| + 5 ≤ |C|`).
* [**Sections.vc2_ac_quadratic_deficit**](QuadraticDeficit.lean) proves the sharp universal quadratic shattered-pair deficit law for **all** $s\ge 3$ and **all** finite ground sets: `|shat1 A| + s.choose 2 ≤ |A| → |A| + s + 2 ≤ |shat1 A| + |shatteredPairs A|`, with corollaries [**Sections.vc2_ac_card_le_choose_two**](QuadraticDeficit.lean) (`|A| ≤ k.choose 2` for all $k\ge 4$, no `Large 1`), [**Sections.vc2_ac_high_density_zero_deficit**](QuadraticDeficit.lean), [**Sections.interior_ne_choose_minus_one_of_prev**](QuadraticDeficit.lean), and the uniform all-$m$ induction step [**Sections.gap_one_classify_step**](QuadraticDeficit.lean): for **every** $m\ge 7$, gap-one classification on $\le m-1$ points plus pair-shadow completeness on $\le m$ points automatically implies full gap-one classification (`Layer 2 F` or `Q.powersetCard r \ {X}`) on $\le m$ points.
* [**Sections.vc1_exists_leaf**](NineGap.lean), [**Sections.low_shat_handshaking**](NineGap.lean), and [**Sections.vc1_large2_shadow_ge_double**](VC1Shadow.lean) establish universal low-shattering shadow floors on arbitrary ground sets: every VC-1 antichain with `Large 2 C` satisfies `2 * |C| ≤ |shadow 2 C| + 2` and `|C| ≠ 4 → 2 * |C| ≤ |shadow 2 C|` (via [**Sections.vc1_nonempty_sets_card_le_used**](VC1Shadow.lean), [**Sections.vc1_large1_used_add_shadow**](VC1Shadow.lean), and [**Sections.vc1_large2_four_max**](VC1Shadow.lean)), while every VC-2 antichain with `Large 2 C` and `|shatteredPairs C| ≤ 3` satisfies `3 * |C| ≤ 2 * |shadow 2 C|`.
* [**Sections.nine_complete**](NineGap.lean) proves gap-one pair-shadow completeness on at most nine used points; [**Sections.nine_gap_one_classify**](NineClassify.lean) immediately classifies all nonempty gap-one VC-2 antichains on at most nine used points via `gap_one_classify_step`.
* [**Sections.tight_one_hole_twins_ge_ten**](ElevenOneHole.lean), [**Sections.eleven_tight_all_pairs_miss_two**](ElevenOneHole.lean), and [**Sections.eleven_failure_has_tight_all_pairs_miss_two**](ElevenOneHole.lean) deduce that for **every** minimal tight `Failure3` family of arbitrary support size $n$, every single-hole pair satisfies `10 ≤ (usedPoints (twins x y F)).card`, and on at most eleven used points no minimal tight `Failure3` family has any single-hole pair (`2 ≤ (missingLink F x y).card` for every distinct pair).

All six modules (`UniversalDeficit.lean`, `QuadraticDeficit.lean`, `NineGap.lean`, `VC1Shadow.lean`, `NineClassify.lean`, `ElevenOneHole.lean`) passed clean independent Lean 4.33.1 verification with `-DwarningAsError=true` (zero `sorry`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]`, reusing verified same-source ancestor `.olean` artifacts). No claim is made here regarding the full conjecture (the general dimension-three residual window remains `10 ≤ n ≤ limit3 t`, with 10-point minimal tight failures reduced to 2-hole 5-petal fans and 11-point minimal tight failures free of single-hole pairs).

## Eight-point gap-one classification and excluding single-hole pairs on ten points

* [**Sections.eight_gap_one_classify**](EightClassify.lean) classifies every nonempty gap-one VC-2 antichain (`Large 2 F`, $|H_2(F)|\le |F|+1$) on at most eight used points as either a complete layer `Layer 2 F` or a single-omission layer `Q.powersetCard r \ {X}` ($3\le r$, $|Q|=r+2$, $X\in\binom Q r$). The interior case ($|F|=27$ on 8 points with all sizes in $\{3,4,5\}$, [**Sections.interior_eight_ne_27**](EightClassify.lean)) is ruled out by coordinate-splitting shattered-pair deficits via [**Sections.six_shat_sharp**](EightClassify.lean) and [**Sections.seven_shat_deficit_bounds**](EightClassify.lean) together with [**Sections.vc1_ac_card_le**](EightClassify.lean).
* [**Sections.tight_one_hole_twins_ge_nine**](TenOneHole.lean) combines `eight_gap_one_classify` with `TightOneHole.tight_one_hole_no_layer` to prove that for **every** minimal tight `Failure3` family of **arbitrary** support size $n$, every single-hole pair `missingLink F x y = {z}` satisfies `9 ≤ (usedPoints (twins x y F)).card`.
* [**Sections.ten_tight_all_pairs_miss_two**](TenOneHole.lean), [**Sections.ten_tight_five_petals**](TenOneHole.lean), and [**Sections.ten_failure_has_tight_five_petals**](TenOneHole.lean) deduce that on ten used points no minimal tight `Failure3` family has any single-hole pair (`2 ≤ (missingLink F x y).card` for every pair), so `FanNine.narrow_support_forces_fan` at $d=3, m=2$ forces a 2-hole 5-petal fan (a triple $T\in H_3(G)$ and disjoint 2-set $Z$ with `gaps 3 G S = Z` for every pair $S\subset T$ and all five 4-sets `insert i T ∈ G` for $i\in Q\setminus(T\cup Z)$) inside every minimal tight subfamily $G\subseteq F$ of any 10-point `Failure3` family.

Both `EightClassify.lean` and `TenOneHole.lean` passed clean independent Lean 4.33.1 verification with `-DwarningAsError=true` (zero `sorry`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]`, reusing verified same-source ancestor `.olean` artifacts). No claim is made here regarding the full conjecture (the remaining 10-point case is now reduced to 2-hole 5-petal fans, and the general dimension-three residual window remains `10 ≤ n ≤ limit3 t`).

## Eight-point gap-one pair shadow completeness

* [**Sections.six_seven_shat_deficit_le_four**](EightGap.lean) proves that every VC-dimension at most two antichain $L$ on at most six points with $|L|\ge 7$ shatters at least $|L|-4$ pairs, via coordinate splitting (`DenseTraces.no_common_trace`), `SevenGap.five_shattered_sharp`, Sperner split-coordinate lower bounds, and degree-sum counting.
* [**Sections.eight_complete**](EightGap.lean) proves gap-one pair shadow completeness on at most eight used points: every antichain $F$ of VC dimension at most two with all member sizes at least three, $|H_2(F)|\le |F|+1$, and $|\bigcup F|\le 8$ has complete pair shadow on $\bigcup F$. At a hypothetical nonedge $u\not\sim v$ (`|W| = 6`), nondeletability (`SevenClassify.seven_gap_one_classify` + `NoAttach.nondeletable_of_layer_minus_one_classify`), `five_shattered_sharp`, `six_seven_shat_deficit_le_four`, and `GraphEndpoint.eight_nonedge_graph_degree_le_four` force both links to be $K_4-e$ on 4 points shattering 4 pairs each (`|N_u\cap N_v|\le 2`), yielding a contradiction on the complementary double section $C$.

`EightGap.lean` passed Lean 4.33.1 verification (zero `sorry`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]`, reusing verified same-source ancestor `.olean` artifacts). No claim is made here regarding the full conjecture.

## Seven-point gap-one classification and excluding small/layer double sections at single-hole pairs

Five new modules complete the seven-point gap-one classification and establish global structural obstructions for single-hole pairs of dimension-three failures:

* [**Sections.seven_gap_one_classify**](SevenClassify.lean) proves that every nonempty gap-one VC-2 antichain (`Large 2 F`, $|H_2(F)|\le |F|+1$) on at most seven used points is either a complete layer `Layer 2 F` or a single-omission layer `Q.powersetCard r \ {X}` with $3\le r$, $|Q|=r+2$, and $X\in\binom Q r$ (ruling out interior 20-member families on 7 points via two-point cut/twin counting).
* [**Sections.one_hole_small_twins_rigid**](OneHoleRigidity.lean), [**Sections.one_hole_no_z_in_single_outside**](OneHoleTriple.lean), [**Sections.one_hole_forces_triple**](OneHoleTriple.lean), and [**Sections.one_hole_ten_classify_of_le_seven**](OneHoleTenCases.lean) prove sharp rigidity for small double sections at a single-hole pair `missingLink F x y = {z}` of any `Failure3` family (without minimal tightness): $|U|\le 6$ forces $|Q|\le 11$, $D = U^{(r)}$, $K = U^{(2)}\cup\{\{u_0,w_0\}\}$, and unique 4-set membership $\{x,y,u_0,w_0\}\in F$; with a single outside point $w$, $z\in U$ is ruled out in every dimension-three support size $n\ge 10$ and $z\notin U$ forces a single-hole triangle `missingLink F x u0 = missingLink F y u0 = {z}`.
* [**Sections.tight_no_private_face**](TightOneHole.lean), [**Sections.one_hole_no_full_rest_all**](TightOneHole.lean), [**Sections.tight_one_hole_no_layer**](TightOneHole.lean), [**Sections.tight_one_hole_twins_ge_eight**](TightOneHole.lean), and [**Sections.ten_tight_one_hole_full_support**](TightOneHole.lean) prove that no minimal tight family `Tight d F` with $|F|\ge 2$ has a private $d$-face; consequently, for **every** minimal tight `Failure3` family of **arbitrary** support size $n$, the double section `twins x y F` at any single-hole pair can be **neither** `Layer 2` **nor** a single-omission layer `U.powersetCard r \ {X}` on any $U$, and therefore must satisfy `8 ≤ (usedPoints (twins x y F)).card` (forcing full support `usedPoints (twins x y F) = rest x y F` at $n = 10$).

These five modules passed Lean 4.33.1 checks (zero `sorry`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]`, reusing verified same-source ancestor `.olean` artifacts). No claim is made here regarding the full conjecture (the dimension-three residual window remains `10 ≤ n ≤ limit3 t`, with the eight-point gap-one theory and `n = 10` exclusion in progress).

## Ruling out nine-point dimension-three failures, seven-point gap-one completeness, and six-point classification

Eleven new modules extend the dimension-two gap-one theory and raise the dimension-three support lower bound from nine to ten:

* [**Sections.seven_complete**](SevenGap.lean) proves pair-shadow completeness on at most seven used points: any antichain of VC dimension at most two, minimum size at least three, and $|H_2(F)|\le |F|+1$ on $|\bigcup F|\le 7$ has complete pair shadow on $\bigcup F$. It builds on `five_shattered_sharp`, `five_shadow_ge`, `large_two_five_gap`, and `seven_link_le`.
* [**Sections.six_gap_one_classify**](SixClassify.lean) proves `three_uniform_six_le_13` (every 3-uniform VC-2 family on six points has at most 13 members) and classifies every nonempty gap-one VC-2 antichain with minimum size at least three on at most six used points as either `Layer 2 F` or a single-omission complete layer `Q.powersetCard r \ {X}` with $3\le r$ and $|Q|=r+2$.
* [**Sections.nine_no_failure**](NineNoFailure.lean) and [**Sections.dimension_three_iff_windows_ten**](TenFiniteThree.lean) rule out every dimension-three failure on at most nine used points (`Failure3.support_ge_ten : 10 ≤ (usedPoints F).card`), combining `FanNine.five_petals`, `SixClassify.six_gap_one_classify`, and `SevenGap.seven_complete` (using that `{x, t, z}` is also a hole to rule out `z` from `twins x y F`). This raises the finite-window lower bound in `FiniteThree` from `9 ≤ n` to `10 ≤ n`.
* [**Sections.one_hole_no_full_rest**](OneHoleFullU.lean) and [**Sections.one_hole_no_minus_one**](OneHoleMinusOne.lean) rule out single-omission layers `U.powersetCard r \ {X}` (`r ≥ 3`, `|U| = r + 2`, `U ⊆ (rest x y F).erase z`) as `twins x y F` at any 1-hole pair `missingLink F x y = {z}` of a `Failure3` family (and full layers on the entire `U = (rest x y F).erase z` when `|U| ≥ 6`).
* [**Sections.near_link_degree_le_omit**](NearDegreeLaw.lean), [**Sections.graph_shattered_deficit_le**](GraphDeficit.lean), [**Sections.nonedge_shattered_deficit**](LinkBudget.lean), [**Sections.nonedge_graph_endpoint_bound**](GraphEndpoint.lean), and [**Sections.nondeletable_of_layer_minus_one_classify**](NoAttach.lean) prove sharp gap-one local laws, graph shattered-pair deficit bounds (`|Q|-3` even, `|Q|-4` odd), endpoint degree bounds (`|N(v)|+4 ≤ |∪F|`, `+5` for odd `|N(u)|`), and non-attachability into `Layer 2` or single-omission layers (`no_deletable_into_layer_minus_one_any`).

These eleven modules passed Lean 4.33.1 checks (zero `sorry`, zero warnings, axioms `[propext, Classical.choice, Quot.sound]`). No claim is made here regarding the full conjecture (the dimension-three residual window is now `10 ≤ n ≤ limit3 t`, and the seven-point gap-one classification is still in progress).

## Gap-one pair shadow completeness on six points and five-point shattered pairs

Let $F$ be an antichain of VC dimension at most two with every member of size at least three and pair shadow satisfying $|H_2(F)|\le |F|+1$.

* [**Sections.near_degree**](NearRemoval.lean) proves a point deletion rule: if a support point $u$ is omitted by some member, then $3\le d(u)\le |F_u|$, and whenever $|F_u|\le d(u)$ deleting $u$ preserves $|H_2|\le |\cdot|+1$.
* [**Sections.dense_four**](SmallSections.lean) proves that on at most four used points an antichain of size $\ge2$ members has $|H_2|\ge |F|+2$ (`four_gap`), and an antichain of size $\ge1$ members with $|F|>|\bigcup F|$ must use exactly four points and lie in $\binom{\bigcup F}{2}$.
* [**Sections.dense_penalty**](DenseTraces.lean) and [**Sections.six_complete**](SixGap.lean) prove that whenever $|\bigcup F|\le 6$ and $|H_2(F)|\le |F|+1$, the pair shadow graph is complete on $\bigcup F$. At a nonedge $u\not\sim v$, an overloaded link $L=F_u$ would use four points in $L\subseteq \binom Q2$ with $|L|\in\{5,6\}$, and disjointness of shattered pairs between $L$ and $\pi_v(F\setminus F_u)$ (`no_common_trace`, `project_pair_budget`, `dense_penalty`) contradicts $|H_2(F)|\le |F|+1$; deleting both endpoints then lands on at most four points, contradicting `four_gap`.
* [**Sections.five_shattered_pairs**](FiveShatter.lean) proves that any antichain $L$ on at most five points with $|L|\ge 6$ shatters at least $|L|-3$ pairs (requiring no VC bound or minimum-size hypothesis), via link/omission Sperner floors (`sperner_floor`, `deg_shat_ge`), pair-link bounds (`pair_sperner_bounds`, `six_link_forces_three`), and degree-sum counting (`sum_deg_shat`).

These five modules passed incremental Lean 4.33.1 checks (reusing verified same-source ancestor `.olean` artifacts, zero `sorry`, axioms `[propext, Classical.choice, Quot.sound]`). No claim is made here regarding the full conjecture or the seven-point case (still under verification).

## A five-petal requirement on nine points

[**Lubell.five_petals**](FanNine.lean) proves that a dimension-three failure on at most nine used points must use exactly nine. Some triple $T$ has a point $z$ outside it such that every pair in $T$ has exactly the same sole missing extension $z$. **All five** sets $T+i$ for the other five points $i$ are members of the original family. Containment in a larger member does not suffice for this conclusion. This is a necessary configuration, not an example of failure.

The same theorem's general form applies to every $d\ge1$. Assume each $(d-1)$-set of support points is missing at least $m$ extensions in the shadow and there are at most $2d+2+m$ used points. Then a failure forces a $d$-face whose $(d-1)$-subsets have the same $m$ missing points, with all $d+2$ possible singleton extensions in the original family. See [LocalOmissions](LocalOmissions.lean) and [NinePoint](NinePoint.lean).

For the proof, charge each member $A$ a share $1/\binom{|A|}d$ at each of its $d$-faces. The width of every link is at most $d+2$. If there are $k$ singleton extensions at a face, all nonsingleton extensions avoid those $k$ points. On $u$ remaining used points they pay at most $\binom u2/\binom{d+2}2$ together, by [LinkRatio](LinkRatio.lean) and the local Lubell inequality. Since $k+u\le d+2$, the total including $k/(d+1)$ is at most one unless all $d+2$ extensions are singletons. A mixed link has strict slack. See [LinkCapacity](LinkCapacity.lean) and [FanObstruction](FanObstruction.lean).

## A local rational weight test in every dimension

For an actual $d$-face $T$, let $w(T)$ be the number of points in the union of the sets $A\setminus T$ over members $A$ containing $T$. Give a member $A$ total weight

$$m(A)=\sum_{T\in\binom Ad}\binom{w(T)}{|A|-d}^{-1}.$$

[**Lubell.mass_shadow**](MassCriterion.lean) proves both conclusions if $m(A)\ge1$ for every member. Conversely any failure has a member of weight below one and a face $T$ in that member with $w(T)>|A|$. Here $w(T)$ counts distinct extensions, not incidences with multiplicity.

In [LocalMass](LocalMass.lean) each face pays at most one in total, by the Lubell inequality on its own link. A link containing different ranks pays strictly less. [StrictLubell](StrictLubell.lean) derives this strictness from the [Ahlswede–Zhang identity](https://doi.org/10.1016/0001-8708%2890%2990023-G) in Mathlib. Among the smallest link members choose one with maximum overlap with a larger member. Adding a point from the larger member leaves a nonempty intersection of all link members below the enlarged set, contributing a positive correction.

A mixed minimal tight family has a face shared across a rank cut, so some member receives less than one. Passing back to the original family can only increase the local widths and decrease that member's weight. This proves the stated necessary condition without any assumption on the number of different ranks.

## Explicit finite tests at a prescribed missing-degree cap

[**Sections.cap_iff_window**](FiniteThree.lean) gives a finite equivalence for each $t$. Test only families on $\mathrm{Fin}(n)$ with

$$9\le n\le 98t^2+84t+4$$

whose union is the entire test ground set. The test additionally requires at least seven members of size above four, vertex cover number at least four for pairs sharing a four-set, at least one missing triple through each pair, and two distinct missing triples through at least one pair. All the original antichain, minimum-size and VC hypotheses remain in force.

[PointRemoval](PointRemoval.lean) transfers a failure to its actual support by relabeling. It checks shattering, the actual shadow, complete layers on arbitrary subsets and the missing-degree cap. Hence no condition on unused points is imposed on the original question. The equivalence holds without passing to a minimal subfamily. There are still infinitely many possible caps, and the test ranges have not been exhaustively searched.

## Improved bound from one high-incidence point

[**Sections.dense_shadow**](TighterSupport.lean) proves both conclusions in dimension three when the actual support has more than

$$98t^2+84t+4$$

points and each pair of support points lies in at most $t$ missing triples. For example, at $t=2$ any failure has at most 564 used points. The argument does not exhaust these finite cases. The case $t\le1$ is proved without a size restriction below.

We can replace the sunflower extraction in the first quadratic bound by a single high-incidence column. On the remaining $n-4$ points the second double section has at least $n-4-7t$ members, all of size at least two. If no point occurs in more than $L=14t+11$ members and the section has more than $2L$ members, the columns through a given row are nested. Otherwise the two columns realize all four patterns, since their union misses a row. A smallest such column gives a private point by incomparability. Choosing one per row leaves at most $7t$ points, which must still cover every row. This limits the section to $7tL$ members. See [HeavyPoint](HeavyPoint.lean).

Beyond the displayed bound a point lies in at least $L+1$ rows. This is enough for the simultaneous-variation argument below, which needs only a common point, not equality of all pairwise intersections. This improves the constant without changing the range of missing degrees allowed.

## Dimension three at bounded missing pair degree

[**Sections.bounded_missing_shadow**](QuadraticSupport.lean) proves both parts in dimension three for any antichain in the question whose support size $n$ satisfies

$$n>203t^2+327t+131,$$

where **each pair** of distinct support points has at most $t$ third support points absent from its triple link. There is no assumption that some pair has degree zero or one in this missing-triple system. Equivalently, for each fixed $t$ any counterexample has bounded support. The cap is measured on the original family throughout, since passing to a smaller subfamily could destroy it.

Here is the argument. Suppose a failure exists. Set $s=7t+4$ and $r=2s+4$. For distinct $x,y$ let $D$ be their double section. The exchange estimates below give complement degree at most $3t$ in the pair shadow of $D$. For any third point $z$, select a neighbor $w$ in that graph for which no point is a missing third point of both $xy$ and $zw$. At most $t^2$ choices are forbidden, by summing over the missing third points of $xy$.

The unit-petal theorem applied to the double section at $z,w$ inside $D$ yields $r$ rows with a common point $c$. Their four lifts to the original family are genuine members. [CorePair](CorePair.lean) shows that $xyc$ must be missing. Otherwise a missing triple through $x,c$ provides a point $v$ outside $x,y$ that cannot occur with $c$ in $D$. In the $r$ rows at least $r-1$ coordinates vary, by VC dimension one. At most $s+1$ coordinates fail to vary in each of two auxiliary double sections, at $c,z$ and at $v,u$, where $u=z$ if $v,z$ are neighbors and otherwise $u$ is any neighbor of $v$. Hence one point $i$ varies in all three families.

The four lifts and these two auxiliary sections now realize all traces on $c,z,i$ inside $D$, contradicting its VC dimension of at most two. See [Variation](Variation.lean). Interchanging the two pairs forces $zwc$ missing as well, contradicting the choice of $w$. See [CrossedHoles](CrossedHoles.lean).

This is a quantitative necessary condition for a failure. The argument leaves open the range below the displayed bound and the case of unrestricted missing pair degrees.

## A necessary grid after two exchanges, for arbitrary missing degrees

Let $F$ be a residual family at $d=3$ on $n$ used points. Write $t$ for an upper bound on all missing pair degrees and $s=7t+4$. If $r\ge2$ and

$$n>(r-1)(2s+3)+(t+1)(s+1)+1+s,$$

then [**Sections.forced_grid**](ExchangePetals.lean) gives the following. For any distinct $x,y,z$ one can choose a fourth point $w$ and $r$ distinct petals of size one over a common nonempty core. Each core-plus-petal set lifts to four actual members of $F$ by adjoining one of $x,y$ and one of $z,w$, in all four combinations. More strongly, [four_petals](ExchangePetals.lean) works for every $w$ adjacent to $z$ in the pair shadow of the double section at $x,y$.

[ExchangeDepth](ExchangeDepth.lean) proves that the first double section falls at most $t$ short of its pair shadow. Its pair shadow has at most $3t$ missing neighbors per point among the other $n-2$ points. The second double section is a VC-one antichain of size at least $n-s$. For each of its used points $i$, a missing triple through $x,i$ supplies a forbidden partner. The positive-petal bound below applies with the original ground set and these partners.

## A finite bound from one pair in dimension three

For distinct support points $x,y$ let $c(x,y)$ be the number of third support points not forming a shadow triple with them. Suppose $c(x,y)\le1$ and $c(x,a)+c(y,a)\le m$ for each other support point $a$.

[**Sections.one_hole_shadow**](HoleSize.lean) proves both parts of Zhao–Ge 4.1 at $d=3$ if the support size exceeds $2m^2+5$. Consequently, if $c$ is globally bounded by $t$ and some pair misses at most one third point, any counterexample has at most $8t^2+5$ support points. For families where every pair misses at least two third points, the quadratic estimate at the start of this note applies.

The stronger [one_hole_size](HoleSize.lean) uses only the maximum missing degree in the exchange graph of the shadow on the other points. The union of the two missing links bounds that degree, without needing to count overlaps twice. In a counterexample every pair has at least one missing third point, so the selected pair has exactly one, say $z$. Each other vertex has a nonneighbor in the exchange graph, except possibly $z$. The double section has deficit at most one if nonempty, by the strict projection allowance. Applying [near_container](ContainerSize.lean) on the remaining points proves the support estimate. The empty double section is handled directly. [SingleHole](SingleHole.lean) gives the link and projection bounds.

## Dimension three with at most one missing third point per pair

[**Sections.linear_missing_shadow**](LinearTripleShadow.lean) gives both conclusions in dimension three when the triples missing from the actual shadow on the support form a partial Steiner triple system. Equivalently, no two missing triples share a pair. Together with the full-codegree pair result, any residual family at $d=3$ must have at least one missing triple through **each** pair and at least two through **some** pair.

It is enough to consider at least eight support points and exactly one missing third point per pair. Fix a missing triple $xyz$ and project away $x,y$. In the exchange graph $K$ of the shadow, $z$ is adjacent to all remaining vertices. On the other vertices, the two links of $x,y$ each omit a perfect matching and those matchings are disjoint. Hence every vertex there has exactly two nonneighbors. See [LinearHoles](LinearHoles.lean).

Let $D$ be the original double section. Its members have at least three points, its VC dimension is at most two and $H_2(D)\subseteq K$. By the degree obstruction below and [ConeDeficit](ConeDeficit.lean), $|D|+2\le |K|$, even allowing $K$ to contain extra edges. Meanwhile the only missing projected faces of size at most one are the empty set and possibly the singleton $z$. The projected excess is at most one if $D$ is nonempty. If $D$ is empty it is at most two and $K$ has at least five edges. The projection identity in [TripleCost](TripleCost.lean) therefore gives strictness in both cases.

## Dimension three with one full-codegree pair

[**Sections.through_pair_shadow**](PairClassification.lean) proves both parts for $d=3$ whenever **one pair** occurs with every third point of the support. This closes the one-unit gap described below. No restriction is placed on member sizes beyond the original minimum. In any residual family at $d=3$, missing triples must therefore cover **every pair** of support points.

The main step [**Sections.strict_allowance**](StrictMarks.lean) applies in all dimensions $d\ge3$. If two members differ by exchanging $x,y$, the allowance inequality below is strict. For a full-codegree pair in dimension three the only possible allowance is the empty set. The strict estimate removes that one unit.

Here is the rigidity argument. In the marked Sauer bound, equality forces each low face containing no mark to be the direction set of a full cube. Indeed, at any coordinate the projection inequality, the double-section inequality and the count of lost marks must all be equalities. Removing a coordinate of an unmarked face then leaves a face in the double section. Iterating lifts the cube. See [MarkedRigidity](MarkedRigidity.lean).

For a direction set of size at least $d-1$ avoiding marks, the entire cube avoids marks. If the top contained a mark, one could delete a direction outside the mark and obtain two comparable members containing it. Thus when all members have size at least $d-1$, the part avoiding every mark attains the unmarked Sauer bound on its actual low faces. Every member of size at least $d$ in that part lies in a full $d$-cube. See [MarkedExtremal](MarkedExtremal.lean).

For the two-point projection, mark exactly the missing $(d-1)$-faces. A double-section member avoids these marks, has size at least $d$ and cannot lie in a three-cube. This proves strictness. With a full-codegree pair, the dimension-two result applied to the double section forces a complete link, reducing to the single-point result below. This proof uses the exact overlaps of the projected faces.

## Dimension three with one complete link

[**Sections.hub_shadow**](HubClassification.lean) proves both parts at $d=3$ whenever there is a point $x$ on the support such that **every triple through $x$** belongs to the actual shadow. No coverage of triples avoiding $x$ is assumed. Consequently every point of a residual family at $d=3$ must lie in a missing triple.

Fix another point $y$. In the projection deleting $x,y$, every remaining singleton comes from a triple containing both endpoints and every remaining pair comes from a triple containing $x$. Every shattered triple is automatically a projected shadow face. Thus the projected Sauer bound is at most one above the projected shadow count.

Suppose the family has at least as many members as shadow faces, and at least five support points are used. The exchange family on the shadow side consists of pairs and its union contains all remaining points, so it has at least two members. The projection identity therefore forces a nonempty double section on the original side. The [cube argument](TripleProjection.lean) removes the potential extra unit in the Sauer bound. Using the formalized dimension-two theorem now gives an exact complete layer in the double section, on all support points except $x,y$. See [TripleHub](TripleHub.lean).

Varying $y$ fills the original layer, both for sets containing $x$ and those avoiding it. Smaller supports follow from the earlier one-interior-rank theorem. The known ambient binomial bound in dimension three goes back to [Anstee and Sali (1997)](https://doi.org/10.1016/S0012-365X%2896%2900137-9). Here the right-hand side counts only the triples actually present.

### Intermediate one-unit obstruction, now excluded

[**Sections.through_pair_defect**](OneDefect.lean) was a necessary condition on a residual family at $d=3$ before the strict marked estimate above excluded this case. Suppose the pair $x,y$ occurs and every third point on the support occurs with the pair. Let $D$ consist of the sets avoiding $x,y$ that can be extended with either endpoint to a member. Define $K$ in the same way from $H_3(F)$.

Then $D$ is a nonempty antichain of VC dimension at most two and minimum size at least three. Its actual pair shadow equals $K$ and has exactly **one more pair than there are members of $D$**. The graph $K$ on the remaining points is incomplete and has minimum degree at least two. The projection of $F$ exceeds that of $H_3(F)$ by exactly one.

Indeed the marked estimate gives $|K|\le |D|+1$. If $D$ attained its own shadow bound, the dimension-two theorem would give a complete layer and $K$ could add at most one edge to the resulting complete graph. [Two distinct neighbors at every remaining point](AlmostPair.lean) follow from tightness, so no new point could occur. Completeness of $K$ would give a complete link at $x$, which the preceding result rules out. This leaves exactly the stated one-unit gap.

## A one-unit deficit in dimension two

[**Sections.no_two_missing**](TwoMissing.lean) rules out a particular pair-shadow graph for a VC-two antichain of sets of size at least three with $|H_2(F)|\le |F|+1$. The graph cannot consist of a universal vertex $z$ with at least five neighbors, each of which has exactly two nonneighbors among the other neighbors of $z$.

The more general [degree obstruction](DegreeObstruction.lean) uses [double counting](NearGraph.lean) to find a neighbor $a$ of $z$ in more members than its graph degree. For any neighbor $w$ of $z$ not adjacent to $a$, the common neighborhood of $z,w$ must be a clique. Otherwise the double section at $z,w$ spends the entire available unit, forcing its complementary projection to be shattering-extremal. [The section at $a$](LinkExcess.lean) inherits extremality and has no three-term inclusion chain, since $w$ cannot occur with $a$ and only $z$ is left to restore. Thus it has VC dimension at most one, contradicting the choice of $a$.

### A finite obstruction at bounded complement degree

[**Sections.near_size**](NearSize.lean) gives a uniform estimate. Let $U$ contain the support of an antichain of VC dimension at most two, with member sizes at least three and at most one more shadow pair than members. Suppose every point of $U$, with one possible exception, has a nonneighbor in the pair-shadow graph. If the maximum number of nonneighbors, excluding the point itself, is at most $m$, then $|U|\le 2m^2+3$.

The proof uses [distance two in the complement](DistanceCover.lean). Otherwise the exceptional point has at least three neighbors. Double counting gives another point $a$ in more members than its degree. Take a nonneighbor $w$ of $a$ and a point $b$ outside the closed radius-two ball around $w$ in the complement. The edge $bw$ dominates the original graph, so the projection argument above forces its common neighborhood to be a clique. Every point except possibly the exceptional one then lies in the radius-two ball of $b$ or $w$, each of size at most $m^2+1$.

## Two equivalent counting problems

[**conjecture_iff_projections** and **conjecture_iff_swaps**](ProjectionReduction.lean) each reduce **both** parts of Zhao–Ge 4.1 to a single counting inequality. These are equivalences, with the new inequalities still open here.

Keep the hypotheses of Conjecture 4.1. It suffices to consider $d\ge3$ and minimal tight families $F$, meaning $|F|=|H_d(F)|$ and $|G|<|H_d(G)|$ for each nonempty proper subfamily $G$. Put $H=H_d(F)$. Write $p_{xy}(F)$ for the number of distinct sets left after deleting $x,y$ from every member. Write $e_{xy}(F)$ for the number of sets $S$ avoiding $x,y$ with both $S+x,S+y$ in $F$, setting it to zero for $x=y$. The two equivalent targets separately read

$$\sum_{x,y}p_{xy}(F)\le\sum_{x,y}p_{xy}(H), \qquad
\sum_{x,y}e_{xy}(F)\ge\sum_{x,y}e_{xy}(H).$$

Both sums range over ordered pairs in the ambient set. The second target compares twice the number of edges obtained by exchanging one point within the same rank. The first follows from the full conjecture by complementation on the support of a complete layer, which induces a bijection after projection.

For the converse, [SwapSections](SwapSections.lean) uses the antichain identity $p_{xy}+e_{xy}=|F|$. The family $D$ counted by $e_{xy}(F)$ is an antichain of VC dimension at most $d-1$ with sizes at least $d$. Its actual $(d-1)$-shadow lies in the family counted by $e_{xy}(H)$. Induction gives the **reverse** exchange inequality separately at every pair. Therefore the desired sum bound forces equality at every pair.

For a co-occurring pair the latter family is nonempty. Thus $D$ is a complete layer and its shadow is the entire exchange family on the shadow side. [SwapClosure](SwapClosure.lean) shows that the union of all members containing the pair is exactly the support of this complete layer together with the two endpoints. Replacing one endpoint by any third point of that union leaves the union unchanged. [SwapRigidity](SwapRigidity.lean) then fills a complete layer on this union. Saturation and passage to minimal tight subfamilies finish the reverse implication. This generalizes the two-point method in [Zhao and Ge, Appendix A](https://arxiv.org/pdf/2611.24505#page=10).

### A bound for projections without tightness

[**Sections.cut_allowance**](CutAllowance.lean) gives a quantitative bound for every two-point projection, including those outside the tight case. For $d\ge2$, put $P=\pi_{xy}F$, $V=\pi_{xy}H_d(F)$ and let $L_j(P)$ contain all faces of members of $P$ of sizes at most $j$. Then

$$|P|\le |V|+|L_{d-2}(P)\setminus V|.$$

In particular, for $d=3$ if every triple through the chosen pair is present on the support, the excess is at most one. This estimate alone does not eliminate the last unit in the tight case.

[**Sections.face_marks_bound**](MarkedProjection.lean) formalizes the [earlier hand argument](../../partial-results-20261228/shadows/投影与跨层核对.md), generalizing Zhao–Ge Lemma A.2. In a family of VC dimension at most $d$, one can subtract a whole antichain of faces below size $d$ from the face-count version of the Sauer bound, provided each marked face occurs and the members containing it are mutually incomparable and strictly larger. Upon deleting one marked coordinate, the unextended marks stay with the projection. Marks using the coordinate can descend to its double section. The two other classes of marks use disjoint parts of the unoccupied link shadow by incomparability. See [MarkedFaces](MarkedFaces.lean).

Apply this to the $(d-1)$-faces of $P$ absent from $V$. Every original member containing such a face avoids both deleted points, so its local antichain condition is inherited. This pays for the entire missing $(d-1)$-layer.

### A missing face is necessary for a bad projection

[**Sections.unpaid_witness**](ProjectionWitness.lean) proves the following at any $d\ge3$ for an admissible minimal tight family. Suppose $x,y$ occur together and $p_{xy}(F)>p_{xy}(H_d(F))$. The projected family must shatter some nonempty set $S$ of size strictly less than $d$ that is absent from the projected shadow.

To see where the extra unit goes, suppose all nonempty shattered sets are present in the projected shadow. Pajor's bound leaves room for an excess of at most one, accounting for the empty set. Tightness ensures at least two exchanges on the shadow side, since removing a member preserves each $d$-face containing the chosen pair. Thus an excess requires a nonempty double section. Equality in Pajor's bound and coverage of every projected $d$-face by the shatterer then force each projected member of size at least $d$ to lie in a full $d$-cube.

For a double-section member $R$, any strict subset present in the projection must lift with *both* endpoints, and any strict superset must lift with *neither*. Each of these two classes is therefore an antichain. Every vertex of a cube of dimension at least three has a two-step inclusion chain above or below it, a contradiction.

[StrongCubes](StrongCubes.lean) includes proofs of the classical strong-shattering bound and extremality criterion. See the [shattering-extremal families literature](https://arxiv.org/abs/1710.03165). [CubeThrough](CubeThrough.lean) and [TripleProjection](TripleProjection.lean) formalize the cube and double-section argument.

### Why the stronger pointwise test fails without tightness

[**Sections.Control.control**](ControlProof.lean) gives an admissible family in every $d\ge3$ with $|F|<|H_d(F)|$ yet $p_{xy}(F)>p_{xy}(H_d(F))$ for a particular co-occurring pair. This refutes the **unrestricted pointwise** version. The summed test on minimal tight families remains open.

Take $Q$ of size at least $2d-1$ and two new points $x,y$. For each $T\subseteq Q$ with $|T|$ successively $d-3,d-2,d-1,d$, take $Q\setminus T$ together with the respective label $\varnothing,\{y\},\{x\},\{x,y\}$. These labels prevent containment. Each member omits at most $d$ points, so the VC bound holds. The two sizes are different and the upper-rank theorem gives strictness. After forgetting $x,y$, the original family has size equal to the sum of four binomial coefficients. A projected shadow set has size between $d-2$ and $d$, so only the last three coefficients are available. See [CutControl](CutControl.lean) for the construction.

## Equivalent remaining problem

[**VCShadow.conjecture_iff_no_residual**](Residual.lean) reduces the full conjecture to the nonexistence of the single family described by `ResidualFamily`. This reduction retains both directions of equality. It uses the earlier [minimal tight family](../../partial-results-20261228/shadows/ShadowTight.lean) and [one-interior-rank theorem](../../partial-results-20261228/shadows/ShadowOneMiddle.lean). A failure of the inequality itself also yields such a family. No proof of nonexistence is asserted.

For the statement in this directory, a **larger member** has size strictly greater than $d+1$. The residual family has all of the following properties at once.

* The actual shadow and family have equal size. Every proper nonempty subfamily has strictly more shadow faces than members. Two different member sizes occur strictly between $d$ and $|\bigcup F|-d$, so at least $2d+3$ points are used.
* At least $d+4$ members are larger. Removing any $d$ members still leaves a pair sharing a $(d+1)$-face. At the minimum size $m$, some pair of larger-than-$m$ members shares an $m$-face. Three larger members violate the fixed-differences condition below.
* A nonempty face of size below $d$ has a nonzero signed inclusion moment while all its strict supersets up to size $d$ have zero moments. The bound on the largest member below holds for the same family.
* The two-rank and end-rank cases split into an invertible incidence matrix or the indicated support obstructions in the code. Singularity is never required as a premise of the original question.

[**VCShadow.conjecture_iff_three**](DimensionTwo.lean) now gives the equivalent problem with $d\ge3$ entirely in Lean. This uses an independent formalization of the known $d=2$ proof in [Zhao and Ge, Theorem 4.4 and Appendix A](https://arxiv.org/pdf/2611.24505#page=10). The mathematical low-dimensional result is theirs.

[SectionTools](SectionTools.lean) uses Mathlib's sections and Pajor inequality. [MarkedPairs](MarkedPairs.lean) proves the marked estimate of Lemma A.2, using the unmarked points as the budget. For any shadow edge $xy$, let $K$ be its common neighborhood, and $D$ the sets $A$ avoiding $x,y$ with both $A+x$ and $A+y$ present. [PairCut](PairCut.lean) proves $|F|+|K|\le |H_2(F)|+|D|$. [PairEquality](PairEquality.lean) shows that at equality $D$ is the full codimension-one layer on $K$. A maximal clique then gives a complete layer on its own support, with no ambient-support assumption. The exact statement is [Sections.dimension_two_shadow](DimensionTwo.lean).

## Two sizes with points outside the upper support

[**VCShadow.two_rank_cut_injective**](TwoRankBound.lean) proves full row rank on the actual $d$-shadow for sizes $d+1$ and $b>d+1$ when every smaller member uses a point outside the union of the larger members. The outside point can depend on the member. This gives the inequality. This result alone does not classify equality. In the reverse direction, any dependence in a two-size family has a nonzero support in which **some smaller member is covered by the union of the larger ones**.

Here is the proof. Write $Q$ for the upper support. Split a rational relation into bottom and upper weights $u,v$. For $|S|\le d$, sum the equations over $d$-sets containing $S$. This gives

$$\binom{d+1-|S|}{d-|S|} M_u(S)+\binom{b-|S|}{d-|S|} M_v(S)=0.$$

The two moments therefore vanish simultaneously. If $S$ uses any outside point both vanish. Choose an active bottom member $A$ minimizing $|U|$ for $U=A\cap Q$. Every proper subset $S$ of $U$ has zero bottom moment. Indeed its mass after excluding all outside points is zero. In inclusion-exclusion all terms involving outside points vanish through order $d$, and higher terms cannot have a contributing bottom member by minimality of $|U|$.

If $M_u(U)=0$, all proper moments inside $A$ vanish and the nonzero weight at $A$ shatters it. Otherwise $U$ is minimal with nonzero upper moment inside $U$. All traces on $U$ occur in upper members, supplying the traces on $A$ avoiding the outside points. Every trace using an outside point has nonzero bottom mass by inclusion-exclusion, again shattering $A$. Both cases contradict the VC bound. Thus only the upper uniform relation remains, and it too vanishes. See [SplitMoments](SplitMoments.lean) and [ExteriorSplit](ExteriorSplit.lean).

## A necessary size restriction for every candidate counterexample

Write $k$ for the number of members larger than $d+1$. If $|H_d(F)|\le |F|$, **every** larger member $B$ satisfies

$$\binom{q}{d+1}\le (q-d+1)k \qquad(d+1\le q\le |B|).$$

Thus a violation of this numerical condition proves strictness outright. Taking $q=d+3$, if $4k<\binom{d+3}2$, the only sizes that can occur in a counterexample are $d+1$ and $d+2$. Both must occur since the uniform case is known. See [bad_rank_window, bad_forces_adjacent and rank_window_strict](RankWindow.lean).

For the underlying local bound take any $Q$ containing no bottom member, where the bottom family $L$ consists of the $(d+1)$-members. Put $M_Q=(H_d(F)\setminus H_d(L))\cap\binom Qd$. Then

$$|L|+|H_{d+1}(F)\cap\binom Q{d+1}|\le |H_d(F)|+|M_Q|(|Q|-d)$$

for $|Q|\ge d$. Discard rows containing a face in $M_Q$. For distinct surviving rows $X,Y$, delete from $Y$ one point outside $X$. The remaining $d$-face is covered by a member of $L$ with its extra point outside $Q$. Hence the trace on $X$ is realized in $F$. Every surviving row is therefore independent of the other surviving rows together with $L$, by the vanishing-moment argument. Each discarded face in $M_Q$ costs at most $|Q|-d$ rows. See [WitnessedRows](WitnessedRows.lean).

If $|H_d(F)|\le |F|$, then $|M_Q|\le k$ since $|H_d(L)|\ge |L|$. Any $q$ points of a larger member give an admissible $Q$ with every $(d+1)$-row present. Substitution gives the first display.

## Arbitrarily many larger members with private omissions

[**VCShadow.private_omissions_shadow**](OmissionClassification.lean) proves both conclusions when every larger member misses a point present in every other larger member. No condition of this kind is imposed on the $(d+1)$-members. In the same file, **fixed_differences_shadow** gives both conclusions under the weaker assumption that whenever $B,C$ are larger members and $|B\setminus C|\ge2$, every larger member other than $C$ contains $B\setminus C$. The latter case reduces to private omissions or a star.

The quantitative step [FrameOn.shadow_defect](OmissionBound.lean) applies if on $q>d+1$ points $Q$ the larger members realize every one-point deletion, each uniquely. Let $L$ be the family of $(d+1)$-members and $M=H_d(F)\setminus H_d(L)$. Then

$$|L|+\binom{q}{d+1}\le |H_d(F)|+\binom{|M|}{2}.$$

Keep those $(d+1)$-subsets of $Q$ containing at most one member of $M$. Every discarded set is a union of two members of $M$. On any kept set $X$, each kept row $Y$ has a trace realized by $F$. For an adjacent pair use the one-point deletion omitting the point in $X\setminus Y$. Otherwise at least one deletion from $Y\setminus X$ leaves a $d$-face covered by a member of $L$. Its extra point must lie outside $Q$ by incomparability. This gives the desired trace. See [ManyOmissions](ManyOmissions.lean). Consequently all kept rows are independent modulo the bottom rows.

For private omissions take $q$ equal to the number of larger members. In a minimal tight family with $d\ge2$ and $q\ge d+4$, one has $|M|\le q-1$ by strictness on $L$, which cannot be empty since $\binom qd>q$. The displayed bound contradicts $\binom q{d+1}\ge\binom q3>q+\binom{q-1}2$. The smaller cases follow from the results below.

## At most $d+3$ larger members

[**VCShadow.few_large_three_shadow**](FewLargeThree.lean) proves the actual-shadow inequality and the full equality equivalence on arbitrary support when at most $d+3$ members have size greater than $d+1$. This includes arbitrarily many $(d+1)$-members. The small parameter $d=1$ uses the earlier link result. Here are the steps for $d\ge2$.

* Take a minimal tight family. The cases with at most $d+2$ larger members are treated below. Suppose there are exactly $d+3$. For a private $(d+2)$-face $U$ in a larger member $B$, another larger member $C$ cannot meet $U$ in at most $d$ points. Otherwise extend $U\cap C$ to a $d$-set $P$ in $C$. Deleting $C$ preserves coverage of $P$, giving a different member $A$ containing it. Choose $x\in C\setminus A$ and $y\in C\setminus(P+x)$. The rows $P+x,P+y$ both project onto $U$ just as $C$ does. On the first row, $A$ witnesses the trace of the second. Thus both can be adjoined before all $d+2$ facets of $U$, giving $d+4$ additional rows. See [TwoExtra](TwoExtra.lean).
* If $B\setminus C$ has at least two elements, every other larger member except $C$ must contain that whole difference. Indeed if $D$ misses a point there, mark it and a second point of the difference. Mark one point of $B$ outside each remaining larger member. At most $d+2$ points suffice and extending to $U$ contradicts the previous step. See [SharedDrops](SharedDrops.lean).
* [Frame](Frame.lean) shows that either the larger members are a star (excluded below), or each misses a point present in all the others. This gives $d+3$ distinct points $Q$ with all the single-point deletions of $Q$ realized as traces of larger members. Every $(d+1)$-subset of $Q$ lies in a larger member, so no bottom member is inside $Q$.
* At most $d+3$ shadow faces are absent from the bottom shadow, by tightness. Each $d$-set inside $Q$ has $3d>d+3$ distinct one-point swaps there. Applying this twice gives two adjacent bottom-shadow faces $P,R$ inside $Q$. See [FrameCounting](FrameCounting.lean).
* Pick $x\in Q\setminus(P\cup R)$ and $U=Q\setminus\{x\}$. This $U$ is private. The rows $P+x,R+x$ project to $P,R$ on $U$, witnessed by bottom members that leave $Q$. The larger member missing the sole point of $P\setminus R$ witnesses their mutual trace. The same two-extra-row argument contradicts tightness. See [FrameExclusion](FrameExclusion.lean).

## A small vertex cover of the overlap graph

[**VCShadow.overlap_cover_shadow**](OverlapCover.lean) proves the inequality and equality equivalence if removing at most $d$ members leaves pairwise intersections of size at most $d$. Equivalently, draw an edge for each pair sharing a $(d+1)$-face. This graph has a vertex cover of size at most $d$ in the case proved here. The conclusion counts the entire original family. The number of edges and the number of larger members are unrestricted.

Pass to a minimal tight family and write $G$ for the retained members. If $G$ has only $(d+1)$-members, the few-larger-members result applies. Otherwise choose a larger $B$ in $G$. Pick a point in $B$ outside each discarded member and extend to a $(d+2)$-face $U$ inside $B$. Only $B$ contains $U$.

Give the points of $B$ highest priority and truncate the other retained members to size $d+1$ as below. These rows are distinct and their traces on $U$ are unchanged. By tightness each $d$-face in $U$ still has a witness after removing $B$. The [facet lemma](PrivateFace.lean) adjoins all $d+2$ facets of $U$, disjoint from the chosen rows. This gives $|G|+d+1$ independent rows on the actual shadow, contradicting tightness. In particular any counterexample requires vertex cover number at least $d+1$.

## No bound on the number of larger members

[**VCShadow.disjoint_m_faces_shadow**](DistinctFaces.lean) proves both parts for any $m>d$ with all member sizes at least $m$, provided any two distinct members **larger than** $m$ intersect in fewer than $m$ points. There is no bound on the number or sizes of these members. In particular $m$ can be the minimum member size. Incomparability gives the same intersection condition for pairs involving an $m$-member. This case and the result with few larger members are complementary.

The main ingredient [top_independent](TopRows.lean) works without the intersection assumption. Order the ground set and keep the highest $m$ points of each member. The **distinct** resulting rows on $d$-faces are independent. In the support of a dependence, take an output $X$ maximizing its smallest point. Every other output in that support has lost only points below the minimum of $X$. Thus all traces on $X$ already occur in the original family. On a uniform layer all moments through order $d$ vanish. A minimal nonzero moment inside $X$ would force a shattered set larger than $d$ in the original family. But the moment on $X$ is exactly its own nonzero coefficient. See [UniformPivot](UniformPivot.lean).

For strictness pick a member $B$ larger than $m$, assuming at least two members. Give its points highest priority and truncate all the other members. The intersection bound prevents collisions and ensures all these outputs retain their whole intersection with $B$. Choose another member $A$ maximizing $|B\cap A|$ and $z\in B\setminus A$. Put $T=(B\cap A)\cup\{z\}$. Only $B$ contains $T$. Take an $m$-subset $Y$ of $B$ containing $B\cap A$ but omitting $z$, and another $m$-subset $X$ of $B$ containing $T$.

First adjoin $Y$. All old rows have realized traces on $Y$, so the same moment argument preserves independence. Next adjoin $X$. All old rows have realized traces on $T$, including the row $Y$ whose trace is witnessed by $A$. Only $X$ contains $T$, so again independence persists. These are $|F|+1$ rows whose columns lie in the actual shadow. The formalized uniform result handles the remaining case. This does not require the original mixed-size incidence matrix to have full row rank.

## Bound and equality when at most $d+2$ members are larger than $d+1$

[**VCShadow.few_large_two_shadow**](FewLarge.lean) proves both parts of the conjecture in this range on arbitrary support. The number of $(d+1)$-members is unrestricted. The new proof finishes the boundary case left by the clique reduction below.

In a minimal tight family with exactly $d+2$ larger members, each ordered pair of distinct larger members has difference of size one. If there are no bottom members this is a uniform family. Otherwise some bottom member $A$ and larger member $B$ intersect in a $d$-set $P$, by the cut property of a minimal tight family. No other larger member $C$ can contain $P$. Indeed choose $z\in C\setminus B$ and a private $(d+2)$-face $U$ in $B$. The row $P+z$ projects onto $U$ just as $A$ does. It would give an extra row in addition to all the facets of $U$.

Each of the $d+1$ larger members other than $B$ therefore misses a point of $P$. Two miss the same point. Adjacency forces every larger member to contain the common core left by deleting that point from $B$. See [StarReduction](StarReduction.lean).

[**VCShadow.star_strict**](ExtensionRows.lean) excludes this configuration even with arbitrarily many larger members, provided there are at least two. If these are $S+i$ for distinct $i$ outside $S$, take $W\subset S$ of size $d$ and $x\in S\setminus W$. Adjoin the rows $W+i$ for every such $i$ and also $W+x$ to the bottom rows. On $W+i$ all other new rows have trace $W$, witnessed by a different larger member. The full trace is witnessed by $S+i$. Thus a dependence using $W+i$ would shatter it in the original family. Removing these rows from consideration leaves only $W+x$ and the bottom rows, which are again independent. This proves strictness by counting the extra row. The more general `extension_bound` only requires suitable witnesses for the extensions of one $d$-face.

## Intermediate clique reduction

[**VCShadow.few_failure_clique**](UpperClique.lean) shows that if the full conclusion fails with at most $d+2$ larger members, there are exactly $d+2$ of them and every two distinct larger members differ by exactly one point in each direction. In particular the full conclusion holds in this range if their sizes vary, or two of them are at exchange distance greater than one. This is a necessary condition only.

Suppose $B,C$ are larger members with $|B\setminus C|\ge2$ in a minimal tight family. Reserve two points of $B\setminus C$ and one point of $B$ outside each of the other larger members except $B,C$. Extend the reserved points to $U\subseteq B$ of size $d+2$. As before, $U$ is private to $B$. Now $|C\cap U|\le d$. Some $(d+1)$-subset $X$ of $C$ retains the entire intersection but is not contained in $U$. Adjoin $X$ to the original small members first. A dependence using it would shatter $X$ in the original family. Since $X$ has the same trace on $U$ as $C$, we can still adjoin all $d+2$ facets. This gives $d+3$ additional independent rows. See [ExtraProjection](ExtraProjection.lean). In a counterexample the minimal tight subfamily must already use all $d+2$ larger members by the unrestricted support theorem below.

## Unrestricted support with at most $d+1$ larger members

[**VCShadow.few_large_shadow**](FreeSupport.lean) proves the actual-shadow bound and the equality equivalence whenever at most $d+1$ members have size greater than $d+1$. There is **no restriction** on the support, sizes of these larger members, or number of $(d+1)$-members. This supersedes the transversal requirement in the earlier argument below.

The main tool is [adjoin_facets](PrivateFace.lean). Take a $(d+2)$-set $U$ contained in a member of $F$. Suppose for each $d$-subset $P$ of $U$ there is a member containing $P$ but missing some point of $U$. Start with independent $(d+1)$-rows whose traces on $U$ occur in $F$. Adjoining all $(d+1)$-subsets of $U$ preserves independence on the $d$-columns.

Indeed, in the support of a row dependence every participating facet $X$ of $U$ would be shattered by that support. Choose a missing trace on $X$ in $F$. Only another facet $Y$ in the support could supply it. Their intersection $P$ has size $d$. By hypothesis a member containing $P$ misses a point of $U$. Since it cannot have trace $P$ on $X$, its trace on $U$ must be exactly $X$. This works for every participating facet. Now all traces of the support on $U$ occur in $F$, contradicting shattering of $X$. A dependence on the initial rows alone was excluded.

Apply this in an inclusion-minimal subfamily with at least as many members as shadow faces. Deleting a member preserves the shadow. If there is a larger member $B$, pick one point in $B$ outside each other larger member by incomparability. Extend these at most $d$ points to a $(d+2)$-set $U$ in $B$. Only $B$ contains $U$, so deletion of $B$ provides the required witnesses for every $P$. The original $(d+1)$-members give independent rows. Adjoining the $d+2$ facets now exceeds the size of the actual shadow, a contradiction. The uniform theorem and saturation conclude the classification. The local lemma itself places no limit on the number of larger members.

## Earlier proof using external transversals

**Both the inequality and the equality classification hold** if there are at most $d+1$ members of size greater than $d+1$ and all but at most one of these larger members $C$ have a set $E_C$ of at most $d+1$ points outside $C$ meeting every other member. The number of members of size $d+1$ is unrestricted. In particular, on at most $2d+3$ points the second assumption is automatic by taking $E_C=Q\setminus C$. Opposite pairs are allowed. In the general version the ground set can be arbitrarily large.

Here is the proof. If a nonempty family has at least as many members as shadow faces, take an inclusion-minimal such subfamily. It has equality and deleting any member preserves the shadow. The hypotheses above pass to this subfamily. Suppose it contains a larger member $B$, choosing the exceptional one if present.

For each of the at most $d$ other larger members $C$, use the indicated $E_C$. When $|E_C|=d+1$, fix a missing trace $P_C$ there. It is nonempty since $C$ realizes the empty trace. For each member $A\ne C$, mark a point in $A\cap E_C$, choosing one outside $P_C$ if $P_C\subseteq A\cap E_C$. Retaining the point when shrinking $A$ preserves both nonemptiness of the trace and avoidance of $P_C$. If $|E_C|\le d$ only nonemptiness matters.

Extend the marks in $A$ to a $d$-set $W_A\subset A$. Choose a representative $Y_A$ of size $d+1$ between $W_A$ and $A$. For $B$ choose two distinct representatives $Y,Z$ extending $W_B$. All representatives are distinct by the marked points and the antichain condition. Some other member contains $W_B$ because deletion preserves the shadow. It cannot be a tested larger member, so it has size $d+1$ and meets $B$ exactly in $W_B=Y\cap Z$.

The representatives have independent incidence rows on the actual $d$-shadow. Indeed, take the support of a nonzero relation. All moments through order $d$ vanish by uniformity. For each tested $C$, the mass of the empty trace on $E_C$ is zero. For $|E_C|=d+1$ this follows since a nonzero top moment would give all traces by inclusion-exclusion, including the missing one. The only representative avoiding $E_C$ is $Y_C$, so it has coefficient zero. The remaining support consists of original small members and possibly $Y,Z$. Every supported representative is shattered by the support. On $Y$ all those traces are already realized by the original family, since $B$ supplies the full trace and the member meeting $B$ in $W_B$ supplies the trace of $Z$. The same argument excludes $Z$, then the VC bound excludes a relation on the original small members alone.

This gives an extra independent row, contradicting equality. The minimal family therefore has only size $d+1$. Apply the formalized uniform theorem and the saturation of a complete layer to conclude for the original family. The argument uses a different matrix from the full row rank conjecture for the original members.

The exact statements are [sparse_shadow and short_sparse_shadow](SparseClassification.lean). The other modules are [Fence](Fence.lean), [Representatives](Representatives.lean) and [SparseUpper](SparseUpper.lean). This proves a sufficient condition, so in particular a counterexample on $2d+3$ points must have at least $d+2$ larger members.

## A necessary condition for a row dependence

Assume $|Q|>2r$ and each member has size $r$ or at least $|Q|-r$. This rank condition is automatic for $|Q|=2d+3$. The following result strengthens the [previous no-opposite-pair criterion](../../partial-results-20261228/shadows/ShadowEndRanks.lean).

If the rational incidence rows on $H_d$ are dependent, **one and the same subfamily** $G$ must satisfy all three conditions below.

1. Some $r$-member and its complement in $Q$ both belong to $G$.
2. The $r$-shadow of $G$ shatters **every** $r$-member of $G$.
3. Every $d$-face of $G$ belongs to at least two members of $G$.

Take $G$ to be the support of a nonzero relation. The previous criterion gives the first condition. For the second, spread each weight $u_B$ evenly over the $r$-sets in $B$, giving each $u_B/(|B|-d)$. This preserves the vanishing moments of order $d$ and makes all lower moments vanish as well. By incomparability each original $r$-member keeps its nonzero coefficient. Inclusion-exclusion gives a nonzero signed mass at every trace on it. The third condition follows from the original equations.

Consequently full row rank, hence $|F|\le |H_d|$, holds if the $r$-shadow fails to shatter the smaller member of each opposite pair. For example two disjoint complementary members of sizes $r,r+1$ with $r\ge2$ satisfy this test. The criterion also permits peeling members using conditions 2 and 3 before checking condition 1. Existence of such a subfamily by itself would establish neither dependence nor a counterexample.

See [TraceCore](TraceCore.lean) and [ActiveRanks](ActiveRanks.lean), especially `VCShadow.dependence_collision`, `traceSafe_injective` and `short_traceSafe_bound`. The distinction between the rank strengthening and the cardinality problem is discussed in [Bai, §19](https://zenodo.org/records/25558364). The previously published formalization [here](../../partial-results-20261228/shadows) supplies the definitions and the disjointness argument.

The results on this page are distinct from the small-shadow, asymptotic and weighted-uniform bounds discussed by [555tery](https://github.com/lefttosolve2/open-math-agents/pull/163449#issuecomment-7323737392) and the [ambient-size theorem of Ge, Wang, Xu and Zhang](https://arxiv.org/abs/2611.06860). We make no priority claim.

## Unit petals from a small support excess in VC dimension one

Let an antichain of VC dimension at most one have $N$ members on at most $N+s$ points, with $s\ge0$. For any $r\ge2$, if

$$N>(r-1)(2s+3)+s+2,$$

then [**Columns.slack_petals**](SlackPetals.lean) finds $r$ rows obtained by adding one distinct point to a common core, or by deleting one distinct point from a common set. All pairs differ by one exchange. The second orientation is a sunflower after complementation. No uniformity is assumed in the initial family. This complements the uniformity-based thresholds of [Fox, Pach and Suk](https://doi.org/10.4230/LIPIcs.SoCG.2021.37) and [OpenAI group 379](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/379.md).

Fix a reference row and orient each coordinate as the set of rows differing from the reference there. These columns are laminar by VC dimension one. Assign each nonreference row a smallest column containing it. The assignments are injective. Every assigned nonsingleton column has a maximal proper assigned subcolumn. Their owners differ in at least two coordinates by incomparability. One of those coordinates is unassigned and has the original assigned column as its least strict assigned ancestor. Thus these charges are distinct.

At least $N-s-2$ rows now have a private signed coordinate. After removing these private coordinates, at most $2s+2$ points remain, giving at most $2s+3$ different traces. Rows in a common trace class differ only in their own two private coordinates and must exchange them. See [RootedColumns](RootedColumns.lean), [PrivateColumns](PrivateColumns.lean) and [SinglePetals](SinglePetals.lean).

### Forcing the addition orientation

[**Columns.positive_petals**](OrientedPetals.lean) gives actual single-point petals with no complementation. Assume each point occurring in the rows has a forbidden partner in the given ground set, with which it never occurs. The partners can be chosen so that no point is used as a partner more than $t$ times. Under the preceding VC-one and size assumptions, it suffices that

$$N>(r-1)(2s+3)+(t+1)(s+1)+1.$$

Indeed a negative leaf is a point omitted just once. A point forbidden with it can only occur in the exceptional row. Its index must be unassigned, as that row was already assigned the negative coordinate. This charges at most $t(s+1)$ negative leaves to at most $s+1$ unassigned positions. The positive leaves in the same trace class have a common core, even retaining the negative coordinates. The same estimates give $|A|\le(t+2)(s+1)$ for any row taken as the reference.

## A test of sunflower and cover data

[**Probe.comparison**](ProbeComparison.lean) compares two *admissible* antichains. They are controls for a possible proof method. Neither contradicts the conjecture.

| Statistic | First family | Second family |
|---|---:|---:|
| Support size, number of members, uniform size, VC dimension | 28, 8, 4, 1 | 28, 8, 4, 1 |
| Sizes of the two nonempty pairwise intersections | 3, 1 | 2, 2 |
| Integral and fractional expectation thresholds of the upward closure | 1/2, 1/2 | 1/2, 1/2 |
| Actual 3-shadow | 31 | 32 |
| Unordered single-point exchanges | 1 | 0 |

[PetalProbe](PetalProbe.lean) gives the sets and exact kernel computations. [PetalPatterns](PetalPatterns.lean) proves the hypotheses and that **every** selection of at least three indices is a sunflower in the first family exactly when it is one in the second. There is no triple intersection, so only the empty-core selections qualify. [OpenAI group 379](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/379.md) guarantees a sunflower in sufficiently large uniform families for a fixed petal count. Here even the full index pattern for those petal counts fails to determine the two requested statistics.

For the thresholds we use the [group 175 conventions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/TalagrandExpectationThreshold.lean) including the empty set. The direct certificate in [CoverCost](CoverCost.lean) and [ProbeComparison](ProbeComparison.lean) works for any eight distinct four-sets with each point in at most two of them. At $p=1/2$ the eight generators cover their upward closure at cost $1/2$. For $p>1/2$, every test set $S$ lies in strictly fewer than $16p^{|S|}$ generators. Summing the eight fractional cover constraints gives cost strictly above $1/2$. This is a direct calculation on the original cover constraints. Neither comparison theorem nor any external proof placeholder is imported. The optional [exact enumeration](probe.py) uses only the Python standard library.

## Checks

Run `python3 replay.py` here with Lean 4.33.1 on PATH and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. The script builds the local import closure in a fresh directory. The author-side build from source and the printed axiom checks use only `propext`, `Classical.choice` and `Quot.sound` for the named results. No independent review or platform acceptance is claimed.
