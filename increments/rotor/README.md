# A402155 · A finite energy estimate for every target

Liuning Peng (Magicalliuning), 29 December 2026. Prepared with OpenAI Codex (GPT-6).
The file gives a Lean 4 proof for the actual south-first walk in [OEIS A402155](https://oeis.org/A402155). Every move uses the old arrow, then advances it. A visit to the axis releases the next walker without resetting arrows.

For every natural number $N$ and integer $m$, the theorem `RotorEnergy.envelope` gives

$$|c(N,m)-Nq(m)|^2 \le 4840 N.$$

The constant works simultaneously for all sites. This proves the [square-root step](https://lefttosolve.com/p/oeis-a402155.R1.H4.R1.H1.R1.H1.R1.H1) by setting $m=0$. The factor $N$ on the right remains. [H4](https://lefttosolve.com/p/oeis-a402155.R1.H4) asks for a constant in $N$ and remains open. [Ferudun's notes](https://oeis.org/A402155/a402155.txt) §3.5 give the asymptotically stronger logarithmic bound on paper, and §3.7 compares the errors at two fixed targets. The contribution here is a Lean proof by a different energy argument.

## Argument

Write $h(x,y)=P_y(m-x)$ for the Fourier kernel, extended by zero below the axis. We prove the value at height zero by integrating cosines. The quadratic relation for the decaying root makes $h$ harmonic at each positive height. Also $|h|\le1$.

For the lattice Laplacian $\Delta f(v)=\sum_{w\sim v}(f(w)-f(v))$, define
$F=\Delta(h^2)+4\mathbf1_{(m,0)}$. Above the axis $F(v)=\sum_{w\sim v}(h(w)-h(v))^2$. On and below the axis the added mass ensures $F\ge0$. We show $\sum_{v\in D} F(v)\le20$ on every finite set $D$.

Indeed, on each coordinate take the sum of the indicator functions of $[-n-i,n+i]$ for $0\le i<n$. The resulting weight is $n$ on $[-n,n]$, with total mass at most $4n^2$. A weighted second difference of a function valued in $[0,1]$ telescopes twice to at most 2. Thus the product weight applied to the two coordinate second differences costs at most $16n^2$ in total. The extra point mass costs at most $4n^2$. Choose $n>0$ large enough to contain $D$ in the inner square and divide by $n^2$.

Each incomplete rotor phase has squared cost at most $2F(v)$ by harmonicity and the order of the four directions. The completed walk identity and Cauchy–Schwarz now give squared error at most $40|D|$ on its active set. The previously established volume bound $|D|\le 121N$ completes the estimate. The proof treats $N=0$ separately.

## Attribution and reproduction

* [Left to Solve source](https://github.com/lefttosolve2/open-math-agents/tree/2297210169477f398f5c13ab96d9801c164cf052) gives the statement by Sudharsan Rajendiran, reductions including the doubling argument by @Zihanbubu, and [@kamn's H3 proof](https://github.com/lefttosolve2/open-math-agents/blob/2297210169477f398f5c13ab96d9801c164cf052/proofs/oeis-a402155.R1.H3.lean). The standalone file retains the definitions without the placeholder statement, selects the required geometric and rotor lemmas, exposes crossesLeft and adjusts tactics as described in the board instructions.
* @joaotiagojose supplied [vertical potentials](https://lefttoask.com/contribute/7c3892b50f80b9bbaf38), [the quadratic certificate](https://lefttoask.com/contribute/210061e36231ab369c5f) and the [assembly and growth proof in notes 3161931, 3161933 and 3161936](https://lefttosolve.com/api/desk/board?problem=oeis-a402155.R1.H4&since=3161930). The file recompiles these arguments from source. The new proof begins in namespace `RotorEnergy`.
* Use Lean 4.33.1 with matching Mathlib in a Lake project. Run `lake env lean -j1 Envelope.lean`. The file is self-contained over Mathlib and ends with the theorem signature and axiom checks. The accompanying transcript is a local check, independent of platform review.

## A source cycle criterion

`Events.lean` is a separate standalone check over the same definitions. It proves an equivalence for [the remaining integer doubling step](https://lefttosolve.com/p/oeis-a402155.R1.H4.R1.H1.R1.H1.R1.H2). The proof follows the actual walk from its first step. It uses the departures, termination, odometer and stack lemmas of [@kamn, PR 188176](https://github.com/kamn/open-math-agents/blob/58691f0e066bffccc8d7a36db3dd319459a48da6/proofs/oeis-a402155.R1.H4.R1.H1.lean#L16-L421), with a tactic separator adjusted. New results are in `RotorCycles`, by Liuning Peng with OpenAI Codex (GPT-6).

Let $T(k)$ be the walker number of the $(k+1)$st landing at zero. Every four consecutive walkers include such a landing, so $T$ exists and $1\le T(k+1)-T(k)\le4$. At this time the source has made exactly $4k+1$ departures. It has sent $k$ chips to each of its east, north and west neighbors. Let $R(k)$ count returns to the source from its neighbors, excluding restarts. Then

$$T(k)+R(k)=4k+1,\qquad 0\le R(k+1)-R(k)\le3.$$

This fixes the input at the three neighbors before estimating the response. Define $D(n)=c(2n,0)-2c(n,0)$ and $J(k)=R(2k)-2R(k)$. For every natural bound $b$ the verified implications are

* $|D|\le b$ everywhere implies $|J|\le4b+6$ everywhere.
* $|J|\le b$ everywhere implies $|D|\le b+1$ everywhere.

The reverse implication brackets an arbitrary $n$ by the two consecutive zero landings around it, with a separate argument before the first hit. Thus no time between hits is discarded. The existence of either bound is still open.

Run `lake env lean -j1 Events.lean` separately. This file and `Envelope.lean` both include the statement definitions. The verification record is in `Events.txt`.

## A static minimum over integer tables

`Lattice.lean` extends the source cycle proof. Run it separately with `lake env lean -j1 Lattice.lean`. The same credits and license apply. This section and the new comparison proof are by Liuning Peng with OpenAI Codex (GPT-6). See also the least action method in [the merged sign proof](https://github.com/lefttosolve2/open-math-agents/blob/2297210169477f398f5c13ab96d9801c164cf052/proofs/oeis-a402155.R1.H2.lean) and the stack formulas in [Ferudun's notes](https://oeis.org/A402155/a402155.txt).

At an interior site $v$, let $u_N,u_W,u_S,u_E$ be the four neighboring entries of a nonnegative integer table $u$. Define

$$A(u,v)=\lfloor (u_N+3)/4\rfloor+\lfloor (u_W+2)/4\rfloor+\lfloor (u_S+1)/4\rfloor+\lfloor u_E/4\rfloor.$$

For each $k\ge0$ set $u=0$ along the axis, prescribe $u(s)=4k+1$ at $s=(0,1)$ and require $u(v)\ge A(u,v)$ at every other interior site. Let $M(k)$ be the minimum of $A(u,s)$ over these tables. No trajectory, support cutoff, symmetry or condition at infinity appears in this definition.

**Exact comparison.** The departure counts at $T(k)$, zeroed below height one, realize the constraints and give $A(u,s)=R(k)$. For an arbitrary competing table, induct on the individual moves up to this stopping time. The prescribed value controls departures from the source. Elsewhere an imminent departure has been supplied by a previous arrival, and monotonicity of $A$ bounds all arrivals by the table. Hence the actual table is pointwise least, so $M(k)=R(k)$. This also proves attainability of the minimum.

The Lean theorem `clock_test` gives $c(n,0)\ge k+1$ exactly when $n+M(k)\ge4k+1$. The theorem `static_iff` proves that the integer doubling step is equivalent to a uniform bound on $|M(2k)-2M(k)|$. This last static estimate remains open.

## Signed comparison and a four-phase test

`Residue.lean` extends `Lattice.lean` and can be checked separately with `lake env lean -j1 Residue.lean`. New signed comparison and residue arguments by Liuning Peng with OpenAI Codex (GPT-6). The earlier credits apply to the included dependencies.

Extend $A$ to signed integers using floor division by four. The finite-support comparison `RotorCycles.cut` says that $A(z,s)\le A(w,s)$ if $z\le w$ on and below the axis and at $s$, and, at every other interior point where $z>w$,

$$z-w\le A(z)-A(w).$$

Indeed the four outgoing positive differences at a vertex sum to $(z-w)_+$ by monotonicity and the four floor formulas. The total positive incoming difference is at most this total after summation and translation. A strict reversal at the source would make the total strictly larger. The separate signed minimum principle follows by tracing the neighbor forced to share a negative minimum. The residue fixes the same direction at each step, contradicting finite support.

Let $U_k$ be the actual departure table at the $(k+1)$st zero, zeroed on and below the axis, and put $p=U_k\bmod 4$. For a finite-support integer correction $w$ vanishing on and below the axis, with $w(s)=-1$, set

$$B_p(w)=A(2p+w)-2A(p).$$

Theorem `erase` cancels **every full turn** in $A(2U_k+w)-2A(U_k)$. Theorems `upper` and `lower` compare $J(k)=M(2k)-2M(k)$ using only this residue field and the correction.

* If $w\ge B_p(w)$ everywhere above the axis except at $s$, then $J(k)\le B_p(w)(s)$.
* If $w\le B_p(w)$ there, then $J(k)\ge B_p(w)(s)$.

The two corrections may differ. The comparison is uniform in the support size and requires no lower bound on the entries of the correction. It leaves open the construction of witnesses with uniformly bounded source costs for every actual residue field.

### Necessity of the four-phase test

`Witness.lean` proves that the preceding two certificates characterize the doubling step exactly. At any fixed scale the actual difference $W=U_{2k}-2U_k$ has finite support, equals $-1$ at the source and vanishes on and below the axis. The off-source inequalities hold as equalities and $B_p(W)(s)=J(k)$. Thus `RotorCycles.certificates` gives both directions for each integer bound, and `RotorCycles.criterion` connects the uniform statement directly to the original counting step. The exact witness alone supplies no uniform estimate.

This extension by Liuning Peng with OpenAI Codex (GPT-6) imports `Residue.lean`. In a Mathlib project, from a fresh directory containing both files, run

```sh
lake env lean -j1 -o Residue.olean Residue.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 Witness.lean'
```

## The full equivalence

The combined check uses [the four-conjunct statement](https://github.com/lefttosolve2/open-math-agents/blob/2297210169477f398f5c13ab96d9801c164cf052/statements/oeis-a402155.lean) verbatim as a proposition called `Four`. The statement theorem itself is excluded. The proof combines these ingredients.

1. @kamn's [PR 188176](https://github.com/lefttosolve2/open-math-agents/pull/188176) proves the first three conjuncts and the uniform comparison of each fixed error with the error at zero. Its old H1 has a different meaning from the H1 on the current main branch. The assembly uses the mathematical lemmas directly and omits the old submission endpoint.
2. [@Zihanbubu's amplification](https://github.com/lefttosolve2/open-math-agents/blob/2297210169477f398f5c13ab96d9801c164cf052/reductions/oeis-a402155.R1.H4.R1.H1.R1.H1.R1.lean) and the envelope above turn the origin doubling bound into bounded error at zero. Conversely, bounded error at zero immediately bounds the doubling defect by three times the error bound.
3. `RotorBridge.all_static` and `RotorBridge.all_residues` identify the four-conjunct problem with the static integer bound and the two four-phase tests respectively.

The equivalences leave one open estimate. They neither prove nor disprove the bounded discrepancy conjecture. No growth conjecture is included.

To reproduce, copy this directory to an empty work directory inside a Lean 4.33.1 Lake project with Mathlib. Run `python3 build_equivalence.py` and then `lake env lean -j1 Full.lean`. The script checks SHA-256 for the public external sources. Its optional first argument supplies a local source directory for an offline replay. The proof code in `Equivalence.lean.in` is the last section of this assembly. The transcript includes the assembled source hash. Original proofs are credited in the corresponding sections. The new assembly and equivalences are by Liuning Peng with OpenAI Codex (GPT-6).

The combined build emitted linter suggestions inside the imported PR 188176 material. The log preserves them. All seven audited endpoints have only the three standard axioms. A separate [formalization by Yuvan](https://github.com/kahlio76/a402155-lean) addresses the first three conjectures using the finite simulation convention and is independent of this assembly.

## Reading every landing count from a finite array of digits

`Readout.lean` works directly with the number $n$ of walkers. The comparison proof allows signed integer tables and directed cycles. Attributions for the included parts of `Residue.lean` apply here. The new results `RotorCycles.boundary_count` and `RotorCycles.readout` are by Liuning Peng with OpenAI Codex (GPT-6). Run `lake env lean -j1 Readout.lean` as a standalone check.

For context, [Ferudun §2.8](https://oeis.org/A402155/a402155.txt) uses balance, nonnegativity and the absence of last-exit cycles to certify the actual departure counts. Its surplus argument already preserves the absorbed counts when cycles are removed. See also [Kager and Levine](https://pi.math.cornell.edu/~levine/rrdiamond.pdf) on strong abelianity. Here the signed cut compares boundary currents directly, bypassing identification of the actual departure counts.

Take any array $d$ of digits $0,1,2,3$ supported in $[-H,H]\times[1,H]$. Put $b_0=0$. For $t=0,\ldots,H$, update simultaneously by

$$b_{t+1}(x,y-1)=4b_t(x,y)-b_t(x,y+1)-b_t(x-1,y)-b_t(x+1,y)+d(x,y)-A(d,x,y).$$

Let $b=b_{H+1}$. Accept the array if $b(x,0)=n\mathbf1_{x=0}$ for **every** $x$. Only finitely many entries can be nonzero, by `support_sweep`. For every integer $m$ the exact result is

$$c(n,m)=b(m,1)+\lfloor(d(m,1)+3)/4\rfloor.$$

Indeed $4b+d$ above the axis and zero elsewhere is an exact signed balance solution. Comparing any two such solutions in both orders using the finite cut fixes the inflow at every axis site. There is no requirement that the candidate array itself be attainable as the actual final arrows. The radius bounds the input digits only and creates no artificial sink.

### Completeness of the digit test

`Reverse.lean` proves that every $n$, including zero, has an accepted finite array. Divide the actual departure counts by four at each vertex. The remainders are the digits. For every positive row, once the recursion has reached above the support the sweep recovers the quotient there. One more equation at height one recovers the prescribed input $n$ at column zero.

Consequently `RotorCycles.exact_range` identifies the entire landing profile for each $n$ with the readouts of the accepted arrays for that $n$. The theorem `RotorCycles.score_iff` transfers the boundedness of the integer score from [@kamn's reduction](https://github.com/lefttosolve2/open-math-agents/pull/188176) in both directions. All four assertions are therefore equivalent to boundedness of
$|2(\mathrm{exitValue}(0)+\mathrm{exitValue}(1))-n|$
over **all** accepted finite digit arrays. Proving that bound remains open.

This extension by Liuning Peng with OpenAI Codex (GPT-6) imports `Readout.lean`. Run

```sh
lake env lean -j1 -o Readout.olean Readout.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 Reverse.lean'
```

## Direct reduction to a four-digit inequality

[PR 400170](https://github.com/lefttosolve2/open-math-agents/pull/400170) gives a direct route from H4. The first step compares $4(c(n,m)-nq(m))$ with the integer score. The second identifies every column count by the finite sweep. The third asks for one constant bounding the absolute score on all accepted digit arrays. Only this third estimate remains mathematically open in the reduction.

The combined theorem `RotorBridge.last_step` identifies the exact four-conjunct statement with that third step in both directions. The older two-site identity is due to @kamn in PR 188176. The new finite test and assembly are by Liuning Peng with OpenAI Codex (GPT-6). The script uses the pinned dependencies of the full equivalence above, with the same credits. Replaying locally does not assert any platform decision.

In a fresh directory containing this supplement, run

```sh
python3 build_equivalence.py
python3 build_digits.py
lake env lean -j1 DigitReplay.lean
```

The three files with names starting with `Digit` and ending in `.lean.in` are source fragments used by the assembly. `digit-check.txt` records the combined source hash, inherited linter messages and axiom reports.

## A bound for adding two inputs

The new proofs `Carry.lean` and `Additive.lean` extend the signed comparison of `Readout.lean`. Liuning Peng with OpenAI Codex (GPT-6), using the prior sources above. Write $C_A(n)=\sum_{x\in A}c(n,x)$ for any finite set of landing sites. Take **any** two compact signed balance solutions $z,w$ for $n,m$ walkers. Define $d(t)=\min(r,4-r)$ for the Euclidean remainder $r=t\bmod 4$. Then

$$|C_A(n+m)-C_A(n)-C_A(m)|\le\sum_v\min(d(z_v),d(w_v)).$$

The same right side works simultaneously for every finite $A$. It counts at most two per site, and only sites incomplete in both tables matter. Thus disjoint nonzero residues give exact superposition of all landing counts. For the two-site score $S(n)=2(c(n,0)+c(n,1))-n$, the right side is multiplied by two.

The proof first counts the positive and negative parts of the four outgoing rounding defects. Both masses equal the circular overlap at a site, by a kernel decision over two digits and the choice of sign. After translation, taking a positive part can only decrease the total. Comparing the sum of the two tables to the actual table for $n+m$ via the cut inequality cancels all interior terms. The remaining terms include every specified boundary target. This works even if the chosen tables contain cycles. For background on the linear contribution of full turns see [Ferudun §§2.1 and 2.8](https://oeis.org/A402155/a402155.txt).

Check the source in a fresh copy of this directory inside a Lean 4.33.1 Mathlib project.

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Readout Carry Additive; do lean -j1 -o "$m.olean" "$m.lean"; done'
```

## An obstruction from exact local resets

`Local.lean` (Liuning Peng with OpenAI Codex, GPT-6) imports `Additive.lean`. Continue the preceding replay with

```sh
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 Local.lean'
```

Write $S(n)=2(c(n,0)+c(n,1))-n$. The following two statements are equivalent by `RotorCycles.localization`.

1. $S$ is bounded for all $n$.
2. There exists a **single finite set** $F$ such that, for **every** $n$ and **every** compact signed balance solution $z$ at that input,
   $$|S(n)|\le 2\sum_{v\in F}d(z_v),\qquad d(t)=\min(t\bmod 4,4-(t\bmod 4)).$$

The second condition gives $|S|\le4|F|$. For necessity use the integrality of the score to choose times of its global maximum and minimum. Take the union of the supports of those two balance solutions and apply the superposition bound at each extreme. In particular **an exact reset on this finite set forces score zero**.

To refute the conjecture it would therefore suffice to find, for every finite set, one balance solution that has no incomplete turns there and has nonzero score. The weaker condition $2\sum_F d(z_v)<|S(n)|$ for a suitable input and table for every $F$ is necessary and sufficient for a refutation. These are tests, not a construction of the required family. The equivalence of the bounded-score statement with the original four assertions follows from the combined proof above.

## Odd inputs cannot reset arbitrarily large neighborhoods

There is a finite set $F$ such that every compact signed balance solution $z$ for $n$ with $z_v\equiv0\pmod 4$ throughout $F$ satisfies

$$n=2c(n,0)+6c(n,1)-10c(n,2)+2c(n,3).$$

In particular $n$ is even. This result is independent of the conjectured boundedness of $S(n)$. It rules out the odd-input version of the preceding reset obstruction. It gives no explicit radius and leaves open the even-input case.

The probability identity $2q(0)+6q(1)-10q(2)+2q(3)=1$ also follows from [Ferudun's exact values](https://oeis.org/A402155/a402155.txt). Here `Moment.lean` derives it directly by differentiating $\sin t\,((2-\cos t)^2-1)^{3/2}$ inside $(0,\pi)$ and accounting for both endpoints by continuity. The coefficients sum to zero. The uniform bounds for fixed differences of errors proved in [@kamn's PR](https://github.com/lefttosolve2/open-math-agents/pull/188176) therefore bound the corresponding integer discrepancy. Any bounded integer-valued observable additive on disjoint phases vanishes on sufficiently large local resets. Indeed take a finite set containing the supports of tables attaining its two extrema and apply additivity at both. This proves the displayed identity.

New proofs by Liuning Peng with OpenAI Codex (GPT-6). The theorem `RotorCycles.parity_reset` in `Parity.lean` takes the dipole estimate explicitly. The full assembly supplies that estimate and checks `RotorBridge.even_restarts` unconditionally, together with the previous localization and refutation statements for the full four-clause target. Starting from a fresh copy in the same Mathlib environment, run

```sh
python3 build_equivalence.py
python3 build_digits.py
python3 build_reset.py
lake env lean -j1 Resets.lean
```

The replay uses the hash-pinned public dependencies listed above. Linter suggestions from the earlier PR are retained in the combined log.

## Congruences for every odd modulus

For every odd positive integer $r$ there is a finite set $F_r$ such that, if a compact signed balanced table for $n$ is a multiple of four at each site of $F_r$, then
$$2\mid n,\qquad r\mid 3n-2(c(n,0)-c(n,1)).$$
The set may grow with $r$. This does not impose every divisibility condition on a single nonzero input. The proof does not assume H4. It applies to an actual reset by taking the actual departure table and also to arbitrary signed balance certificates.

Here is the arithmetic argument. Put $Q_0=2$, $Q_1(x)=2(1-x)$ and $Q_{j+2}=2(1-x)Q_{j+1}-4Q_j$. Equivalently, $Q_j(x)=2^{j+1}T_j((1-x)/2)$ for the Chebyshev polynomial $T_j$. Write $W_j$ for the integer stencil on sequences with symbol $Q_j(\cos t)$, evaluated at zero. For odd $r=2k+1>1$,

$$\int_0^\pi Q_r(\cos t)\sqrt{(2-\cos t)^2-1}\,dt=\frac{2^{r+2}(-1)^k}{r}.$$

Use $u=\cos(t/2)$, then $u=\sqrt2\sin\theta$. The last integral involves the product of $1+\cos(2\theta)$ with $\cos(2r\theta)$ over $[0,\pi/4]$. Its two even nonzero side frequencies integrate to zero. Evaluating the first mode separately eliminates $\pi$.

With $D=4\delta_0-\delta_{-1}-\delta_1$, this gives

$$r(W_r D-2W_r q)=2^r(-1)^k(3-2(q(0)-q(1))).$$

The corresponding expression with $D$ multiplied by $n$, $q$ replaced by the landing counts, and the scalar 3 replaced by $3n$ is an integer error. Odd modes kill constants, so bounded dipole differences give a bound for each fixed mode. The extremum argument in `Parity.lean` forces this error to vanish on a sufficiently large local reset. Removing the power of two gives the claimed divisibility.

Liuning Peng with OpenAI Codex (GPT-6). The probability kernel and first substitution are from [Alper Ferudun §3](https://oeis.org/A402155/a402155.txt). The proof also draws on @kamn's trigonometric calculation and fixed-target comparison as credited above. `RotorBridge.reset_constraints` is checked with the comparison theorem instantiated. Run the previous three assembly scripts, then `python3 build_odd.py` and `lake env lean -j1 OddChecks.lean`. See `odd-check.txt` for the local checks including the linter suggestions inherited from PR 188176.

## When two phase patterns agree

The reset restriction extends to **any two times**. Let $T(n)=3n-2(c(n,0)-c(n,1))$. For any odd positive integer $r$ and $\varepsilon>0$, there exists one finite set $F$ with the following property. For any $n<m$ and any two compact signed balance solutions at those inputs, agreement modulo four on $F$ forces
$$2\mid(m-n),\quad 2r\le5(m-n),\quad T(m)-T(n)=2rj,\quad |m-n-(\pi/4)rj|<\varepsilon$$
for some positive integer $j$. This concerns exact equality of the directions at the two endpoints. It does not require the chosen phase pattern to be south. It places no a priori bound on the size of the monitor $F$.

The proof extends the absolutely summable dipole identity to signed balance tables by reindexing finite currents. The dipole discrepancy at any fixed site is uniformly approximable from finitely many residues, since the tail of the absolute majorant tends to zero. An integer-valued combination of these discrepancies is exactly determined once the uncertainty is less than one. Apply this to the parity and odd Chebyshev stencils above. Finally $T$ has increments in $\{1,3,5\}$ and $T(n)-8n/\pi$ equals twice the difference of the errors at 1 and 0. Neither H4 nor a bound on the two-site score is assumed.

`Trace.lean`, `Locality.lean` and `ReturnLaw.lean` are by Liuning Peng with OpenAI Codex (GPT-6). The previously credited dipole calculation is used as an input and checked in the full build. After the previous four assembly scripts, run `python3 build_returns.py` and `lake env lean -j1 Returns.lean`. See `returns-check.txt` for the signature, axiom reports and inherited linter messages.

## What the two endpoint phases forget

**Finite example on the original walk.** Label the two monitored sites $s=(0,1)$ and $e=(1,1)$. Observe each seven-walker block immediately after the preceding landing and after the final landing. The two sites both point east at all three observation times. Count net current outward through the other edges of this pair, excluding the absorbing edges and excluding restarts. Internal horizontal currents cancel. The current plus the two exit counts is the block length.

| Walkers | Source turns | Landings at 0 | Landings at 1 | Other net outward current | Score change |
| --- | ---: | ---: | ---: | ---: | ---: |
| 14 through 20 | 3 | 3 | 1 | 3 | 1 |
| 21 through 27 | 2 | 2 | 1 | 4 | −1 |

`Tape.lean` checks the actual positions from the all-south state by kernel reduction, then links that computation to the official stopping times. `Current.lean` proves the conservation law for every finite subset of row one and checks the example. Thus no function of these two sites' initial and final directions and the duration always recovers the current. This example is specific to that monitor. A larger one can distinguish the blocks.

**Information test.** Inspired by the SevenProbe check, `ProtocolProbe.lean` uses the actual [OpenAI Protocol.charge definitions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean) at the pinned public commit. A binary label selects one block. Two observation codes both report the duration and four directions, followed by either the net current or the number of source turns. Each code recovers the label. Their last entries add to six on both samples. The equality partitions, and hence all six charges, coincide for every input distribution. The labelled numerical outputs differ on the second block. The comparison only concerns what these data determine. It does not apply or refute a synthetic arithmetic cohomology theorem.

Proofs by Liuning Peng with OpenAI Codex (GPT-6). Protocol definitions by OpenAI under the Apache License 2.0 included here. The original body is retained, the module and import header are adapted for Lean 4.33.1, and the noncomputable section is closed. No endorsement is implied. The earlier walk credits apply. In a fresh copy inside the Mathlib project run

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Readout Tape Current ProtocolProbe; do lean -j1 -o "$m.olean" "$m.lean"; done'
```

## Equal-length blocks and the missing current

For any finite nonempty set $A$ of integer landing coordinates, there is a finite site monitor $F$ with the following uniform property. Take any two blocks of the same length $h$, beginning after $a$ and $b$ walkers. On $F$, require equality of their **starting** phases and, separately, equality of their **ending** phases. A block need not return to its own starting pattern.

Write $C_x(a,h)=c(a+h,x)-c(a,x)$, and let $J_A(a,h)$ be net flow out of the first-row sites above $A$ through all nonabsorbing edges, excluding restarts. Then for a single integer $k$,
$$C_x(a,h)-C_x(b,h)=k\quad(x\in A),\qquad J_A(b,h)-J_A(a,h)=|A|k.$$
In particular equal net currents are necessary and sufficient for equality of the entire landing profile on $A$. The divisibility by $|A|$ holds without assuming bounded discrepancy. The proof uses the dipole approximation at both endpoints with strict error less than $1/2$ and then uses integrality and conservation. It keeps the actual direction data and the signed numerical current, as suggested by the two-block diagnostic above.

**Equivalence for the original question.** For every such $A$, the four-clause problem is equivalent to the existence of a finite $F$ and a uniform bound on $|J_A(b,h)-J_A(a,h)|$ for the matched blocks. To see why the finite monitor condition suffices, enlarge it to include a monitor for the preceding identity. At fixed length, color each starting index by the two endpoint patterns. The zero count in the moving block changes by at most one per shift. Its diameter within each color class is bounded by a common $B$. With $p$ colors the unrestricted diameter is at most $p(B+1)$, by splitting at the last occurrence of the initial color. This includes the first two adjacent length-$h$ blocks and therefore bounds the integer doubling defect. The number of colors does not depend on $h$. The matched-current bound itself remains open.

`Block.lean` and `Color.lean` by Liuning Peng with OpenAI Codex (GPT-6) build on the return law, explicitly using @kamn's stack and dipole formulas as credited above. After the previous five assembly scripts run `python3 build_blocks.py` and `lake env lean -j1 BlocksCheck.lean`. See `blocks-check.txt` for the combined source hash, inherited linter messages and verification.

## A four-equal-colors lemma

`Mono.lean` and `MonoMain.lean` form an independent Mathlib argument by Liuning Peng with OpenAI Codex (GPT-6). For background, the [literature on additive complexity](https://cs.uwaterloo.ca/journals/JIS/VOL16/Banero/banero3.html) relates discrepancies of arbitrary equal-length factors to bounded prefix errors. Here we restrict the tested pairs using an arbitrary finite coloring.

Let $f:\mathbb N\to\mathbb Z$ have steps of absolute value at most one. Assume that, for every $h$, there exists $k>0$ such that $|f(a+kh)-f(a)|\le k$ for every $a$. Uniformly sublinear increments suffice. Give each index one of finitely many colors in any way. Then $f$ is bounded if and only if the differences
$$f(j)-f(i)-f(l)+f(k),\qquad i+l=j+k,$$
are uniformly bounded in absolute value when **all four indices have the same color**.

Suppose $f$ is unbounded. Long intervals on which $|f|$ is uniformly large exist by the step bound. By minimizing the set of colors needed for such intervals, obtain one color with bounded gaps $K$ there. On a dense stretch, record for each length-$h$ window how far to shift each endpoint to reach that color. Equal shift pairs give equal new lengths and introduce at most $4K$ extra error in comparison. The window increment changes by at most two per step. Splitting after the last occurrence of a color bounds its diameter using the number of offset pairs. Averaging along $k$ consecutive windows now bounds each window increment on sufficiently long dense stretches.

Finally choose $K+2$ locations of that color with widely separated absolute values of $f$. Translate their positions into a sufficiently long dense stretch and shift each by at most $K$ to the same color. Two shifts coincide, preserving one distance. Comparison contradicts the separation. Neither recurrence of the full coloring nor any prescribed set of return times is required.

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Mono MonoMain; do lean -j1 -o "$m.olean" "$m.lean"; done'
```

## Only four identical endpoint patterns are needed

Theorem `RotorBlock.test` strengthens the current criterion. For every fixed nonempty finite set $A$ of landing coordinates the following is equivalent to the entire four-part problem.

*There exist a finite set $F$ of sites and a constant $B$ such that the difference in the two net currents through the nonabsorbing boundary above $A$ is at most $B$ in absolute value for any two equal-length blocks with all four endpoints carrying the very same pattern on $F$.*

In particular both blocks are now full returns on $F$, with the **same** initial pattern. The common pattern itself can vary. The converse obstruction says that failure would require arbitrarily large current differences on such pairs for **every** finite monitor. No bound on this last class is claimed.

The score changes by one in absolute value at each step. For its drift condition, compare a window of length $L$ with the initial block of length $L$. At each fixed landing site the difference of score increments is within a fixed additive error of four times the difference of the two site counts by the dipole estimate. Sum over a finite test set $D$. The difference of counts on $D$ is at most $L$ in absolute value. This gives a bound $4L/|D|+C_D$ for the difference of score increments. Taking $|D|=16h+1$ and then $L=kh$ with $k$ large enough, the previously proved square-root envelope controls the initial block. Thus the four-equal-colors lemma applies. The matched-profile identity transfers this test to the specified net current.

`MonoDrift.lean` and `MonoRotor.lean` by Liuning Peng with OpenAI Codex (GPT-6) build on the preceding pinned inputs. After the first six assembly scripts run `python3 build_mono.py` and `lake env lean -j1 MonoCheck.lean`. The combined axiom reports and earlier linter suggestions are in `mono-check.txt`.

## A spatial characterization of failure

If two matched blocks overlap, interchange the two side lengths of their four endpoint times. This preserves the count difference up to sign and makes the blocks disjoint. The Lean theorem `RotorBlock.disjoint_test` consequently permits the additional order $a+h\le b$.

By `RotorBlock.exact_failure` the negation of the complete four-clause statement is equivalent to the following assertion. **For every** finite monitor $F$, height parameter $R$ and threshold $B$, there exist disjoint actual equal-length blocks $(a,a+h]$, $(b,b+h]$ with $a+h\le b$ and an integer $k$ of absolute value greater than $B$ such that

* all four endpoint patterns coincide on $F$ and on the box $[-R,R]\times[0,R+1]$,
* at every site $(x,y)$ with $1\le y$ and $|x|+y\le R+1$, the difference in departures in **each** of the four directions is exactly $ky$, hence the difference in total departures is $4ky$.

For a sufficiently enlarged finite monitor, agreement makes all four differences at a vertex equal. The bottom values are the same integer $k$ across the chosen interval by the dipole argument. Equal-length source injections cancel. The resulting homogeneous discrete harmonic equation determines each successive row in the shrinking triangle. The reverse implication already sees the unbounded discrepancy of block counts at the source. These statements require genuine intervals of the original orbit. Constructing a harmonic function $ky$ in a box alone cannot refute the conjecture.

`Column.lean` and `TiltTest.lean` by Liuning Peng with OpenAI Codex (GPT-6). After the preceding seven assembly scripts, run `python3 build_tilt.py` and `lake env lean -j1 TiltCheck.lean`. The log `tilt-check.txt` includes the inherited linter messages and the axiom audit.

## Arbitrary finite time colorings

In [PR 400869](https://github.com/lefttosolve2/open-math-agents/pull/400869) the final estimate permits **any** finite coloring of times, chosen once. For a block beginning at time $a$ and of length $h$, count the landings at zero. Only compare to a second block beginning at $b\ge a+h$ when the colors at $a,a+h,b,b+h$ are all equal. The existence of such a coloring and a uniform bound on these count differences is equivalent to all four claims. The coloring is allowed to use data beyond local rotor directions.

For the interpolation define
$$f(n)=c(n,0)-c(\lfloor n/2\rfloor,0)-c(\lceil n/2\rceil,0).$$
It moves by at most one. Its even terms are exactly the doubling defects. Keep the parity and the colors at $n$ and both half-indices. This makes the equality of lengths persist on passing to either half. The hypothesis on disjoint intervals controls overlapping ones by exchanging the side lengths of the endpoint parallelogram. The drift needed by the general color lemma follows by comparing shifts of a long window with the dipole estimates and summing them over a sufficiently large finite set of targets. Thus the restricted count test implies bounded doubling. Conversely bounded discrepancy allows even the constant coloring.

The exact reduction and the first two steps were checked separately on their relevant definitions. The combined proof also verifies the reverse direction relative to `Four` as `RotorRelative.complete`. By Liuning Peng with OpenAI Codex (GPT-6), using the preceding credited proofs. After the first eight assembly scripts run `python3 build_color.py` and `lake env lean -j1 ColorCheck.lean`. See `color-check.txt`.

## Exact increments of the biased energy and a uniform response theorem

Liuning Peng (@Magicalliuning), 29 December 2026, with OpenAI Codex (GPT-6).
The starting point is [Ho2ru's variational principle on the parent board, note 2743439](https://lefttosolve.com/api/desk/board?problem=oeis-a402155&since=2743438), and [@kamn's last-exit argument](https://github.com/lefttosolve2/open-math-agents/blob/2297210169477f398f5c13ab96d9801c164cf052/proofs/oeis-a402155.R1.H1.lean#L223-L518). Local compass lemmas are credited in `Dual.lean`. The walk and stack lemmas are from `Readout.lean` above. The estimates below use neither the incorrect midpoint sign in note 2743655 nor the corrected analytic estimates in note 2744056.

Orient the physical edges east and south, omitting east edges on the axis. Let $J_n$ be net crossings up to the $n$th completed walker and let $A_e$ be 1 on east edges, 0 on south edges. Define

$$E(J)=\sum_e (J_e^2-A_e J_e),\qquad E_n=E(J_n).$$

**Exact increment.** In `RotorDual.increment` and `RotorDual.integral`,

$$E_{n+1}-E_n = 2c(n,0)+1-2\mathbf1_{a(n+1)>0},\qquad
E_N=2\sum_{0\le n<N}c(n,0)+N-2\#\{1\le j\le N:a(j)>0\}.$$

Every walker's net current lies in $\{-1,0,1\}$ on every edge. If the walker lands at zero, its entire net current is the single direct edge from the source to the origin. The assertion concerns net crossings, and allows repeated traversals.

**Rooted comparison.** Use the face rectangle $[-R,R]\times[0,R]$ with integer vertices. Faces are named by their southwest corners. Orient the dual edges right and up. The former encode southward physical currents, the latter eastward ones. Let $\delta z$ be the tip value minus the base value. A stream vanishes on the top, left and right sides and is arbitrary on the bottom. For $R$ enclosing the finite departure support and every root face $r$,

$$E(J_n+\delta z)-E(J_n)\ \ge\ 2z(r)+\sum_e\big((\delta z_e)^2-|\delta z_e|\big).$$

To prove this, extend the last exits by west edges at unvisited vertices. Each chosen edge touches the corresponding rotor marker. The chosen edges are distinct and every proper nonempty dual cut contains a free edge. Otherwise a vertex of least last-exit rank choosing a crossing has another crossing selected by a predecessor. Starting from all non-root faces, remove the unique remaining face on such a free crossing at each step. Counting the edges shows that this assigns all free edges. The sum of endpoint minima is therefore bounded above by the marker sum plus the face sum minus $z(r)$. Summing the rotor increments telescopes from the southwest corners to the markers, giving the displayed bound. The proof works for signed integer weights.

For times $i,j$, put $h=j-i$ and subtract the direct current $hD_0$ from $J_j-J_i$. The result equals $\delta z$ for a stream obtained by summing eastward currents from above. Using the two time orders and choosing the roots separately gives

$$z(r)-z(s)+\sum_e\big((\delta z_e)^2-|\delta z_e|\big)
\le h\big(h-c(j,0)+c(i,0)\big).$$

For one step the two central bottom faces take values $\mathbf1_{a<0}$ and $-\mathbf1_{a>0}$. These realize the maximum and minimum. Both energy inequalities are tight, giving the increment above.

**Integer perturbations.** Write $D_m$ for the unit current on the absorbing edge at $m$. Minimize over all integer streams on this rectangle with the three zero sides,

$$P_R(n,w)=\inf_z E(nD_0+w+\delta z).$$

For any sufficiently large $R$ the true current is attained at the pointwise greatest minimizing stream for $w=0$. Every minimizing current differs from it by at most 1 on each edge. For arbitrary integer edge data $w$ the same rectangle gives

$$\left|P_R(n,w)-P_R(n,0)-\sum_e(2J_n(e)-A_e)w_e\right|\le\sum_e w_e^2.$$

The upper bound uses the unperturbed stream. The lower bound uses the rooted inequality at a top face and $(d+w)^2+w^2\ge |d|$ for integers. In particular the price difference $L_R(n,m)=P_R(n,D_m)-P_R(n,0)$ satisfies

$$|L_R(n,m)-2c(n,m)|\le 1\qquad (1-R\le m\le R).$$

The same $R$ works simultaneously for all displayed sites. The check allows $R$ to grow with the time. There is no cutoff on the original walk. For each fixed $m$, `response_iff` identifies the original bound with boundedness of $|L_R(n,m)-2nq(m)|$ for all $n$ and all sufficiently large $R$ depending on $n$. The separate `doubling_iff` gives a purely integer test on $L_R(2n,m)-2L_R(n,m)$ for all sufficiently large $R$ at each $n$. A uniform bound on that test remains open.

**An intrinsic version without boxes.** In `Absolute.lean`, let $P(n,w)$ be the infimum of $E(K+w)$ over *all* compact integer currents $K$ with divergence $n$ at the source and zero at every other site of positive height. For every finitely supported integer $w$ on the physical edges, `attainable` shows that the infimum is attained, `minimum_eq` proves $P(n,0)=E_n$, and `response_all` proves the same quadratic response estimate with $P$ in place of $P_R$. To pass to the whole half-plane, enclose each competitor separately and integrate its divergence-free part on the resulting face rectangle. The upper estimate tests $J_n$ directly. In particular, `all_sites` gives
$$|P(n,D_m)-P(n,0)-2c(n,m)|\le 1$$
for **all** $n$ and $m$, including $n=0$ and sites never visited. No prescribed domain size is part of this test.

To reproduce the standalone check, run `python3 build_work.py` in a fresh working directory with this source tree and then `lake env lean -j1 WorkCheck.lean` in a Lean 4.33.1 project with matching Mathlib. The script reads the files next to it and writes the assembled source in the current directory. See `work-check.txt` for the local check and list of axioms.

## One condition on three integer minima for all four original clauses

Define $M(n,m)=P(n,D_m)-P(n,0)$ using the intrinsic compact-current minimum above. In the assembled proof `RotorPlanar.central` the **full four-clause statement** is equivalent to

$$\exists B\in\mathbb Z\quad \forall n\in\mathbb N,\quad
|P(n,D_0)+P(n,D_1)-2P(n,0)-n|\le B.$$

There is no rotor state, hitting time, analytic kernel or domain parameter on the right. Indeed, the expression differs by at most two from the integer score $2(c(n,0)+c(n,1))-n$. Use the previously checked two-site equivalence, including [@kamn's dipole transfer and adjacent probability identity](https://github.com/lefttosolve2/open-math-agents/pull/188176). The remaining estimate is open. This is a bounded difference of three integer minima at one scale.

There is another equivalent condition, checked in `RotorPlanar.complete`. For every fixed **nonzero** $m$, require $|M(2n,m)-2M(n,m)|$ bounded for all $n$. The error of the passage from this difference to twice the corresponding count difference is at most 3. A bound on the count difference, together with the verified square-root envelope, controls the discrepancy by the amplification of @Zihanbubu. The dipole estimate at $m=1$ then recovers the origin.

By Liuning Peng with OpenAI Codex (GPT-6). For the complete compilation, assemble `ColorCheck.lean` and `WorkCheck.lean` as above, then run `python3 build_planar.py` and `lake env lean -j1 PlanarCheck.lean`. The earlier pinned sources and their licenses and credits apply. The transcript in `planar-check.txt` includes the existing linter suggestions. The label of the nonzero-target route in this standalone compilation does not indicate a platform submission or acceptance.

### Direct reduction of H4 to three integer minima

[PR 401304](https://github.com/lefttosolve2/open-math-agents/pull/401304) submits the direct reduction of H4. [Board note 3323377](https://lefttosolve.com/api/desk/board?problem=oeis-a402155.R1.H4&since=3323376) describes the approach. The files here give local checks, independent of platform review. Liuning Peng with OpenAI Codex (GPT-6).

* H1 is the all-target unit response estimate.
* H2 is a static consequence of that estimate and the dipole theorem of Ferudun and @kamn. For every fixed $m$, the quantity $2M(n,m)-M(n,0)-M(n,1)-n(4q(m)-1)$ has bounded absolute value. The constant may vary with $m$.
* H3 asks for one absolute bound on $M(n,0)+M(n,1)-n$. This is the remaining open inequality.

Run `python3 build_work.py`, then `python3 build_triple.py` and check `TripleSmall.lean`, `TripleFirst.lean` and `TripleSecond.lean` separately with `lake env lean -j1`. The first checks the reduction, the next two include independent proofs of H1 and H2. The script verifies the exact assembled source hashes. The inherited proof of the dipole estimate emits linter suggestions. See `triple-check.txt` for the summaries.

## Compact binary calibration and an exact integer Dirichlet principle

Liuning Peng (@Magicalliuning), 29 December 2026, with OpenAI Codex (GPT-6). [Ho2ru's parent-board notes 2743439 and 2743559](https://lefttosolve.com/api/desk/board?problem=oeis-a402155&since=2743438) give the two minimization problems and an absolute comparison by 1. Building on the last-exit argument credited in `Dual.lean`, the new statements identify the exact optimal values, characterize *all* scalar optimizers, and give a one-sided readout.

Take any finitely supported integer potential $u$ on the positive half-plane, zero on and below the axis. Write $p_e$ for its drop along an east or south edge, $s=(0,1)$, and

$$F_n(u)=2n u(s)-\sum_e p_e^2.$$

Then $\max_u F_n(u)=E_n-n$. The maximum is attained. A compact $u$ is a maximizer **exactly when**, on every edge of the original lattice, $J_n(e)-p_e\in\{0,1\}$. Consequently for **every** maximizer and every integer $m$,
$$u(m,1)\le c(n,m)\le u(m,1)+1.$$
This includes the unvisited region. Thus the previous two-site test is equivalent to bounding $|2(u(0,1)+u(1,1))-n|$ over all $n$ and all such optimizers. The remaining bound is open.

The main point is compactness. In the dual rectangle fix the northeast root. The free-edge matching now selects **one** endpoint of each edge independently of the test function. The multiset of selected endpoints consists of all rotor markers and one copy of each nonroot face. In the empty configuration this multiset counts each edge base once. Comparing them against arbitrary face weights, including weights on the outer boundary, gives a zero-curl current $J_n-t$ with $t$ binary. Extend both by zero, then integrate up each column from the axis. The outer curl equations imply that the primitive vanishes above the rectangle as well as to its sides. This constructs a compact optimizer without a condition at infinity.

For any compact $u$, summation by parts gives the exact gap
$$E_n-n-F_n(u)=\sum_e (J_n(e)-p_e)(J_n(e)-p_e-1).$$
All summands are nonnegative integers. This proves the characterization and shows why the correction is one-sided.

**A sign constraint.** The first differences of the optimum are $2(c(n,0)-\mathbf1_{a(n+1)>0})$, by the preceding single-walker identity. Testing the optimizers at consecutive times brackets half this difference between their source values, hence it is nondecreasing. Therefore any negative landing and any subsequent positive landing have a zero landing strictly between them. Equivalently, in each gap between zero landings, all positives precede all negatives. See `RotorDual.separated`.

Run `python3 build_work.py` as above, then in the source directory of a matching Mathlib project use

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in WorkCheck Matching Primitive Scalar Optimal; do lean -j1 -o "$m.olean" "$m.lean"; done'
```

The independent clean replay and axiom summary is in `Compact.txt`.

## Quadratic scaling laws, energy deficit, and an eastern-wing barrier

Liuning Peng (@Magicalliuning), 29 December 2026, with Antigravity (Gemini). Building on `Optimal.lean`, `Scalar.lean`, `WorkCheck.lean`, and Ho2ru's variational notes (`2743439`, `2743559`, `2744316`), `Scaling.lean` adds the following Lean 4.33.1 theorems (all verified end-to-end with zero warnings, zero `sorry`, and only `[propext, Classical.choice, Quot.sound]`; see `Scaling.txt`). H4 itself remains open.

1. **Super-homogeneous quadratic scaling and exact gaps.** Write $V(n)=E_n-n=\max_u (2nu(0,1)-\sum_e(\nabla u)_e^2)$. Testing $ku$ for an optimizer $u$ at $n$ gives
   $$k^2 V(n) \le V(kn) \qquad (k,n\in\mathbb N)$$
   (`RotorDual.super_quadratic`), with exact integer gap
   $$V(kn)-k^2 V(n)=\sum_{e\in\mathrm{edges}(R)} (J_{kn}(e)-k\nabla u(e))(J_{kn}(e)-k\nabla u(e)-1)$$
   (`RotorDual.scale_gap_exact`, specialized to $k=2$ in `doubling_gap_exact`), and the two-scale pairing identity for $u$ optimal at $a$ and $v$ optimal at $b$ (`super_add_gap_exact`, `super_add_ge`).
2. **Nonnegativity and scaling of Ho2ru's energy deficit.** Define $D(n)=n^2 q(0)-V(n)$. Given any square-root origin discrepancy bound $|c(N,0)-Nq(0)|\le C\sqrt N$ (supplied unconditionally by `RotorEnergy.envelope` in `Envelope.lean` / merged [PR #399846](https://github.com/lefttosolve2/open-math-agents/pull/399846) with $C=\sqrt{4840}$), dividing $k^2 V(n)\le V(kn)\le (kn)^2 q(0)-kn q(0)+2C(kn)^{3/2}$ by $k^2$ and letting $k\to\infty$ proves
   $$V(n)\le n^2 q(0),\qquad D(n)\ge 0,\qquad D(kn)\le k^2 D(n)$$
   (`energy_upper_q0`, `energyDeficit_nonneg`, `energyDeficit_scale_le`).
3. **Exact defect identity.** With $P(N)=\#\{1\le j\le N:a(j)>0\}$ and $M(N)=\#\{1\le j\le N:a(j)<0\}$,
   $$E_N - N^2 q(0) = 2\sum_{j=0}^{N-1}\bigl(c(j,0)-jq(0)\bigr) + \bigl(c(N,0)-Nq(0)\bigr) - \bigl(P(N)-M(N)\bigr)$$
   (`energy_defect_identity`).
4. **Least-action eastern-wing barrier.** If at time $n$ a column $L\ge 0$ satisfies $U_n(L,y)\le 5$ for all $y\ge 1$ and $U_n(L,y)=0$ for all $y>R_0-L$, then every site $(x,y)$ with $x>L,y\ge 1$ obeys $U_n(x,y)\le 2$ for $x+y\le R_0$, $U_n(x,y)\le 1$ for $x+y=R_0+1$, and $U_n(x,y)=0$ for $x+y>R_0+1$ (`wing_barrier`). Consequently $c(n,m)\le 1$ for $L<m\le R_0+1$ and $c(n,m)=0$ for $m>R_0+1$ (`wing_exits`). Note that verifying the wall hypothesis $U_n(L,y)\le 5$ for all $n$ remains open.

To reproduce from a clean directory inside a Lean 4.33.1 Mathlib project:

```sh
python3 build_work.py
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in WorkCheck Matching Primitive Scalar Optimal Scaling; do lean -j1 -o "$m.olean" "$m.lean"; done'
```

### Empirical observations (conjectural, not proved)

Separate C++ simulations on the true south-first walk suggest (without proving):
* Through $N=10^7$, the two-site score $S(n)=2(c(n,0)+c(n,1))-n$ stays in $[-3,4]$ (and $2(c(n,0)+c(n,-1))-n$ stays in $[-2,4]$ on $10^4\le n\le 10^7$), with decade mean/sd stabilizing at $+0.4896/0.9321$ ($[10^4,10^5)$), $+0.4862/0.9345$ ($[10^5,10^6)$), $+0.4851/0.9348$ ($[10^6,10^7)$); $c(n,0)-nq(0)$ stays in $[-0.9079,+1.2057]$ with decade sd $0.3252,0.3260,0.3260$.
* Across checkpoints $N=2.5\times 10^5,\dots,4\times 10^6$, $E_N-N^2 q(0)-(1-1/\sqrt 2)N$ oscillates within $[-96.52,+160.58]$ (value $-5.57$ at $N=4\times 10^6$, corresponding to $D(N)/N\approx 1/\sqrt 2$ and Cesàro mean of $c(n,0)-nq(0)$ near $(2-\sqrt 2)/4\approx 0.146447$; observed $+0.146490$ on $[3.75\times 10^6,4\times 10^6]$).
* At $N=4\times 10^6$ ($L=1287,R=3105,H=1820$), all $1{,}651{,}653$ sites with $x>L,x+y\le R$ have $U_N(x,y)=2$ exactly, and all $1{,}818$ sites with $x>L,x+y=R+1$ have $U_N(x,y)=1$ exactly (zero exceptions), matching the barrier shape of `wing_barrier`.
* The bulk-to-outer transition in arrow alignment (`same_x`: $0.264$ on $[32,64)$, $0.695$ on $[64,128)$, $0.957$ on $[128,256)$, $0.990$ on $[256,512)$ at $N=2\times 10^5$) occurs at the curvature scale $r\sim N^{1/3}$ where $|\nabla^2 U_N|\sim 1$.

## Uniform-in-target $O(\log n)$ discrepancy, exact linear energy deficit $\Theta(n)$, $O(1)$ Cesàro discrepancy, and discrete-convex integer capacity

Liuning Peng (@Magicalliuning), 29 December 2026, with Antigravity (Gemini). Building on the exact integer Dirichlet principle (`WorkCheck.lean`, `Matching.lean`, `Primitive.lean`, `Scalar.lean`, `Optimal.lean`) and the discrete half-plane Green's function (`GreenBase.lean`, `GreenBounds.lean`, `GreenGrad.lean`, `GreenInf.lean`), the five new modules `LogBound.lean`, `LogBoundAll.lean`, `Capacity.lean`, `CapacityCurvature.lean`, and `DeficitLower.lean` establish the following unconditional theorems on the actual all-south A402155 rotor walk (all nine new modules verified from a clean cold start in Lean 4.33.1 with `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`, zero `sorry`, zero warnings, and only `[propext, Classical.choice, Quot.sound]`; see `LogBoundCapacity.txt`). **H4 (`O(1)` discrepancy) itself remains open.**

1. **Discrete half-plane Green's function & Caccioppoli gradient estimate (`GreenBase.lean`, `GreenBounds.lean`, `GreenGrad.lean`, `GreenInf.lean`).** Using the exact discrete sine spectral expansion of the finite-rectangle Dirichlet Green's function $G_R$ on $[-R,R]\times[1,R]$ and the infinite half-plane Green's function $G_\infty(x,y) = \frac{1}{\pi}\int_0^\pi \lambda(t)^y \cos(xt)\,dt$ ($\lambda(t) = 2-\cos t-\sqrt{(2-\cos t)^2-1}$), we prove Poisson-kernel boundary bounds (`pR_le`), dyadic Caccioppoli gradient estimates $\sum_{e\in\mathrm{edges}(R+1)}|\nabla G_R(e)|\le 25000\log(R+2)$ (`GR_l1_grad`), and Green comparison $|G_\infty(0,1)-G_R(0,1)|\le 20480/(R+1)^2$ (`Ginf_sub_GR`, and shifted $|q(m)-G_R(m,1)|\le 40960/(R+1)^2$ for $2|m|\le R$ in `Ginf_sub_GR_at`).
2. **Unconditional uniform-in-target $O(\log n)$ discrepancy (`LogBound.lean`, `LogBoundAll.lean`).** Combining the binary calibration $J_n - \nabla u_n \in \{0,1\}$ with $L^1$ Green gradient bounds and dyadic shell averaging via a discrete 2D half-plane Hardy inequality (`hardy_2d`, `hardy_2d_shift`) yields a **single universal constant $C>0$ simultaneously for all $n\in\mathbb N$ and all $m\in\mathbb Z$** (without invoking dipole transfer):
   $$\exists C>0,\ \forall n\in\mathbb N,\ \forall m\in\mathbb Z,\quad |c(n,m)-nq(m)|\le C\log(n+2)$$
   (`RotorLog.log_bound_zero`, `RotorLog.log_bound_uniform`), together with the uniform doubling bound $|c(2n,m)-2c(n,m)|\le C\log(n+2)$ (`RotorLog.doubling_log_uniform`).
3. **Exact two-sided linear order $D(n)=\Theta(n)$ for Ho2ru's energy deficit (`LogBound.lean`, `LogBoundAll.lean`, `DeficitLower.lean`).** Testing the floored Green competitor $\lfloor n G_{R_0}\rfloor$ at $R_0=\lfloor\sqrt n\rfloor+1$ gives the upper bound $D(n) = n^2 q(0)-(E_n-n)\le 20608 n$ (`RotorLog.deficit_linear`), while finite Parseval (`sine_orth`) on rows $y\in[R,2R]$ ($R\approx 32\sqrt n$) where $|n\nabla_y G_M|\le 1/2$ gives the matching linear lower bound $D(n)\ge n/10^{11}$ (`RotorLog.energyDeficit_lower`, combined in `RotorLog.energyDeficit_theta`).
4. **Unconditional $O(1)$ Cesàro discrepancy (`Capacity.lean`).** Combining $0\le D(n)\le 20608 n$ (`RotorLog.energyDeficit_two_sided`) with `RotorDual.integral` proves
   $$\exists B>0,\ \forall N\ge 1,\quad \left|\frac{1}{N}\sum_{j=0}^{N-1}\bigl(c(j,0)-jq(0)\bigr)\right|\le B$$
   (`RotorLog.cesaro_discrepancy_bounded`), showing that the discrepancy at the origin can never drift monotonically to $\pm\infty$.
5. **Pure discrete-geometry integer capacity $\Phi(k)$, exact parity & curvature, Legendre duality, and binary-layer steps (`Capacity.lean`, `CapacityCurvature.lean`, `DeficitLower.lean`).** Define the walker-free discrete integer Dirichlet capacity of $(0,1)$ in the upper half-plane:
   $$\Phi(k) = \min\Bigl\{\sum_e (\nabla u(e))^2 : u:\mathbb Z^2\to\mathbb Z \text{ compact in } y\ge 1,\ u(0,1)=k\Bigr\}.$$
   We prove unconditionally for every $k\in\mathbb Z$:
   * **Attainment & exact parity:** $\Phi(k)$ is attained and always even, $2\mid\Phi(k)$ (`RotorLog.capacity_attained`, `RotorLog.dirichlet_even`, `RotorLog.Phi_even`).
   * **Exact discrete curvature bounds:** $2\le \Phi(k+1)-2\Phi(k)+\Phi(k-1)\le 8$ (`RotorLog.capacity_strict_convex`, `RotorLog.capacity_curvature_le_eight`). Consequently the exact integer jump times $n_k = (\Phi(k+1)-\Phi(k))/2$ satisfy $\Phi(k+1)-\Phi(k)=2n_k$ and $n_k-n_{k-1}\in\{1,2,3,4\}$ for every $k\in\mathbb Z$ (`RotorLog.jumpTime_step_bounds`).
   * **Submodularity & binary-layer steps:** discrete Dirichlet energy is submodular (`RotorLog.dirichlet_submodular`), and for every $k\in\mathbb Z$ there exist compact minimizers $u'$ of $\Phi(k)$ and $v'$ of $\Phi(k+1)$ with $v'-u'\in\{0,1\}$ everywhere (`RotorLog.capacity_binary_step`).
   * **Exact Legendre duality & 1D geometry equivalence:** $E_n-n=\max_{k\in\mathbb Z}(2nk-\Phi(k))$ (`RotorLog.legendre_le`, `RotorLog.legendre_attained`); bounded discrepancy at zero is equivalent to $|\Phi(k+1)-\Phi(k)-(2k+1)/q(0)|=O(1)$ (`RotorLog.capacity_slope_iff`) and to $|n_k-(k+1/2)/q(0)|=O(1)$ (`RotorLog.capacity_jumpTime_iff`), with the unconditional bound $|\Phi(k+1)-\Phi(k)-(2k+1)/q(0)|\le C\log(k+2)$ (`RotorLog.capacity_slope_log`).

To reproduce from a clean directory inside a Lean 4.33.1 Mathlib project:

```sh
python3 build_work.py
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in WorkCheck Matching Primitive Scalar Optimal; do lean -j1 -o "$m.olean" "$m.lean"; done
for m in GreenBase GreenBounds GreenGrad GreenInf LogBound LogBoundAll Capacity CapacityCurvature DeficitLower; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
done'
```

The clean cold-start replay transcript, SHA256 hashes, and `#print axioms` audit for all 22 theorems are recorded in `LogBoundCapacity.txt`.

## Zero-gap continuous convex relaxation, sharp deficit/Cesàro bounds, non-divergence, and exact Pythagorean capacity-excess law

Liuning Peng (@Magicalliuning), 30 December 2026, with Antigravity (Gemini). Extending the nine-module Green/capacity stack above, the two new strict modules `RelaxedCap.lean` and `Tauberian.lean` establish the following unconditional theorems on the actual all-south A402155 rotor walk (all 11 strict modules `GreenBase..Tauberian` verified end-to-end from a clean cold start in Lean 4.33.1 with `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`, zero `sorry`, zero warnings, and only `[propext, Classical.choice, Quot.sound]` across all 53 audited main theorems; see `CleanReplayW4P2.txt`). **H4 (`O(1)` discrepancy) itself remains open.**

1. **Zero-gap continuous convex relaxation (`RelaxedCap.lean`).** Define the piecewise-linear convex envelope $\phi(t) = (2\lfloor t\rfloor + 1)t - \lfloor t\rfloor(\lfloor t\rfloor + 1)$ of $m \mapsto m^2$ on $\mathbb Z$ (`RotorLog.phi_convex`). Integrating the random shift-rounding $u_\theta(p) = \lfloor w(p) + \theta\rfloor$ over $\theta\in(0,1)$ yields **exact zero-gap continuous relaxations** for both integer capacity and rotor energy:
   $$\Phi(k) \le \sum_{e\in\mathrm{edges}(R)} \phi(\nabla w(e)) \quad (w(0,1)=k),\qquad 2nw(0,1) - \sum_{e\in\mathrm{edges}(R)} \phi(\nabla w(e)) \le E_n - n$$
   for every compact real potential $w:\mathbb Z^2\to\mathbb R$, even with non-integer $w(0,1)$ (`RotorLog.relaxed_capacity_exact`, `RotorLog.relaxed_energy_exact`).
2. **Fenchel–Young dual deficit lower bound and 51× sharper linear upper bound (`RelaxedCap.lean`).** Combining Fenchel–Young duality for $\phi$ (`RotorLog.fenchel_young_phi`) with $G_\infty \ge 0$ (`RotorLog.Ginf_nonneg`) gives the explicit fractional-part lower bound
   $$\sum_{e\in\mathrm{edges}(R+1)} \bigl(n\nabla G_R(e) - \mathrm{round}(n\nabla G_R(e))\bigr)^2 \le D(n)$$
   (`RotorLog.dual_deficit_lower`), while testing $w = n G_R$ at $R = \lfloor\sqrt{144n}\rfloor + 2$ directly in `relaxed_energy_exact` improves the Hardy-based upper bound from $20608n$ to
   $$D(n) \le 400n \qquad (\forall n\in\mathbb N)$$
   (`RotorLog.energyDeficit_sharp_upper`).
3. **Exact left-right symmetry and amplitude-scaling slope control (`RelaxedCap.lean`).** Every $\Phi(k)$ ($k\ge 0$) is attained by a clamped, left-right symmetric integer potential $u(-x,y)=u(x,y)$ with $0\le u\le k$ (`RotorLog.capacity_attained_clamped_sym`), and any clamped minimizer $u$ satisfies the zero-constant slope inequality
   $$\left|(\Phi(k+1)-\Phi(k)) - \frac{2\Phi(k)}{k}\right| \le \frac{\|\nabla u\|_1}{k} \qquad (k\ge 1)$$
   (`RotorLog.capacity_scaling_bounds`).
4. **Discrete Tauberian identities, sharp Cesàro bounds, and non-divergence to $\pm\infty$ (`Tauberian.lean`).** With $\mathrm{price}(n) = c(n,0) - \mathbf 1_{a(n+1)>0}$, exact summation gives
   $$2\sum_{j=N}^{N+L-1}(\mathrm{price}(j)-jq(0)) = D(N) - D(N+L) + Lq(0)$$
   (`RotorLog.price_sum_exact`), yielding exact forward/backward Tauberian windows (`price_tauberian_upper`, `price_tauberian_lower`), the exact step equivalence $|c(n,0)-nq(0)|=O(1) \iff |D(n+1)-D(n)|=O(1)$ (`deficit_step_exact`, `deficit_step_iff_bounded`), the linear-oscillation criterion $|D(n)-\alpha n|\le A \Rightarrow |c(n,0)-nq(0)|=O(1)$ (`deficit_linear_osc_implies_bounded`), the sharp Cesàro bracket
   $$-200 + \frac{q(0)}{2} \le \frac{1}{N}\sum_{j=0}^{N-1}(\mathrm{price}(j)-jq(0)) \le \frac{q(0)}{2} - \frac{1}{2\cdot 10^{11}} \qquad (N\ge 1)$$
   (`RotorLog.cesaro_price_sharp`), and unconditional non-divergence: on every dyadic/geometric block $[N,1001N)$ there exists $j$ with $c(j,0)-jq(0)\le 2$, and on every $[N,2N)$ there exists $j$ with $c(j,0)-jq(0)\ge -400$, so $c(N,0)-Nq(0)$ tends neither to $+\infty$ nor to $-\infty$ (`discrepancy_frequently_bounded`, `discrepancy_not_tendsto_top`, `discrepancy_not_tendsto_bot`).
5. **Exact Pythagorean capacity-excess law and $\Theta(k)$ scaling (`Tauberian.lean`).** At the exact jump time $n_k = (\Phi(k+1)-\Phi(k))/2$ (`jumpTime_legendre_exact`), the Legendre excess satisfies the exact Pythagorean identity
   $$\left(\Phi(k) - \frac{k^2}{q(0)}\right) + q(0)\left(n_k - \frac{k}{q(0)}\right)^2 = D(n_k)$$
   (`RotorLog.capacity_excess_identity`), proving $\Phi(k) \ge k^2/q(0)$ for all $k\in\mathbb Z$ (`capacity_excess_nonneg`) and exact linear two-sided scaling $c_1 k \le \Phi(k) - k^2/q(0) \le C_1 k$ for all $k\ge 1$ (`RotorLog.capacity_excess_theta`).

To reproduce all 11 strict modules from a clean directory inside a Lean 4.33.1 Mathlib project:

```sh
python3 build_work.py
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in WorkCheck Matching Primitive Scalar Optimal; do lean -j1 -o "$m.olean" "$m.lean"; done
for m in GreenBase GreenBounds GreenGrad GreenInf LogBound LogBoundAll Capacity CapacityCurvature DeficitLower RelaxedCap Tauberian; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
done'
```

The full 16-module cold-start replay transcript and `#print axioms` audit for all 53 main theorems are recorded in `CleanReplayW4P2.txt`.
