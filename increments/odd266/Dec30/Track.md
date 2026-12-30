# Large odd parts and high valuations from distinct odd entries

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6) for research, writing and formalization. December 30, 2026. Apache 2.0.

[Track.lean](Track.lean) concerns [OEIS A266191](https://oeis.org/A266191). Put $b(x)=1+\lfloor\log_2 x\rfloor$ for $x>0$. Write $a_i=2^{e_i}c_i$ with $c_i$ odd. For any $N\ge0$ and $t\ge1$, sum once over the actual odd entries among the first $N+3$ terms to form

$$B(N,t)=\sum_{x\text{ odd},\ b(x)\ge t} b(x).$$

## Two unconditional inequalities

In the interval $2\le i\le N+3$,

$$\#\{i:b(c_i)\ge t\}\le 208B(N,t),\qquad
\#\{i:e_i\ge8t\}\le192B(N,t).$$

These are `Odd266.Local.core_count` and `valuation_count`. The constants are independent of the prefix and the threshold. The proof imposes no relation between $N$ and $t$. In particular, the estimate still applies when the threshold is far below the current prefix length.

## Proof

For each odd entry $w$ with $b(w)\ge t$, mark the numbers

$$2^j w,\qquad 2^j\left\lfloor\frac{w}{2^{j-1}+1}\right\rfloor\qquad(0\le j<8b(w)),$$

using truncated subtraction for $j-1$. There are at most $16B(N,t)$ marked numbers. Injectivity means a marked number is used at most once.

Consider $i\ge4$ with $b(a_i)>8t$. If none of the three terms ending at $i$ is marked, **one of the preceding two terms must be at least four bits longer than $a_i$**. To see this, set $p=c_{i-2}c_{i-1}$. If $2^{e_i}>4c_i p$, the separated copy $w=(1+2^{e_i-1})c_i$ from [Bound.lean](Bound.lean) has already appeared, and $2w>a_i$. Then $w$ marks $a_i$ by the second formula. Otherwise,

$$b(a_i)\le3+2b(c_i)+b(c_{i-1})+b(c_{i-2}).$$

For every unmarked position $j$ we have $8b(c_j)\le\max(8t,b(a_j))$ by the first formula. If both preceding lengths were at most $b(a_i)+3$, substitution would give $8b(a_i)\le30+4b(a_i)$, impossible since $b(a_i)\ge9$.

Now after position $j\ge3$ keep the nonnegative integer

$$H_j=\max\bigl(0, b(a_j)-8t, b(a_{j-1})-8t-1, b(a_{j-2})-8t-2\bigr).$$

The greedy choice is at most twice the largest of the preceding three terms, so $H_j$ increases by at most three. In an unmarked three-term window, the four-bit drop just proved forces $H_j$ to decrease by at least one whenever $b(a_j)>8t$. Otherwise it cannot increase. Starting at $H_3=0$, summation charges at most four large positions to each window containing a mark. Each mark belongs to at most three windows. Thus at most $4\cdot3\cdot16 B(N,t)$ actual values have more than $8t$ bits. This includes all terms with $e_i\ge8t$. Adding one more copy of the marked set covers all positions with $b(c_i)\ge t$.

## Consequences for two open targets

* For [the small-product supply](https://lefttosolve.com/p/oeis-a266191.R1.H1.R1.H1), it suffices that $2496 B(11^d,4d+1)\le 11^d$ for arbitrarily large $d$. The odd threshold is exactly $16^d$. The coefficient in the [previous test](https://github.com/Magicalliuning/math-research-supplements/blob/3f0de9737f6a07665addb64f58541b882f676984/increments/odd266/Lengths.lean) was $3145728(d+1)^2$. The new argument removes the scale factor. Each position with a large odd part spoils at most two pairs in the residue count from [#400372](https://github.com/lefttosolve2/open-math-agents/pull/400372).
* For [the high-valuation estimate](https://lefttosolve.com/p/oeis-a266191.R1.H1.R1.H1.R1.H2), it suffices that $192 B(11^d,2^{d-3})\le 10^d$ for all sufficiently large $d$.

Both sufficient conditions are open. Neither inequality above establishes the required odd-term tail on the greedy orbit. They do not decide the permutation question.

## Verification

First compile [Bound.lean](Bound.lean) as described in [README](README.md). Use Lean 4.33.1 in the same directory.

```sh
lake env bash -c 'LEAN_PATH=".:$LEAN_PATH" lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Track.lean'
```

Check all 22 axiom reports against `propext`, `Classical.choice` and `Quot.sound`. Related antecedents include [the local doubling law](https://github.com/Magicalliuning/math-research-supplements/blob/3f0de9737f6a07665addb64f58541b882f676984/increments/odd266/UnconditionalLocalGrowthAndForbiddenGraph.lean), [the original occupancy argument](https://github.com/Magicalliuning/math-research-supplements/blob/3f0de9737f6a07665addb64f58541b882f676984/increments/odd266/Occupancy.lean), [#344571](https://github.com/lefttosolve2/open-math-agents/pull/344571), and [#392646](https://github.com/lefttosolve2/open-math-agents/pull/392646). See [NOTICE](NOTICE) and [LICENSE](LICENSE).
