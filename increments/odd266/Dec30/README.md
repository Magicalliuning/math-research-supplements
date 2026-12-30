# How many odd values must A266191 visit?

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) for research, writing and formalization. December 30, 2026. Apache 2.0.

For the [greedy sequence](https://oeis.org/A266191), let $K$ count the distinct **odd entries** among the first $m+3$ terms. The unconditional result in [Bound.lean](Bound.lean) is

$$m+2 \le 2K\,3^K,\qquad \lfloor\log_3(m+2)\rfloor\le K+\lfloor\log_3(2K)\rfloor.$$

This counts both residues together. It does not prove the return of a fixed odd part or resolve the permutation question. In particular, the earlier [class-3 growth note](https://lefttosolve.com/api/desk/board?problem=oeis-a266191&since=2168916) concerns a different count.

## Local cost and the two residue classes

Write $a_i=2^{e_i}c_i$ with $c_i$ odd. For $j\ge0$ let $p_j=c_{j+2}c_{j+3}$. The winner at $i=j+4$ satisfies $c_i\equiv p_j\pmod4$, and $c_i p_j$ has no adjacent binary ones. Every visited odd part occurs as an actual odd term by greedy halving.

If $2^{e_i}>4c_i p_j$, then $w=(1+2^{e_i-1})c_i$ has the same residue modulo 4 as $c_i$, and $a_i/2<w<a_i$. Its product with $p_j$ consists of two separated copies of $c_i p_j$. Thus $w$ has already appeared. This uses the separated-copy argument in the earlier work on [class growth](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/odd266/ClassGrowth.lean) at each individual visit.

Suppose that $D$ bounds all odd entries so far and all products of two such entries from different residues modulo 4. Every tested triple involves both classes, so its odd product is at most $D^2$. The previous paragraph gives $2^{e_i}\le4D^2$ across the prefix. The largest compatible earlier entry $x$ has the same core residue as the next winner. There is always such an entry, initially 3 and subsequently the outgoing term of the previous triple. Its double remains eligible and is unused by maximality. Thus the next winner is at most $2x$. Multiplying by any earlier odd of the opposite class gives a bound $8D^3$, since the odd part of $x$ times that odd is at most $D$.

Only a new odd term can change the inventory. The preceding estimates give $D=2^{3^K-2}$ as a valid bound by induction. Now encode positions 2 through $m+3$ injectively by $(c_i,e_i)$ with $e_i<2\cdot 3^K$. The Lean declarations are `prior_odd`, `layer_cap`, `next_cap`, `potential`, `distinct_odd_lower` and `log_form` in `Odd266.Barrier`.

## A distribution bound for each residue

Let $S$ be the odd entries of residue $r$ in the first $N+3$ terms, all at most $M$. Theorems `exp_bound` and `distribution` give

$$\#\{j<N:p_j\equiv r\pmod4,\ p_j\le T\}\le |S|\,(1+\lfloor\log_2(4MT)\rfloor).$$

Indeed, $2^{e_{j+4}}\le 4M p_j$ by the earlier-odd test, and the same injection applies. This counts stages, including repeats of a given product. If the bound $M$ holds at every horizon, in **any finite set** of $s$ stages of that residue at most $Mk$ can have $4Mp_j<2^k$. Thus at least half pass $4Mp_j\ge2^k$ when $s\ge2Mk$. The sum of $\lfloor\log_2(4Mp_j)\rfloor$ is at least $k\max(s-Mk,0)$. See `anywhere`, `median` and `log_mass`.

In particular, if the number of products at most $256^d$ of a given residue divided by $d+1$ is unbounded over unrestricted $d,N$, the actual odd values of that residue are unbounded (`unbounded_color`). This is weaker in its conclusion than the [byte-extension approach](https://github.com/lefttosolve2/open-math-agents/pull/392646). It does not establish its required supply in the first $16^d$ stages.

## Reproduction and attribution

Run the following from a project with Lean 4.33.1 and Mathlib at the [upstream pin](https://github.com/lefttosolve2/open-math-agents/tree/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2). No sequence data file is needed.

```sh
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o Bound.olean Bound.lean
```

The module prints the axioms of all 36 new lemmas and theorems. Check the exit status and allow only `propext`, `Classical.choice` and `Quot.sound`.

The standalone module uses [Sudharsan Rajendiran's definitions](https://github.com/lefttosolve2/open-math-agents/blob/6e465b48d2cfc7ffe9b22b0a9505328df9a7a2c2/statements/oeis-a266191.lean), helper proofs from [@MonMothma1ABY](https://github.com/lefttosolve2/open-math-agents/pull/392646) and [@Magicalliuning](https://github.com/lefttosolve2/open-math-agents/pull/400372), and the halving and period laws of [R2](https://github.com/lefttosolve2/open-math-agents/pull/344571). The source identifies the adapted imports and omitted conjecture. Original copyright and licensing details are in [NOTICE](NOTICE) and [LICENSE](LICENSE).
