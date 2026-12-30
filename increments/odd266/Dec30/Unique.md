# Recovering a dyadic visit from its earlier odd copy

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) for research, writing and formalization. December 30, 2026. Apache 2.0.

Write $a_i=2^{e_i}c_i$ with $c_i$ odd for [A266191](https://oeis.org/A266191). At a step $i=m+4$ let $p_m=c_{m+2}c_{m+3}$. Suppose $2^{e_i}>4c_i p_m$. Then [Bound.lean](Bound.lean) and [Track.lean](Track.lean) give an earlier odd entry

$$w=(2^{e_i-1}+1)c_i,\qquad a_i/2<w<a_i.$$

[Unique.lean](Unique.lean) shows that **distinct such visits require distinct earlier odd values**. Indeed, in an equality $(2^t+1)u=(2^s+1)v$ with $t<s$ and $0<u<2^t$, one has $v<u$ but also $u\equiv v\pmod{2^t}$, a contradiction. The required size condition holds because $2^{e_i}>4c_i p_m$. Without a size restriction, $45=(2^2+1)9=(2^3+1)5$ would be ambiguous.

## Consequences

For every $N,t\ge0$, count indices $4\le i\le N+3$ with $e_i\ge3t+2$. Their number is at most

* three times the number of indices $2\le j\le N+3$ with $c_j\ge 2^t$, plus
* the number of distinct odd entries greater than $2^{3t+1}$ among the first $N+3$ terms.

To see this, remove every triple touching a core at least $2^t$. All remaining high visits satisfy the separated-copy inequality and can use the injective assignment to earlier odds. The argument counts these earlier odds once, with no factor depending on their lengths.

Set $b(x)=1+\lfloor\log_2 x\rfloor$ for $x>0$ and let $S$ be the odd entries among the first $N+3$ terms. A second consequence is

$$\sum_{i=4}^{N+3} e_i\le \sum_{w\in S} b(w)+3\sum_{i=2}^{N+3} b(c_i)+N.$$

On the exceptional visits $e_i\le b(w)$, and each remaining exponent is at most one plus the sum of the three core lengths. Compare the block argument in [#404225](https://github.com/lefttosolve2/open-math-agents/pull/404225). These estimates constrain the two-adic valuation tail. They do not establish the required asymptotic estimates or a prescribed ray's recurrence.

The declaration `shifted` also shows that **every** intermediate shifted odd copy $(2^j+1)c_i$ with $2\le j<e_i$ and $2c_i p_m<2^j$ has appeared before that visit. This statement does not imply the existence of such a visit.

## Verification

Follow [README](README.md) and [Track.md](Track.md), compiling the latter module with the additional option `-o Track.olean`. Then run in the same directory using Lean 4.33.1 and the same Mathlib environment.

```sh
lake env bash -c 'LEAN_PATH=".:$LEAN_PATH" lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Unique.lean'
```

Check all 14 axiom reports. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [NOTICE](NOTICE) and [LICENSE](LICENSE).
