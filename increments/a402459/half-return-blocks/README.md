# Repetitions and carries for a half-length return in A402459

Liuning Peng (@Magicalliuning), 29 December 2026. OpenAI Codex assisted with the argument, code, checks and writing.

Let $H=3^n$, $n>0$. Consider natural numbers $x,y$ satisfying

$$2y^2+1=2x^2+H^2,\qquad 2x^2<H^2\le3x^2.$$

Set $g=\gcd(x,y)$. Assume **at least one** of $(y-x)/g$ and $(y+x)/g$ divides $H-1$. This includes the even B branch. No exact order, upper bound on $g$, or primitivity is required.

## Main results

1. **Repetitions.** Suppose just the lowest $n$ trits of $X=x^2$ belong to $\{0,1\}$. If two blocks of width $\ell>0$ in the $2n$-digit word are equal at distinct starts, then
   $$3^\ell < 2048^3 g^{12}.$$
   The blocks may overlap each other and cross the midpoint. For cyclic blocks of width at most $2n$ the bound becomes $3^\ell<2048^9 g^{36}$. For every fixed $K\ge1$, all sufficiently large such windows have **no equal cyclic blocks** of width $\ell$ satisfying $K\ell\ge2n$ at two distinct starts. In other words the longest repeated block is $o(n)$. This includes the ordinary, nonwrapping case.
2. **Carry.** With no digit assumption, put $u=H-y$ and $c=\lfloor u^2/H\rfloor$, as in the [even carry split](https://github.com/lefttosolve2/open-math-agents/blob/7276f4dcd9f35aa61323829d91222022abde5f6a/reductions/oeis-a402459.R3.lean). Then
   $$H<1024g^4(c+1).$$
   For each fixed $K\ge1$, only finitely many such arithmetic windows have $(c+1)^K H\le H^K$. In particular an unbounded sequence in this class cannot have subexponential carries.

Both numerical estimates are elementary. The asymptotic statements use the previously proved [exponential-gcd finiteness theorem](https://github.com/Magicalliuning/a402459-short-order-abc/blob/67241a264059f0b31b31664fccd2479cd5b874c7/Solution.lean) from rational ABC. No threshold was evaluated. Neither statement eliminates all windows with a half-length return.

## Proof

Choose the returning factor $p$ from $y-x,y+x$ and denote the other by $q$. Write $pj=g(H-1)$, so $2gq=j(H+1)$ and $0<j<4g$. Put

$$D=4gj,\qquad a=j^2-2g^2,\qquad b=j^2+2g^2.$$

Then $D^2X=(aH+b)^2$, $Dy=bH+a$, $0<b<D$, $3\mid b$, $3\nmid D$, and $2(b^2-a^2)=D^2$.

At a cut $i$ in the lower half define $c_i$ by $3^i c_i+b^2=D^2(X\bmod 3^i)$. In the upper half subtract $2abH$ as well in the numerator defining $c_i$. These integers have absolute value less than $4D^2$. For an $r$-trit block lying entirely in one half, its value times $-D^2$ agrees with $c_i$ modulo $3^r$. Hence two equal blocks with $3^r\ge8D^2$ give equal integers.

* In the same half, equality at distance $d$ forces $D^2\mid(3^d-1)b^2$. The lower cut at $d$ then has $c_d=D^2-b^2$. This forces digit 2 of $X$ at $d<n$.
* Across halves, equality forces $D^2\mid 3^k a^2+b^2$ for some $k$. The norm identity and congruences modulo 8 imply that $D,a,b$ are all even. Dividing by two repeats the conditions with smaller positive $D$, a contradiction.

Cutting the two blocks wherever either meets the midpoint leaves a common piece of width at least $\ell/3$. Use $D<16g^2$. The same argument at the end of the word handles cyclic blocks. For the carry use $D(u+1)>H$, hence $H<4D^2(c+1)$. Raising the numerical bounds to fixed powers would force $g$ to grow exponentially, which is possible only finitely often by the cited theorem.

## Lean and comparison

[HalfReturn.lean](HalfReturn.lean) proves the finite-width estimate. Its `factor_bound` also allows any representation $pj=w(H-1)$ with $3\nmid w$ and uses $w$ instead of $g$. [Macroscopic.lean](Macroscopic.lean) contains the list application `word_bound`, `finite_repetitions` and `no_long_repeat`. See [Circle.lean](Circle.lean) for `no_long_cyclic_repeat` and [Carry.lean](Carry.lean) for `carry_finite`. [Examples.lean](Examples.lean) checks an arithmetic window of length 462 with a half return and a trit 2 at index 3. It is not a counterexample.

The [25 December repetition argument of mn4wdrvvbk-concorde](https://github.com/mn4wdrvvbk-concorde/A402459/blob/ba18fde84814e18ffcc3f0542fdcc0deacb94c39/factor-bounds/Repetitions.md) treats different block words and extends to subexponential carries. The author's [conditional independence result](https://gist.github.com/Magicalliuning/7df836b536891039de6bb51adfd55029) concerns lengths with large least prime factor. Here the starting positions can be arbitrary in the original even word, under the stated half-return assumption. No Vojta hypothesis is used. [OEIS A402459](https://oeis.org/A402459) is due to Himesh Neupane. The [long primitive problem](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2) remains open. No priority or platform acceptance claim is made.

## Replay

In the [pinned short-order project](https://github.com/Magicalliuning/a402459-short-order-abc/tree/67241a264059f0b31b31664fccd2479cd5b874c7), using Lean 4.35.0-rc2 and its pinned Mathlib, run `lake exe cache get`, `lake build Solution`, then `lake env bash /absolute/path/to/half-return-blocks/replay.sh`. The script rebuilds all local modules in temporary storage and checks 50 axiom reports. The verification used the already compiled Solution and OAI dependencies, including Steven Kearney's port of the [OpenAI ABC formalization](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/383.md). It did not replay the entire upstream library.
