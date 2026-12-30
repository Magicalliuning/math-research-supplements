# One candidate per valuation in the ternary square shift

Liuning Peng (@Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematics, code, verification and exposition. This note uses two earlier proofs by the author and collaborators identified below.

## Range and result

Write $L=2n$ or $2n+1$, $x^2$ for the original ternary word with trits in $\{0,1\}$ and leading trit 1, and $y^2$ for its digitwise increment. Thus

$$2y^2+1=2x^2+3^L,\qquad 3^{L-1}\le x^2,\qquad y^2<3^L.$$

Take $v=\nu_3(x)$ and $m=n-v$. The following bounds are for **$n\ge10$ and $n\le2v$**. No assumption on the primitivity of the word, on the multiplicative orders of the root factors or on the parity of $v$ is needed.

* $n\ge10001$ and $v\ge5001$.
* $\boxed{1139\le m\le v,\qquad 29v\le225m+995.}$
* At each fixed $v$ there is at most **one** triple $(L,x,y)$ across both length parities. A single sequence of lifts determines that triple if it exists.
* For any $M$, [scan_iff](Valuation.lean#L664) gives an exact finite decision for whether such an arithmetic word exists with $m\le M$. Only valuations $5001\le v\le\lfloor(225M+995)/29\rfloor$ need a candidate test. The linear bound counts candidate indices. The cost of arithmetic at each index grows with the index.

[Words](Valuation.lean#L757) takes least-significant-first lists as in [the long primitive word step](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2). The length restriction starts at 20. The earlier [parity reduction](https://github.com/lefttosolve2/open-math-agents/pull/407195) treats the small lengths independently. The result leaves the low valuation case $2v<n$ and an infinite sequence of possible indices in the high case. It does not resolve [OEIS A402459](https://oeis.org/A402459), proposed by Himesh Neupane.

## Zero remainder and periodic coverings

In [R3.H1.R1.H2](https://lefttosolve.com/p/oeis-a402459.R3.H1.R1.H2), the odd length satisfies $n=v+m\le 2v$, and $x=3^v(3^m+u)$. Put

$$B=u^2+2\cdot3^m u,\qquad F=2(3^m+u)^2+3^{2m+1}.$$

The stripped hypotheses $10\le v+m$, $m\le v$, $2B<3^{2m}$, all digits of $B$ at most 1, and $2y^2+1=9^v F$ suffice for the bounds. See [stripped and zero_remainder](Valuation.lean#L469). In particular no residue condition on $u$ modulo 4 is needed. This covers both cases of the [valuation-parity split](https://github.com/lefttosolve2/open-math-agents/pull/406516). The earlier [M21 certificate](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/a402459/UnboundedCoveringM21.lean) has $u\equiv3\pmod4$ and allows arbitrary $v$, even outside $m\le v$. Its range outside that assumption is separate.

For every $m$ and every positive period $P$ consider

$$a=\max(m,10001-m),\quad b=\lfloor(225m+995)/29\rfloor.$$

The [periodic criterion](Valuation.lean#L557) only needs to cover $a+j$ for $0\le j<\min(P,\max(0,b+1-a))$. For each index one may use a different modulus $q>1$, composite or prime, satisfying $9^P\equiv1\pmod q$ and excluding $2r^2+1\equiv9^{a+j}F\pmod q$ for every $r<q$. Then no solution is possible. This is sufficient. No assumption is made that such modular witnesses exist for every remaining $m$.

To cover **all natural $v$** for fixed $m,u$, drop both $m\le v$ and $10\le v+m$ while retaining the hypotheses on $B$ and the equation for $F$. The [cover_all](Valuation.lean#L622) theorem splits the work into two ranges.

1. Use any positive period $R$ to cover $0\le j<\min(R,\max(m,10-m))$. This keeps all the shorter lengths.
2. Only if $m\ge1139$, apply the interval criterion above, with an independently chosen positive period $P$.

Even without either restriction, $29v\le225m+995$ always holds. The bound $m\ge1139$ concerns only the second range.

## Two independent steps

**A cutoff in the offset.** The [existing Hensel proof](../hensel-collapse-10000/HenselCollapse10000.lean) applies because $3^n\mid2y^2+1$. Its three theorems distinguish even length, odd length above the leading threshold and odd length below that threshold. The below-threshold case is only used to generalize the arithmetic estimate. It does not describe a canonical original word of odd length.

For $T=\lfloor2v/5\rfloor\ge397$, apply the integer [Padé estimate](Pade.lean) with $c=1$ to $3^{5T}\mid 2y^2+1$. Squaring $3^{127T-75}<y^{45}$ and using $y^2<3^L$ gives

$$254\lfloor2v/5\rfloor<45L+150.$$

Eliminating $n$ gives $29v\le225m+995$. The latter inequality alone still allows $n=10001$, $m=1138$, $v=8863$. The floor inequality excludes that endpoint. See [Frontier](Valuation.lean#L338) and [Boundary](Valuation.lean#L832). The lower bound $n\ge10001$ is inherited. No exponent range beyond the earlier Hensel certificate is checked by enumeration.

**Recovery.** Write $Q=3^{2v}$. Exact valuation implies $2y^2+1\equiv 2Q\pmod{3Q}$. Two roots in $[0,3Q)$ of that equation coincide or sum to $3Q$. If $L\le4v$ then $y<Q$. Otherwise $L=4v+1$ and the leading trit implies $3Q<2y<4Q$. Both intervals together select at most one sign, proving [uniqueness](Valuation.lean#L12).

Use the Hensel lift $(r,q)$ at precision $2v+1$, with $r\equiv1\pmod3$ and $2r^2+1=3Qq$. Then $r+2Q$ solves the required shifted congruence. Fold its residue and its negative into the permitted intervals. This gives [recover](Valuation.lean#L140). In [Quotient](Valuation.lean#L253) one can also get $(2y^2+1)/Q$ without squaring the full root, as $3q+2c^2Q-4cr$ for $c=4$ if $2Q\le r$ and $2r\le5Q$, and $c=1$ otherwise. Finally $L=\lfloor\log_3(2y^2+1)\rfloor$ determines $x$ by an integer square root and an exact square check.

## Sources and replay

The finite Hensel certificate and lift come from the author's [earlier package](https://github.com/Magicalliuning/math-research-supplements/tree/aba15ca6b135edf2bb9cacba320ab02e0138e09d/increments/a402459/hensel-collapse-10000). The lift specification is reproduced from that package. The Padé file extracts the author's earlier rational coefficient, determinant and variable-precision bounds for A402459, with a separate namespace. These ingredients are prior work. Compare [Cole Dexter and GPT 6.2 Astra's ternary divisor sieve](https://github.com/cole-dexter/research/blob/38109f95ca66564b0faf7c4f6b142795c04b3c55/proofs/OEIS-A402459-ternary-sieve.lean), which counts admissible factor residues for a fixed suffix length, and [mn4wdrvvbk-concorde's finite and carry results](https://github.com/mn4wdrvvbk-concorde/A402459/tree/ba18fde84814e18ffcc3f0542fdcc0deacb94c39). No priority, peer review or platform acceptance is claimed.

Keep the adjacent directory `hensel-collapse-10000` from this checkout. In a Lean 4.33.1 Mathlib project run `lake env bash /absolute/path/to/valuation-frontier/replay.sh`. All local outputs go to a fresh directory. The proof uses no ABC or Vojta assumption. [Audit.lean](Audit.lean) checks the named declarations, including the imported Hensel theorems.
