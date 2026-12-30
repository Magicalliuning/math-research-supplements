# The reflected middle is exactly the existing zero-carry problem

Liuning Peng (@Magicalliuning), 30 December 2026. OpenAI Codex assisted with the argument, formalization and verification.

[Bridge.lean](Bridge.lean) proves an equivalence between two actual Lean propositions about [OEIS A402459](https://oeis.org/A402459) by Himesh Neupane.

* The first is H1 of the [reflected-middle reduction](../reflected-middle/) proposed in [#411364](https://github.com/lefttosolve2/open-math-agents/pull/411364) under the nonzero suffix decoder.
* The second is [R3.H2](https://lefttosolve.com/p/oeis-a402459.R3.H2), the zero-carry problem of mn4wdrvvbk-concorde, introduced in [#344065](https://github.com/lefttosolve2/open-math-agents/pull/344065) and merged on 25 December 2026.

The contribution here is the checked passage in both directions between differently normalized statements. The zero-carry formulation was already public. The [23 December note](https://github.com/mn4wdrvvbk-concorde/A402459/tree/ba18fde84814e18ffcc3f0542fdcc0deacb94c39/zero-carry) and [PythonProgrammer77's #388663](https://github.com/lefttosolve2/open-math-agents/pull/388663), merged on 27 December, are relevant prior work. The latter includes related even and odd size bounds, residue tests and a much stronger lower bound on the half-length. No priority for those estimates is claimed.

## Matching the hypotheses

Write $P=3^n$, $R=(P-1)/2$, and $r$ for the displacement denoted by $u$ in R3.H2. The two blocks of the original word in the reflected formulation are

$$d=r^2-R,\qquad h=R+1-2r.$$

Their digitwise complements are $R-d=P-1-r^2$ and $R-h=2r-1$. Complementation in width $n$ preserves the restriction to digits 0 and 1, including leading zeros. In these variables the arithmetic relation in R3.H2 becomes

$$2x^2+4rP=P^2+2r^2+1\quad\Longleftrightarrow\quad x^2=d+Ph.$$

For $n\ge6$, $r^2<P$ already gives $10r<P$. The equation modulo three gives $3\mid x$. In the reverse direction, the digit conditions on the two complements recover the original blocks. The shifted square is $(P-r)^2$, so the parity test of the reflected reduction gives $9d<P$ for even $n$ and $3d\ge P$ for odd $n$. The shorter cases $2\le n<6$ are discharged by a separate kernel check after proving $r<16$ and $x<243$.

## What can be reused

`JoinZero.equivalence` proves both implications. In particular, proving the existing R3.H2 suffices to close the first hypothesis of the reflected reduction. `JoinZero.reuse` applies that implication to the decoder step. Its second input, the remaining suffix and distance tests, is still required. Neither R3.H2 nor the original conjecture is solved by this equivalence. There is no need to count the two equivalent cases as separate mathematical advances.

## Verification

Keep the adjacent [reflected-middle](../reflected-middle/) directory. In a Lean 4.33.1 OMA environment with the merged [R3](https://github.com/lefttosolve2/open-math-agents/blob/63c1812eeaee03589f608f81598f7857cf8c73d7/reductions/oeis-a402459.R3.lean) and [suffix decoder](https://github.com/lefttosolve2/open-math-agents/blob/63c1812eeaee03589f608f81598f7857cf8c73d7/reductions/oeis-a402459.R2.H1.R1.H2.R2.lean) modules built, run `lake env bash /absolute/path/to/replay.sh`. This uses the proposed file as Reflection.lean so no proposed child module is needed on upstream main.
