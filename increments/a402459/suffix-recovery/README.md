# One ternary suffix determines both roots and the length

Liuning Peng (@Magicalliuning), 30 December 2026. OpenAI Codex assisted with the argument, Lean proofs, checks and writing.

## Cross-length uniqueness

For $L\ge6$, consider natural roots satisfying

$$2y^2+1=2x^2+3^L,\qquad 3^{L-1}\le x^2,\qquad y^2<3^L.$$

Fix $k$ and allow **all** $k\le L<2k$. Knowing $D=x^2\bmod 3^k$ determines at most one triple $(L,x,y)$ in the entire interval. Internal trits may even be 2. There is no primitivity, length parity, multiplicative order or valuation assumption.

[Suffix.lean](Suffix.lean) proves this in `OneSuffix.across` with the explicit reconstruction `read`. It also gives an exact computable reduction of the original base-three question.

## The full conjecture as one family of finite tests

`OneSuffix.statement` states the original [A402459 conjecture](https://oeis.org/A402459) of Himesh Neupane in the [upstream Lean formulation](https://github.com/lefttosolve2/open-math-agents/blob/32b255efc9dd42a01ff85c5f572520c02be57d6c/statements/oeis-a402459.lean). The local file imports only Mathlib. It does not use the upstream conjecture as a theorem.

For $r,s\ge0$ with $r+s=k$, prescribe the low $r$ trits by $0\le d<3^r$. The Boolean `sweep r s d` examines the values

$$D=d+3^r A,\qquad A\in\left\{\sum_{i=0}^{s-1}\epsilon_i3^i:\epsilon_i\in\{0,1\}\right\}.$$

The list has length $2^s$ before short-circuiting. By `sweep_iff`, success is equivalent to a genuine square-shift word with these prescribed low trits in the length interval. In particular, exact valuation $v$ of the root allows $r=2v+1$ and $d=3^{2v}$, even when $s$ is positive. See `fixed_valuation`.

For a general candidate the lowest two digits of the input are zero. Take $k_j=6\cdot 2^j$. The intervals $[k_j,2k_j)$ partition the lengths starting at six. The short arithmetic cases are checked separately in the kernel. The main theorem is

$$\text{A402459 at base 3}\quad\Longleftrightarrow\quad
\forall j\in\mathbb N,\quad \mathtt{sweep}(2,k_j-2,0)=\mathtt{false}.$$

This is an equivalence. The universal rejection on the right is unproved. In particular this is not a finite resolution of the conjecture. The number of suffixes still grows exponentially with $k$.

## Recovery

Write $P=3^k$. The equation gives $2y^2+1\equiv2D\pmod P$. The shifted root is a unit at 3. We lift its representative congruent to 1 modulo 3 one digit at a time. Among the three lifts, at most one works with that sign, by factoring the difference of squares. When no witness exists the program may return a default candidate. All arithmetic equalities, bounds and digits are checked before acceptance.

If $L\le2k-2$, then $3y<P$. If $L=2k-1$, the leading digit and the square equation force $P<2y$ and $3y<2P$. Among two opposite residues, the smaller is selected when it is less than $P/3$, and the larger otherwise. Thus the sign is recovered without knowing $L$. Finally

$$L=\lfloor\log_3(2y^2+1)\rfloor,\qquad x=\left\lfloor\sqrt{(2y^2+1-3^L)/2}\right\rfloor$$

for any witness. The Lean example at $(L,x,y)=(16,4611,6541)$ recovers the arithmetic triple and correctly rejects it for a forbidden digit.

Compare the author's [fixed-length one-third uniqueness](../abc-chords/), [one valuation in the high range](../valuation-frontier/), [precision interval separation](../precision-intervals/) and [Cole Dexter and GPT 6.2 Astra's divisor sieve](https://github.com/cole-dexter/research/blob/38109f95ca66564b0faf7c4f6b142795c04b3c55/proofs/OEIS-A402459-ternary-sieve.lean). This result treats unequal lengths without an ABC input and gives an executable reconstruction. No priority, peer review or platform acceptance is claimed.

## Replay

Run `lake env bash /absolute/path/to/suffix-recovery/replay.sh` in a Lean 4.33.1 Mathlib project. The script rebuilds the file and checks 35 axiom reports. All lifting and digit checks in the proof use kernel-checked arguments.
