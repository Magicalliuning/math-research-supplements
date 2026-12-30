# A single line of shifts in the joint window

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[FourShifts.lean](FourShifts.lean) and [LineForm.lean](LineForm.lean) give a sufficient test for [R2.H2](https://github.com/lefttosolve2/open-math-agents/pull/388015) on the [selected joint window](Window.md). Choose any nonzero shift $u$. Its four multiples $L=\{u,2u,-u,-2u\}$ suffice if the following test holds:

$$\sum_{v\in L}|\langle W_{v,f(v)}\rangle|^2\ge \frac{49}{50}\sum_{v\in L}
\left(\sum_x |\psi(x+v)||\psi(x)|\right)^2$$

for some map $f$ of shifts to frequencies. The conclusion is $P\ge49/625+1/50000$.

In particular the bound holds in the window for arbitrary nonnegative entries multiplied by one arbitrary phase per row. Neither constant row magnitudes nor a polynomial relation between row phases is required. A stronger restriction on the phase field lets us check just **one generator**. Write $\psi(x)=|\psi(x)|\xi(x)$ with unit phases on the entire grid. Suppose there are $a$ and a unit $\gamma$ with

$$\operatorname{Re}(\gamma\overline{\xi(x+u)}\omega^{a\cdot x}\xi(x))\ge999/1000$$

for every $x$. Composing two increments and reversing them yields the four shifts of $L$. The chosen phase field has to extend through zero sites consistently for this last test.

## Transpose bound

Let $A$ contain $n$ nonzero shifts, set $M=\sum_{v\in A}|\langle W_{v,f(v)}\rangle|^2$ and $C_A=\sum_{v\in A} C(v)$. The [row bound](Rows.md) controls $M-C_A$ by the sum of absolute four-point correlations in those rows. Using symmetry in both shifts and completing squares against $t(1_A(v)+1_A(w))$ gives, for all $t\ge0$,

$$4t(M-C_A)\le E+(48n+2n^2)t^2.$$

For a full line of four nonzero shifts, use the [five-coset estimate](PartialAlignment.md) to get $\sum_{v\in L} B_v\ge11147/8125$, where $B_v=\sum_x|\psi(x+v)||\psi(x)|$. The window gives $C_L\le171/1000$. Choosing $t=13/5000$ yields $E\ge3/2000$, as required. The window assumption is on the input state in these coordinates. The proof does not assert it is preserved when changing to an arbitrary basis.

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Alignment PhaseArc HalfPlane Lines PartialAlignment RowFormula FourShifts Generators LineForm ShiftCheck
```
