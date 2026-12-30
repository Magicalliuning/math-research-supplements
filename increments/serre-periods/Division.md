# Obtaining both Frobenius graphs from a division equation

[AutomaticGraphs.lean](combined/SerreUniformity/AutomaticGraphs.lean) proves that one integral expansion and one branch of the modular equation suffice for the two prime-level polynomial identities in [GraphBridge](Graphs.md).

Let $P_p$ be monic over the integers in its second variable, of degree at most $p+1$ in that variable. Assume $P_p(j(z),j(z/p))=0$ throughout the upper half-plane. At $z=p\tau$ this gives the pair $(j(p\tau),j(\tau))$. At $z=-1/\tau$ the same identity gives the reversed pair by modular invariance, since $(-1/\tau)/p=-1/(p\tau)$.

For the [transfer step](Expansion.md), write $J(X)=Xj(\tau)$ in the parameter $X=q(\tau)$. The series is assumed to be integral with constant term one. Its dilation represents $X^p j(p\tau)$. Reduction modulo $p$ sends the dilation to the Frobenius power of $J$. As $J/X$ is transcendental over the prime field, these two analytic relations give polynomial identities in the indeterminate $X$ over the prime field. This step does not require a symmetry assumption on the polynomial.

The direct Lean 4.36.0 check of `uniformity_of_division` reported `propext`, `Classical.choice` and `Quot.sound`. The theorem takes geometric uniformity, an integral numerator, bounded division equations and the prime discriminant bound as explicit arguments. Its conclusion is the exact Serre uniformity statement over the rationals. The [shell recipe](replay-division.sh) is syntax-checked. It assumes the external Arithmetic modules are available in the Lean path.
