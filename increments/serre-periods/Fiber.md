# Specialization at an integer

[FiberSeparation.lean](SerreUniformity/FiberSeparation.lean) gives a finite exceptional set argument without choosing a valuation of the complex numbers. Fix an integer $m$ and a finite set $S$ of complex numbers. Let $P$ be an integer polynomial whose reduction modulo $p$ is a power of $X-m$. Suppose $z$ in $S$ is integral over the integers and $P(z)=0$.

The integral minimal polynomial of $z$ divides $P$. Its reduction is still monic of positive degree, so it has $m$ as a root modulo $p$. Thus $p$ divides the integer obtained by evaluating that minimal polynomial at $m$. For all sufficiently large $p$, uniformly over $S$, that integer must be zero. Irreducibility gives $z=m$.

The polynomial and the exponent may depend on $p$ and $z$. The result is useful for the specialization of the [two graph identities](SerreUniformity/TwoBranches.lean), but it assumes the reduced polynomial shape as an input. The direct Lean 4.36.0 check of `separate_finite_fiber` reported only the three standard axioms.
