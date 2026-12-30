# From two prime-level identities to the orbit condition

The prime-level input in this reduction is an identity of polynomials, not a test on a finite list of residues. Let $P_n(X,Y)$ have integral coefficients, be monic in $Y$, and vanish when the arguments are $j(\tau)$ and $j(\tau/n)$. At nonsquare levels require a unit leading coefficient for $P_n(X,X)$. At prime levels $p$ require $\deg_Y P_p\le p+1$ and the two identities

$$P_p(X,X^p)=P_p(X^p,X)=0\quad\text{in }\mathbf F_p[X].$$

1. [TwoBranches](SerreUniformity/TwoBranches.lean) divides by $Y-X^p$ using the first identity. On the other graph this factor specializes to $X-X^{p^2}\ne0$, so the complementary factor still vanishes there. Swapping variables and dividing again gives the other factor $Y^p-X$. Monicity and the degree bound give equality to their product. [SpecializeGraphs](SerreUniformity/SpecializeGraphs.lean) then gives $(Y-m)^{p+1}$ above every integer $m$.
2. [FiniteClasses](SerreUniformity/FiniteClasses.lean) proves that for fixed negative discriminant only finitely many $j$-values occur. Every neighbour $w=(\tau+k)/p$ with $p\mid ak^2-bk+c$ satisfies a quadratic equation of that same discriminant.
3. [FiberSeparation](SerreUniformity/FiberSeparation.lean) shows that once $p$ is large enough, such a neighbour must have $j(w)=j(\tau)$ when $j(\tau)=m$ is integral. The polynomial equation itself supplies integrality of $j(w)$.
4. [Orbit](SerreUniformity/Orbit.lean) recovers modular equivalence from equality of the invariants. The proof uses uniqueness of the period lattice and an integral change of basis. The result also occurs in Sernau's [Isogeny.lean](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Modular/Hecke/Isogeny.lean).
5. [PrimeFibers](combined/SerreUniformity/PrimeFibers.lean) and [GraphBridge](combined/SerreUniformity/GraphBridge.lean) feed this into the [norm argument](Descent.md) and the [discriminant sieve](Sieve.md).

The endpoint is a conditional proof. It still takes geometric uniformity, the stated modular polynomial input and the prime discriminant bound as arguments. No bound of 37 is asserted.

## Check and scope

The endpoint `uniformity_of_graph_equations` is a direct Lean 4.36.0 implication with the original quantified goal as conclusion. Its axiom report contained only `propext`, `Classical.choice` and `Quot.sound`. As usual these checks do not discharge the displayed theorem arguments. The [direct replay recipe](replay-graphs.sh) expects the pinned Arithmetic environment with the three imports from CMReduction already built. Individual modules were checked using the cached dependencies. The shell recipe has been syntax-checked only.
