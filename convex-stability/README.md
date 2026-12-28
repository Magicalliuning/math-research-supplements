# Perturbing symmetric cores and complete mixability

[Chinese paper, 12 pages](stability.pdf) · [Typst source](stability.typ) · [Lean sources at the checked commit](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/tree/c78a11b3a7e0f7b791958259a5fac28674249b93/formalization)

The paper explains eleven statements from five previously developed families. The perturbation bounds give sufficient conditions, including their indicated endpoints.

| Sections | Scope | Lean directory |
| --- | --- | --- |
| A | Square cores and a parallelogram area criterion for every copy count at least three | parallelogram |
| B | Four-dimensional symmetric cores for at least five copies | four-dimensional |
| C | Odd dimensions at least three, at the critical copy count | odd-critical |
| D | Simultaneous zero sum and constant sum of gauge values in the plane | gauge-perimeter |
| E | A uniform planar bound and consequences for measurable sets and reflected intersections | planar-reserve |

The five groups contain 111 module entries before accounting for reuse. Section 11 lists the precise Lean declarations. The [simplex cone marginal theorem](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/tree/c78a11b3a7e0f7b791958259a5fac28674249b93/formalization/src/simplex-cone) uses different marginal laws and is separate. General complete mixability for all convex bodies remains open in this work.
