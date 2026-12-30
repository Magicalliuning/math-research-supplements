# A same-discriminant neighbour criterion

[LocalBridge.lean](combined/SerreUniformity/LocalBridge.lean) proves `uniformity_of_neighbors` with exactly the goal type `SerreUniformityStatement`. In [the four-input reduction](NewBridge.md) it replaces the third input by the following orbit condition.

For a primitive reduced equation $a\tau^2+b\tau+c=0$ of negative discriminant with integral modular invariant, suppose that for every sufficiently large prime $l$ and every integer $k$ satisfying $l\mid ak^2-bk+c$, there is a modular transformation taking $\tau$ to $(\tau+k)/l$. The threshold is allowed to depend on the equation. The neighbour satisfies
$$al z^2 + (b-2ak)z + (ak^2-bk+c)/l=0,$$
with the same discriminant. The proof combines the [prime norm descent](Descent.md) with the [prime-power sieve](Sieve.md).

The orbit condition remains to be proved, along with the prime discriminant bound and the modular equation input. Geometric uniformity also remains an explicit input. The combined implication was checked with Lean 4.36.0, and the axiom report listed only `propext`, `Classical.choice` and `Quot.sound`. The [reproduction script](replay-neighbors.sh) has been syntax-checked only.
