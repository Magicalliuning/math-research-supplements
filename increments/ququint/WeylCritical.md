# A first-order obstruction to equality in the collision bound

Liuning Peng (@Magicalliuning), with OpenAI Codex, 30 December 2026.

[WeylCritical.lean](WeylCritical.lean) is an independent formal argument for a restricted stationary phenomenon. See the author's earlier [stationary constraint](https://gist.github.com/Magicalliuning/01e72e7dcb8ff2110872afd0c1c6948b/5dd21d447f712c2f946793fe4068d18871be949a) for related and stronger hand arguments under different assumptions.

Write $p_i=|\psi_i|^2$ and $c=\sum_i p_i^2$ in the computational basis. The [R2 expansion](Global.md) gives
$$ P\ge B(c)=(13c^2-2c+1)/12. $$
For a **global minimizer** of purity among normalized complex states, equality in this particular bound implies
$$(13c-1)p_i(p_i-c)=0\quad\text{for every }i.$$
Thus either $c=1/13$ or all nonzero populations equal $c$. In particular $P>B(c)$ at every minimizing state with $1/25<c<1/24$. No hypothesis on the phases or on the existence of a counterexample is used.

The proof varies a single amplitude by a real factor $1+t$ and compares the derivatives of two nonnegative remainders after homogenizing. Their common purity derivative cancels. This only excludes vanishing combined R2 variance and off-axis energy in the stated interval. It does not establish the required magnitude of that energy.

Use Lean 4.33.1 with matching Mathlib. Run `bash replay.sh Energy Shear Bridge ParentData Global WeylCritical` in this directory.

The author-side build on Lean 4.33.1 passed with the three standard axioms. Lean reported redundant tactics in the derivative proof.
