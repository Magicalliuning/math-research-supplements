# A common guarded-window theorem for A301743 and A303462

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6). Apache-2.0.

The proof imports the real [A303462 budget definitions and results](https://github.com/Magicalliuning/math-research-supplements/blob/77b683b4f5db9d447655c940e3d90590f1830b53/increments/erase303/Budget.lean). Let S(m) be the guarded proper prefixes of m from A301743. Let E₀(m), E₁(m) be the two erasure profiles for the even and odd start phases. [CommonWindow.lean](CommonWindow.lean) proves

    S(m) = E₀(m) ∩ E₁(m)

for every target, including targets with zero digits. The proof converts the indexed digit test of `Suffix303.shared_iff` to exact word concatenation.

A literal guarded window reads **every digit** of m starting at a real cut and sees a nonzero next digit. On either trajectory, while m stays absent, the choices at these windows increase strictly along the chain of guarded proper prefixes of m. At most |S(m) minus already used values| such windows can be missed. This is at most the number of digits of m minus one. Each sequence uses its own earlier inventory.

For A301743 the window can be seen on the already known sum tape before the next choice. For A303462 this shared bound is for literal windows on the resulting stream. An ordinary projected erasure opportunity can constrain only one parity, and then its full profile is needed. For example 43 competes with 73 at phase 1 but is outside S(73). This is also why the intersection cannot replace the union in the general two-phase erasure budget.

The theorem supplies no lower bound on the occurrence of such windows. It does not settle either permutation question.

## Reproduction

Use Lean 4.33.1 with the corresponding Mathlib. In a separate directory obtain [erase303 at the pinned commit](https://github.com/Magicalliuning/math-research-supplements/tree/77b683b4f5db9d447655c940e3d90590f1830b53/increments/erase303). Run that project's `python3 prepare.py` there to assemble its published dependencies, including the Left to Solve statement, reduction, proof and board lemmas. Then run `lake env python3 /path/to/sum301/comparison/replay.py /path/to/erase303`. The script checks all twelve imported files by hash, builds in a fresh directory, and prints the axioms. A separate build avoids the two projects' unrelated modules named Growth and Marker colliding.
