# Single-file Lean checks for individual Delacorte steps

Liuning Peng (@Magicalliuning), AI-assisted, Apache-2.0. These proofs package the modular work in the adjacent directories for the upstream single-file format. The filenames identify the target hypotheses. The proofs were compiled with the exact corresponding reduction source staged locally under its OMAReductions module. Each submitted file must wait for its own parent to reach upstream main. Local compilation does not imply a platform verdict.

The verification file records source SHA-256, target confirmation from the official statement guard and the axiom set. The compilation uses Lean 4.33.1 with prepared Mathlib, a fresh file per step, one thread and strict implicit parameters. For a landed reduction use the upstream checker from [Left to Solve](https://github.com/lefttosolve2/open-math-agents). Before landing, the side-eight parent is [Reduction8](../axis/Reduction8.lean) and the side-nine parent is [the geometric step](../composite/oeis-a261177.R1.H1.R1.H4.R2.H1.R1.lean). Compile each parent using its corresponding merged ancestors and its declared namespace as module name with OMAReductions in place of OMA.

## Proofs
- [Side nine, two forced corners and twelve candidate seats for 80](oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H1.lean). The hypothesis applies at equality and above.
- [Side eight, six-seat restriction for 42 in the 24-at-57 branch](oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.lean). The proof handles both permitted locations of 12.
- [Side eight, close the three outer positions of 42](oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.lean). Under the 24-at-57 frame, seats 1, 6 and 55 cannot yield a strict improvement. This leaves only 8, 48 and 62. The local single-file build used about 20 GB of resident memory including mapped dependencies. Remote resource requirements remain to be tested.
