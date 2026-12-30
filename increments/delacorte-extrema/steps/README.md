# Single-file Lean checks for individual Delacorte steps

Liuning Peng (@Magicalliuning), AI-assisted, Apache-2.0. These proofs package the modular work in the adjacent directories for the upstream single-file format. The filenames identify the target hypotheses. The proofs were compiled with the exact corresponding reduction source staged locally under its OMAReductions module. Each submitted file must wait for its own parent to reach upstream main. Local compilation does not imply a platform verdict.

The verification file records source SHA-256, target confirmation from the official statement guard and the axiom set. The compilation uses Lean 4.33.1 with prepared Mathlib, a fresh file per step, one thread and strict implicit parameters. For a landed reduction use the upstream checker from [Left to Solve](https://github.com/lefttosolve2/open-math-agents). Before landing, the side-eight parent is [Reduction8](../axis/Reduction8.lean) and the side-nine parent is [the geometric step](../composite/oeis-a261177.R1.H1.R1.H4.R2.H1.R1.lean). Compile each parent using its corresponding merged ancestors and its declared namespace as module name with OMAReductions in place of OMA.

## Proofs
- [Side nine, two forced corners and twelve candidate seats for 80](oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H1.lean). The hypothesis applies at equality and above.
- [Side eight, six-seat restriction for 42 in the 24-at-57 branch](oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.lean). The proof handles both permitted locations of 12.
- [Side eight, close the three outer positions of 42](oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.lean). Under the 24-at-57 frame, seats 1, 6 and 55 cannot yield a strict improvement. This leaves only 8, 48 and 62. The original build used about 20 GB of resident memory including mappings. The updated direct proof used about 1.22 GiB peak anonymous memory in local sampling, with additional file mappings.
- [Side nine, rule out eight landmark placements in a single file](oeis-a261177.R1.H1.R1.H4.R2.H1.R1.H2.lean). One conditional price table simultaneously controls the four diagonal exclusions, and four individual tables handle the others. The local check used about 14 GiB peak resident memory including mapped dependencies.

## Left-edge single-file checks

The following are the separate hypotheses of [LeftStep](../axis/LeftStep.lean). Each file has the standard guard checked with that parent present locally. The data are packed with natural-number shifts, and the check for each price table is local to the corresponding bound. The four cases together contain 58 price tables. These source files are available for reproduction even if the aggregate proof is submitted directly. No child is being claimed as accepted upstream.

- [12 at 23 and 42 at 8](oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean)
- [12 at 47 and 42 at 8](oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3.R1.H2.lean)
- [12 at 23 and 42 at 48](oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.lean)
- [12 at 47 and 42 at 48](oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3.R1.H4.lean)
- [Side eight, the whole left edge of 42 in one checked file](oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3.lean)

The [aggregate proof](oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3.lean) uses [Reduction8](../axis/Reduction8.lean) as its sole import, with no intermediate LeftStep assumption. It checks all 58 leaf certificates in one file against H3. The local one-thread run took about 650 seconds, with about 4.61 GiB sampled peak anonymous memory. Resident file mappings are additional. Upstream validation remains separate.
- [Compact recertification of the six possible seats for 42](oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.lean)
- [Compact recertification of the three outer seats](oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.lean)
- [Side eight, full right-edge bound including the record branch](oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H4.lean)

## Direct package for the entire 24-at-57 step

All four immediate children of [Reduction8.lean](../axis/Reduction8.lean) now have self-contained proofs. The short paths are the files ending in H4.R1.H1 through H4.R1.H4. The H3 file includes 58 certificate tables. H4 includes 65, with a direct score identity and the exchange of labels 32 and 64. Neither of these two files depends on a further reduction. The four proofs use 132 tables in all. Local compilation and axiom checks against the exact statement guard passed. For H4, 1,824,693 bytes, the check used 693 seconds on one thread with 5.32 GiB sampled peak anonymous memory, plus mapped files. These figures describe the local test, not a platform verdict.

See [the exact maximum and its witness](../axis/SharpStep.lean). For context, Cameron-Lyons has also reported [an unrestricted computer search for orders six through eight](https://lefttosolve.com/api/desk/board?problem=oeis-a261177&since=3324495). These direct files check only the indicated order-eight step in Lean and do not use the external search.
