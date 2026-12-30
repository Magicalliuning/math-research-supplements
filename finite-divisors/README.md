# A059917 · five proper-divisor certificates

Liuning Peng · historical Lean file, 3 December 2026 · published in this collection 29 December 2026

For the five indices 7 through 11 the integers $(3^{2^n}+1)/2$ have proper divisors 257, 12289, 134382593, 59393 and 790529, respectively. The [proof](oeis-a059917.R1.H1.lean) uses exact divisibility checks. It says nothing about all larger indices.

The original [reduction by goldjoshua81-dev](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a059917.R1.lean) lists the divisors. The same finite step was covered by [deepqntm's PR 185008](https://github.com/lefttosolve2/open-math-agents/pull/185008). This source is offered for comparison only. There is no priority claim or duplicate submission. The site metadata for [A059917](https://oeis.org/A059917) remains with its contributors.

The historical Lean 4.33.1 checker accepted OMA.solution for OMA.R_oeis_a059917_R1.H1 with propext and Quot.sound. The current source hash matches the accepted record. This publication did not repeat the build. The generated OMA reduction import is needed for replay. The contribution was developed with AI assistance. See [upstream notices](../formal-archive-202612/NOTICE) and [Apache 2.0](../formal-archive-202612/LICENSE).
