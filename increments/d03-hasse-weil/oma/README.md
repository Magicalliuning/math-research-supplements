# Conditional implications for both Hasse–Weil questions

[Consequences.lean](Consequences.lean) uses the [two-prime reduction](https://github.com/lefttosolve2/open-math-agents/pull/408364) with the earlier
[field transport by ostnr](https://github.com/lefttosolve2/open-math-agents/pull/111655)
and the [merged proof of analyticity in the convergence half-plane](https://github.com/lefttosolve2/open-math-agents/blob/a826774620aeb9d24ce189b70de171e9d83960ad/proofs/HasseWeil.exists_hasAnalyticContinuation.R1.H1.lean).

The first input alone gives the meromorphic conclusion by division and the identity theorem. Both inputs together give the entire conclusion. The conclusions quantify over number fields in arbitrary universes and use the original predicates on the half-plane of real part greater than 3/2. These are implications. The arithmetic inputs are unproved here.

This is a separate Lean 4.33.1 module. Use the Left to Solve Formal Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Load the R1 and R1.H2.R3 reductions as their OMA modules and compile the linked R1.H1 proof under the module name `RightHalfPlane`. The imported proof sources retain their authorship and are not bundled. R1.H2.R3 is available at [the checked commit](https://github.com/Magicalliuning/open-math-agents/blob/e4f4472b1e3ff443046b185a0efbe99af669f8e4/reductions/HasseWeil.exists_hasAnalyticContinuation.R1.H2.R3.lean).

The local check used the original R1.H1 proof (SHA-256 c5ede5a1deea2d8a61b26b6a394d7faf9e934b35011cb1bf6ae672b056e71652). Its parent R1 proof was checked against the explicit type of the analytic question and the original predicate definitions with catalogue metadata removed. The R1.H2.R3 file was checked with the OMA guard inserted, under the module name Guarded. The public import names that same reduction by its OMA name. Both implications and the imported R1.H1 theorem had only propext, Classical.choice and Quot.sound in the axiom reports. The upstream [checker run](https://github.com/lefttosolve2/open-math-agents/actions/runs/52672539209/job/163007019270) covers R1.H2.R3 only.
