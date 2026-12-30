# Numerical certificates for rational singular moduli

Part of the work on [Serre uniformity over the rationals](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Paper/SerreUniformity.lean#L68). The uniformity result for the period-lattice definition of non-CM is due to Alpöge, Anonymous and Claude, with a [Lean rewrite by Luke Sernau](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/SerreUniformity.lean). The target in Formal Conjectures instead lists thirteen rational CM values. This directory addresses numerical steps toward that classification.

[FixedPoint.lean](SerreUniformity/FixedPoint.lean) uses Mathlib's twenty-place bounds on π and stores endpoints at scale $10^{24}$. It proves inequalities for directed integer rounding, the degree-ten Taylor polynomial for the exponential with a rigorous remainder, the two Horner recurrences and repeated squaring.

[CMIntervals.lean](SerreUniformity/CMIntervals.lean) proves a general soundness theorem and checks the eleven rows for $d = 7, 8, 11, 12, 16, 19, 27, 28, 43, 67, 163$. With $r=(-1)^d \exp(-\pi\sqrt d)$ and the signed integer $J$ from the table, the resulting bounds are

$$0<|r|\le 1/4000,\qquad
\left|\frac{(1+240r+2160r^2)^3}{r(1-r-r^2)^{24}}-J\right|\le 4/10.$$

This controls a rational approximation. Identifying it with the correct integer value of the modular invariant still requires integrality and a separate analytic error estimate. The two elliptic fixed points are outside this numerical table.

## Verification

Lean 4.36.0, Mathlib v4.36.0. The checks used single-threaded Lean against existing Mathlib build products. Run `lake exe cache get` and `lake build` in this directory for a Lake build. The kernel check of `checkCMCert_all11` reported only `propext`. The soundness theorem `cmRatApprox_close_of_cert` reported `propext`, `Classical.choice` and `Quot.sound`. One unused tactic warning was emitted at line 87 of CMIntervals. The Lake recipe is provided for reproduction. The recorded run invoked Lean directly.

These are intermediate results. No proof of Serre uniformity or of the bound 37 is claimed here.

Liuning Peng (Magicalliuning). Derived from the D01 project drafts with AI assistance (AGY and Codex). MIT license for the local work.
