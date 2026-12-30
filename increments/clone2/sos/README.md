# `sos/` — Unconditional Zero-Derivative Level-1 SOS Upper Bound on `Clone2.Physical.omega2`

Formal Lean 4.33.1 + Mathlib end-to-end proof of an **unconditional** upper bound on the exact unrestricted finite-dimensional two-copy quantum cloning game value `Clone2.Physical.omega2`:

$$\frac{4 + s}{16} \;\le\; \omega_2 \;\le\; \frac{90209264925257}{156250000000000} \;\approx\; 0.577339295522 \;<\; 0.57734 \;<\; 0.595695,$$

where $s \in (5.1971, 5.1972)$ is the unique real root $> 2$ of $s^3 - 2s^2 - 17s + 2 = 0$, and $0.595695$ is the published upper bound of Naig & Fenner (arXiv:2608.00930).

## Key Properties
- **Directly on the literal physical game**: Proves the bound for **all** positive finite local private dimensions `dA, dB > 0`, **all** density matrices $\rho \succeq 0$ with $\operatorname{Tr}(\rho) = 1$, and **all** unitary strategies $(U, V)$ via `Clone2.Physical.omega2`.
- **Zero external assumptions**: Uses **zero** $SO(3) \times SO(3)$ rotation derivatives, **zero** continuous Haar integrals, and **zero** stationarity / trial / skew hypotheses (`labels = []` in `verify.py` terminology).
- **Pure kernel verification**: All numerical certificate checks use `decide +kernel` (never `native_decide`), zero `sorry`, and audit strictly to `[propext, Classical.choice, Quot.sound]`.

## Modules
1. [`PauliAlgebra.lean`](PauliAlgebra.lean): 1-qubit Pauli algebra `pauli1` / `pauli1Conj`, exact Bell-stabilizer identity `pauli_bell_stab`, dressed player operators `opA` / `opB`, Hermiticity, exact phase-canceling same-challenge multiplication (`opA_mul_same`, `opB_mul_same`), exact `sign16` commutation (`opA_opB_comm`), and Bell-projector absorption (`opA_bellProj`, `opB_bellProj`, `bellProj_opA`, `bellProj_opB`).
2. [`Symmetry.lean`](Symmetry.lean): Reduced word evaluation (`evalWordA`, `evalWordB`), `S₃ × S₃` axis relabeling, exact finite `V₄ = ⟨copySwap, playerSwap⟩` strategy-twin symmetries, fully symmetrized moments `symMom`, boundary stripping, anti-commutation vanishing, payoff identity `symMom_00_add_11`, universal bound `|symMom| ≤ symMom 0 0 [] [] + symMom 1 1 [] []`, Cauchy-Schwarz `16 p² ≤ ∑_{x,y} symMom x y [] []`, and exact `S₃ × S₃` irrep SOS positivity `symMom_sos_col_nonneg`.
3. [`CertBridge.lean`](CertBridge.lean): Computable canonicalizer `stripBoundary` / `axesPerm` / `orbitCands` / `canonMom` / `canonEntry`, compressed relative-orbit evaluator `relOrbit` with `j ≤ i` symmetry, soundness proofs (`symMom_eq_canonMom`, `symEntry_eq_canonEntry`, `eval_blockTerms_nonneg`), and master theorem `omega2_le_of_sos_cert`.
4. [`CertL1.lean`](CertL1.lean): Exact integer zero-derivative level-1 SOS certificate at `scale = 10^8` (3 irrep blocks of sizes 34, 18, 6; 91 canonical tags; `a = 46186853959321472`, `b = 46186854086633600`, `rem = 289555097984`), proving `omega2_le_l1_sos`, `omega2_lt_057734`, and the unconditional two-sided formal bracket `omega2_two_sided_bracket`.
5. [`Audit.lean`](Audit.lean): `#print axioms` audit of all 34 key theorems.
6. [`replay.sh`](replay.sh): Clean scratch-directory end-to-end replay script (`duality/` → `normal/` → `physical/` → `sos/`).

## Reproducing
```bash
bash sos/replay.sh
```

## Verification Log
- Toolchain: Lean `4.33.1` + Mathlib `v4.33.1` (`lean -j1`).
- Clean scratch replay (`bash sos/replay.sh`, building all 20 modules `duality/*` → `normal/*` → `physical/*` → `sos/*` into a fresh temporary directory): `345.12s`, peak RSS `5.99 GB`, exit code `0`.
- Axiom audit ([`Audit.lean`](Audit.lean)): all 34 audited theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide` / `Lean.ofReduceBool`, zero custom axioms).
