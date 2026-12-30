/-
Copyright 2026 Magicalliuning.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Core Definitions for Least Primes in Arithmetic Progressions under GRH

This file records:
- `DirichletLZerosOnLine`: the Generalized Riemann Hypothesis for Dirichlet L-functions in the
  exact form proved in `lsernau/grh-lean` (`src/Statements.lean`);
- `leastPrimeIn`, `maxLeastPrime`: matching `FormalConjectures/Arxiv/2404.02329/LeastPrimeInAP.lean`;
- `erdos456P`: matching `Erdos456.p` in `FormalConjectures/ErdosProblems/456.lean`;
- `tentWeight`: the nonnegative compactly supported weight on `(m, 16 * m)` built as a three-point
  linear combination of Riesz `(1 - (n/N)^(1/2))₊` weights whose Mellin kernel annihilates all
  constants and avoids integer trivial-zero collisions.
-/

@[expose] public section

namespace GRHLeastPrimeAP

/-- Generalized Riemann Hypothesis for Dirichlet L-functions: every zero of `L(s, χ)` in the
critical strip `0 < Re(s) < 1` has real part `1 / 2`.
Matches `DirichletLZerosOnLine` in `lsernau/grh-lean` (`src/Statements.lean`) verbatim. -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- The least prime `p ≡ a [MOD q]`.
Matches `Arxiv.«2404.02329».leastPrimeIn` verbatim. -/
noncomputable def leastPrimeIn (q a : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p ≡ a [MOD q]}

/-- The largest of `leastPrimeIn q a` over coprime residues `a < q`.
Matches `Arxiv.«2404.02329».maxLeastPrime` verbatim. -/
noncomputable def maxLeastPrime (q : ℕ) : ℕ :=
  ((Finset.range q).filter (Nat.Coprime q)).sup (leastPrimeIn q)

/-- The least prime `p ≡ 1 [MOD n]`.
Matches `Erdos456.p` verbatim. -/
noncomputable def erdos456P (n : ℕ) : ℕ :=
  sInf {k : ℕ | k.Prime ∧ k ≡ 1 [MOD n]}

/-- Three-point linear combination of `μ = 1/2` Riesz weights:
`W_m(n) = 2 (1 - √(n / 16m))₊ - 3 (1 - √(n / 4m))₊ + (1 - √(n / m))₊`.
Supported on `(m, 16 * m)`, nonnegative everywhere, bounded by `1`, and peak `1` at `n = 4 * m`. -/
noncomputable def tentWeight (m n : ℕ) : ℝ :=
  (if n < 16 * m then 2 * (1 - ((n : ℝ) / (16 * m : ℕ)) ^ (1 / 2 : ℝ)) else 0)
  - (if n < 4 * m then 3 * (1 - ((n : ℝ) / (4 * m : ℕ)) ^ (1 / 2 : ℝ)) else 0)
  + (if n < m then (1 - ((n : ℝ) / (m : ℕ)) ^ (1 / 2 : ℝ)) else 0)

end GRHLeastPrimeAP
