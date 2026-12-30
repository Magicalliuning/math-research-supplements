/-
Copyright 2026 The Formal Conjectures Authors / Magicalliuning.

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

public import SatoTateElliptic.Defs
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-! The shared statement used to compare the two CM formulations.
The period condition is the specialization to the rationals of the
definition in the Arithmetic project of Luke Sernau and contributors. -/

@[expose] public section

namespace SatoTateElliptic

def PeriodCM (W : WeierstrassCurve ℚ) : Prop :=
  ∃ (σ : ℚ →+* ℂ) (L : PeriodPair), L.g₂ = σ W.c₄ / 12 ∧ L.g₃ = σ W.c₆ / 216 ∧
    ∃ c : ℂ, (∀ n : ℤ, c ≠ n) ∧ ∀ z ∈ L.lattice, c * z ∈ L.lattice

def PeriodClassification : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], PeriodCM W → SatoTateConjecture.HasCM W

end SatoTateElliptic
