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

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Shared definitions for `SatoTateConjecture.satoTate_conjecture`

Exact verbatim copies of the definitions from
`google-deepmind/formal-conjectures`
(`FormalConjectures/Wikipedia/ModularityConjecture.lean` and
`FormalConjectures/Wikipedia/SatoTateConjecture.lean`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ModularityConjecture

/-- We need to reduce a rational modulo `p`, in practice we won't be dividing by zero since the
conductor of the elliptic curve saves us. -/
def ratRed (q : ℚ) (p : ℕ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

/-- The set of points on an elliptic curve over `ZMod n`. -/
def setOfPointsModN (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) :=
  {P : ZMod n × ZMod n |
    let ⟨x, y⟩ := P
    y ^ 2 + ratRed E.a₁ n * x * y + ratRed E.a₃ n * y =
      x ^ 3 + ratRed E.a₂ n * x ^ 2 + ratRed E.a₄ n * x + ratRed E.a₆ n}

/-- The set of point `mod n` is finite. -/
instance apFintype (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ+) :
    Fintype (setOfPointsModN E p) := by
  rw [setOfPointsModN]
  apply Subtype.fintype _

/-- Note that normally this is written as `p + 1 - #E(𝔽ₚ)`, but since we don't have a point at
infinity on this affine curve we only have `p`. The trace is integer-valued and can be negative. -/
noncomputable def WeierstrassCurve.ap (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) : ℤ :=
  (p : ℤ) - Cardinal.toNat (Cardinal.mk (setOfPointsModN E p))

end ModularityConjecture

namespace SatoTateConjecture

open Real

/-- The thirteen rational CM $j$-invariants, corresponding respectively to the
imaginary quadratic orders of discriminants
$-3,-4,-7,-8,-11,-12,-16,-19,-27,-28,-43,-67,-163$. -/
def cmJInvariants : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736,
    -12288000, 16581375, -884736000, -147197952000, -262537412640768000}

/-- An elliptic curve $E$ over $\mathbb{Q}$ has complex multiplication over
$\overline{\mathbb{Q}}$ if its $j$-invariant belongs to the set of thirteen
rational CM $j$-invariants. -/
def HasCM (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  E.j ∈ cmJInvariants

/-- The normalized coefficient $a_p(E)/(2\sqrt{p})$, using the point-counting
definition from `ModularityConjecture`.

At primes where the supplied equation has integral coefficients and nonsingular
reduction, this is the normalized Frobenius trace and lies in $[-1,1]$. -/
noncomputable def normalisedAp
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ) : ℝ :=
  (ModularityConjecture.WeierstrassCurve.ap E p : ℝ) /
    (2 * √p)

/-- The cumulative distribution function of the Sato–Tate measure. For
$t \in [-1,1]$, it is given by
$$
F(t) = \frac{t\sqrt{1-t^2}+\arcsin t}{\pi}+\frac{1}{2}.
$$
Mathlib's definitions of `Real.sqrt` and `Real.arcsin` make this expression
equal to $0$ for $t \le -1$ and $1$ for $t \ge 1$. -/
noncomputable def satoTateCDF (t : ℝ) : ℝ :=
  (t * √(1 - t ^ 2) + arcsin t) / π + 1 / 2

/-- For $a \le b$, the mass assigned to $[a,b]$ by the Sato–Tate distribution.
This is a real-valued interval mass, not a `MeasureTheory.Measure` object. -/
noncomputable def satoTateMeasure (a b : ℝ) : ℝ :=
  satoTateCDF b - satoTateCDF a

/-- The number of primes $p < N$ for which the normalized coefficient belongs
to $[a,b]$. -/
noncomputable def primeCountInInterval
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (a b : ℝ) (N : ℕ) : ℕ :=
  ((Nat.primesBelow N).filter
      (fun p : ℕ ↦ a ≤ normalisedAp E p ∧ normalisedAp E p ≤ b)).card

end SatoTateConjecture
