/-
Copyright 2026 The Formal Conjectures Authors.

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
import SerreUniformity.Target

/-!
Adapted from google-deepmind/formal-conjectures at
afa871bc41c37d66121cea679f4e2c3553ac5e7a, Paper/SerreUniformity.lean.
The same file at Left to Solve's upstream pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53
has byte-identical contents. This audit elaborates the original definitions
in a fresh namespace, then checks definitional equality and the theorem
against the problem type without importing a conjecture declaration.
-/
namespace D01StatementAudit

def cmJInvariants : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -884736,
    -12288000, 16581375, -884736000, -147197952000, -262537412640768000}

open scoped Classical in
/--
Every additive automorphism of $E[p]$ is induced by a Galois automorphism.
For elliptic $E$ and prime $p$, this means that the mod-$p$ representation is surjective.
-/
def HasFullTorsionAction (E : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  let T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)
  ∀ f : T ≃+ T, ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
    ∀ P : T, WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P.val = (f P).val

example : cmJInvariants = SerreUniformity.cmJInvariants := rfl
example : HasFullTorsionAction = SerreUniformity.HasFullTorsionAction := rfl

example :
    ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p :=
  SerreUniformity.serre_uniformity

end D01StatementAudit

/-- info: 'SerreUniformity.serre_uniformity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SerreUniformity.serre_uniformity
