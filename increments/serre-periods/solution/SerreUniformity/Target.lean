import Theorems.SerreUniformity
import SerreUniformity.CMTransfer

namespace SerreUniformity

theorem serre_uniformity :
    ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p :=
  ⟨2 ^ 2 ^ 145, transfer_torsion (2 ^ 2 ^ 145) (@Theorems.serre_uniformity_rat)⟩

example : SerreUniformityStatement := serre_uniformity
#print axioms serre_uniformity
end SerreUniformity
