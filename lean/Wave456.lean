import Six
import Support
import Four
import Five

open Matrix Zeta2
namespace Wave
noncomputable section

/-- The canonical diagonal matrix has trace one and is PSD. The two equivalences
    quantify over every complex unitary, including the boundary. -/
def ExactRay (p : ℕ) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    Density (raySpectrum p t) ∧
    (Absolutely PPT (raySpectrum p t) ↔ t ≤ r) ∧
    (Absolutely Sep (raySpectrum p t) ↔ t ≤ r)

theorem exact_ray {p : ℕ} {r : ℝ} (hp : p=4 ∨ p=5 ∨ p=6)
    (h : ∀ t : ℝ, 0 ≤ t → (AllPPT p t ↔ t ≤ r))
    (g : ∀ t : ℝ, 0 ≤ t → (AllSep p t ↔ t ≤ r)) : ExactRay p r := by
  intro t ht
  exact ⟨ray_density (canonical_projection hp) ht, (abs_ppt_iff hp ht).trans (h t ht),
         (abs_sep_iff hp ht).trans (g t ht)⟩

theorem absolute4 : ExactRay 4 t4 := exact_ray (by decide) ppt_iff4 sep_iff4
theorem absolute5 : ExactRay 5 t5 := exact_ray (by decide) ppt_iff5 sep_iff5
theorem absolute6 : ExactRay 6 2 := exact_ray (by decide) ppt_iff6 sep_iff6

theorem optimal {p : ℕ} {r : ℝ} (h : pairAt p r) :
    Witness.MaxPair (9-p) (witnessAt p r) (sym p) ∧
    (witnessAt p r * sym p).trace.re = 1+r⁻¹ := by
  apply attain_support h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact sep4_endpoint
  · exact sep5_endpoint
  · exact sep6_endpoint

theorem all_three : ExactRay 4 ((1+Real.sqrt 17)/4) ∧
    (∃! r : ℝ, 0 < r ∧ r^3 + 2*r^2 - 4*r - 4 = 0 ∧ ExactRay 5 r) ∧
    ExactRay 6 2 := by
  refine ⟨absolute4,⟨t5,⟨by linarith [t5_pos],t5_zero,absolute5⟩,?_⟩,absolute6⟩
  exact fun _ h => root5_unique h.1 h.2.1
end
end Wave

set_option pp.fullNames true
#print Wave.ExactRay
#print Wave.Absolutely
#print Wave.Density
#print Wave.raySpectrum
#print Wave.rayState
#print Wave.canonical
#print axioms Wave.absolute4
#print axioms Wave.absolute5
#print axioms Wave.absolute6
#print axioms Wave.optimal
#print axioms Wave.all_three
