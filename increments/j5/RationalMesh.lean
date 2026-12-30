import GaussFrame

/-! Enumerate the real sup-norm mesh by finite arrays of integers.
All lower and upper endpoints are retained. -/
open Set
namespace Qutrit.Exact

abbrev Node (n : ℕ) := Coord → Fin (2*n+1)
def offset {n : ℕ} (a : Node n) (i : Coord) : ℚ := ((a i).val - (n : ℚ)) / n
noncomputable def point {n : ℕ} (a : Node n) : Point := fun i => offset a i

def Valid {n : ℕ} (a : Node n) : Prop :=
  (∃ i, 1/2 ≤ |offset a i|) ∧ ∀ i, |offset a i| ≤ 1

def Near {n : ℕ} (a c : Node n) : Prop :=
  ∀ i, |offset a i - offset c i| ≤ 2/(n : ℚ)

instance {n : ℕ} (a : Node n) : Decidable (Valid a) := by unfold Valid; infer_instance
instance {n : ℕ} (a c : Node n) : Decidable (Near a c) := by unfold Near; infer_instance

theorem lattice_point {n : ℕ} (a : Node n) (i : Coord) : point a i ∈ lattice n := by
  exact ⟨a i,by simp [point,offset]⟩

theorem valid_iff {n : ℕ} (a : Node n) : Valid a ↔ point a ∈ mesh n := by
  have h : (1:ℝ)/2 ≤ ‖point a‖ ↔ ∃ i, (1:ℝ)/2 ≤ ‖point a i‖ := by
    rw [← not_lt,pi_norm_lt_iff (by norm_num)]
    push Not
    rfl
  change Valid a ↔ (∀ i, point a i ∈ lattice n) ∧ 1/2 ≤ ‖point a‖ ∧ ‖point a‖ ≤ 1
  rw [and_iff_right (lattice_point a),h,pi_norm_le_iff_of_nonneg (by norm_num)]
  simp only [Valid,point,Real.norm_eq_abs]
  apply and_congr
  · apply exists_congr
    intro i
    have he : (1:ℚ)/2 ≤ |offset a i| ↔
        (↑((1/2 : ℚ)) : ℝ) ≤ ↑|offset a i| := by norm_cast
    push_cast at he
    exact he
  · norm_cast

theorem near_iff {n : ℕ} (a c : Node n) :
    Near a c ↔ dist (point a) (point c) ≤ 2/(n : ℝ) := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
  simp only [Near,Pi.sub_apply,Real.norm_eq_abs,point]
  apply forall_congr'
  intro i
  have he : |offset a i - offset c i| ≤ (2:ℚ)/n ↔
      (↑|offset a i - offset c i| : ℝ) ≤ ↑((2/n : ℚ)) := by norm_cast
  push_cast at he
  exact he

theorem mesh_point {n : ℕ} {p : Point} (h : p ∈ mesh n) :
    ∃ a : Node n, Valid a ∧ point a = p := by
  have hg (i : Coord) : ∃ k : Fin (2*n+1), ((k.val : ℝ) - n) / n = p i := h.1 i
  choose a ha using hg
  have he : point a = p := by
    funext i
    simpa [point,offset] using ha i
  exact ⟨a,(valid_iff a).mpr (he.symm ▸ h),he⟩

#print axioms valid_iff
#print axioms near_iff
#print axioms mesh_point
end Qutrit.Exact
