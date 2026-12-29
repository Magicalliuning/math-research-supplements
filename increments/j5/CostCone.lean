import ResidualCone
/-! Sufficiency of separate costs for each partial-transpose test.
The upper bound on each cost is common to all directions. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
namespace Qutrit.U711
open U117 Ray

def lower (s A : ℝ) (Q : Two) : Two := (s*A) • (1 : Two) - s • rev Q

theorem lower_one {A s : ℝ} {Q : Two} (hq : Q.IsHermitian)
    (hs : 0 ≤ s) (ha : 0 ≤ A) (hf : ‖Q‖^2 ≤ 2*A^2) :
    OneBad (lower s A Q) := by
  have he : lower s A Q = 1 - s • rev Q - (1-s*A) • (1 : Two) := by
    unfold lower
    module
  rw [he]
  apply no_pair (Zeta2.pt_hermitian hq) ha hs ((rev_norm Q).trans_le hf)
  rw [sub_self]; exact PosSemidef.zero

def Allow (T : Op) (Q : Two) (A s : ℝ) (K : Two) : Prop :=
  K.PosSemidef ∧ ((1-s*A) • (1 : Two)-K).PosSemidef ∧
    ((1-s*A) • (1 : Two)-rev K).PosSemidef ∧
    Sep (T - includeTwo (1 - s • Q - K))

theorem rev_id : rev 1 = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [rev,Zeta2.rowPT,one_apply,eq_comm (a:=k) (b:=i)]

theorem candidate_cost {T : Op} {Q K : Two} {A s : ℝ} (hq : Q.PosSemidef)
    (hqa : (A • (1 : Two)-Q).PosSemidef) (hs : 0 ≤ s)
    (hk : Allow T Q A s K) : 1 - s • Q - K ∈ candidates T (lower s A Q) := by
  obtain ⟨hk0,hk1,hk2,hsep⟩ := hk
  refine ⟨?_,?_,hsep,?_⟩
  · rw [show (1 : Two)-s • Q-K = s • (A • (1 : Two)-Q) + ((1-s*A) • (1 : Two)-K) by module]
    exact (hqa.smul hs).add hk1
  · rw [show (1 : Two)-(1-s • Q-K) = s • Q+K by abel]
    exact (hq.smul hs).add hk0
  · rw [map_sub,map_sub,rev_id,map_smul,lower]
    convert hk2 using 1
    module

theorem cost_suffices {T : Op} {Q : Two} {A s : ℝ} (hq : Q.PosSemidef)
    (hqa : (A • (1 : Two)-Q).PosSemidef) (hs : 0 ≤ s) (ha : 0 ≤ A)
    (hf : ‖Q‖^2 ≤ 2*A^2)
    (hp : ∀ z ∈ unitSet Plane, ∃ K, Allow T Q A s K ∧
      s * energy (rev Q) z + energy (rev K) z ≤ 1) :
    Sep T := by
  apply select_residual (lower_one hq.1 hs ha hf)
  intro z hz
  obtain ⟨K,hk,he⟩ := hp z hz
  refine ⟨_,candidate_cost hq hqa hs hk,?_⟩
  rw [map_sub,map_sub,map_smul,rev_id,energy_sub,energy_sub,energy_scale]
  have he' : energy (1 : Two) z = 1 := by rw [energy,one_mulVec,unit_dot hz,Complex.one_re]
  rw [he']
  linarith

#print axioms lower_one
#print axioms cost_suffices
end Qutrit.U711
