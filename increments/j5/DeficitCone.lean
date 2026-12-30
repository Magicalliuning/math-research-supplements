import Deficit

/-! The only tests required for the common two-row remainder are now
one unit vector at a time, with no quantification over mixed states. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
namespace Qutrit.U711
open U117 Ray

def planeMark (b : ℝ) (x y : PlaneVec) := mark2 (1-b^2) (2*b) x y

def Directional (T : Op) (x y : PlaneVec) (a b : ℝ) (z : PlaneVec) : Prop :=
  ∃ K, Allow T (planeMark b x y) (1-b^2) (1-a) K ∧
    (1-a) * energy (rev (planeMark b x y)) z + energy (rev K) z ≤ 1

theorem plane_suffices {T : Op} {x y : PlaneVec} (h : Pair x y) {a b : ℝ} (ha : a ≤ 1)
    (hb : 0 ≤ b) (ht : 2*b ≤ 1-b^2)
    (hd : ∀ z ∈ unitSet Plane, Directional T x y a b z) : Sep T := by
  have h2 : 0 ≤ 2*b := by positivity
  have h1 := h2.trans ht
  apply cost_suffices (mark2_pos h1 h2 x y) (h.bound h2 ht) (sub_nonneg.mpr ha) h1 _ hd
  rw [h.frob h1 h2]
  linarith only [pow_le_pow_left₀ h2 ht 2]

theorem dir_product {T : Op} {x y : PlaneVec} {a b : ℝ} {z : PlaneVec}
    (hz : z ∈ Ray.unitSet Plane) (hu : ∃ c d, z = Zeta2.tensorCol c d)
    (h : ∃ K, Allow T (planeMark b x y) (1-b^2) (1-a) K)
    (hxy : Pair x y) (ha : a ≤ 1) (hb : 0 ≤ b) (ht : 2*b ≤ 1-b^2) :
    Directional T x y a b z := by
  obtain ⟨K,hK⟩ := h
  let M := (1 : Two) - (1-a) • planeMark b x y - K
  have h2 : 0 ≤ 2*b := by positivity
  have hp : M.PosSemidef := (candidate_cost (mark2_pos (h2.trans ht) h2 x y)
    (hxy.bound h2 ht) (sub_nonneg.mpr ha) hK).1
  have he : 0 ≤ energy (rev M) z := by
    obtain ⟨c,d,rfl⟩ := hu
    change 0 ≤ (star _ ⬝ᵥ (Zeta2.rowPT M *ᵥ _)).re
    rw [← Zeta2.trace_form,Zeta2.pt_pair,Zeta2.tensor_ket_pt,Zeta2.trace_form]
    exact energy_nonneg hp _
  refine ⟨K,hK,?_⟩
  have h0 : energy (1 : Two) z = 1 := by rw [energy,one_mulVec,unit_dot hz,Complex.one_re]
  unfold M at he
  rw [map_sub,map_sub,rev_id,map_smul,energy_sub,energy_sub,energy_scale,h0] at he
  linarith

#print axioms plane_suffices
#print axioms dir_product
end Qutrit.U711
