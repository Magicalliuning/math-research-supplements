import ReadyFrame

/-! Necessary scalar and orthogonality checks before the finite mesh.
This implementation accepts the unnormalized orthogonal columns directly. -/
open Matrix
namespace Qutrit.Exact

def sumQ (w : QSpec) : ℚ := ∑ i, w i
def sqQ (w : QSpec) : ℚ := ∑ i, w i ^ 2

def Screen (x w : QSpec) : Prop :=
  0 ≤ sumQ w ∧ sqQ w ≤ (sumQ w)^2 ∧ (sumQ x)^2 < 8*sqQ x ∧
    11*x 0 < 3*sumQ x

instance (x w : QSpec) : Decidable (Screen x w) := by unfold Screen; infer_instance

theorem screen_cast (x w : QSpec) :
    Screen x w ↔ 0 ≤ total (cast w) ∧ squareSum (cast w) ≤ (total (cast w))^2 ∧
    (total (cast x))^2 < 8*squareSum (cast x) ∧ 11*cast x 0 < 3*total (cast x) := by
  have hu (y : QSpec) : (sumQ y : ℝ) = total (cast y) := by simp [sumQ,total,cast]
  have hv (y : QSpec) : (sqQ y : ℝ) = squareSum (cast y) := by simp [sqQ,squareSum,cast]
  rw [Screen,← hu,← hu,← hv,← hv,cast]
  norm_cast

theorem ready_screen {q : Data} {n : ℕ} (h : Ready q n) :
    Screen (stateQ q) (witnessQ q) := by
  obtain ⟨hu,hx,hb,hn⟩ := ready_frame h
  let U := normalize (columns q.1)
  let w := cast (witnessQ q)
  have hbad : ¬ ASep (cast (stateQ q)) := fun hs => returns_bad hu hb hn (hs _ hu)
  have hs : Sep 1 := by
    rw [← basis_sum]
    exact Sep.sum _ fun i => sep_hull (subset_convexHull ℝ atoms (basis_mem i))
  have ht : 0 ≤ tr (orbit U w * 1) := hs.evaluate ((block_iff _ _).mp hb)
  rw [Matrix.mul_one,trace_orbit hu] at ht
  exact (screen_cast ..).mpr ⟨ht,witness_purity hu hb,
    lt_of_not_ge fun he => hbad (ball (strict_feasible hx) he),
    (outside_of_bad (strict_feasible hx) hbad).2.1⟩

def verify (q : Data) (n : ℕ) : Bool :=
  if 2 ≤ n then
    if Screen (stateQ q) (witnessQ q) then
      if Basic q then
        if Aligned q.1 then decide (MeshQ q.1 q.2.2 n) else false
      else false
    else false
  else false

theorem verify_iff (q : Data) (n : ℕ) : verify q n = true ↔ Ready q n := by
  constructor
  · intro h
    unfold verify at h
    split_ifs at h; simp_all [Ready]
  · intro h
    rw [verify,if_pos h.1,if_pos (ready_screen h),if_pos h.2.2.1,
      if_pos h.2.1,decide_eq_true h.2.2.2]

theorem verified_density {q : Data} {n : ℕ} (h : verify q n = true) :
    let V := normalize (columns q.1)
    let x := cast (stateQ q)
    let A := orbit V ((total x)⁻¹ • x)
    Density A ∧ AbsolutePPT A ∧ ¬ Mixture A := by
  obtain ⟨hu,hs,hb,hn⟩ := ready_frame ((verify_iff ..).mp h)
  have hx := strict_feasible hs
  have hp := negative_total hx hn
  have hy := hx.scale (inv_pos.mpr hp).le
  refine ⟨orbit_density hu hy.2.1 ?_,(test_on_orbit hu _).mpr (sufficient_tests hy),?_⟩
  · rw [total_scale,inv_mul_cancel₀ hp.ne']
  · intro hm
    have he := Sep.scale hp.le hm.sep
    rw [orbit_scale,smul_smul,mul_inv_cancel₀ hp.ne',one_smul] at he
    exact returns_bad hu hb hn he

theorem verified_failure :
    (¬ DensityQuestion) ↔ ∃ q : Data, ∃ n : ℕ, verify q n = true := by
  simp only [verify_iff,ready_iff]

theorem verified_all :
    DensityQuestion ↔ ∀ q : Data, ∀ n : ℕ, verify q n = false := by
  rw [← not_iff_not,verified_failure]
  simp

#check verified_density
#check verified_all
#print axioms verify
#print axioms verify_iff
#print axioms verified_density
#print axioms verified_failure
#print axioms verified_all
end Qutrit.Exact
