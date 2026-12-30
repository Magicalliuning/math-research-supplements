import FlagProbe
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp

/-! The two inverse comparisons even have opposite decisions at one common threshold. -/
noncomputable section
namespace Clone2.Geometric
open Set

def criterionValue (n : ℕ) (p : Bool) (s : ℝ) :=
  1 + law n p (schur s) 1 - s

theorem law_range (n : ℕ) (p : Bool) {f : ℝ → ℝ} {l u : ℝ}
    (hf : ∀ x, 0 < x → x ≤ 1 → l ≤ f x ∧ f x ≤ u)
    (x : ℝ) (hx : 0 < x) (hu : x ≤ 1) :
    l ≤ law n p f x ∧ law n p f x ≤ u := by
  obtain ⟨I,fi,w,a,_,hw,ht,ha,h⟩ := flags n
  have hb i : l ≤ f (x*a p i) ∧ f (x*a p i) ≤ u :=
    hf _ (mul_pos hx (ha p i).1) (mul_le_one₀ hu (ha p i).1.le (ha p i).2)
  rw [h]
  constructor
  · calc
      l = ∑ i, w i*l := by rw [← Finset.sum_mul,ht,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i).1 (hw i).le
  · calc
      _ ≤ ∑ i, w i*u := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i).2 (hw i).le
      _ = u := by rw [← Finset.sum_mul,ht,one_mul]

theorem continuous_schur (x : ℝ) :
    ContinuousOn (fun s => schur s x) (Icc (3:ℝ) 5) := by
  unfold schur inv
  have hd : ∀ s ∈ Icc (3:ℝ) 5, s^2-4+3*x^4 ≠ 0 := by
    intro s hs
    nlinarith [hs.1,sq_nonneg (x^2)]
  fun_prop (disch := first | exact hd | grind)

theorem continuous_law (n : ℕ) (p : Bool) (x : ℝ) :
    ContinuousOn (fun s => law n p (schur s) x) (Icc (3:ℝ) 5) := by
  induction n generalizing p x with
  | zero => cases p <;> exact continuous_schur _
  | succ n ih =>
    simp only [law]
    exact ((ih p _).add (continuousOn_const.mul (ih (!p) x))).div_const _

theorem root_exists (n : ℕ) (p : Bool) :
    ∃ t ∈ Ioo (3:ℝ) 5, criterionValue n p t = 0 := by
  have h0 : 0 < criterionValue n p 3 := by
    have h := (law_range n p (f:=schur 3) (l:=4) (u:=10) (by
      intro x hx hu
      rw [split_values _ _ (by norm_num)]
      have hb := pow_le_one₀ hx.le hu (n:=4)
      unfold sqMass
      have hp : (0:ℝ) < 3^2-(4-3*x^4) := by nlinarith [sq_nonneg (x^2)]
      rw [le_div_iff₀ hp,div_le_iff₀ hp]
      constructor <;> linarith [sq_nonneg (x^2)]) 1 one_pos le_rfl).1
    unfold criterionValue
    linarith
  have h1 : criterionValue n p 5 < 0 := by
    have h := (law_range n p (f:=schur 5) (l:=2) (u:=7/2) (by
      intro x hx hu
      rw [split_values _ _ (by norm_num)]
      have hb := pow_le_one₀ hx.le hu (n:=4)
      unfold sqMass
      have hp : (0:ℝ) < 5^2-(4-3*x^4) := by nlinarith [sq_nonneg (x^2)]
      rw [le_div_iff₀ hp,div_le_iff₀ hp]
      constructor <;> linarith [sq_nonneg (x^2)]) 1 one_pos le_rfl).2
    unfold criterionValue
    linarith
  have hc : ContinuousOn (criterionValue n p) (Icc (3:ℝ) 5) :=
    (continuousOn_const.add (continuous_law n p 1)).sub continuousOn_id
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (3:ℝ) ≤ 5) hc
    (show 0 ∈ Icc _ _ from ⟨h1.le,h0.le⟩)
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,he⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

theorem cutoff (n : ℕ) :
    ∃ s ∈ Ioo (3:ℝ) 5, criterionValue n false s = 0 ∧ 0 < criterionValue n true s := by
  obtain ⟨s,hs,h0⟩ := root_exists n false
  have hgap := (separation n 1 one_pos).2.2.2 s (by linarith [hs.1])
  refine ⟨s,hs,h0,?_⟩
  unfold criterionValue at *
  linarith
end Clone2.Geometric
