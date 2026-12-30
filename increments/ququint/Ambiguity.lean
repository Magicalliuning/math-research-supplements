import Randomize

/-!
# A factor-two bound on the loss from the positive baseline
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
namespace PhaseBudget
open Finset
open scoped Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G]

def uncertain (M : Finset G) (m : G → ℝ) (u w x y : G) : ℝ :=
  if Balanced M m u w x y then 0 else 1

def ambiguity (U M : Finset G) (m : G → ℝ) : ℝ :=
  ∑ u ∈ U, ∑ w ∈ U, ∑ x, ∑ y, mass m u w x * mass m u w y * uncertain M m u w x y

variable {M : Finset G} {m : G → ℝ}

lemma orbit_sum (M : Finset G) (m : G → ℝ) (u w x y : G) :
    (∑ a : Rot M m, ‖face (phase a) u w x - face (phase a) u w y‖^2) =
      (Fintype.card (Rot M m) : ℝ) * 2 * uncertain M m u w x y := by
  by_cases h : Balanced M m u w x y
  · rw [uncertain,if_pos h,mul_zero]
    exact sum_eq_zero fun a _ => by rw [fixed h (phase_unit a) (phase_free a)]; simp
  have e (a : Rot M m) :
      ‖face (phase a) u w x - face (phase a) u w y‖^2 = 2-2*(character u w x y a).re := by
    rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
      face_norm (phase_unit a),face_norm (phase_unit a),character,Complex.star_def]
    ring
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum,← Complex.re_sum,orthogonal h,uncertain,if_neg h,
    sum_const,card_univ,nsmul_eq_mul]
  simp

theorem average (U M : Finset G) (m : G → ℝ) :
    (∑ a : Rot M m, loss U m (phase a)) =
      (Fintype.card (Rot M m) : ℝ) * 2 * ambiguity U M m := by
  unfold loss ambiguity
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum,orbit_sum]
  ring

omit [Fintype G] in
lemma pointwise {b : G → ℂ} (hb : UnitField b) (hf : Free M m b) (u w x y : G) :
    ‖face b u w x - face b u w y‖^2 ≤ 4 * uncertain M m u w x y := by
  by_cases h : Balanced M m u w x y
  · rw [uncertain,if_pos h,fixed h hb hf]
    simp
  · rw [uncertain,if_neg h]
    have ha := norm_sub_le (face b u w x) (face b u w y)
    rw [face_norm hb,face_norm hb] at ha
    nlinarith [norm_nonneg (face b u w x - face b u w y)]

theorem bound (U : Finset G) (hm : ∀ x, 0 ≤ m x) {b : G → ℂ} (hb : UnitField b) (hf : Free M m b) :
    energy U (amp m 1) - energy U (amp m b) ≤ 2 * ambiguity U M m := by
  suffices h : loss U m b ≤ 4*ambiguity U M m by
    rw [formula U m hb] at h
    linarith
  unfold loss ambiguity
  simp only [mul_sum]
  refine sum_le_sum fun u _ => sum_le_sum fun w _ => sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [mul_left_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left (pointwise hb hf u w x y)
    (mul_nonneg (mass_nonneg hm _ _ _) (mass_nonneg hm _ _ _))

theorem attainable (U M : Finset G) (m : G → ℝ) :
    ∃ a : Rot M m, ambiguity U M m ≤ energy U (amp m 1) - energy U (amp m (phase a)) := by
  by_contra! he
  have h : (∑ a : Rot M m, loss U m (phase a)) <
      ∑ _ : Rot M m, 2 * ambiguity U M m := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro a _
    rw [formula U m (phase_unit a)]
    exact mul_lt_mul_of_pos_left (he a) (by norm_num)
  rw [average, sum_const,card_univ,nsmul_eq_mul,mul_assoc] at h
  exact lt_irrefl _ h

theorem sandwich (U M : Finset G) {m : G → ℝ} (hm : ∀ x, 0 ≤ m x) (k : ℝ) :
    let safe := ∀ b, UnitField b → Free M m b → k ≤ energy U (amp m b)
    (2 * ambiguity U M m ≤ energy U (amp m 1) - k → safe) ∧
    (safe → ambiguity U M m ≤ energy U (amp m 1) - k) := by
  intro safe
  constructor
  · intro h b hb hf
    linarith only [h,bound U hm hb hf]
  · intro h
    obtain ⟨a,ha⟩ := attainable U M m
    linarith only [ha,h _ (phase_unit a) (phase_free a)]
end
end PhaseBudget
