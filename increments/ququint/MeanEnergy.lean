import Ambiguity

/-!
# Arbitrary measured complex products, exact center and width
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
namespace PhaseBudget
open Finset
open scoped Classical
noncomputable section
variable {G : Type*} [AddCommGroup G]

def cosine (p : G → ℂ) (u w x y : G) :=
  (face p u w x * star (face p u w y)).re

lemma cosine_bound {p : G → ℂ} (hp : UnitField p) (u w x y : G) :
    -1 ≤ cosine p u w x y ∧ cosine p u w x y ≤ 1 := by
  let z := face p u w x * star (face p u w y)
  have hz : ‖z‖ = 1 := by rw [show z = face p u w x * star (face p u w y) by rfl,
    norm_mul,norm_star,face_norm hp,face_norm hp,one_mul]
  have h := Complex.re_le_norm (-z)
  rw [norm_neg,hz,Complex.neg_re] at h
  change -1 ≤ z.re ∧ z.re ≤ 1
  exact ⟨by linarith, z.re_le_norm.trans_eq hz⟩

def fixedPart (M : Finset G) (m : G → ℝ) (p : G → ℂ) (u w x y : G) :=
  if Balanced M m u w x y then cosine p u w x y else 0

lemma fixedChange {M : Finset G} {m : G → ℝ} (p : G → ℂ) {b : G → ℂ}
    (hb : UnitField b) (hf : Free M m b) (u w x y : G) :
    fixedPart M m (fun z => p z * b z) u w x y = fixedPart M m p u w x y := by
  unfold fixedPart
  split
  next h =>
    unfold cosine
    rw [face_mul,face_mul,fixed h hb hf,star_mul]
    congr 1
    calc
      _ = (face p u w x * star (face p u w y)) *
        (face b u w y * star (face b u w y)) := by ring
      _ = _ := by rw [cancel (face_norm hb _ _ _),mul_one]
  next => rfl

variable [Fintype G]
def center (U M : Finset G) (m : G → ℝ) (p : G → ℂ) :=
  ∑ u ∈ U, ∑ w ∈ U, ∑ x, ∑ y,
    mass m u w x * mass m u w y * fixedPart M m p u w x y

lemma expand (U : Finset G) (m : G → ℝ) (p : G → ℂ) :
    energy U (amp m p) = ∑ u ∈ U, ∑ w ∈ U, ∑ x, ∑ y,
      mass m u w x * mass m u w y * cosine p u w x y := by
  unfold energy
  simp_rw [square]
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [face_amp,face_amp,star_mul]
  unfold cosine
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem invariant (U M : Finset G) {m : G → ℝ} {p q : G → ℂ}
    (hp : UnitField p) (hq : UnitField q) (h : EdgeData M m p q) :
    center U M m p = center U M m q := by
  let b := fun x => q x * star (p x)
  have hb : UnitField b := ratio_unit hp hq
  have eq : (fun x => p x * b x) = q := by
    funext x
    unfold b
    rw [mul_left_comm,cancel (hp x),mul_one]
  have hf : Free M m b := (free_iff M m hp hb).mp (by rwa [eq])
  rw [← eq]
  unfold center
  simp_rw [fixedChange p hb hf]

theorem width (U M : Finset G) {m : G → ℝ} (hm : ∀ x, 0 ≤ m x) {p : G → ℂ}
    (hp : UnitField p) :
    |energy U (amp m p) - center U M m p| ≤ ambiguity U M m := by
  rw [expand]
  unfold center ambiguity
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w hw => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (mass_nonneg hm _ _ _) (mass_nonneg hm _ _ _))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mass_nonneg hm _ _ _) (mass_nonneg hm _ _ _))
  unfold fixedPart uncertain
  split
  · simp
  · simpa using (abs_le.mpr (cosine_bound hp u w x y))

lemma averagePair (M : Finset G) (m : G → ℝ) (p : G → ℂ) (u w x y : G) :
    (∑ a : Rot M m, cosine (fun z => p z * phase a z) u w x y) =
      (Fintype.card (Rot M m) : ℝ) * fixedPart M m p u w x y := by
  by_cases h : Balanced M m u w x y
  · have eq (a : Rot M m) : cosine (fun z => p z * phase a z) u w x y =
        fixedPart M m p u w x y := by
      have e := fixedChange p (phase_unit a) (phase_free a) u w x y
      rwa [fixedPart,if_pos h] at e
    simp_rw [eq]
    rw [sum_const,card_univ,nsmul_eq_mul]
  · let z := face p u w x * star (face p u w y)
    have eq (a : Rot M m) : cosine (fun z => p z * phase a z) u w x y =
        (z * character u w x y a).re := by
      unfold cosine z character
      rw [face_mul,face_mul,star_mul]
      congr 1
      ring
    simp_rw [eq]
    rw [← Complex.re_sum,← mul_sum,orthogonal h,fixedPart,if_neg h]
    simp

theorem exactMean (U M : Finset G) (m : G → ℝ) (p : G → ℂ) :
    (∑ a : Rot M m, energy U (amp m (fun z => p z * phase a z))) =
      (Fintype.card (Rot M m) : ℝ) * center U M m p := by
  simp_rw [expand]
  unfold center
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum,averagePair]
  ring

theorem bounds (U M : Finset G) {m : G → ℝ} (hm : ∀ x, 0 ≤ m x)
    {p : G → ℂ} (hp : UnitField p) (k : ℝ) :
    let safe := ∀ q, UnitField q → EdgeData M m p q → k ≤ energy U (amp m q)
    (center U M m p - ambiguity U M m ≥ k → safe) ∧
    (safe → center U M m p ≥ k) := by
  intro safe
  constructor
  · intro h q hq he
    have lo := (abs_le.mp (width U M hm hq)).1
    rw [← invariant U M hp hq he] at lo
    linarith
  · intro h
    have each (a : Rot M m) : k ≤ energy U (amp m (fun x => p x * phase a x)) := by
      apply h
      · intro x
        simp only [norm_mul,hp x,phase_unit a x,one_mul]
      · exact (free_iff M m hp (phase_unit a)).mpr (phase_free a)
    have e := sum_le_sum (s := univ) fun a _ => each a
    rw [sum_const,card_univ,nsmul_eq_mul,exactMean] at e
    exact le_of_mul_le_mul_left e (by positivity)
end
end PhaseBudget
