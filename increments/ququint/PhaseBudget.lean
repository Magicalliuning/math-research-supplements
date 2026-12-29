import Mathlib

/-!
# Exact phase dispersion for rectangular autocorrelations on a finite grid
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).

The comparison of inputs with the same recorded data was motivated by
SevenProbe and the protocol definitions of Synthetic Arithmetic Cohomology I.
No entropy inequality from that source is used.
-/
namespace PhaseBudget
open Finset
noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G]

def UnitField (p : G → ℂ) := ∀ x, ‖p x‖ = 1
def amp (m : G → ℝ) (p : G → ℂ) (x : G) : ℂ := (m x : ℂ) * p x
def face (z : G → ℂ) (u w x : G) :=
  star (z (x+w+u)) * z (x+w) * (z (x+u) * star (z x))
def mass (m : G → ℝ) (u w x : G) :=
  m (x+w+u) * m (x+w) * (m (x+u) * m x)

def energy (U : Finset G) (z : G → ℂ) : ℝ :=
  ∑ u ∈ U, ∑ w ∈ U, ‖∑ x, face z u w x‖^2

def loss (U : Finset G) (m : G → ℝ) (p : G → ℂ) : ℝ :=
  ∑ u ∈ U, ∑ w ∈ U, ∑ x, ∑ y,
    mass m u w x * mass m u w y * ‖face p u w x - face p u w y‖^2

omit [Fintype G] in
lemma face_norm {p : G → ℂ} (hp : UnitField p) (u w x : G) : ‖face p u w x‖ = 1 := by
  simp [face,hp _]

omit [Fintype G] in
lemma face_amp (m : G → ℝ) (p : G → ℂ) (u w x : G) :
    face (amp m p) u w x = (mass m u w x : ℂ) * face p u w x := by
  unfold face amp mass
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

lemma pair (a b : ℝ) (z w : ℂ) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    a*b*‖z-w‖^2 = 2*(a*b-((a*z)*star (b*w)).re) := by
  have h (v : ℂ) (hv : ‖v‖=1) : v.re*v.re+v.im*v.im=1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hv,one_pow]
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  linear_combination a*b*h z hz + a*b*h w hw

omit [AddCommGroup G] in
lemma square (z : G → ℂ) :
    ‖∑ i, z i‖^2 = ∑ i, ∑ j, (z i * star (z j)).re := by
  rw [show ‖∑ i, z i‖^2 = ((∑ i, z i) * star (∑ i, z i)).re by
    rw [Complex.star_def, Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]]
  rw [star_sum,sum_mul,Complex.re_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum,Complex.re_sum]

omit [Fintype G] in
lemma flatFace (m : G → ℝ) (u w x : G) :
    face (amp m 1) u w x = (mass m u w x : ℂ) := by
  rw [face_amp]
  simp [face]

theorem formula (U : Finset G) (m : G → ℝ) {p : G → ℂ} (hp : UnitField p) :
    loss U m p = 2*(energy U (amp m 1)-energy U (amp m p)) := by
  unfold loss energy
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [square,square,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [flatFace,flatFace,face_amp,face_amp,pair _ _ _ _ (face_norm hp _ _ _) (face_norm hp _ _ _)]
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

def Parallel (U : Finset G) (m : G → ℝ) (p : G → ℂ) : Prop :=
  ∀ u ∈ U, ∀ w ∈ U, ∀ x y, mass m u w x ≠ 0 → mass m u w y ≠ 0 →
    face p u w x = face p u w y

omit [Fintype G] in
lemma mass_nonneg {m : G → ℝ} (hm : ∀ x, 0 ≤ m x) (u w x) : 0 ≤ mass m u w x :=
  mul_nonneg (mul_nonneg (hm _) (hm _)) (mul_nonneg (hm _) (hm _))

theorem zero_iff (U : Finset G) {m : G → ℝ} (hm : ∀ x, 0 ≤ m x) (p : G → ℂ) :
    loss U m p = 0 ↔ Parallel U m p := by
  let F := fun u w x y => mass m u w x * mass m u w y * ‖face p u w x - face p u w y‖^2
  have h (u w x y) : 0 ≤ F u w x y :=
    mul_nonneg (mul_nonneg (mass_nonneg hm _ _ _) (mass_nonneg hm _ _ _)) (sq_nonneg _)
  change (∑ u ∈ U, ∑ w ∈ U, ∑ x, ∑ y, F u w x y) = 0 ↔ _
  constructor
  · intro e u hu w hw x y hx hy
    have e1 := (sum_eq_zero_iff_of_nonneg (fun u _ => sum_nonneg fun w _ =>
      sum_nonneg fun x _ => sum_nonneg fun y _ => h u w x y)).mp e u hu
    have e2 := (sum_eq_zero_iff_of_nonneg (fun w _ =>
      sum_nonneg fun x _ => sum_nonneg fun y _ => h u w x y)).mp e1 w hw
    have e3 := (sum_eq_zero_iff_of_nonneg (fun x _ =>
      sum_nonneg fun y _ => h u w x y)).mp e2 x (mem_univ _)
    have e4 := (sum_eq_zero_iff_of_nonneg (fun y _ => h u w x y)).mp e3 y (mem_univ _)
    have e5 := (mul_eq_zero.mp e4).resolve_left (mul_ne_zero hx hy)
    simpa [sub_eq_zero] using e5
  · intro e
    refine sum_eq_zero fun u hu => sum_eq_zero fun w hw => sum_eq_zero fun x _ =>
      sum_eq_zero fun y _ => ?_
    by_cases hx : mass m u w x = 0
    · simp [F,hx]
    by_cases hy : mass m u w y = 0
    · simp [F,hy]
    simp [F,e u hu w hw x y hx hy]

end
end PhaseBudget
