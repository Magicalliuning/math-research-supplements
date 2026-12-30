import WalkStep
import BallSteps

/-!
Families of enclosing balls for two and three weak steps. The same
linear map realizes a fixed walk at all other starting vectors. This
allows distinct enclosing balls at different corners of a parameter box.
-/
open V13.FanCover V13.Orbit.Motion Set
noncomputable section
namespace V13.ShortFan

theorem twoBall {t : ℝ} (h : 1 < 4*t) :
    encloses 2 (t/(4*t-1)) (4*t^3/(4*t-1)^2) := by
  have p := sub_pos.mpr h
  intro K g X Y path
  refine iterateBall (t:=t) oneBall (by linarith) (by linarith) ?_ ?_ path
  · rw [← mul_div_assoc,div_eq_iff p.ne']
    ring
  have e : (4*t^3/(4*t-1)^2-(t/(4*t-1))^2) = t^2/(4*t-1) := by
    rw [div_pow,← sub_div,div_eq_div_iff (pow_ne_zero _ p.ne') p.ne']
    ring
  rw [e,← mul_div_assoc,div_eq_iff p.ne']
  ring

theorem threeBall {t : ℝ} (h : 2 < 4*t) :
    encloses 3 (t/(8*t-4)) ((t*(4*t-1)/(8*t-4))^2) := by
  have p : 0 < 4*t-1 := by linarith
  have v : 0 < 8*t-4 := by linarith
  have q : 0 < t := by linarith
  have prev : 1 < 4*t := by linarith
  intro K g X Y path
  refine iterateBall (t:=4*t^3/(4*t-1)) (twoBall prev) (by positivity) ?_ ?_ ?_ path
  · have big : 1 < 4*t-1 := by linarith
    exact div_lt_div_of_pos_left (by positivity) p (by nlinarith)
  · rw [← mul_div_assoc,div_eq_iff v.ne']
    field_simp
    ring
  rw [div_pow,div_pow,← sub_div,← mul_div_assoc,div_eq_iff (pow_ne_zero _ v.ne')]
  field_simp
  ring

def Cap (k : ℕ) (u v w : ℝ) :=
  0 < w ∧ ∀ {K : Set E} {A B : E}, Walk K 0 k A B →
    ‖w • B - u • A‖ ≤ v*‖A‖

theorem scaleBall {k : ℕ} {b s u v w : ℝ} (ball : encloses k b s)
    (pw : 0 < w) (nv : 0 ≤ v) (e : w*b=u) (f : w^2*s=v^2) : Cap k u v w := by
  refine ⟨pw,fun {_} {A B} path => ?_⟩
  have h := ball path
  simp only [sub_zero] at h
  rw [← e,mul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos pw]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,← f,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem capTwo {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (lt : q^2 < 4*p^2) :
    Cap 2 (p^2*q) (2*p^3) ((4*p^2-q^2)*q) := by
  have h : 1 < 4*(p^2/q^2) := by rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul];exact lt
  have hv := sub_pos.mpr lt
  refine scaleBall (twoBall h) (mul_pos (sub_pos.mpr lt) hq) (by positivity) ?_ ?_
  · field_simp
  field_simp
  ring

theorem capThree {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (lt : 2*q^2 < 4*p^2) :
    Cap 3 (p^2*q^2) (p^2*(4*p^2-q^2)) ((8*p^2-4*q^2)*q^2) := by
  have h : 2 < 4*(p^2/q^2) := by rw [← mul_div_assoc,lt_div_iff₀ (by positivity)];exact lt
  have hv : 0 < 8*(p^2/q^2)-4 := by linarith only [h]
  have hw : 0 < 8*p^2-4*q^2 := by linarith only [lt]
  have hi : 0 < 4*p^2-q^2 := by linarith only [lt,sq_nonneg q]
  refine scaleBall (threeBall h) (by positivity) (by positivity) ?_ ?_
  · field_simp
  field_simp

def stroke (u : E) : E →ₗ[ℝ] E where
  toFun := send u
  map_add' := by intros;rw [send,inner_add_right,add_smul];rfl
  map_smul' := by intros;rw [send,real_inner_smul_right,mul_smul];rfl

theorem transport {K : Set E} {A B : E} {k : ℕ} (w : Walk K 0 k A B) :
    ∃ f : E →ₗ[ℝ] E, f A = B ∧ ∀ x, Walk univ 0 k x (f x) := by
  induction w with
  | nil => exact ⟨LinearMap.id,rfl,fun _ => .nil (mem_univ _)⟩
  | @cons k X Y Z _ edge _ ih =>
    simp only [sub_zero] at edge
    obtain ⟨u,hu,eq⟩ := stepBall.mp edge
    obtain ⟨f,hf,go⟩ := ih
    refine ⟨f.comp (stroke u),?_,fun x => .cons (mem_univ _) ?_ (go _)⟩
    · change f (send u X) = Z
      rw [eq,hf]
    simp only [sub_zero]
    exact sends u _ hu

end V13.ShortFan
#print axioms V13.ShortFan.capTwo
#print axioms V13.ShortFan.capThree
#print axioms V13.ShortFan.transport
