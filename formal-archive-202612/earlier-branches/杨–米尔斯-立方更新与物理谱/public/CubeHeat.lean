import Mathlib

/-! A finite projection-gradient heat estimate. The geometric and continuum
statements in the accompanying note are not imported or postulated. -/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace CubeHeat
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (b : I → ℝ) (P : I → E →ₗ[ℝ] E) (c : I → I → Prop) [DecidableRel c]

def grad (f : E) (i : I) := b i • P i f
def back (v : I → E) := ∑ j, b j • P j (v j)
def residual (v : I → E) (i j : I) := b j • P j (v i) - b i • P i (v j)
def extra (v : I → E) (i j : I) :=
  if c i j then b j • P j (residual b P v i j) else 0
def liftOp (v : I → E) (i : I) :=
  grad b P (back b P v) i + ∑ j, extra b P c v i j

theorem intertwine
    (hc : ∀ i j, c i j → ∀ x, P j (P i x) = P i (P j x)) (f : E) :
    liftOp b P c (grad b P f) = grad b P (back b P (grad b P f)) := by
  funext i
  unfold liftOp
  suffices h : ∑ j, extra b P c (grad b P f) i j = 0 by rw [h,add_zero]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : c i j
  · have hz : residual b P (grad b P f) i j = 0 := by
      unfold residual grad
      rw [map_smul,map_smul,hc i j h f,smul_comm,sub_self]
    simp [extra,h,hz]
  · simp [extra,h]

omit [Fintype I] in
theorem cancel (i j : I) (h : c i j)
    (hc : ∀ x, P j (P i x) = P i (P j x)) (v : I → E) :
    b i • P i (b j • P j (v j)) + extra b P c v i j =
    b j • P j (b j • P j (v i)) := by
  unfold extra residual
  rw [if_pos h,map_sub,smul_sub,map_smul (P i),map_smul (P j) (b i),
    hc,smul_comm (b j) (b i),add_sub_cancel]

theorem positive
    (hc : ∀ i j, c i j ↔ c j i)
    (hp : ∀ i (x y : E), ⟪x, P i y⟫ = ⟪P i x, y⟫)
    (v : I → E) :
    0 ≤ ∑ i, ⟪v i, liftOp b P c v i⟫ := by
  have h1 : 0 ≤ ∑ i, ⟪v i, grad b P (back b P v) i⟫ := by
    have he (i : I) : ⟪v i, grad b P (back b P v) i⟫ =
        ⟪b i • P i (v i),back b P v⟫ := by
      rw [grad,real_inner_smul_right,real_inner_smul_left,hp]
    simp_rw [he]
    rw [← sum_inner]
    exact real_inner_self_nonneg
  let a (i j : I) := ⟪v i,extra b P c v i j⟫
  have h2 (i j : I) : 0 ≤ a i j + a j i := by
    by_cases h : c i j
    · have hr : residual b P v j i = - residual b P v i j := by
        simp [residual]
      dsimp only [a,extra]
      rw [if_pos h,if_pos ((hc i j).mp h),hr,map_neg,smul_neg,inner_neg_right,
        real_inner_smul_right,real_inner_smul_right,hp j,hp i,← real_inner_smul_left,
        ← real_inner_smul_left,← sub_eq_add_neg,← inner_sub_left]
      exact real_inner_self_nonneg
    · have hj := mt (hc j i).mp h
      simp [a,extra,h,hj]
  have hd := Finset.sum_nonneg (s := univ) fun i _ =>
    Finset.sum_nonneg (s := univ) fun j _ => h2 i j
  simp only [Finset.sum_add_distrib] at hd
  have hx : ∑ i, ∑ j, a j i = ∑ i, ∑ j, a i j := Finset.sum_comm
  have h3 : 0 ≤ ∑ i, ∑ j, a i j := by linarith
  simp only [liftOp,inner_add_right,inner_sum,Finset.sum_add_distrib]
  exact add_nonneg h1 h3

theorem pair_upper {u v mul bound : ℝ} (hm : 0 ≤ mul)
    (h : mul ≤ bound) :
    2*mul*(u*v) ≤ bound*(u^2+v^2) := by
  nlinarith [mul_le_mul_of_nonneg_left (sq_nonneg (u-v)) hm,
    mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg u) (sq_nonneg v))]

theorem axis (n : ℕ) :
    6 * (∑ k ∈ Finset.range (n+1), k^2) = n*(n+1)*(2*n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add,ih]
    ring

theorem heat_floor {v s k omega : ℝ} (hv : 0 < v)
    (hs : 0 < s) (hl : k^2 = 8*v*omega)
    (he : s*k=1) : 2*omega*s = 1/(4*v*s) := by
  have h0 : 0 < 4*v*s := by positivity
  apply (eq_div_iff h0.ne').2
  calc
    _ = s^2 * (8*v*omega) := by ring
    _ = 1 := by rw [← hl,← mul_pow,he,one_pow]

theorem weight_identity (x y : ℝ) :
    2*(Real.cosh (x-y)-1)*Real.cosh x*Real.cosh y -
      (Real.sinh x-Real.sinh y)^2 = (Real.cosh (x-y)-1)^2 := by
  rw [Real.cosh_sub]
  have e : Real.cosh x ^ 2 * Real.cosh y ^ 2 =
      (Real.sinh x ^ 2+1)*(Real.sinh y ^ 2+1) := by rw [Real.cosh_sq,Real.cosh_sq]
  linear_combination e

theorem weight_estimate (x y : ℝ) :
    (Real.sinh x-Real.sinh y)^2 ≤
      2*(Real.cosh (x-y)-1)*Real.cosh x*Real.cosh y := by
  apply sub_nonneg.mp
  rw [weight_identity]
  positivity

theorem velocity {n : ℝ} (hn : 2 ≤ n) :
    (2+1/n)^4 * (1+1/n)/3 ≤ 625/32 := by
  have hn' : 0 < n := by linarith
  have h : 1/n ≤ (1/2:ℝ) := by gcongr
  calc
    _ ≤ (2+1/2:ℝ)^4 * (1+1/2)/3 := by gcongr
    _ = _ := by norm_num

end CubeHeat
#print axioms CubeHeat.intertwine
#print axioms CubeHeat.cancel
#print axioms CubeHeat.positive
#print axioms CubeHeat.pair_upper
#print axioms CubeHeat.axis
#print axioms CubeHeat.heat_floor
#print axioms CubeHeat.weight_identity
#print axioms CubeHeat.weight_estimate
#print axioms CubeHeat.velocity
