import Jet
namespace Lens
open Real Remainder

noncomputable def A (j : ℕ) (x : ℝ) := cos (x/j)^j
noncomputable def amp (j : ℕ) : Plane := fun x _ => A j x

def radiusJ (j : ℕ) (t : B) : J :=
  if j=0 then flat (num 1) else
    let u := div t j
    let c := trig false u
    let s := trig true u
    let e := power c j
    let g := mul (neg s) (power c (j-1))
    let f := div (neg e) j
    let w := div (mul (mul (mul (num (j-1:ℕ)) s) s) (power c (j-2))) j
    ⟨e,g,num 0,if 2 ≤ j then plus f w else f,num 0⟩

theorem amplitudeS (j : ℕ) : S 4 (amp j) 1 1 0 := by
  by_cases p : j=0
  · have h := waveS (k:=4) (P:=1) (T:=0) (d:=0) (r:=0) (s:=0)
      (A:=1) (m:=1) (n:=0) (by simp) (by simp) (by norm_num) (by norm_num)
    rwa [show amp j = wave 1 0 0 0 0 by ext; simp [amp,A,p,wave]]
  have p' : (0:ℝ) < j := by positivity
  have h := (waveS (k:=4) (P:=1) (T:=0) (d:=0) (r:=1/j) (s:=0)
    (A:=1) (m:=1/j) (n:=0) (by simp) (by simp)
    (le_of_eq (abs_of_nonneg (by positivity))) (by simp)).powOne j
  rw [show (j:ℝ)*(1/j)=1 by field_simp,mul_zero] at h
  rw [show amp j = fun x y => (wave 1 0 0 (1/j) 0 x y)^j by
    ext; simp [amp,A,wave,div_eq_mul_inv,mul_comm]]
  exact h

theorem aX {j : ℕ} (p : 0 < j) :
    dx (amp j) = fun x _ => -sin (x/j)*cos (x/j)^(j-1) := by
  apply xe
  intro x y
  have z : (0:ℝ) < j := by positivity
  unfold amp A
  convert (((hasDerivAt_id' x).div_const (j:ℝ)).cos.pow j) using 1
  <;> first | rfl | field_simp

theorem aXX {j : ℕ} (p : 0 < j) :
    dx (dx (amp j)) = fun x _ => -A j x / j +
      (((j-1:ℕ):ℝ)*sin (x/j)*sin (x/j)*cos (x/j)^(j-2)) / j := by
  rw [aX p]
  apply xe
  intro x y
  have z : (0:ℝ) < j := by positivity
  have h := (hasDerivAt_id' x).div_const (j:ℝ)
  unfold A
  convert (h.sin.neg.mul (h.cos.pow (j-1))) using 1
  <;> first | rfl | skip
  rw [show j-1-1=j-2 by omega]
  simp only [Pi.pow_apply,Pi.neg_apply]
  rw [show cos (x/(j:ℝ))^j=cos (x/j)^(j-1)*cos (x/j) by
      simpa [Nat.sub_add_cancel p] using pow_succ (cos (x/(j:ℝ))) (j-1)]
  ring

theorem aY (j : ℕ) : dy (amp j) = fun _ _ => 0 := by
  apply ye
  intro x y
  exact hasDerivAt_const y (A j x)

theorem aYY (j : ℕ) : dy (dy (amp j)) = fun _ _ => 0 := by
  rw [aY]
  apply ye
  intro x y
  exact hasDerivAt_const y 0

theorem radiusV {x y : ℝ} {t : B} (j : ℕ) (h : Has t x) (hx : |x| ≤ 7) :
    Valid (amp j) (radiusJ j t) x y 1 1 0 := by
  by_cases p : j=0
  · have e : amp j = fun _ _ => 1 := by ext; simp [amp,A,p]
    have v := validFlat (x:=x) (y:=y) (L:=1) one (by simp)
    refine ⟨amplitudeS j,?_,?_,?_,?_,?_⟩ <;> rw [e,radiusJ,if_pos p]
    exact v.v
    exact v.X
    exact v.Y
    exact v.XX
    exact v.YY
  have pj : 0 < j := by omega
  have w : |x/(j:ℝ)| ≤ 7 := by
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ j),div_le_iff₀ (by positivity : (0:ℝ)<j)]
    have z : (1:ℝ) ≤ j := by exact_mod_cast pj
    linarith
  have c : Has (trig false (div t j)) (cos (x/j)) := (h.div pj).trig false w
  have s : Has (trig true (div t j)) (sin (x/j)) := (h.div pj).trig true w
  rw [radiusJ,if_neg p]
  refine ⟨amplitudeS j,c.pow j,?_,?_,?_,?_⟩
  · rw [aX pj]
    exact s.neg.mul (c.pow (j-1))
  · rw [aY]; exact zero
  · rw [aXX pj]
    by_cases q : 2 ≤ j
    · simp only [if_pos q]
      exact ((c.pow j).neg.div pj).add
        (((((nat (j-1)).mul s).mul s).mul (c.pow (j-2))).div pj)
    · have r : j-1=0 := by omega
      simp only [if_neg q,r,Nat.cast_zero,zero_mul,zero_div,add_zero]
      exact (c.pow j).neg.div pj
  · rw [aYY];exact zero

end Lens
