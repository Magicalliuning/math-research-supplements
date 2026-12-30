import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Relative error for a polynomial upper bound to the mixed resolvent. -/
noncomputable section
namespace Clone2.Envelopes
open Polynomial Set
variable {s : ℝ}

def wave (n : ℕ) (x : ℝ) := (Chebyshev.T ℝ (n:ℤ)).eval (x/2)
def amp (s : ℝ) (k : ℕ) := wave (k+1) s

theorem wave_range (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-2:ℝ) 2) :
    wave n x ∈ Icc (-1:ℝ) 1 :=
  Chebyshev.eval_T_real_mem_Icc _ ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem wave_step (n : ℕ) (x : ℝ) :
    wave (n+2) x = x*wave (n+1) x - wave n x := by
  unfold wave
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Chebyshev.T_add_two,eval_sub,
    eval_mul,eval_X,eval_ofNat]
  ring

theorem grows (hs : 2 < s) (n : ℕ) :
    1 ≤ wave n s ∧ wave n s + (s/2-1) ≤ wave (n+1) s := by
  induction n with
  | zero => simp [wave]
  | succ n ih =>
    have h := ih.1.trans (show wave n s ≤ wave (n+1) s by linarith only [ih.2,hs])
    refine ⟨h,?_⟩
    rw [wave_step]
    linarith only [ih.2,hs, mul_le_mul_of_nonneg_left h (show 0 ≤ s-2 by linarith)]

theorem amp_one (hs : 2 < s) (k : ℕ) : 1 < amp s k := by
  obtain ⟨h,h'⟩ := grows hs k
  unfold amp
  linarith

theorem amp_linear (hs : 2 < s) (k : ℕ) :
    1+((k:ℝ)+1)*(s/2-1) ≤ amp s k := by
  induction k with
  | zero => simp [amp,wave]
  | succ k ih =>
    unfold amp at *
    push_cast
    linarith only [ih,(grows hs (k+1)).2]

def control (s : ℝ) (k : ℕ) (x : ℝ) :=
  (amp s k - wave (k+1) x)/(s-x)

/-- Division is exact. The certificate only uses the first k moments after mass. -/
theorem polynomial (k : ℕ) (s : ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ ∀ x : ℝ, x ≠ s → p.eval x = control s k x := by
  let q := (Chebyshev.T ℝ ((k+1:ℕ):ℤ)).comp (C (1/2:ℝ)*X)
  have hq (x : ℝ) : q.eval x = wave (k+1) x := by
    simp only [q,eval_comp,eval_mul,eval_C,eval_X,wave]
    rw [show (1/2:ℝ)*x = x/2 by ring]
  let f := q-C (amp s k)
  have hd : f.natDegree ≤ k+1 := by
    apply (natDegree_sub_le _ _).trans
    refine max_le ?_ (by simp)
    unfold q
    rw [natDegree_comp,Chebyshev.natDegree_T,Int.natAbs_natCast]
    rw [natDegree_C_mul (by norm_num : (1/2:ℝ) ≠ 0),natDegree_X,Nat.mul_one]
  have hz : f.eval s = 0 := by simp [f,hq,amp]
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr (show f.IsRoot s from hz)
  refine ⟨p,?_,?_⟩
  · by_cases hh : p = 0
    · simp [hh]
    rw [hp,natDegree_mul (X_sub_C_ne_zero s) hh,natDegree_X_sub_C] at hd
    omega
  · intro x hx
    have he := congrArg (eval x) hp
    simp only [f,eval_sub,eval_C,eval_mul,eval_X,hq] at he
    rw [control,eq_div_iff (sub_ne_zero.mpr hx.symm)]
    linarith only [he]

theorem sandwich (hs : 2 < s) (k : ℕ) {x : ℝ} (hx : x ∈ Icc (-2:ℝ) 2) :
    (amp s k-1)*(1/(s-x)) ≤ control s k x ∧
    control s k x ≤ (amp s k+1)*(1/(s-x)) := by
  have h := wave_range (k+1) hx
  have ht : 0 ≤ s-x := sub_nonneg.mpr (hx.2.trans hs.le)
  simp only [control,←mul_div_assoc,mul_one]
  exact ⟨div_le_div_of_nonneg_right (by linarith [h.2]) ht,
    div_le_div_of_nonneg_right (by linarith [h.1]) ht⟩

def factor (s : ℝ) (k : ℕ) := (amp s k+1)/(amp s k-1)

theorem attain (hs : 2 < s) (k : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ ∀ x ∈ Icc (-2:ℝ) 2,
      1 ≤ (s-x)*p.eval x ∧ (s-x)*p.eval x ≤ factor s k := by
  obtain ⟨p,hd,he⟩ := polynomial k s
  have ha := sub_pos.mpr (amp_one hs k)
  refine ⟨C (amp s k-1)⁻¹ * p,(natDegree_C_mul_le _ _).trans hd,?_⟩
  intro x hx
  have ht := hx.2.trans_lt hs
  have h := wave_range (k+1) hx
  rw [eval_mul,eval_C,he x ht.ne,control,factor]
  have hp := sub_pos.mpr ht
  constructor <;> field_simp <;> linarith [h.1,h.2]

/-- No degree-k scalar majorant on the full interval has smaller worst-case
    multiplicative error. No restriction to points of physical support is made here. -/
theorem optimal (hs : 2 < s) {k : ℕ} {p : ℝ[X]} (hd : p.natDegree ≤ k)
    {c : ℝ} (h : ∀ x ∈ Icc (-2:ℝ) 2, 1 ≤ (s-x)*p.eval x ∧ (s-x)*p.eval x ≤ c) :
    factor s k ≤ c := by
  have basic {b : ℝ} (hb : 1 < b) (hcb : c ≤ b) : factor s k ≤ b := by
    let q := C (1/(b-1)) * (C (b+1) - C (2:ℝ)*(C s - C (2:ℝ)*X)*p.comp (C (2:ℝ)*X))
    have hdeg : q.natDegree ≤ k+1 := by
      refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
        (max_le (by simp) (natDegree_mul_le.trans ?_)))
      have h1 : (C s - C (2:ℝ)*X).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp)
          ((natDegree_C_mul_le _ _).trans (by simp)))
      have h2 : (p.comp (C (2:ℝ)*X)).natDegree ≤ k := by
        rw [natDegree_comp]
        exact (Nat.mul_le_mul hd ((natDegree_C_mul_le _ _).trans
          (by simp : (X:ℝ[X]).natDegree ≤ 1))).trans (by simp)
      exact (Nat.add_le_add ((natDegree_C_mul_le _ _).trans h1) h2).trans (by omega)
    have form (y : ℝ) : q.eval y = (b+1-2*((s-2*y)*p.eval (2*y)))/(b-1) := by
      simp only [q,eval_mul,eval_C,eval_sub,eval_X,eval_comp]
      ring
    have bound (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) : |q.eval y| ≤ 1 := by
      have h' := h (2*y) ⟨by linarith [hy.1],by linarith [hy.2]⟩
      rw [form,abs_le,le_div_iff₀ (by linarith : 0 < b-1),div_le_iff₀ (by linarith : 0 < b-1)]
      constructor <;> linarith [h'.1,h'.2]
    have hb' := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (n:=k+1) (k:=0) (P:=q) (show 1 ≤ s/2 by linarith)
      (degree_le_natDegree.trans (by exact_mod_cast hdeg)) bound
    change q.eval (s/2) ≤ amp s k at hb'
    rw [form,show 2*(s/2) = s by ring,sub_self,zero_mul,mul_zero,sub_zero,
      div_le_iff₀ (sub_pos.mpr hb)] at hb'
    rw [factor,div_le_iff₀ (sub_pos.mpr (amp_one hs k))]
    linarith only [hb']
  have hc := h 0 (by norm_num)
  by_contra! hbad
  have hc1 := hc.1.trans hc.2
  have hmid := basic (b:=(factor s k + c)/2) (by linarith) (by linarith)
  linarith

end Clone2.Envelopes
