import Box
namespace Lens
open Real Set
noncomputable section
def fn (s : Bool) := if s then Real.sin else Real.cos

theorem derPhase (s : Bool) (n : ℕ) :
    iteratedDeriv n (fn s) 0 =
      if n%4 = s.toNat then 1 else if n%4 = s.toNat+2 then -1 else (0:ℝ) := by
  let k := n/4
  have z : n = 2*(2*k) ∨ n = 2*(2*k)+1 ∨ n = 2*(2*k+1) ∨ n = 2*(2*k+1)+1 := by
    unfold k
    omega
  rcases z with z|z|z|z
  · have hz : n%4=0 := by omega
    rw [hz,z]
    cases s <;> simp [fn,Real.iteratedDeriv_even_cos,Real.iteratedDeriv_even_sin,
      pow_mul,Pi.mul_apply]
  · have hz : n%4=1 := by omega
    rw [hz,z]
    cases s <;> simp [fn,pow_mul,Pi.mul_apply]
  · have hz : n%4=2 := by omega
    rw [hz,z]
    cases s <;> simp [fn,Real.iteratedDeriv_even_cos,Real.iteratedDeriv_even_sin,
      pow_succ,pow_mul,Pi.mul_apply]
  · have hz : n%4=3 := by omega
    rw [hz,z]
    cases s <;> simp [fn,pow_succ,pow_mul,Pi.mul_apply]

def polynomial (s : Bool) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range (n+1), (x^k / (k.factorial:ℝ)) * iteratedDeriv k (fn s) 0

theorem remainder (s : Bool) (x : ℝ) (n : ℕ) :
    |fn s x - polynomial s n x| ≤ |x|^(n+1)/((n+1).factorial:ℝ) := by
  by_cases z : 0=x
  · subst x
    rw [polynomial,Finset.sum_range_succ']
    simp [pow_succ]
  have hf : ContDiff ℝ ⊤ (fn s) := by
    cases s
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  obtain ⟨t,_,k⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f:=fn s) (n:=n) z ((hf.of_le le_top).contDiffOn)
  have eq : taylorWithinEval (fn s) n (uIcc 0 x) 0 x = polynomial s n x := by
    rw [taylor_within_apply,polynomial]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc z)
      (hf.of_le le_top).contDiffAt left_mem_uIcc,sub_zero,smul_eq_mul,div_eq_mul_inv]
    ring
  have b : |iteratedDeriv (n+1) (fn s) t| ≤ 1 := by
    cases s
    · exact Real.abs_iteratedDeriv_cos_le_one _ _
    · exact Real.abs_iteratedDeriv_sin_le_one _ _
  rw [← eq,k,sub_zero,abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n+1).factorial)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) b) (by positivity)

theorem trunc (s : Bool) {x : ℝ} (h : |x| ≤ 7) :
    |fn s x - polynomial s 48 x| ≤ 1/(D:ℝ) := by
  apply (remainder s x 48).trans
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h (48+1))
    (by positivity : (0:ℝ) ≤ (48+1:ℕ).factorial)).trans
  norm_num [D,Nat.factorial]
end

def term (a : B) : ℕ → B
  | 0 => num 1
  | n+1 => div (mul (term a n) a) (n+1)
def poly (s : Bool) (a : B) : ℕ → B
  | 0 => if s then num 0 else num 1
  | n+1 =>
    let b := poly s a n
    if (n+1)%4=s.toNat then plus b (term a (n+1))
    else if (n+1)%4=s.toNat+2 then minus b (term a (n+1))
    else b
def trig (s : Bool) (a : B) := plus (poly s a 48) ⟨-1,1⟩

variable {x : ℝ} {a : B}

theorem Has.term (u : Has a x) (n : ℕ) :
    Has (Lens.term a n) (x^n/(n.factorial:ℝ)) := by
  induction n with
  | zero => simpa [Lens.term] using one
  | succ n ih =>
    have p := (ih.mul u).div (Nat.succ_pos n)
    rw [Lens.term,pow_succ,Nat.factorial_succ]
    push_cast at *
    convert p using 1
    rw [div_eq_mul_inv, mul_inv_rev]
    ring

theorem Has.poly (u : Has a x) (s : Bool) (n : ℕ) :
    Has (Lens.poly s a n) (polynomial s n x) := by
  induction n with
  | zero => cases s <;> simp [Lens.poly,polynomial,fn] <;> first | exact one | exact zero
  | succ n ih =>
    unfold polynomial at *
    rw [Finset.sum_range_succ,derPhase]
    rw [Lens.poly]
    split
    · rw [mul_one]
      exact ih.add (u.term (n+1))
    · split
      · rw [mul_neg_one,← sub_eq_add_neg]
        exact ih.sub (u.term (n+1))
      · simpa using ih

theorem Has.trig (u : Has a x) (s : Bool) (h : |x| ≤ 7) :
    Has (Lens.trig s a) (fn s x) := by
  have w := abs_le.mp (trunc s h)
  have p : Has ⟨-1,1⟩ (fn s x - polynomial s 48 x) := by
    simp only [Has,Int.cast_neg,Int.cast_one]
    constructor <;> linarith only [(le_div_iff₀ dp).mp w.2, (div_le_iff₀ dp).mp (show -1/(D:ℝ) ≤ fn s x-polynomial s 48 x by rw [neg_div];exact w.1)]
  have v := (u.poly s 48).add p
  rw [add_comm,sub_add_cancel] at v
  exact v

end Lens
