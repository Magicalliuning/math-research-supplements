import GapControl

namespace Tri286.Transport
open Finset Tri286.Offset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

variable {v : ℕ} {r : ℕ → ℕ}

lemma sharp (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (ε B : ℝ) (he : 0≤ε) (hb : 0≤B) (h : ∀ n : ℕ, (tilt r n:ℝ) ≤ ε*n+B) :
    ∃ A : ℝ, 0≤A ∧ ∀ n : ℕ,
      (gap r n:ℝ) ≤ (Real.sqrt 2-1+ε)*n^2+A*n := by
  let A : ℝ := 1+ε+2*B+6*K+32
  have ha : 0≤A := by dsimp [A]; positivity
  refine ⟨A,ha,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · simp [gap,hz,cone]
    obtain ⟨c,d,e,lo,hi,hd,_⟩ := rounding_Y n
    have h₁ := half_step hr K upper ε B h n (2*d) c (by omega)
    have h₂ := ih (2*d) (by omega)
    have h₃ := (sqrt_split c d lo hi).1
    have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hp : 2*(d:ℝ) ≤ n := by exact_mod_cast (show 2*d ≤ n by omega)
    have h₄ := mul_le_mul_of_nonneg_left hp ha
    have h₅ := mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 1+ε+2*B+2*K by positivity)
    have h₆ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2) he
    have en : (c:ℝ)+2*d=n := by exact_mod_cast e.symm
    rw [en] at h₃
    push_cast at h₁ h₂
    dsimp only [A] at *
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hn]

lemma square_round (c d : ℝ) (lo : 0 ≤ c-Real.sqrt 2*d) (hi : c-Real.sqrt 2*d ≤ 4) :
    (Real.sqrt 2-1)*((c+2*d)^2+c^2)+4*d^2-((c+2*d)^2-c^2) ≤ 16 := by
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have ht : s<3/2 := sqrt_bounds_Q.2
  change 0≤c-s*d at lo
  change c-s*d≤4 at hi
  have h : (2*s-2)*(c-s*d)^2 ≤ 16 := by nlinarith [sq_nonneg (c-s*d)]
  change (s-1)*((c+2*d)^2+c^2)+4*d^2-((c+2*d)^2-c^2) ≤ 16
  linear_combination h + (4*c*d-(2*s-2)*d^2)*hs

lemma scale (r : ℕ → ℕ) (w : ℕ → ℤ) (k : ℤ) (n : ℕ) :
    bias r (fun i => k*w i) n = k*bias r w n := by
  have hh (f : ℕ → ℕ) : tally f (fun i => k*w i) n=k*tally f w n := by
    rw [tally,tally,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  simp only [bias,hh,mul_add,mul_sub]

lemma optimize (z : ℤ) (R : ℝ)
    (b : ∀ k : ℤ, ∀ h : ℕ, |k| ≤ h → 2*(k:ℝ)*z ≤ R+4*(h:ℝ)*h+4*h) :
    (z:ℝ)^2 ≤ 16*R+50 := by
  let h := z.natAbs/4
  have e : 2*(h:ℝ)*|(z:ℝ)| ≤ R+4*(h:ℝ)*h+4*h := by
    rcases le_total 0 z with p|p
    · rw [abs_of_nonneg (by exact_mod_cast p)]
      simpa using b h h (by rw [abs_of_nonneg (Int.natCast_nonneg h)])
    rw [abs_of_nonpos (by exact_mod_cast p)]
    have hh := b (-(h:ℤ)) h (by rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg h)])
    push_cast at hh
    linarith
  have lo : 4*(h:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast (show 4*(h:ℤ) ≤ |z| by rw [← Int.natCast_natAbs];dsimp [h];omega)
  have hi : |(z:ℝ)| ≤ 4*(h:ℝ)+3 := by exact_mod_cast (show |z| ≤ 4*(h:ℤ)+3 by rw [← Int.natCast_natAbs];dsimp [h];omega)
  have a : 2*(h:ℝ)^2 ≤ R+2 := by
    nlinarith [sq_nonneg ((h:ℝ)-1),mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) h)]
  have y := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at y
  nlinarith only [y,a,sq_nonneg (4*(h:ℝ)-3)]

end Tri286.Transport
