import Sharp

/-! A sublinear error for each parity under one omission.
For two omitted columns the error is at most of square-root order. -/
namespace Tri286.Transport
open Finset Tri286.Offset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

variable {v : ℕ} {r : ℕ → ℕ}

lemma jump (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (w : ℕ → ℤ) (bw : ∀ i, |w i| ≤ 1) (phase : ∀ i j : ℕ, i%2=j%2 → w i=w j)
    (ε A : ℝ) (he : 0≤ε) (ha : 0≤A)
    (bound : ∀ n : ℕ, (gap r n:ℝ) ≤ (Real.sqrt 2-1+ε)*n^2+A*n)
    (n : ℕ) (hn : 8 ≤ n) :
    ∃ c : ℕ, 4*c ≤ 3*n ∧ ((bias r w n:ℝ)-bias r w c)^2 ≤
      32*ε*n^2+(32*A+400)*n := by
  obtain ⟨c,d,e,lo,hi,hd,hc⟩ := rounding_Y n
  have h₁ := square_round c d lo hi
  have en : (c:ℝ)+2*d=n := by exact_mod_cast e.symm
  rw [en] at h₁
  have h₂ : (c:ℝ) ≤ n := by exact_mod_cast (show c ≤ n by omega)
  have h₃ : (d:ℝ) ≤ n := by exact_mod_cast (show d ≤ n by omega)
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2) he
  let R := 16+2*ε*n^2+(2*A+4)*n
  have h₅ : (((bias r w n-bias r w c:ℤ):ℝ))^2 ≤ 16*R+50 := by
    apply optimize
    intro k h hk
    have sb (i : ℕ) : |k*w i| ≤ (h:ℤ) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (bw i)).trans hk
    have b := exchange hr n c d h e (fun i => k*w i) sb
      (fun i j u => by rw [phase i j u])
    rw [scale,scale] at b
    have u : (n:ℝ)*n+n-((c:ℝ)*c+c)+2*(k*bias r w n-k*bias r w c:ℝ) ≤
        (gap r n:ℝ)+gap r c+4*((d:ℝ)*d+d+(h:ℝ)*h+h) := by exact_mod_cast b
    push_cast
    dsimp only [R]
    linarith only [bound n,bound c,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left h₂ ha,u]
  refine ⟨c,by omega,?_⟩
  push_cast at h₅
  dsimp only [R] at h₅
  have n₀ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith only [h₅,n₀]

lemma contract (z : ℕ → ℝ) (hz : z 0=0) (ε K : ℝ) (he : 0≤ε) (hk : 0≤K)
    (h : ∀ n : ℕ, 8 ≤ n → ∃ c : ℕ, 4*c ≤ 3*n ∧
      (z n-z c)^2 ≤ 32*ε*n^2+K*n) :
    ∃ B : ℝ, 0≤B ∧ ∀ n : ℕ, (z n)^2 ≤ 2048*ε*n^2+B*n := by
  let B := 64*K+∑ i ∈ range 8, (z i)^2
  have hb : 64*K ≤ B := le_add_of_nonneg_right (sum_nonneg (fun i _ => sq_nonneg (z i)))
  have hb' : 0≤B := by linarith
  refine ⟨B,hb',fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<8
    · by_cases heq : n=0
      · simp [heq,hz]
      have small : (z n)^2 ≤ B :=
        (single_le_sum (f:=fun i => (z i)^2) (fun i _ => sq_nonneg _) (mem_range.mpr hn)).trans
          (le_add_of_nonneg_left (by positivity))
      have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact small.trans ((le_mul_of_one_le_right hb' h₁).trans (le_add_of_nonneg_left (by positivity)))
    obtain ⟨c,hc,b⟩ := h n (by omega)
    have p : 4*(c:ℝ) ≤ 3*n := by exact_mod_cast hc
    have q := pow_le_pow_left₀ (by positivity) p 2
    have u := Nat.cast_nonneg (α:=ℝ) n
    linarith only [ih c (by omega),b,sq_nonneg (8*z n-9*z c),
      mul_le_mul_of_nonneg_left q he,mul_le_mul_of_nonneg_left p hb',
      mul_le_mul_of_nonneg_right hb u,mul_nonneg he (sq_nonneg (n:ℝ)),mul_nonneg hk u]

theorem bias_control (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (w : ℕ → ℤ) (bw : ∀ i, |w i| ≤ 1) (phase : ∀ i j : ℕ, i%2=j%2 → w i=w j)
    (K : ℕ) (upper : ∀ n : ℕ, flux r 0 0 n ≤ (K:ℤ)*n)
    (ε B : ℝ) (he : 0≤ε) (hb : 0≤B) (h : ∀ n : ℕ, (tilt r n:ℝ) ≤ ε*n+B) :
    ∃ A : ℝ, 0≤A ∧ ∀ n : ℕ, (bias r w n:ℝ)^2 ≤ 2048*ε*n^2+A*n := by
  obtain ⟨A,ha,b⟩ := sharp hr K upper ε B he hb h
  exact contract (fun n => (bias r w n:ℝ)) (by simp [bias,tally]) ε (32*A+400)
    he (by positivity) (jump hr w bw phase ε A he ha b)

end Tri286.Transport
