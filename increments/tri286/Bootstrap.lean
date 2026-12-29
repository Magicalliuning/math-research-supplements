import Cut

/-!
A linear upper bound on the single fixed-cut sum controls the rate.
All variables below are real-valued functions on the natural numbers.
-/
namespace Tri286
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1

lemma split_bound (G : ℕ → ℝ) (A : ℝ) (_ha : 0 ≤ A)
    (h : ∀ n : ℕ, 24 ≤ n → ∃ i j : ℕ, i+j ≤ n ∧ 3*i ≤ 2*n ∧ 3*j ≤ 2*n ∧
      |G n| ≤ |G i| + |G j| + A*n)
    (h0 : G 0 = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |G n| ≤ ε*n^2 + B*n := by
  obtain ⟨K,hK⟩ := exists_nat_gt (3*A / ε)
  let B := ∑ n ∈ range (K+24), |G n|
  have hb : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨B,hb,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < K+24
    · by_cases hz : n=0
      · simp [hz,h0]
      have h₁ : |G n| ≤ B :=
        single_le_sum (f:=fun i => |G i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
      have h₂ : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith [mul_nonneg he.le (sq_nonneg (n:ℝ))]
    obtain ⟨i,j,hij,hi,hj,hg⟩ := h n (by omega)
    have hn' : 3*A ≤ ε*n := by
      have hp := (div_lt_iff₀ he).mp hK
      have hk : (K:ℝ) ≤ n := by exact_mod_cast (by omega : K ≤ n)
      nlinarith
    have hsum : (i:ℝ)+j ≤ n := by exact_mod_cast hij
    have hi' : 3*(i:ℝ) ≤ 2*n := by exact_mod_cast hi
    have hj' : 3*(j:ℝ) ≤ 2*n := by exact_mod_cast hj
    have hs : 3*((i:ℝ)^2+j^2) ≤ 2*(n:ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (α:=ℝ) i),
        mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg (α:=ℝ) j),
        mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg (α:=ℝ) n)]
    linarith [ih i (by omega),ih j (by omega),mul_le_mul_of_nonneg_left hs he.le,
      mul_le_mul_of_nonneg_left hsum hb,
      mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α:=ℝ) n)]

lemma centered_control (G M Y : ℕ → ℝ) (A : ℝ) (ha : 0 ≤ A)
    (h0 : G 0=0) (h : ∀ n : ℕ, G n ≤ M n+Y n+A*n)
    (s : ∀ n : ℕ, ∃ a p : ℕ, n=a+p ∧ p ≤ 2*a ∧ a ≤ p+4 ∧
      M n ≤ G p+A*(n+1) ∧ Y n ≤ G a+A*(n+1) ∧ Y a ≤ G n+A*(n+1))
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |M n+2*Y n| ≤ ε*n^2 + B*(n+1) := by
  have split (n : ℕ) (hn : 24 ≤ n) : ∃ i j : ℕ, i+j ≤ n ∧ 3*i ≤ 2*n ∧ 3*j ≤ 2*n ∧
      |G n| ≤ |G i| + |G j| + 5*A*n := by
    obtain ⟨a,p,h₁,h₂,h₃,m,y,z⟩ := s n
    obtain ⟨b,q,h₄,h₅,h₆,m',_,_⟩ := s a
    have h7 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h8 : (a:ℝ) ≤ n := by exact_mod_cast (by omega : a ≤ n)
    rcases le_total 0 (G n) with hp|hp
    · refine ⟨a,p,by omega,by omega,by omega,?_⟩
      rw [abs_of_nonneg hp]
      linarith [h n,le_abs_self (G a),le_abs_self (G p),mul_le_mul_of_nonneg_left h7 ha]
    refine ⟨a,q,by omega,by omega,by omega,?_⟩
    rw [abs_of_nonpos hp]
    linarith [h a,neg_le_abs (G a),le_abs_self (G q),mul_le_mul_of_nonneg_left h7 ha,
      mul_le_mul_of_nonneg_left h8 ha]
  obtain ⟨B,hb,bd⟩ := split_bound G (5*A) (by positivity) split h0 (ε/3) (by positivity)
  refine ⟨3*B+5*A,by positivity,fun n => ?_⟩
  obtain ⟨a,p,h₁,_,_,m,y,_⟩ := s n
  have mono (i : ℕ) (hi : i ≤ n) : |G i| ≤ ε/3*n^2 + B*n := by
    apply (bd i).trans
    gcongr
  have hp := abs_le.mp (mono p (by omega))
  have hj := abs_le.mp (mono a (by omega))
  have hh := abs_le.mp (bd n)
  rw [abs_le]
  constructor <;> linarith [h n, mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) n)]

lemma sqrt_split (a d : ℝ) (h : 0 ≤ a-Real.sqrt 2*d) (hh : a-Real.sqrt 2*d ≤ 4) :
    Real.sqrt 2/2*(2*d)^2 + a^2 ≤ (Real.sqrt 2-1)*(a+2*d)^2 + 16 ∧
    Real.sqrt 2/2*a^2 + 2*d^2 ≤ (1-Real.sqrt 2/2)*(a+2*d)^2 + 16 := by
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7/5 < s := sqrt_bounds_Q.1
  have h₂ : s < 3/2 := sqrt_bounds_Q.2
  change 0 ≤ a-s*d at h
  change a-s*d ≤ 4 at hh
  have h₃ : (a-s*d)^2 ≤ 16 := by nlinarith
  change s/2*(2*d)^2 + a^2 ≤ (s-1)*(a+2*d)^2 + 16 ∧
    s/2*a^2 + 2*d^2 ≤ (1-s/2)*(a+2*d)^2 + 16
  constructor
  · have hm : (2-s)*(a-s*d)^2 ≤ 16 := by nlinarith [sq_nonneg (a-s*d)]
    linear_combination hm + (-2*a*d-(2-s)*d^2)*hs
  · have hm : (s-1)*(a-s*d)^2 ≤ 16 := by nlinarith [sq_nonneg (a-s*d)]
    linear_combination hm + (2*a*d-(s-1)*d^2)*hs

lemma projection_control (P Q R : ℕ → ℕ) (K : ℕ)
    (h0 : P 0=0)
    (center : ∀ p a, Q (p+a) ≤ P p+a*a)
    (far : ∀ a d, R (a+2*d) ≤ P a+2*d*d)
    (right : ∀ a d, (a+2*d)*(a+2*d)+R a ≤ P (a+2*d)+(a+2)*(a+2)+2*d*d+2)
    (gap : ∀ n, P n ≤ Q n+R n+K*n)
    (ε : ℝ) (he : 0<ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |(Q n:ℝ)+2*R n-(n:ℝ)^2| ≤ ε*n^2 + B*(n+1) := by
  let s := Real.sqrt 2
  let G (n : ℕ) := (P n:ℝ)-s/2*n^2
  let M (n : ℕ) := (Q n:ℝ)-(s-1)*n^2
  let Y (n : ℕ) := (R n:ℝ)-(1-s/2)*n^2
  let A : ℝ := K+30
  have eq (n : ℕ) : (Q n:ℝ)+2*R n-(n:ℝ)^2 = M n+2*Y n := by dsimp [M,Y]; ring
  simp_rw [eq]
  refine centered_control G M Y A (by dsimp [A]; positivity) (by simp [G,h0]) ?_ ?_ ε he
  · intro n
    have h : (P n:ℝ) ≤ Q n+(R n:ℝ)+K*n := by exact_mod_cast gap n
    dsimp [G,M,Y,A]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  intro n
  obtain ⟨a,d,hn,hl,hu,h₁,h₂⟩ := rounding_Y n
  refine ⟨a,2*d,hn,by omega,h₂,?_⟩
  have hq : (Q (2*d+a):ℝ) ≤ P (2*d)+(a:ℝ)*a := by exact_mod_cast center (2*d) a
  have hr : (R (a+2*d):ℝ) ≤ P a+2*(d:ℝ)*d := by exact_mod_cast far a d
  have hy : ((a:ℝ)+2*d)*((a:ℝ)+2*d)+R a ≤
      (P (a+2*d):ℝ)+((a:ℝ)+2)*((a:ℝ)+2)+2*d*d+2 := by exact_mod_cast right a d
  rw [Nat.add_comm (2*d)] at hq
  subst n
  obtain ⟨u,v⟩ := sqrt_split a d hl hu
  have hk : (0:ℝ) ≤ K*((a:ℝ)+2*d+1) := by positivity
  dsimp [G,M,Y,A,s]
  push_cast
  constructor
  · linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) d]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) d]
end Tri286
