import Mathlib
namespace E86Incident
open Finset

-- Replace the entry at r by a fresh entry inserted at a larger rank q.
def slide {α : Type*} (r q : ℕ) (z : α) (u : ℕ → α) (i : ℕ) : α :=
  if i < r then u i else if i < q then u (i+1) else if i=q then z else u i

theorem rank_slide {α : Type*} (r k q : ℕ) (z : α) (u v : ℕ → α)
    (hr : r < k) (hq : k < q) (h : ∀ i, i ≠ k → u i=v i) :
    ∀ i, i ≠ k-1 → slide r q z u i = slide r q z v i := by
  intro i hi
  unfold slide
  split_ifs <;> first | rfl | apply h; omega

theorem flip_rank (r k q n : ℕ) (h₁ : q < k) (h₂ : k < r) (h₃ : r < n) :
    n-1-r < n-1-k ∧ n-1-k < n-1-q ∧ n-1-(k+1) = n-1-k-1 := by omega

theorem chain_charge (u v : ℕ → ℝ) (n : ℕ) (a b : ℝ) (hb : 0 ≤ b)
    (l : ∀ i < n, |u (i+1)-u i| ≤ 2*a+2*b)
    (r : ∀ i < n, |v (i+1)-v i| ≤ 2*a+2*b)
    (h : |u n-v n| ≤ 2*a) : |u 0-v 0| ≤ (4*(n:ℝ)+2)*(a+b) := by
  have c : ∀ i ≤ n, |u 0-v 0| ≤ |u i-v i| + 4*(i:ℝ)*(a+b) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hx := ih (Nat.le_of_succ_le hi)
      have hy := abs_sub_le (u i) (u (i+1)) (v i)
      have hz := abs_sub_le (u (i+1)) (v (i+1)) (v i)
      rw [abs_sub_comm (u i) (u (i+1))] at hy
      push_cast
      linarith [l i hi, r i hi]
  linarith [c n le_rfl]

theorem rank_cost (j r n : ℝ) (hj : 0 ≤ j) (hr : 0 ≤ r)
    (h₁ : j ≤ n) (h₂ : r ≤ n) :
    n*|j-r| ≤ n*j + n*r - 2*j*r := by
  rcases le_total r j with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg hr (sub_nonneg.mpr h₁)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg hj (sub_nonneg.mpr h₂)]

theorem odd_total (n : ℕ) :
    (∑ i ∈ range (n+1), (i:ℝ)) = (n:ℝ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem slide_total (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ n) :
    (∑ i ∈ range (n+1), (4*|(i:ℝ)-r|+2)) ≤ 2*((n:ℝ)+1)^2 := by
  by_cases h : n=0
  · subst n
    have h0 : r=0 := by norm_num at hr'; linarith
    simp [h0]
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero h
  have aux : ∑ i ∈ range (n+1), ((n:ℝ)*|(i:ℝ)-r|) ≤
      ∑ i ∈ range (n+1), ((n:ℝ)*(i:ℝ) + n*r - 2*r*i) := by
    apply sum_le_sum
    intro i hi
    have hle : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show (2:ℝ)*r*i=2*i*r by ring]
    exact rank_cost _ _ _ (by positivity) hr hle hr'
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul, odd_total] at aux ⊢
  push_cast at aux ⊢
  apply le_of_mul_le_mul_left _ hn
  linarith

theorem variation_loss (x : ℕ → ℝ) (m : ℕ) (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    x a - x b ≤ ∑ i ∈ range m, |x (i+1)-x i| := by
  have f : ∀ n, ∀ i ≤ n, ∀ j ≤ n, |x i - x j| ≤
      ∑ k ∈ range n, |x (k+1)-x k| := by
    intro n
    induction n with
    | zero =>
      intro i hi j hj
      simp [Nat.eq_zero_of_le_zero hi, Nat.eq_zero_of_le_zero hj]
    | succ n ih =>
      intro i hi j hj
      rw [sum_range_succ]
      by_cases li : i ≤ n
      · by_cases lj : j ≤ n
        · exact le_add_of_le_of_nonneg (ih i li j lj) (abs_nonneg _)
        · have : j=n+1 := by omega
          subst j
          rw [abs_sub_comm (x (n+1)) (x n)]
          exact (abs_sub_le _ (x n) _).trans (add_le_add_left (ih i li n le_rfl) _)
      · have : i=n+1 := by omega
        subst i
        by_cases lj : j ≤ n
        · linarith [ih n le_rfl j lj, abs_sub_le (x (n+1)) (x n) (x j)]
        · have : j=n+1 := by omega
          subst j
          rw [sub_self,abs_zero]
          exact add_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (abs_nonneg _)
  exact (le_abs_self _).trans (f m a ha b hb)

-- Upper positions 0..n. Lower positions 0..n-1.
theorem cut_sum (n : ℕ) (y w : ℕ → ℝ) (hy : ∀ i ≤ n, y i ≤ 1)
    (h : ∀ i j, i ≤ j → j < n → y i + w i ≤ 1 ∨ y (j+1)+w j ≤ 1) :
    (∑ i ∈ range (n+1), y i) + (∑ i ∈ range n, w i) ≤ (n:ℝ)+1 := by
  induction n generalizing y w with
  | zero => simpa using hy 0 le_rfl
  | succ n ih =>
    by_cases h₀ : y 0 + w 0 ≤ 1
    · have h' := ih (fun i => y (i+1)) (fun i => w (i+1))
        (fun i hi => hy (i+1) (by omega))
        (fun i j hij hj => h (i+1) (j+1) (by omega) (by omega))
      rw [sum_range_succ' y, sum_range_succ' w]
      push_cast
      linarith
    · have hs : ∑ j ∈ range (n+1), (y (j+1)+w j) ≤ ∑ _j ∈ range (n+1), (1:ℝ) :=
        sum_le_sum fun j hj => (h 0 j (Nat.zero_le j) (mem_range.mp hj)).resolve_left h₀
      rw [sum_add_distrib] at hs
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at hs
      rw [sum_range_succ' y]
      linarith [hy 0 (Nat.zero_le _)]

theorem window_sum (n : ℕ) (y w x d : ℕ → ℝ) (c : ℝ)
    (hy : ∀ i ≤ n, y i ≤ 1) (hl : x n ≤ 1)
    (h : ∀ i j, i ≤ j → j < n → y i + w i ≤ 1 ∨ y (j+1)+w j ≤ 1)
    (he : ∀ i < n, x i-w i ≤ c*d i) :
    (∑ i ∈ range (n+1), (x i+y i-1)) ≤ 1+c*∑ i ∈ range n, d i := by
  have hx := sum_le_sum (s := range n) (fun i hi => he i (mem_range.mp hi))
  rw [sum_sub_distrib, ← mul_sum] at hx
  rw [sum_sub_distrib, sum_add_distrib, sum_range_succ x]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  linarith [cut_sum n y w hy h]

theorem two_levels (x y a b L : ℝ) (hb : 0 ≤ b) :
    ((2*x-1-4*L^2*a)+(2*y-1-4*L^2*b))/2 ≤ (x+y-1)-2*L^2*a := by
  nlinarith [mul_nonneg (sq_nonneg L) hb]

theorem price_entropy (δ m e : ℝ) (hd : 0 < δ) (he : 0 ≤ e)
    (hl : 1 ≤ m*δ) (hu : m*δ ≤ 3/2) (h : 2*δ ≤ 1/m+8*m^2*e) :
    δ^3/18 ≤ e := by
  have hm : 0 < m := by by_contra! h₀; nlinarith
  have hf : 1/m ≤ δ := (div_le_iff₀ hm).mpr (by linarith)
  have hx : δ ≤ 8*m^2*e := by linarith
  have hy := mul_le_mul_of_nonneg_right hx (sq_nonneg δ)
  have hz : (m*δ)^2 ≤ (3/2:ℝ)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hz he]

theorem projection_alternative (u v : ℝ) (h : 1 < u → v ≤ 1) :
    u ≤ 1 ∨ v ≤ 1 := or_iff_not_imp_left.mpr (fun hu => h (lt_of_not_ge hu))

theorem zero_innovation (δ e : ℝ) (hd : 0 < δ) (he : e < δ^3/36)
    (hf : δ^3/18 ≤ e + 0) : False := by
  linarith [pow_pos hd 3]

theorem endpoint_mse {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (h₁ : ∑ i ∈ s, p i = 1) (a : ℝ)
    (ha : 0 ≤ a) (hx : a ≤ ∑ i ∈ s, p i * |x i|) :
    a^2 ≤ ∑ i ∈ s, p i * (x i)^2 := by
  have he : 0 ≤ ∑ i ∈ s, (p i*(x i)^2 - 2*a*(p i * |x i|) + a^2*p i) := by
    refine sum_nonneg (fun i hi => ?_)
    have ht := mul_nonneg (hp i hi) (sq_nonneg (|x i|-a))
    rw [sub_sq, sq_abs] at ht
    linarith
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h₁] at he
  nlinarith [mul_le_mul_of_nonneg_left hx ha]

end E86Incident

#print axioms E86Incident.rank_slide
#print axioms E86Incident.flip_rank
#print axioms E86Incident.chain_charge
#print axioms E86Incident.rank_cost
#print axioms E86Incident.odd_total
#print axioms E86Incident.slide_total
#print axioms E86Incident.variation_loss
#print axioms E86Incident.cut_sum
#print axioms E86Incident.window_sum
#print axioms E86Incident.two_levels
#print axioms E86Incident.price_entropy
#print axioms E86Incident.projection_alternative
#print axioms E86Incident.zero_innovation
#print axioms E86Incident.endpoint_mse
