import Mathlib

/-! Positive monotone convolution square roots for discrete concave target counts. -/

namespace Erdos66ConcaveRoot

open Finset PowerSeries

def row (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), a i * a (n-i)

/-- Successive losses of the desired decreasing square root. -/
private noncomputable def loss (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  (p n + ∑ i : Fin n, loss p i.val * loss p (n-1-i.val)) / 2
termination_by n
decreasing_by all_goals have := i.isLt; omega

private theorem loss_step (p : ℕ → ℝ) (n : ℕ) :
    2 * loss p n = p n + ∑ i ∈ range n, loss p i * loss p (n-1-i) := by
  conv_lhs => rw [loss]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ loss p i * loss p (n-1-i))]
  ring

private theorem loss_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (n : ℕ) : 0 ≤ loss p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [loss]
    apply div_nonneg _ (by norm_num)
    apply add_nonneg (hp n)
    exact sum_nonneg (fun i _ ↦ mul_nonneg (ih _ i.isLt) (ih _ (by have := i.isLt; omega)))

private theorem square_triangle (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (n : ℕ) :
    (∑ j ∈ range n, row d j) ≤ (∑ i ∈ range n, d i)^2 := by
  simp only [row]
  rw [sum_range_diag_flip n (fun i j ↦ d i * d j)]
  calc
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, d i * d j := by
      apply sum_le_sum
      intro i _
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n i))
        (fun j _ _ ↦ mul_nonneg (hd i) (hd j))
    _ = _ := by rw [sq, sum_mul]; simp only [mul_sum]

private theorem loss_budget {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (budget : ∀ n, (∑ i ∈ range n, p i) ≤ 1) (n : ℕ) : (∑ i ∈ range n, loss p i) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let d := loss p
    have total : 2 * (∑ i ∈ range (n+1), d i) =
        (∑ i ∈ range (n+1), p i) + ∑ j ∈ range n, row d j := by
      rw [mul_sum]
      simp_rw [show ∀ i, 2*d i = p i + ∑ k ∈ range i, d k*d (i-1-k) from loss_step p,
        sum_add_distrib]
      congr 1
      rw [sum_range_succ']
      simp [row]
    have ht := square_triangle d (loss_nonneg hp) n
    have hn : 0 ≤ ∑ i ∈ range n, d i := sum_nonneg (fun i _ ↦ loss_nonneg hp i)
    have hsq := pow_le_pow_left₀ hn ih 2
    change (∑ i ∈ range (n+1), d i) ≤ 1
    linarith [budget (n+1)]

private theorem coeff_square (a : ℕ → ℝ) (n : ℕ) :
    coeff n ((PowerSeries.mk a : PowerSeries ℝ)^2) = row a n := by
  simp only [sq, coeff_mul, coeff_mk, row]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a i * a j) n

/-- An increasing target with nonincreasing nonnegative increments starting at one
has a nonnegative, nonincreasing convolution square root starting at one. -/
theorem concave_root (s : ℕ → ℝ) (s0 : s 0 = 1) (hs : Antitone s) (hn : ∀ i, 0 ≤ s i) :
    ∃ a : ℕ → ℝ, a 0 = 1 ∧ Antitone a ∧ (∀ i, 0 ≤ a i) ∧
      ∀ n, row a n = ∑ i ∈ range (n+1), s i := by
  let p := fun i ↦ s i - s (i+1)
  let d := loss p
  let a := fun n ↦ 1 - ∑ i ∈ range n, d i
  let b := fun n ↦ ∑ i ∈ range (n+1), s i
  have hp (n : ℕ) : 0 ≤ p n := sub_nonneg.mpr (hs (Nat.le_succ n))
  have budget (n : ℕ) : (∑ i ∈ range n, p i) ≤ 1 := by
    calc _ = s 0 - s n := by induction n with
                              | zero => simp
                              | succ n ih => rw [sum_range_succ, ih]; dsimp [p]; ring
         _ ≤ 1 := by rw [s0]; linarith [hn n]
  have ad : (1-X : PowerSeries ℝ)*(PowerSeries.mk a : PowerSeries ℝ) = 1 - PowerSeries.mk d * X := by
    rw [sub_mul, one_mul, mul_comm X]
    ext n
    cases n with
    | zero => simp [a]
    | succ n => simp [coeff_succ_mul_X, a, sum_range_succ]
  have dd : (PowerSeries.mk d : PowerSeries ℝ) + PowerSeries.mk d = PowerSeries.mk p + (PowerSeries.mk d)^2*X := by
    ext n
    cases n with
    | zero => simpa [d, two_mul] using loss_step p 0
    | succ n => simpa [coeff_succ_mul_X, coeff_square, row, d, two_mul] using loss_step p (n+1)
  have bs : (1-X : PowerSeries ℝ)*(PowerSeries.mk b : PowerSeries ℝ) = PowerSeries.mk s := by
    rw [sub_mul, one_mul, mul_comm X]
    ext n
    cases n with
    | zero => simp [b]
    | succ n => simp [coeff_succ_mul_X, b, sum_range_succ]
  have sp : (1-X : PowerSeries ℝ)*(PowerSeries.mk s : PowerSeries ℝ) = 1-PowerSeries.mk p*X := by
    rw [sub_mul, one_mul, mul_comm X]
    ext n
    cases n with
    | zero => simp [s0]
    | succ n => simp [coeff_succ_mul_X, p]
  have unit0 : (1-X : PowerSeries ℝ) ≠ 0 := by
    intro he
    have := congrArg (coeff 0) he
    simp at this
  have eq : (PowerSeries.mk a : PowerSeries ℝ)^2 = PowerSeries.mk b := by
    apply mul_left_cancel₀ (pow_ne_zero 2 unit0)
    calc
      (1-X : PowerSeries ℝ)^2 * PowerSeries.mk a ^ 2 = (1 - PowerSeries.mk d * X)^2 := by rw [← mul_pow, ad]
      _ = 1-PowerSeries.mk p*X := by linear_combination -(X : PowerSeries ℝ)*dd
      _ = (1-X : PowerSeries ℝ)^2 * PowerSeries.mk b := by rw [sq, mul_assoc, bs, sp]
  refine ⟨a, by simp [a], antitone_nat_of_succ_le (fun n ↦ ?_),
    fun n ↦ sub_nonneg.mpr (loss_budget hp budget n), ?_⟩
  · simp only [a, sum_range_succ]
    linarith [loss_nonneg hp n]
  · intro n
    simpa [coeff_square, b] using congrArg (coeff n) eq

/-- The logarithmic target has an exact monotone fractional solution at every index. -/
theorem log_root : ∃ a : ℕ → ℝ, a 0 = 1 ∧ Antitone a ∧ (∀ i, 0 ≤ a i) ∧
    ∀ n, row a n = Real.log ((n : ℝ)+2) / Real.log 2 := by
  let s (n : ℕ) := Real.log (1 + 1 / ((n : ℝ)+1)) / Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have mono : Antitone s := by
    intro i j hij
    apply div_le_div_of_nonneg_right _ hl.le
    apply Real.log_le_log (by positivity)
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)) _
  have sn (i : ℕ) : 0 ≤ s i := by
    apply div_nonneg _ hl.le
    apply Real.log_nonneg
    have : 0 ≤ 1 / ((i : ℝ)+1) := by positivity
    linarith
  have sz : s 0 = 1 := by norm_num [s, hl.ne']
  obtain ⟨a, ha, hm, hn, rows⟩ := concave_root s sz mono sn
  refine ⟨a,ha,hm,hn,fun n ↦ (rows n).trans ?_⟩
  induction n with
  | zero => simp [sz, hl.ne']
  | succ n ih =>
    rw [sum_range_succ, ih]
    have hn1 : (n : ℝ)+1+1 ≠ 0 := by positivity
    have hn2 : (n : ℝ)+1+2 ≠ 0 := by positivity
    simp only [s, Nat.cast_succ]
    rw [show 1+1/((n : ℝ)+1+1) = ((n : ℝ)+1+2)/((n : ℝ)+1+1) by field_simp; ring,
      Real.log_div hn2 hn1, show (n : ℝ)+1+1 = (n : ℝ)+2 by ring]
    ring

/-- For a decreasing weight vector, every row product contains a small factor. -/
theorem square_row_le {a : ℕ → ℝ} (hm : Antitone a) (hn : ∀ i, 0 ≤ a i) (n : ℕ) :
    row (fun i ↦ (a i)^2) n ≤ a 0 * a (n/2) * row a n := by
  simp only [row, mul_sum]
  apply sum_le_sum
  intro i hi
  have h1 := hm (Nat.zero_le i)
  have h2 := hm (Nat.zero_le (n-i))
  have bound : a i * a (n-i) ≤ a 0 * a (n/2) := by
    by_cases h : n/2 ≤ n-i
    · exact mul_le_mul h1 (hm h) (hn _) (hn _)
    · rw [mul_comm (a i)]
      exact mul_le_mul h2 (hm (by omega)) (hn _) (hn _)
  calc (a i)^2 * (a (n-i))^2 = (a i*a (n-i))*(a i*a (n-i)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right bound (mul_nonneg (hn _) (hn _))

/-- Agreement through a given row forces agreement through the same input index. -/
theorem root_prefix_unique {a b : ℕ → ℝ} {N : ℕ} (ha : a 0 = 1) (hb : b 0 = 1)
    (same : ∀ n ≤ N, row a n = row b n) : ∀ n ≤ N, a n = b n := by
  have split (u : ℕ → ℝ) (n : ℕ) : row u (n+1) = 2*u 0*u (n+1) +
      ∑ i ∈ range n, u (i+1)*u (n-i) := by
    rw [row, sum_range_succ, sum_range_succ']
    simp only [Nat.sub_self, Nat.add_sub_add_right, Nat.sub_zero]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hN
    cases n with
    | zero => exact ha.trans hb.symm
    | succ n =>
      have hrow := same (n+1) hN
      rw [split,split,ha,hb] at hrow
      have middle : (∑ i ∈ range n, a (i+1)*a (n-i)) =
          ∑ i ∈ range n, b (i+1)*b (n-i) := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [ih (i+1) (by omega) (by omega),ih (n-i) (by omega) (by omega)]
      linarith

/-- A reflected point is seen by one of two nearest lifts of one of two fixed offsets.
The first-period digit stays inside the very same thick tile. -/
theorem four_targets (q w H α β j u v y : ℤ) (hq : 0 < q) (hH : q ≤ H)
    (hj : 0 ≤ j ∧ j ≤ w) (hv : 0 ≤ v ∧ v < w) (hy : H ≤ y ∧ y < 2*H)
    (he : y = β+j*(q+1)-w*u-v) :
    ∃ t : ℤ, (t = 0 ∨ t = w) ∧
      let k := (2*H-1-α-β-t)/q
      ∃ l : ℤ, (l = k ∨ l = k+1) ∧
        let x := α+β+t+q*l-y
        0 ≤ x ∧ x < H ∧ 0 ≤ v+t-j ∧ v+t-j < w ∧
          x = α+q*(l-j)+w*u+(v+t-j) := by
  let t := if j ≤ v then 0 else w
  have ht : (t = 0 ∨ t = w) ∧ 0 ≤ v+t-j ∧ v+t-j < w := by
    clear he
    obtain ⟨hj0, hjw⟩ := hj
    obtain ⟨hv0, hvw⟩ := hv
    by_cases h : j ≤ v
    · simp only [t, if_pos h]
      exact ⟨Or.inl trivial, by omega, by omega⟩
    · simp only [t, if_neg h]
      exact ⟨Or.inr trivial, by omega, by omega⟩
  refine ⟨t,ht.1,?_⟩
  let z := 2*H-1-α-β-t
  let k := z/q
  let n := α+β+t+q*k
  have loc : n ≤ 2*H-1 ∧ 2*H-1 < n+q := by
    have e := Int.emod_add_mul_ediv z q
    have h0 := Int.emod_nonneg z hq.ne'
    have h1 := Int.emod_lt_of_pos z hq
    dsimp [n,k,z] at *
    omega
  have pos : ∃ l : ℤ, (l = k ∨ l = k+1) ∧
      0 ≤ α+β+t+q*l-y ∧ α+β+t+q*l-y < H := by
    by_cases h : y ≤ n
    · refine ⟨k, Or.inl rfl, ?_⟩
      change 0 ≤ n-y ∧ n-y < H
      omega
    · refine ⟨k+1, Or.inr rfl, ?_⟩
      rw [mul_add, mul_one]
      dsimp [n] at h loc
      omega
  obtain ⟨l,hl,hx,hy'⟩ := pos
  exact ⟨l,hl,hx,hy',ht.2.1,ht.2.2,by rw [he]; ring⟩

end Erdos66ConcaveRoot

#print axioms Erdos66ConcaveRoot.concave_root

#print axioms Erdos66ConcaveRoot.log_root
#print axioms Erdos66ConcaveRoot.square_row_le

#print axioms Erdos66ConcaveRoot.root_prefix_unique

#print axioms Erdos66ConcaveRoot.four_targets
