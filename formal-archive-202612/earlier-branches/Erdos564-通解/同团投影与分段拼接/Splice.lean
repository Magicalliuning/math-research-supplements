import Mathlib.Tactic

/- Auxiliary discrete identities. Entropies and geometric codes are handled
in the written note. Endpoints in range q include the harmless zero index. -/
namespace Splice
open Finset

def hinge (t h : ℕ) : ℝ := (↑(t-h) : ℝ)

theorem hinge_step (t h : ℕ) :
    hinge (t+1) h = hinge t h + if h ≤ t then 1 else 0 := by
  unfold hinge
  split_ifs with ht
  · rw [show t+1-h=t-h+1 by omega, Nat.cast_add, Nat.cast_one]
  · rw [show t+1-h=0 by omega, show t-h=0 by omega, add_zero]

def slope (D : ℕ → ℝ) (j : ℕ) := D (j+1)-D j

def delta (D : ℕ → ℝ) (j : ℕ) :=
  if j = 0 then 0 else slope D j - slope D (j-1)

theorem diff (D : ℕ → ℝ) (t : ℕ) :
    slope D t = slope D 0 + ∑ h ∈ range (t+1), delta D h := by
  induction t with
  | zero => simp [delta]
  | succ t ih =>
    rw [sum_range_succ, show delta D (t+1) = slope D (t+1) - slope D t by simp [delta]]
    linarith

theorem expand (D : ℕ → ℝ) (hz : D 0 = 0) (q t : ℕ) (ht : t ≤ q) :
    D t = (t : ℝ) * D 1 + ∑ h ∈ range q, hinge t h * delta D h := by
  induction t with
  | zero => simp [hz, hinge]
  | succ t ih =>
    have hs : (∑ h ∈ range q, (if h ≤ t then (1:ℝ) else 0) * delta D h)
        = ∑ h ∈ range (t+1), delta D h := by
      simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
      have he : (range q).filter (fun h => h ≤ t) = range (t+1) := by
        ext h
        simp only [mem_filter, mem_range]
        omega
      rw [he]
    simp_rw [hinge_step, add_mul]
    rw [sum_add_distrib, hs, Nat.cast_succ]
    have hd := diff D t
    unfold slope at hd
    rw [hz] at hd
    linarith [ih (by omega)]

def tent (r a b h : ℕ) : ℝ :=
  hinge (r+a+b) h + hinge r h - hinge (r+a) h - hinge (r+b) h

theorem tent_formula (r a b h : ℕ) :
    tent r a b h =
    (↑(min a (h-r)) : ℝ) + ↑(min b (h-r)) - ↑(min (a+b) (h-r)) := by
  have aux (n : ℕ) : hinge (r+n) h = hinge r h + n - ↑(min n (h-r)) := by
    rw [eq_sub_iff_add_eq]
    unfold hinge
    exact_mod_cast (show r+n-h+min n (h-r)=r-h+n by omega)
  unfold tent
  rw [show r+a+b=r+(a+b) by omega, aux, aux a, aux b, Nat.cast_add]
  ring

theorem tent_nonneg (r a b h : ℕ) : 0 ≤ tent r a b h := by
  rw [tent_formula, sub_nonneg]
  exact_mod_cast (show min (a+b) (h-r) ≤ min a (h-r) + min b (h-r) by omega)

theorem block (D : ℕ → ℝ) (hz : D 0 = 0) (q r a b : ℕ) (ht : r+a+b ≤ q) :
    D (r+a+b) + D r - D (r+a) - D (r+b) =
      ∑ h ∈ range q, tent r a b h * delta D h := by
  rw [expand D hz q _ ht, expand D hz q r (by omega),
    expand D hz q (r+a) (by omega), expand D hz q (r+b) (by omega)]
  simp only [tent, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, Nat.cast_add]
  ring

theorem packing {ι : Type*} (S : Finset ι) (I : Finset ℕ)
    (L w : ι → ℝ) (e : ι → ℕ → ℝ) (d B : ℕ → ℝ)
    (hw : ∀ u ∈ S, 0 ≤ w u) (hd : ∀ j ∈ I, 0 ≤ d j)
    (cost : ∀ u ∈ S, L u ≤ ∑ j ∈ I, e u j * d j)
    (cap : ∀ j ∈ I, (∑ u ∈ S, w u * e u j) ≤ B j) :
    (∑ u ∈ S, w u * L u) ≤ ∑ j ∈ I, B j * d j := by
  calc
    _ ≤ ∑ u ∈ S, w u * ∑ j ∈ I, e u j * d j :=
      sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (cost u hu) (hw u hu)
    _ = ∑ j ∈ I, (∑ u ∈ S, w u * e u j) * d j := by
      simp only [mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (cap j hj) (hd j hj)

theorem count_exponent (r a b h : ℕ) (hr : r < h) :
    h = r + min b (h-(r+a)) + (h-(r+b)) +
      (min a (h-r) + min b (h-r) - min (a+b) (h-r)) := by omega

/-- At a fixed point with a positive normalization surplus, every coordinate
must be positive and every corresponding probability strictly deficient. -/
theorem balance_coordinate (x u p s : ℝ) (hs : 0 < s) (hu : 0 < u)
    (hx : 0 ≤ x) (face : x = 0 → p = 0)
    (fixed : (1+s)*x = x + max (u-p) 0) : p < u := by
  have pos : 0 < x := by
    by_contra! hn
    have h := le_antisymm hn hx
    rw [face h, h, mul_zero, zero_add, sub_zero, max_eq_left hu.le] at fixed
    linarith
  by_contra! h
  rw [max_eq_right (by linarith : u-p ≤ 0)] at fixed
  nlinarith

theorem balanced_limit {ι : Type*} (S : Finset ι) (p : ι → ℝ) (u : ℝ)
    (h : ∑ t ∈ S, p t = 1) (b : (S.card:ℝ) * u = 1)
    (hp : ∀ t ∈ S, p t ≤ u) :
    (∑ t ∈ S, p t ^ 2) = u := by
  have he : ∑ t ∈ S, (u-p t) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, h, b, sub_self]
  have h0 := (sum_eq_zero_iff_of_nonneg (fun t ht => sub_nonneg.mpr (hp t ht))).mp he
  calc
    _ = ∑ t ∈ S, u * p t := by
      refine sum_congr rfl fun t ht => ?_
      rw [pow_two, sub_eq_zero.mp (h0 t ht)]
    _ = u := by rw [← mul_sum, h, mul_one]

theorem majority (q k support copies : ℕ) (h : support ≤ k-1) (hk : 2 ≤ k)
    (hsize : q + 1 = support + copies) (hlarge : 2*k ≤ q) :
    k+2 ≤ copies ∧ q-copies ≤ k-2 := by omega

#print axioms hinge_step
#print axioms diff
#print axioms expand
#print axioms tent_formula
#print axioms tent_nonneg
#print axioms block
#print axioms packing
#print axioms count_exponent
#print axioms balance_coordinate
#print axioms balanced_limit
#print axioms majority
end Splice
