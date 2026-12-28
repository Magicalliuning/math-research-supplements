import Mathlib

/-! Local checks for the two disjoint intervals. These statements do not prove H1. -/
namespace A402459.TwoWindows
open Finset

theorem product_bound (h H : ℝ) (hp : 0 ≤ h+H) (hs : h+H ≤ 61/100) :
    4*h*H ≤ 3721/10000 := by
  nlinarith [sq_nonneg (h-H)]

theorem cubic_difference (k s : ℝ) :
    (k*(k+1)*(k+2)-(k-s)*(k-s+1)*(k-s+2))/6 =
      s*k^2/2+(s-s^2/2)*k+(s^3-3*s^2+2*s)/6 := by ring

theorem full_rank_failure (t k : ℕ) (hk : t+1 < k) :
    ¬ ∀ i : ℕ, i < k → i ≤ t := by
  intro h
  have := h (t+1) hk
  omega

theorem low_order (s w : ℝ) (hw : w ≤ 3721/10000*s)
    (hl : 1/2+(s-1)/4 ≤ w) : 2 < s := by linarith

theorem exponent_sum (n : ℝ) :
    (2*n-2)*(2*n-1)/2 - ((n-2)*(n-1)/2+(n-1)*n/2)+n=n^2 := by ring

theorem triangular (s r : ℕ) (h : s ≤ r) :
    2 * (∑ i ∈ range r, (s-i)) = s*(s+1) := by
  induction s generalizing r with
  | zero => simp
  | succ s ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [mul_add,ih r (by omega)]
      ring

def shift (n i : ℕ) : ℕ := if i < n then i else i+1-n

theorem penalty (s n : ℕ) (hs : 1 ≤ s) (hn : s ≤ n) :
    (∑ a ∈ range (2*n-1), (s-shift n a)) = s^2 := by
  have h₁ : (∑ i ∈ range n, (s-shift n i)) = ∑ i ∈ range n, (s-i) :=
    sum_congr rfl fun i hi => by rw [shift,if_pos (mem_range.mp hi)]
  have h₂ : (∑ i ∈ range (n-1), (s-shift n (n+i))) =
      ∑ i ∈ range (n-1), (s-1-i) :=
    sum_congr rfl fun i _ => by rw [shift,if_neg (by omega)]; omega
  rw [show 2*n-1=n+(n-1) by omega, sum_range_add, h₁,h₂]
  have h₃ := triangular s n hn
  have h₄ := triangular (s-1) (n-1) (by omega)
  rw [Nat.sub_add_cancel hs] at h₄
  have h₅ : (s-1)*s + s = s^2 := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hs, sq]
  nlinarith

theorem discriminant_cost (n s : ℕ) (hs : 1 ≤ s) (hn : s ≤ n)
    (π : ℕ → ℕ) (hb : Set.BijOn π (↑(range (2*n-1))) (↑(range (2*n-1)))) :
    s*(s-1) ≤ ∑ a ∈ range (2*n-1), (s-1+shift n a-π a) := by
  have hπ : (∑ a ∈ range (2*n-1), (2*s-1-π a)) =
      ∑ j ∈ range (2*n-1), (2*s-1-j) :=
    sum_bij (fun a _ => π a) (fun _ ha => hb.mapsTo ha)
      (fun _ ha _ hb' h => hb.injOn ha hb' h)
      (fun j hj => by obtain ⟨b,hb',he⟩ := hb.surjOn hj; exact ⟨b,hb',he⟩) (fun _ _ => rfl)
  have hu := sum_le_sum (s := range (2*n-1)) (fun a _ =>
    show 2*s-1-π a ≤ (s-1+shift n a-π a)+(s-shift n a) by omega)
  rw [hπ,sum_add_distrib,penalty s n hs hn] at hu
  have ht := triangular (2*s-1) (2*n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)] at ht
  have he : (2*s-1)*(2*s)+2*s=(2*s)^2 := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2*s), sq]
  have hf : s*(s-1)+s=s^2 := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hs, sq]
  nlinarith

theorem small_degree_cost (s n : ℝ) :
    (2*n-1)*s-n^2 = s*(s-1)-(s-n)^2 := by ring

theorem bad_uniform_bound : (2*1-1)*(3:ℤ)-1^2 < 3*(3-1) := by norm_num

theorem small_degree_impossible (n s w H : ℝ) (hn : 1 ≤ n) (hs : n+1 ≤ s)
    (hw : w ≤ 3721/10000*s) (hh : 1/4 ≤ H)
    (h : (2*n-1)*s-n^2 ≤ 2*((2*n-1)*w-n^2*H)) : False := by
  have h₁ : 2*n^2 ≤ (2*n-1)*s := by
    nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 2*n-1)]
  have h₂ : s-2*w > s/4 := by linarith
  nlinarith [mul_lt_mul_of_pos_left h₂ (by linarith : 0 < 2*n-1),
    mul_le_mul_of_nonneg_left hh (sq_nonneg n)]

theorem large_degree_impossible (n s w h H : ℝ) (hh : 1/4 ≤ h) (hu : h ≤ 61/200)
    (hH : h ≤ H) (he : 0 < w) (hs : 3 ≤ s) (hw : w ≤ 4*h*H*s) (hc : w ≤ 3721/10000*s)
    (hd : s*(s-1) ≤ 2*((2*n-1)*w-n^2*H)) : False := by
  have hp : 0 < H := by linarith
  have hm : ((2*n-1)*w-n^2*H)*H ≤ w^2-w*H := by nlinarith [sq_nonneg (n*H-w)]
  have h₀ : s*(s-1) ≤ 2*(4*h*s-1)*w := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith [mul_le_mul_of_nonneg_right hd hp.le,mul_le_mul_of_nonneg_right hw he.le]
  have h₁ : 0 ≤ 4*h*s-1 := by nlinarith
  have h₂ : 1-2*(3721/10000:ℝ) ≥ (1-8*(61/200)*(3721/10000))*s := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < s)
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 2*(4*h*s-1)),
      mul_le_mul_of_nonneg_right hu (sq_nonneg s)]
  linarith

theorem first_class (l t : ℝ) (hl : l < 11/100) (ht : 0 ≤ t) :
    4*(l-t) < 1/2-t := by linarith

theorem second_class (l t a c : ℝ) (hl : l < 11/100) (ht : 0 ≤ t)
    (ha : 2*a+c ≤ l-3*t) (hc : c=2*a+t) : 1/4+3*c < 1/2-t := by linarith

theorem two_classes {K : Type*} [Field K] (A B C a b : K) (hne : a ≠ b)
    (ha : A+a*B+a^2*C=0) (hb : A+b*B+b^2*C=0) : A=a*b*C := by
  have hz : (a-b)*(A-a*b*C)=0 := by linear_combination a*hb-b*ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))

theorem transfer (D B S x y a b : ℤ) (hx : B*(x-1)=D*a)
    (hy : S*(y-1)=D*b) : B*S*(x-y)=D*(S*a-B*b) := by linear_combination S*hx-B*hy

#print axioms product_bound
#print axioms cubic_difference
#print axioms full_rank_failure
#print axioms low_order
#print axioms exponent_sum
#print axioms triangular
#print axioms penalty
#print axioms discriminant_cost
#print axioms small_degree_cost
#print axioms bad_uniform_bound
#print axioms small_degree_impossible
#print axioms large_degree_impossible
#print axioms first_class
#print axioms second_class
#print axioms two_classes
#print axioms transfer
end A402459.TwoWindows
