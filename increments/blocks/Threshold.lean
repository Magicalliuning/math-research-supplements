import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Threshold inequalities for a decreasing count vector.
The cutoff inequality was discussed by @brownjasonlee and @minimumnz in the
public discussion of Denewade's Conjecture 2.27. This proof uses polynomial
identities on initial intervals and summation by parts. Written with OpenAI Codex.
-/
open Finset
namespace DenewadeThreshold

def hinge (d B i : ℤ) := max (d-i) 0 - max (i-B) 0

def score (n c d i : ℤ) :=
  c*(c+1) * hinge d (c-(n-1)*d) i + d*(n*d+1)*(n*i-c)

private theorem discrete (z : ℤ) : 0 ≤ z*(z-1) := by
  rcases le_or_gt z 0 with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem middle (n d s z : ℤ) (hn : 2 ≤ n) (hd : 0 ≤ d)
    (hz : 0 ≤ z) :
    0 ≤ d * ((d+1)*s*(s-1)+(n*d+1)*z*(n*(z+1)-2*s)) := by
  have hn' : 0 < n := by omega
  have hnn : 0 ≤ n-1 := by omega
  apply mul_nonneg hd
  have h1 := discrete (s-n*z)
  have h2 := discrete s
  have ha : 0 ≤ (n*d+1)*((s-n*z)*(s-n*z-1) + n*(n-1)*z) + (n-1)*(s*(s-1)) :=
    add_nonneg (mul_nonneg (by positivity) (add_nonneg h1 (by positivity)))
      (mul_nonneg hnn h2)
  have hid : n*((d+1)*s*(s-1)+(n*d+1)*z*(n*(z+1)-2*s)) =
      (n*d+1)*((s-n*z)*(s-n*z-1) + n*(n-1)*z) + (n-1)*(s*(s-1)) := by ring
  rw [← hid] at ha
  exact nonneg_of_mul_nonneg_right ha hn'

theorem polynomial (n c d j : ℤ) (hn : 2 ≤ n) (hd : 0 ≤ d)
    (hnd : n*d < c) (hj : 0 ≤ j) (hjc : j ≤ c) :
    0 ≤ c*(c+1) * (d*(d+1)- max (d-j) 0 * (max (d-j) 0-1) -
        max (j-(c-(n-1)*d)) 0 * (max (j-(c-(n-1)*d)) 0+1)) +
      d*(n*d+1)*(j+1)*(n*j-2*c) := by
  have hn' : 0 < n := by omega
  have hnn : 0 ≤ n-1 := by omega
  have hnd' : 0 ≤ n*d := by positivity
  have hc : 0 ≤ c := by omega
  have hs : 0 ≤ c-n*d := by omega
  by_cases h : j ≤ d
  · rw [max_eq_left (by omega : 0 ≤ d-j),
      max_eq_right (by nlinarith : j-(c-(n-1)*d) ≤ 0)]
    have h1 := discrete (c-n*d)
    have hdj : 0 ≤ d-j := by omega
    have he : 0 ≤ (j+1)*(d*((c-n*d)*(c-n*d-1))+(d-j)*(c-n*d)*(c+n*d+1)) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg hd h1) (by positivity))
    convert he using 1; ring
  rw [max_eq_right (by omega : d-j ≤ 0)]
  by_cases hh : j ≤ c-(n-1)*d
  · rw [max_eq_right (by omega : j-(c-(n-1)*d) ≤ 0)]
    convert middle n d (c-n*d) (j-d) hn hd (by omega) using 1; ring
  rw [max_eq_left (by omega : 0 ≤ j-(c-(n-1)*d))]
  have h1 : 0 ≤ c-j := by omega
  have h2 : 0 ≤ j-(c-(n-1)*d) := by omega
  have he : 0 ≤ (c-j)*(c-n*d)*(((n-1)*d+1)*(c-n*d)+(n+1)*d+1+
      (j-(c-(n-1)*d))*(c+n*d+1)) := by positivity
  convert he using 1; ring

private theorem prevL (x : ℤ) : max x 0 * (max x 0-1) =
    max (x-1) 0 * (max (x-1) 0-1) + 2*max (x-1) 0 := by
  rcases le_or_gt x 0 with h|h
  · rw [max_eq_right h,max_eq_right (by omega : x-1 ≤ 0)]; ring
  · rw [max_eq_left (by omega : 0 ≤ x),max_eq_left (by omega : 0 ≤ x-1)]; ring

private theorem prevR (x : ℤ) : max x 0 * (max x 0+1) =
    max (x+1) 0 * (max (x+1) 0+1) - 2*max (x+1) 0 := by
  rcases le_or_gt 0 x with h|h
  · rw [max_eq_left h,max_eq_left (by omega : 0 ≤ x+1)]; ring
  · rw [max_eq_right (by omega : x ≤ 0),max_eq_right (by omega : x+1 ≤ 0)]; ring

private theorem prefix_identity (n c d : ℤ) (_hn : 2 ≤ n) (hd : 0 ≤ d)
    (hnd : n*d < c) (j : ℕ) :
    2 * (∑ i ∈ range (j+1), score n c d i) =
      c*(c+1) * (d*(d+1)- max (d-j) 0 * (max (d-j) 0-1) -
        max (j-(c-(n-1)*d)) 0 * (max (j-(c-(n-1)*d)) 0+1)) +
      d*(n*d+1)*(j+1)*(n*j-2*c) := by
  have hB : 0 ≤ c-(n-1)*d := by nlinarith
  induction j with
  | zero =>
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,score,hinge,
      sub_zero,zero_sub,max_eq_left hd,max_eq_right (neg_nonpos.mpr hB)]
    ring
  | succ j ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [Nat.cast_add,Nat.cast_one,score,hinge]
    rw [prevL (d-j), prevR ((j:ℤ)-(c-(n-1)*d)),
      show d-(j:ℤ)-1 = d-(j+1:ℤ) by ring,
      show (j:ℤ)-(c-(n-1)*d)+1 = (j+1:ℤ)-(c-(n-1)*d) by ring]
    ring

private theorem abel (f : ℕ → ℤ) (y : ℕ → ℕ) (K : ℕ)
    (hy : ∀ v, v < K → y (v+1) ≤ y v)
    (hp : ∀ j, j ≤ K → 0 ≤ ∑ i ∈ range (j+1), f i) :
    (y K : ℤ) * (∑ i ∈ range (K+1), f i) ≤
      ∑ i ∈ range (K+1), (y i : ℤ) * f i := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h := ih (fun v hv => hy v (by omega)) (fun j hj => hp j (by omega))
    have hle : (y (K+1):ℤ) ≤ y K := by exact_mod_cast hy K (by omega)
    have h' := (mul_le_mul_of_nonneg_right hle (hp K (by omega))).trans h
    rw [sum_range_succ,sum_range_succ (fun i => (y i : ℤ)*f i) (K+1),mul_add]
    exact add_le_add_left h' _

theorem threshold {n m K c d : ℕ} (y : ℕ → ℕ) (hn : 2 ≤ n) (hK : K ≤ c)
    (hnd : n*d < c) (hy : ∀ v, v < K → y (v+1) ≤ y v)
    (hmass : ∑ v ∈ range (K+1), y v = n*m)
    (hweight : ∑ v ∈ range (K+1), v*y v = c*m) :
    0 ≤ ∑ i ∈ range (K+1), (y i : ℤ) * hinge d (c-((n:ℤ)-1)*d) i := by
  have hn' : (2:ℤ) ≤ n := by exact_mod_cast hn
  have hd : (n:ℤ)*d < c := by exact_mod_cast hnd
  have hzero : (0:ℤ) ≤ d := by omega
  let f : ℕ → ℤ := fun i => score n c d i
  have hp (j : ℕ) (hj : j ≤ K) : 0 ≤ ∑ i ∈ range (j+1), f i := by
    have h := polynomial n c d j hn' hzero hd (by omega) (by omega)
    rw [← prefix_identity n c d hn' hzero hd j] at h
    unfold f
    omega
  have h := (mul_nonneg (Int.natCast_nonneg _) (hp K le_rfl)).trans (abel f y K hy hp)
  have hm : ∑ i ∈ range (K+1), (y i:ℤ) = n*(m:ℤ) := by
    simpa only [Nat.cast_sum,Nat.cast_mul] using congrArg (fun w : ℕ => (w : ℤ)) hmass
  have hw : ∑ i ∈ range (K+1), (i:ℤ)*y i = c*(m:ℤ) := by
    simpa only [Nat.cast_sum,Nat.cast_mul] using congrArg (fun w : ℕ => (w : ℤ)) hweight
  let B : ℤ := c-((n:ℤ)-1)*d
  have hf (i : ℕ) : (y i:ℤ) * f i =
      c*((c:ℤ)+1)*((y i:ℤ)*hinge d B i) +
        d*((n:ℤ)*d+1)*((n:ℤ)*((i:ℤ)*y i) - c*y i) := by
    unfold f score B
    ring
  simp only [hf,sum_add_distrib,← Finset.mul_sum,sum_sub_distrib,hm,hw] at h
  have hz : (n:ℤ)*(c*(m:ℤ)) - c*(n*(m:ℤ))=0 := by ring
  rw [hz, mul_zero,add_zero] at h
  have hc : 0 < (c:ℤ) := by omega
  exact nonneg_of_mul_nonneg_right h (by positivity)

end DenewadeThreshold
