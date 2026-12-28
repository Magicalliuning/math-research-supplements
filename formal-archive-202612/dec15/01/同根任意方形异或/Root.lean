import Mathlib

namespace E86Root
open Finset

section Parity
variable {G : Type*} [AddCommGroup G]

-- Each of the twelve edges occurs twice in the boundary of a three-cube.
theorem six_faces_eq (two : ∀ a : G, a + a = 0)
    (a b c d e f g h i j k l : G) :
    (a+b+e+f) + (c+d+g+h) + (a+c+i+j) + (b+d+k+l) +
    (e+g+i+k) + (f+h+j+l) = 0 := by
  calc
    _ = (a+a)+(b+b)+(c+c)+(d+d)+(e+e)+(f+f)+(g+g)+(h+h)+
        (i+i)+(j+j)+(k+k)+(l+l) := by abel
    _ = 0 := by simp only [two]

theorem six_faces_transfer (two : ∀ a : G, a+a=0) (a b c d e f : G)
    (h : a+b+c+d+e+f=0) : b=a+c+d+e+f := by
  apply add_left_cancel (a := b)
  rw [two, ← h]
  abel

theorem rectangle_shift (two : ∀ a : G, a+a=0) (a b c d b' d' : G)
    (h : a+b+c+d=0) (g : a+b'+c+d'=0) : b+b'=d+d' := by
  have eq : (a+b+c+d)+(a+b'+c+d')=(b+b')+(d+d') := by
    calc
      _ = (a+a)+(c+c)+((b+b')+(d+d')) := by abel
      _ = _ := by rw [two, two c, zero_add, zero_add]
  have hz : (b+b')+(d+d')=0 := by rw [←eq,h,g,add_zero]
  exact add_right_cancel (hz.trans (two (d+d')).symm)

theorem common_deriv (a b c d : G) (h : a+b+c=0) (g : d+b+c=0) : a=d :=
  add_right_cancel (add_right_cancel (h.trans g.symm))

theorem third_deriv_zero (two : ∀ a : G, a+a=0) (a : G)
    (h : a+a+a=0) : a=0 := by simpa only [two a, zero_add] using h

theorem anchor_formula (two : ∀ a : G, a+a=0) (a b c d e f g : G)
    (h : a+b+c+d=0) (k : c+e+f+g=0) : a+b+e=d+f+g := by
  have hz : (a+b+e)+(d+f+g)=0 := by
    calc
      _ = ((a+b+c+d)+(c+e+f+g))-(c+c) := by abel
      _ = 0 := by rw [h,k,two c,zero_add,sub_zero]
  exact add_right_cancel (hz.trans (two (d+f+g)).symm)

theorem two_rows_root (two : ∀ a : G, a+a=0) (a b c d e f r s t u v w : G) :
    (a+b+r+s)+(a+c+t+u)+(d+b+e+f)+(d+c+v+w) =
    (r+t+e+v)+(s+u+f+w) := by
  calc
    _ = (a+a)+(b+b)+(c+c)+(d+d)+((r+t+e+v)+(s+u+f+w)) := by abel
    _ = _ := by simp only [two, zero_add]
end Parity

theorem chain_type {α : Type*} (U V : ℕ → α) (m : ℕ)
    (h : ∀ i < m, V i = U i ∧ V i = U (i+1))
    (r : ℕ) (hr : r ≤ m) : U r = U 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have a := h r (by omega)
    exact a.2.symm.trans (a.1.trans (ih (by omega)))

theorem fair_mean (a b c d p : ℝ) (hp : 0 < p)
    (h : a*p+b*p+c*p+d*p ≤ 0) : a+b+c+d ≤ 0 := by
  apply nonpos_of_mul_nonpos_left _ hp
  linarith

theorem fair_interval (a b c : ℝ) (h : a+b+a+c ≤ 0) :
    2*(a+b) ≤ b-c := by linarith

theorem fair_sum (v u : ℕ → ℝ) (m : ℕ)
    (h : ∀ i < m, v i+u (i+1)+v i+u i ≤ 0) :
    2 * ∑ i ∈ range m, (v i+u (i+1)) ≤ u m-u 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    linarith [ih (fun i hi => h i (by omega)), h m (by omega)]

section Odd
variable {K : Type*} [Field K]

theorem walsh_rows (u v a b c : K) (hu : u ≠ 0) (ht : (2:K) ≠ 0)
    (h : u*(-1-1)*(a-b)+v*(1-1)*(0-c)=0) : a=b := by
  have q : (-2:K)*u*(a-b)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr ht) hu))

theorem walsh_corner (u v a b : K) (ht : (2:K) ≠ 0)
    (h : u*(1 - -1)*(a-0)+v*(1 - -1)*(b-0)=0) : u*a+v*b=0 := by
  have q : (2:K)*(u*a+v*b)=0 := by linear_combination h
  exact (mul_eq_zero.mp q).resolve_left ht

theorem symmetric_kill (u v a b : K) (hne : u+v ≠ 0)
    (h : u*a+v*b=0) (e : a=b) : a=0 := by
  subst b
  rw [← add_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hne

theorem skew_agree (u a b : K) (hu : u ≠ 0)
    (h : u*a+(-u)*b=0) : a=b := by
  rw [neg_mul,← sub_eq_add_neg,← mul_sub] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hu)

theorem top_cancel (a b : K) (h : a=b) :
    (1+1)*a-(1+1)*b=0 := by rw [h,sub_self]

theorem constant_cycle (a b c : K) :
    2*(a-b)+2*(b-c)-2*(a-c)=0 := by ring

theorem cyclic_difference (a b c d h t : K)
    (g : a+c-(b+d)=t) : a-b=h ↔ d-c=h-t := by
  constructor
  · intro e
    linear_combination e - g
  · intro e
    linear_combination e + g
end Odd

theorem equal_residue (a b c d l : ℕ) (hl : 3 ≤ l)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (h : (a+c)%l=(b+d)%l) (h4 : a+b+c+d ≤ 3) :
    a+c ≤ 1 ∧ b+d ≤ 1 := by
  rw [Nat.mod_eq_of_lt (show a+c < l by omega),
      Nat.mod_eq_of_lt (show b+d < l by omega)] at h
  omega

theorem cyclic_endpoint (a b a' b' l : ℕ) (hl : 3 ≤ l)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : a' ≤ 1) (hd : b' ≤ 1)
    (h : (a+1-b)%l=(a'+1-b')%l) (h4 : a+b ≤ 1) (h4' : a'+b' ≤ 1) :
    a = 0 ∨ b' = 0 := by
  rw [Nat.mod_eq_of_lt (show a+1-b < l by omega),
      Nat.mod_eq_of_lt (show a'+1-b' < l by omega)] at h
  omega

end E86Root

#print axioms E86Root.six_faces_eq
#print axioms E86Root.six_faces_transfer
#print axioms E86Root.rectangle_shift
#print axioms E86Root.common_deriv
#print axioms E86Root.third_deriv_zero
#print axioms E86Root.anchor_formula
#print axioms E86Root.two_rows_root
#print axioms E86Root.chain_type
#print axioms E86Root.fair_mean
#print axioms E86Root.fair_interval
#print axioms E86Root.fair_sum
#print axioms E86Root.walsh_rows
#print axioms E86Root.walsh_corner
#print axioms E86Root.symmetric_kill
#print axioms E86Root.skew_agree
#print axioms E86Root.top_cancel
#print axioms E86Root.constant_cycle
#print axioms E86Root.cyclic_difference
#print axioms E86Root.equal_residue
#print axioms E86Root.cyclic_endpoint
