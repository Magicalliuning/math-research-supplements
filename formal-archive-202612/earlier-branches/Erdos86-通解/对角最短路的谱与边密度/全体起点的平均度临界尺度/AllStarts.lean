import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Local ingredients in the all-start sparsity law. -/
namespace E86AllStarts
open Finset
noncomputable section

/-- Cyclomatic surplus after excluding components of cycle rank below two. -/
theorem surplus (edges vertices components extra : ℕ)
    (h : edges + components = vertices + extra)
    (hr : 2*components ≤ extra) :
    vertices ≤ edges ∧ extra + 2*vertices ≤ 2*edges := by omega

/-- A center avoiding balls about the defects and their antipodes. -/
theorem two_ends {α : Type*} [Fintype α] (B : Finset α)
    (opp : α ≃ α) (h : 2*B.card < Fintype.card α) :
    ∃ x, x ∉ B ∧ opp x ∉ B := by
  classical
  have hh : (B ∪ B.image opp.symm).card < Fintype.card α := by
    have hi := Finset.card_image_le (s := B) (f := ⇑opp.symm)
    have hu := Finset.card_union_le B (B.image opp.symm)
    omega
  obtain ⟨x,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (B ∪ B.image opp.symm).card < (univ : Finset α).card from
      by simpa using hh)
  have hg := hx.2
  rw [mem_union, not_or] at hg
  refine ⟨x,hg.1,fun ht => hg.2 ?_⟩
  exact mem_image.mpr ⟨opp x,ht,opp.symm_apply_apply x⟩

/-- If a coordinate-set triple is fixed, the two forest orders have
at most one successful possibility each. -/
theorem forest_count {α β γ : Type*}
    (P : Finset α) (Q : Finset β) (R : Finset γ)
    (hP : ∀ x ∈ P, ∀ y ∈ P, x = y)
    (hQ : ∀ x ∈ Q, ∀ y ∈ Q, x = y) :
    ((P ×ˢ R) ×ˢ Q).card ≤ R.card := by
  rw [card_product, card_product]
  have hp : P.card ≤ 1 := card_le_one.mpr hP
  have hq : Q.card ≤ 1 := card_le_one.mpr hQ
  calc
    _ ≤ 1 * R.card * 1 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hp) hq
    _ = _ := by simp

/-- The two factorial costs in the upper bound. -/
theorem prefix_rate (x y z d : ℝ) (hd : 0 ≤ d)
    (hx : x*d ≤ 1) (hy : 0 ≤ y) (hy' : y*d ≤ 1)
    (hz : 0 ≤ z) :
    x*z*y*d^2 ≤ z := by
  calc
    _ = (x*d)*(y*d)*z := by ring
    _ ≤ 1*(y*d)*z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hx (mul_nonneg hy hd)) hz
    _ ≤ z := by simpa using mul_le_mul_of_nonneg_right hy' hz

/-- Geometric random-cover estimate for the even part. -/
theorem cover_bound (p : ℝ) (M : ℕ) (hp1 : p ≤ 1) :
    (1-p)^M ≤ Real.exp (-(M:ℝ)*p) := by
  have h : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have t := pow_le_pow_left₀ (sub_nonneg.mpr hp1) h M
  rw [show -(M:ℝ)*p = (M:ℝ)*(-p) by ring, Real.exp_nat_mul]
  exact t

/-- Small Hamming shells admit a direct binomial lower bound. -/
theorem choose_down (n k : ℕ) (hk : k ≤ n) :
    n^k ≤ n.choose k * k^k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := ih n (by omega)
      have hm : (n+1)*k ≤ n*(k+1) := by nlinarith
      have hm' := Nat.pow_le_pow_left hm k
      rw [mul_pow, mul_pow] at hm'
      have h1 : (n+1)^k ≤ n.choose k * (k+1)^k := by
        by_cases hz : k = 0
        · subst k; simp
        apply Nat.le_of_mul_le_mul_right _ (show 0 < k^k by positivity)
        calc
          _ ≤ n^k * (k+1)^k := hm'
          _ ≤ (n.choose k * k^k) * (k+1)^k := Nat.mul_le_mul_right _ h
          _ = _ := by ring
      rw [pow_succ, pow_succ (k+1)]
      calc
        _ ≤ (n.choose k * (k+1)^k) * (n+1) := Nat.mul_le_mul_right _ h1
        _ = _ := by
          have hc := Nat.add_one_mul_choose_eq n k
          nlinarith [congrArg (fun a : ℕ => a * (k+1)^k) hc]

/-- Forest ordering and dense phases together consume a partition of the selector axes. -/
theorem selector_partition (A B i j k l : ℕ) (hi : i ≤ A)
    (hj : j ≤ A-i) (hk : k ≤ i) (hl : l ≤ B) :
    k + l + (i-k) + j + (B-l) + (A-i-j) = A+B := by omega

/-- Adjacent codewords would be required by a mixed square. -/
theorem mixed (eligible : Bool → Prop) (indep : ¬(eligible false ∧ eligible true))
    (left right : Prop) (a : left → eligible false) (b : right → eligible true) :
    ¬(left ∧ right) := fun h => indep ⟨a h.1,b h.2⟩

/-- The contribution of the two dense exceptional regions and the
horizontal slices to average degree. -/
theorem budget (p e c b a n : ℝ) (h : 0 ≤ n)
    (hc : c ≤ p) (hb : b ≤ p) (ha : a ≤ p)
    (he : 3*n*p ≤ e) : 2 + n*c + n*b + n*a ≤ 2+e := by
  linarith [mul_le_mul_of_nonneg_left hc h,
    mul_le_mul_of_nonneg_left hb h, mul_le_mul_of_nonneg_left ha h]

/-- Lower bound on the relative mass of good roots. -/
theorem fraction (M a t p : ℝ) (ha : 2*t ≤ a)
    (h : a ≤ p*M+(1-p)*t) (ht : 0 ≤ t) (hp : 0 ≤ p) :
    t ≤ p*M := by nlinarith [mul_nonneg ht hp]

theorem growth_loss (n : ℕ) (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    Real.log (p/q^2) / n = Real.log p / n - 2*(Real.log q / n) := by
  rw [Real.log_div hp.ne' (by positivity), Real.log_pow]
  push_cast
  ring

end
end E86AllStarts

#print axioms E86AllStarts.surplus
#print axioms E86AllStarts.two_ends
#print axioms E86AllStarts.forest_count
#print axioms E86AllStarts.prefix_rate
#print axioms E86AllStarts.cover_bound
#print axioms E86AllStarts.choose_down
#print axioms E86AllStarts.selector_partition
#print axioms E86AllStarts.mixed
#print axioms E86AllStarts.budget
#print axioms E86AllStarts.fraction
#print axioms E86AllStarts.growth_loss
