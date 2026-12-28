import Mathlib

namespace E86Root

open Finset

-- S = retained axes at the root, T = retained axes at the neighbor,
-- U = those root axes surviving a low-degree endpoint cutoff.
theorem core_count {α : Type*} [DecidableEq α] [Fintype α]
    (S T U : Finset α) (i : α) (h : U ⊆ S) :
    S.card + T.card ≤ Fintype.card α + (S \ U).card +
                     ((U ∩ T).erase i).card + 1 := by
  have h₁ := card_union_add_card_inter U T
  have h₂ := card_le_univ (U ∪ T)
  have h₃ := card_sdiff_add_card_eq_card h
  have h₄ : (U ∩ T).card ≤ ((U ∩ T).erase i).card + 1 := by
    by_cases hi : i ∈ U ∩ T
    · rw [card_erase_of_mem hi]
      have := card_pos.mpr ⟨i, hi⟩
      omega
    · rw [erase_eq_of_notMem hi]
      omega
  omega

theorem delete_order (n c rank dx dy s : ℝ)
    (h : dx + dy - n - 1 ≤ c + rank - 1)
    (hr : rank ≤ dx + s - n - c) : dy ≤ s := by linarith

theorem root_mass (γ t m : ℝ)
    (h : 3*γ/4 ≤ m) (h' : m ≤ t + γ/2) : γ/4 ≤ t := by linarith

theorem residual (x y p : ℝ) (h : x + y = p) :
    (x-p)^2 = y^2 := by rw [← h]; ring

theorem variance_floor (v m m₂ L h q : ℝ) (hl : L < 1)
    (hv : m₂ + q ≤ v) (hq : 0 ≤ q) (hh : h ≤ 1-L)
    (hc : m^2 ≤ q*h) : m₂ + m^2/(1-L) ≤ v := by
  have hz := sub_pos.mpr hl
  have : m^2/(1-L) ≤ q := (div_le_iff₀ hz).mpr
    (le_trans hc (mul_le_mul_of_nonneg_left hh hq))
  linarith

theorem two_atoms (s : ℝ) (hs : s ≤ 1) :
    (11/20)*max (11/20+s-1) 0 + (9/20)*max (9/20+s-1) 0 ≤
      (if 11/20 ≤ s then (11/20)^2 else 0) +
      (if 9/20 ≤ s then (9/20)^2 else 0) := by
  split_ifs <;> simp only [max_def] <;> split_ifs <;> linarith

-- Counts at the three opposite faces of an oriented triangle.
def rise (x y : Bool) : ℕ := if !x && y then 1 else 0

theorem opposite (i j k : Bool) :
    rise i j + rise j k + rise k i =
      (if i=j ∧ j=k then 0 else 1) ∧
    rise j i + rise k j + rise i k =
      (if i=j ∧ j=k then 0 else 1) := by
  cases i <;> cases j <;> cases k <;> decide

theorem sign_cancel (a b c d : ℝ) (ha : a^2=1) (hb : b^2=1)
    (hc : c^2=1) (hd : d^2=1) :
    (a*b)*(b*c)*(c*d)*(d*a)=1 := by
  calc
    _ = a^2*b^2*c^2*d^2 := by ring
    _ = _ := by simp [ha,hb,hc,hd]

theorem mixed_count (δ z o v u : ℝ) (hu : 0 ≤ u)
    (h : 4*δ^2+4*v=u+(1-u)*(z-o)) (hn : o ≤ z) :
    4*δ^2+4*v-u ≤ z-o := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hn)]

open scoped RealInnerProductSpace

theorem same_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E) (v : ℕ → E) (c : ℝ)
    (hd : ∀ i, ⟪v i, v i⟫ = c) (hp : ∀ i, ⟪f, v i⟫ = c)
    (ho : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 0) : c = 0 := by
  have hc : 0 ≤ c := (hd 0) ▸ real_inner_self_nonneg (x := v 0)
  by_contra hne
  have hpos := lt_of_le_of_ne hc (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (⟪f,f⟫ / c)
  have hbound := (div_lt_iff₀ hpos).mp hn
  let u := ∑ i ∈ range n, v i
  have h₁ : ⟪f, u⟫ = (n:ℝ)*c := by
    simp [u, inner_sum, hp]
  have h₂ : ⟪u,u⟫ = (n:ℝ)*c := by
    have hi (i : ℕ) (h : i ∈ range n) : ⟪v i, u⟫ = c := by
      unfold u
      rw [inner_sum, sum_eq_single_of_mem i h, hd]
      intro j _ hj
      exact ho i j (Ne.symm hj)
    unfold u at *
    rw [sum_inner, sum_congr rfl hi]
    simp
  have hz := real_inner_self_nonneg (x := f-u)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm f u] at hz
  linarith [real_inner_comm f u]

theorem parity_joint (t R e oi oj ai aj wi wj : ℝ)
    (hr : t^2 ≤ R) (hz : R=e-oi-oj)
    (hi : t+R=ai-2*oj-wj) (hj : t+R=aj-2*oi-wi)
    (hoi : 0 ≤ oi) (hoj : 0 ≤ oj) (hwi : 0 ≤ wi) (hwj : 0 ≤ wj) :
    t^2 ≤ e ∧ t+t^2 ≤ ai ∧ t+t^2 ≤ aj := by
  constructor
  · linarith
  constructor <;> linarith

theorem net_mass (t a b a' b' m : ℝ) (ht : 0 ≤ t)
    (ha : t ≤ a) (hb : t ≤ b) (ha' : t ≤ a') (hb' : t ≤ b')
    (h : (a*b + a'*b')/2 + m = 0) : t^2 ≤ -m := by
  nlinarith [mul_le_mul ha hb ht (ht.trans ha),
            mul_le_mul ha' hb' ht (ht.trans ha')]

end E86Root
#print axioms E86Root.core_count
#print axioms E86Root.delete_order
#print axioms E86Root.root_mass
#print axioms E86Root.residual
#print axioms E86Root.variance_floor
#print axioms E86Root.two_atoms
#print axioms E86Root.opposite
#print axioms E86Root.sign_cancel
#print axioms E86Root.mixed_count
#print axioms E86Root.same_energy
#print axioms E86Root.parity_joint
#print axioms E86Root.net_mass
