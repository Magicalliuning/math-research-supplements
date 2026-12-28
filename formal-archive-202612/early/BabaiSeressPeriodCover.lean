import BabaiSeressElementOrder
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

/-!
# 控制大部分点的周期

给定原字长 `K` 的置换 `g`，在若干点上知道的循环长度可以用其乘积 `E`
同时消去。如果这些点至少占四分之三，且 `g^E ≠ 1`，这个幂就是小支撑词。
若 `g^E = 1` 而 `orderOf g > n^4`，则元素阶引理给出另一个非恒等幂，
指数也至多为 `E`。所以只要 `orderOf g > n^4`，其余四分之一点上的循环
无论有多长，都不需要计入幂指数。
-/

namespace BabaiSeressPeriodCover

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressElementOrder
  BabaiSeressQuarterSupport

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem short_power_from_cover (p : Perm X) (hn : 0 < Fintype.card X) {E : ℕ} (pos : 0 < E)
    (cover : 4*(p^E).support.card ≤ Fintype.card X)
    (gap : p^E ≠ 1 ∨ Fintype.card X^4 < orderOf p) :
    ∃ e ≤ E, p^e ≠ 1 ∧ 4*(p^e).support.card ≤ Fintype.card X := by
  by_cases eq : p^E = 1
  · have order := Nat.le_of_dvd pos (orderOf_dvd_of_pow_eq_one eq)
    have large := gap.resolve_left (not_not_intro eq)
    obtain ⟨e, he, ne, small⟩ := sparse_power p hn large
    exact ⟨e, he.trans order, ne, small⟩
  · exact ⟨E, le_rfl, eq, cover⟩

/-- A fixed number of distinct lengths suffices, independently of their
multiplicities and of the periods on the uncovered points. -/
theorem small_support_of_few_periods_or_surviving_power {S : Set (alternatingGroup X)} {K : ℕ}
    (hn : 0 < Fintype.card X) (g : alternatingGroup X) (hg : Short S K g)
    (lengths : Finset ℕ) (legit : ∀ j ∈ lengths, 0 < j ∧ j ≤ Fintype.card X)
    (covered : 4*(univ.filter fun x : X =>
      Function.minimalPeriod ((g : Perm X) : X → X) x ∉ lengths).card ≤ Fintype.card X)
    (gap : (g : Perm X)^(∏ j ∈ lengths, j) ≠ 1 ∨ Fintype.card X^4 < orderOf (g : Perm X)) :
    ∃ h : alternatingGroup X, h ≠ 1 ∧ Short S (K*Fintype.card X^lengths.card) h ∧
      4*(h : Perm X).support.card ≤ Fintype.card X := by
  classical
  let E := ∏ j ∈ lengths, j
  have ep : 0 < E := Finset.prod_pos (fun j hj => (legit j hj).1)
  have bound : E ≤ Fintype.card X^lengths.card := by
    simpa [E] using Finset.prod_le_prod' (s := lengths) (fun j hj => (legit j hj).2)
  have sub : ((g : Perm X)^E).support ⊆ univ.filter (fun x : X =>
      Function.minimalPeriod ((g : Perm X) : X → X) x ∉ lengths) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, fun hj => mem_support.mp hx ?_⟩
    have dv : Function.minimalPeriod ((g : Perm X) : X → X) x ∣ E :=
      Finset.dvd_prod_of_mem (fun j : ℕ => j) hj
    have hw := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr dv
    rw [Equiv.Perm.coe_pow]
    exact hw
  have cover := (Nat.mul_le_mul_left 4 (card_le_card sub)).trans covered
  obtain ⟨e, he, ne, small⟩ := short_power_from_cover (g : Perm X) hn ep cover gap
  have powers (t : ℕ) : Short S (K*t) (g^t) := by
    induction t with
    | zero => intro x; simp
    | succ t ih => simpa [pow_succ, Nat.mul_succ] using short_mul ih hg
  exact ⟨g^e, fun eq => ne (congrArg Subtype.val eq),
    short_mono (Nat.mul_le_mul_left _ (he.trans bound)) (powers _), small⟩

theorem small_support_of_few_periods {S : Set (alternatingGroup X)} {K : ℕ}
    (hn : 0 < Fintype.card X) (g : alternatingGroup X) (hg : Short S K g)
    (lengths : Finset ℕ) (legit : ∀ j ∈ lengths, 0 < j ∧ j ≤ Fintype.card X)
    (covered : 4*(univ.filter fun x : X =>
      Function.minimalPeriod ((g : Perm X) : X → X) x ∉ lengths).card ≤ Fintype.card X)
    (large : Fintype.card X^4 < orderOf (g : Perm X)) :
    ∃ h : alternatingGroup X, h ≠ 1 ∧ Short S (K*Fintype.card X^lengths.card) h ∧
      4*(h : Perm X).support.card ≤ Fintype.card X :=
  small_support_of_few_periods_or_surviving_power hn g hg lengths legit covered (Or.inr large)

/-- A marked prime cycle survives even when the total order is small. -/
theorem small_support_of_marked_period {S : Set (alternatingGroup X)} {K : ℕ}
    (g : alternatingGroup X) (hg : Short S K g) (x : X) {p : ℕ} (hp : p.Prime)
    (mark : Function.minimalPeriod ((g : Perm X) : X → X) x = p)
    (lengths : Finset ℕ) (legit : ∀ j ∈ lengths, 0 < j ∧ j ≤ Fintype.card X)
    (avoid : ∀ j ∈ lengths, ¬p ∣ j)
    (covered : 4*(univ.filter fun y : X =>
      Function.minimalPeriod ((g : Perm X) : X → X) y ∉ lengths).card ≤ Fintype.card X) :
    ∃ h : alternatingGroup X, h ≠ 1 ∧ Short S (K*Fintype.card X^lengths.card) h ∧
      4*(h : Perm X).support.card ≤ Fintype.card X := by
  apply small_support_of_few_periods_or_surviving_power
    (Fintype.card_pos_iff.mpr ⟨x⟩) g hg lengths legit covered
  left
  intro eq
  have fixed := congrArg (fun f : Perm X => f x) eq
  change ((g : Perm X) ^ (∏ j ∈ lengths, j)) x = x at fixed
  rw [Equiv.Perm.coe_pow] at fixed
  have dv := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
    (show Function.IsPeriodicPt ((g : Perm X) : X → X) _ x from fixed)
  rw [mark] at dv
  obtain ⟨j, hj, dj⟩ := (hp.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp dv
  exact avoid j hj dj

/-- The only cost of prescribing an invariant labelled set of `k` points
is the diameter of its tuple orbit. The complement action is unrestricted. -/
theorem short_prescribed_action {S : Set (alternatingGroup X)} (gen : Subgroup.closure S = ⊤)
    {k : ℕ} (v : Fin k → X) (u : alternatingGroup X) :
    ∃ g : alternatingGroup X, Short S (Fintype.card X^k) g ∧
      ∀ i, (g : Perm X) (v i) = (u : Perm X) (v i) := by
  obtain ⟨g, cost, hit⟩ := short_transporter gen v u
  exact ⟨g, by simpa using cost, fun i => congrFun hit i⟩

end BabaiSeressPeriodCover

#print axioms BabaiSeressPeriodCover.small_support_of_few_periods
#print axioms BabaiSeressPeriodCover.small_support_of_marked_period
#print axioms BabaiSeressPeriodCover.short_prescribed_action
