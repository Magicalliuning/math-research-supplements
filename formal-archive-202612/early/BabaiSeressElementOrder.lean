import BabaiSeressQuarterSupport
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Nat.Factorization.Basic

/-!
# 元素阶与小支撑幂

Babai–Seress 的元素阶引理见 https://arxiv.org/abs/1401.0489 。
若一个置换的阶 `M` 大于 `n^d`，可以在 `M / p` 这些指数中选到非恒等的小支撑幂，
其中 `p` 遍历 `M` 的素因子。这里用整数整除代替对数，并在最后计回原生成集的词长。

对于充分大的 `n`，群内确有 `n^4 < M ≤ n^5` 的元素。取
`t = 12 * ⌊n/240⌋`，做五个不交的奇循环，长度为 `1+i*t`，`i=1,…,5`。
这些长度之和为 `5+15*t ≤ n`。两者的公因子与 `t` 互素且整除 `|i-j|*t`，
而 `|i-j|` 整除 `12`，故五个长度两两互素。其乘积至少 `120*t^5`，
对充分大的 `n` 超过 `n^4`。这里的存在性是书面构造。下方 Lean 定理从一个
给定的短词出发；在任意生成集内达到这个阶区间仍需证明。
-/

namespace BabaiSeressElementOrder

open Finset Equiv Equiv.Perm BabaiSeressDiameterTransfer BabaiSeressQuarterSupport

theorem valuation_on_moved {r M p : ℕ} (r0 : r ≠ 0) (M0 : M ≠ 0)
    (dv : r ∣ M) (moves : ¬ r ∣ M/p) : r.factorization p = M.factorization p := by
  obtain ⟨b, h⟩ := dv
  have b0 : b ≠ 0 := by rintro rfl; simp_all
  have prime_nonzero : p ≠ 0 := by rintro rfl; simp at moves
  have ndv : ¬p ∣ b := by
    rintro ⟨c, hc⟩
    apply moves
    refine ⟨c, ?_⟩
    rw [h, hc, mul_left_comm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero prime_nonzero)]
  rw [h, Nat.factorization_mul r0 b0, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd ndv,
    add_zero]

/-- Each point contributes the valuations of its cycle length to the product.
If every prime test moves too many points, this product is impossibly large. -/
private theorem sparse_test {X : Type*} [Fintype X] {M d : ℕ} (hn : 0 < Fintype.card X)
    (M0 : M ≠ 0) (r : X → ℕ) (positive : ∀ x, r x ≠ 0)
    (dv : ∀ x, r x ∣ M) (bounded : ∀ x, r x ≤ Fintype.card X)
    (large : Fintype.card X^d < M) :
    ∃ p ∈ M.primeFactors, d*(univ.filter fun x => ¬r x ∣ M/p).card ≤ Fintype.card X := by
  classical
  by_contra! bad
  let N := Fintype.card X
  let H := ∏ x, r x
  have H0 : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => positive x
  have div : M^N ∣ H^d := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ M0) (pow_ne_zero _ H0)).mp
    intro p
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ M.primeFactors
    · let F := univ.filter fun x => ¬r x ∣ M/p
      have eq (x) (hx : x ∈ F) := valuation_on_moved (positive x) M0 (dv x) (mem_filter.mp hx).2
      have sum_bound : F.card*M.factorization p ≤ H.factorization p := by
        dsimp [H]
        rw [Nat.factorization_prod (fun x _ => positive x), Finsupp.finsetSum_apply]
        calc
          _ = ∑ x ∈ F, (r x).factorization p := by
            simp_rw [sum_congr rfl eq]; simp
          _ ≤ ∑ x, (r x).factorization p := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      calc
        _ ≤ (d*F.card)*M.factorization p := Nat.mul_le_mul_right _ (bad p hp).le
        _ ≤ d*H.factorization p := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ sum_bound
    · have z : M.factorization p = 0 := Finsupp.notMem_support_iff.mp
        (show p ∉ M.factorization.support by simpa using hp)
      simp [z]
  have maxH : H ≤ N^N := by
    simpa [H, N] using Finset.prod_le_prod' (s := (univ : Finset X)) (fun x _ => bounded x)
  have upper : M^N ≤ (N^d)^N := calc
    _ ≤ H^d := Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero H0) _) div
    _ ≤ (N^N)^d := Nat.pow_le_pow_left maxH _
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm N d]
  exact (Nat.not_lt_of_ge upper) (Nat.pow_lt_pow_left large (Nat.ne_of_gt hn))

theorem sparse_power {X : Type*} [Fintype X] [DecidableEq X] (g : Perm X) {d : ℕ}
    (hn : 0 < Fintype.card X) (large : Fintype.card X^d < orderOf g) :
    ∃ e ≤ orderOf g, g^e ≠ 1 ∧ d*(g^e).support.card ≤ Fintype.card X := by
  classical
  let r (x : X) := Function.minimalPeriod (g : X → X) x
  have test (x : X) (t : ℕ) : r x ∣ t ↔ (g^t) x = x := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    change (g : X → X)^[t] x = x ↔ (g^t) x = x
    rw [Equiv.Perm.coe_pow]
  have dv (x : X) : r x ∣ orderOf g := (test x _).mpr (by simp)
  have Mpos := orderOf_pos g
  obtain ⟨p, hp, bound⟩ := sparse_test hn Mpos.ne' r
    (fun x eq => Mpos.ne' (by simpa [eq] using dv x))
    dv (fun _ => Function.minimalPeriod_le_card) large
  have prime := Nat.prime_of_mem_primeFactors hp
  have pm := Nat.dvd_of_mem_primeFactors hp
  let e := orderOf g / p
  have elt : e < orderOf g := Nat.div_lt_self Mpos prime.one_lt
  have ep : 0 < e := Nat.div_pos (Nat.le_of_dvd Mpos pm) prime.pos
  refine ⟨e, elt.le, fun eq => (Nat.not_le_of_lt elt) (Nat.le_of_dvd ep
    (orderOf_dvd_of_pow_eq_one eq)), ?_⟩
  have sets : (g^e).support = univ.filter (fun x => ¬r x ∣ e) := by
    ext x
    simp [mem_support, test]
  rwa [sets]

theorem diameter_of_medium_order {X : Type*} [Fintype X] [DecidableEq X]
    {S : Set (alternatingGroup X)} (gen : Subgroup.closure S = ⊤)
    (hn : 400 ≤ Fintype.card X) {K : ℕ} (p : alternatingGroup X) (hp : Short S K p)
    (lo : Fintype.card X^4 < orderOf (p : Perm X)) (hi : orderOf (p : Perm X) ≤ Fintype.card X^5) :
    (BabaiSeressConjectures.cayleyGraph S).diam ≤ Fintype.card X *
      (4*(K*Fintype.card X^5 + 2*(2*Fintype.card X^6 + Fintype.card X^3)) *
        Fintype.card X^12 + 2*Fintype.card X^3) := by
  obtain ⟨e, he, ne, small⟩ := sparse_power (p : Perm X) (by omega) lo
  have powers (t : ℕ) : Short S (K*t) (p^t) := by
    induction t with
    | zero => intro x; simp
    | succ t ih => simpa [pow_succ, Nat.mul_succ] using short_mul ih hp
  have cost : Short S (K*Fintype.card X^5) (p^e) :=
    short_mono (Nat.mul_le_mul_left K (he.trans hi)) (powers e)
  obtain ⟨c, hc, cc⟩ := three_cycle_of_quarter_support gen hn (p^e) cost
    (fun eq => ne (congrArg Subtype.val eq)) small
  apply (diameter_of_one_short_three_cycle gen (by omega) hc cc).trans
  gcongr
  exact Finset.card_le_univ _

end BabaiSeressElementOrder

#print axioms BabaiSeressElementOrder.sparse_power
#print axioms BabaiSeressElementOrder.diameter_of_medium_order
