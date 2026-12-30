import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

/-!
# A conjugate near the square of a permutation

On an even cycle, list the even positions first and then the odd positions.
The resulting cycle follows the square except at the ends of the two lists.
Odd cycles need no surgery. An even cycle also supplies an odd centralizer
element, so the conjugator can be chosen even. If all cycles are odd, a swap
of neighboring points can correct the conjugator's parity at a cost of three.
-/

namespace BabaiSeressSquareSurgery

open Equiv Equiv.Perm Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Number of even cycles, counting multiplicities. -/
def evenCycles (g : Perm X) : ℕ := (g.cycleType.filter Even).card

/-- Unnormalized Hamming distance. -/
def distance (a b : Perm X) : ℕ := (a⁻¹ * b).support.card

theorem distance_eq_card_filter (a b : Perm X) :
    distance a b = (univ.filter fun x => a x ≠ b x).card := by
  unfold distance
  congr 1
  ext x
  simp only [mem_support, mem_filter, mem_univ, true_and, mul_apply, ne_eq, Perm.inv_eq_iff_eq]
  exact not_congr eq_comm

theorem distance_mul (a b c d : Perm X) :
    distance (a * c) (b * d) ≤ distance a b + distance c d := by
  have factor : (a * c)⁻¹ * (b * d) = (c⁻¹ * (a⁻¹ * b) * c) * (c⁻¹ * d) := by group
  unfold distance
  rw [factor]
  exact ((card_le_card (support_mul_le _ _)).trans (card_union_le _ _)).trans_eq
    (congrArg (· + (c⁻¹ * d).support.card)
      (by simpa using (card_support_conj (σ := c⁻¹) (τ := a⁻¹ * b))))

private def position (k i : ℕ) : ℕ :=
  if i < k then 2 * i else 2 * (i - k) + 1

private theorem even_list_surgery (l : List X) (hl : l.Nodup) (k : ℕ)
    (hk : 0 < k) (hlen : l.length = 2 * k) :
    ∃ q : Perm X, q.IsCycle ∧ q.support = l.formPerm.support ∧
      distance (l.formPerm ^ 2) q ≤ 2 := by
  let index (i : Fin l.length) : Fin l.length :=
    ⟨position k i, by have := i.isLt; dsimp [position]; split <;> omega⟩
  have inj : Function.Injective index := by
    intro i j eq
    have hij := congrArg Fin.val eq
    change position k i = position k j at hij
    apply Fin.ext
    unfold position at hij
    split at hij <;> split at hij <;> omega
  let r := List.ofFn fun i => l.get (index i)
  have hr : r.Nodup := List.nodup_ofFn.mpr ((List.nodup_iff_injective_get.mp hl).comp inj)
  have len : r.length = l.length := List.length_ofFn
  have same (x : X) : x ∈ r ↔ x ∈ l := by
    change x ∈ List.ofFn _ ↔ _
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      exact List.get_mem ..
    · intro hx
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
      obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp inj) i
      exact ⟨j, by simpa [hj] using hi⟩
  have supp (s : List X) (hs : s.Nodup) (ls : 2 ≤ s.length) :
      s.formPerm.support = s.toFinset :=
    List.support_formPerm_of_nodup _ hs (by rintro x rfl; simp at ls)
  refine ⟨r.formPerm, List.isCycle_formPerm hr (by omega), ?_, ?_⟩
  · rw [supp r hr (by omega), supp l hl (by omega)]
    ext x
    simpa using same x
  · let ends : Finset X := {r[k - 1]'(by omega), r[l.length - 1]'(by omega)}
    rw [distance_eq_card_filter]
    apply (card_le_card (t := ends) ?_).trans
      ((card_insert_le ..).trans (by simp))
    intro x hx
    have bad := (mem_filter.mp hx).2
    by_contra outside
    apply bad
    by_cases member : x ∈ r
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
      have notEnd (j : ℕ) (hj : j < r.length) (hm : r[j] ∈ ends) : i.val ≠ j := by
        rintro eq
        apply outside
        simpa [List.get_eq_getElem, eq] using hm
      have first := notEnd (k - 1) (by omega) (by simp [ends])
      have last := notEnd (l.length - 1) (by omega) (by simp [ends])
      have hi := i.isLt
      have next : i.val + 1 < r.length := by omega
      have jump : position k (i.val + 1) = position k i + 2 := by
        unfold position
        split <;> split <;> omega
      have room : position k i + 2 < l.length := by
        unfold position
        split <;> omega
      have get (j : ℕ) (hj : j < r.length) :
          r[j] = l[position k j]'(by exact (index ⟨j, len ▸ hj⟩).isLt) := by
        simp [r, index, List.get_eq_getElem]
      rw [List.get_eq_getElem, r.formPerm_apply_lt_getElem hr i next, get, get, pow_two, mul_apply,
        l.formPerm_apply_lt_getElem hl _ (by omega), l.formPerm_apply_lt_getElem hl _ (by omega)]
      congr 1
      omega
    · have absent : x ∉ l := fun hx => member ((same x).mpr hx)
      simp [pow_two, mul_apply, List.formPerm_apply_of_notMem, member, absent]

private theorem surgery (g : Perm X) :
    ∃ q : Perm X, q.support = g.support ∧ q.cycleType = g.cycleType ∧
      distance (g ^ 2) q ≤ 2 * evenCycles g := by
  induction g using cycle_induction_on with
  | base_one => exact ⟨1, rfl, rfl, by simp [distance, evenCycles]⟩
  | base_cycles g hg =>
    by_cases even : Even g.support.card
    · obtain ⟨k, hk⟩ := even
      obtain ⟨x, moved, _⟩ := (show ∃ _, _ from hg)
      have orbit := hg.cycleOf_eq moved
      have len : (g.toList x).length = g.support.card := by simp [orbit]
      have size := hg.two_le_card_support
      obtain ⟨q, hq, hs, hd⟩ := even_list_surgery (g.toList x) (nodup_toList ..) k
        (by omega) (by omega)
      rw [formPerm_toList, orbit] at hs hd
      refine ⟨q, hs, by rw [hq.cycleType, hg.cycleType, hs], ?_⟩
      simpa [evenCycles, hg.cycleType, Multiset.filter_singleton,
        show Even g.support.card from ⟨k, hk⟩] using hd
    · have cop : Nat.Coprime 2 (orderOf g) := by
        rw [hg.orderOf]
        exact (Nat.not_even_iff_odd.mp even).coprime_two_left
      have square := hg.pow_iff.mpr cop
      obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (x := g) cop
      have sub := support_pow_le (g ^ 2) m
      rw [hm] at sub
      have hs := Finset.Subset.antisymm (support_pow_le g 2) sub
      exact ⟨g ^ 2, hs, by rw [square.cycleType, hg.cycleType, hs], by simp [distance]⟩
  | induction_disjoint a b hab _ ha hb =>
    obtain ⟨c, sc, tc, dc⟩ := ha
    obtain ⟨d, sd, td, dd⟩ := hb
    have hcd : Equiv.Perm.Disjoint c d := disjoint_iff_disjoint_support.mpr
      (by rw [sc, sd]; exact hab.disjoint_support)
    refine ⟨c * d, by rw [hcd.support_mul, hab.support_mul, sc, sd],
      by rw [hcd.cycleType_mul, hab.cycleType_mul, tc, td], ?_⟩
    rw [hab.commute.mul_pow, evenCycles, hab.cycleType_mul, Multiset.filter_add,
      Multiset.card_add, Nat.mul_add]
    exact (distance_mul ..).trans (Nat.add_le_add dc dd)

/-- A conjugate of `g` differs from its square on at most two inputs per even cycle. -/
theorem exists_conjugator (g : Perm X) :
    ∃ h : Perm X, distance (g ^ 2) (h * g * h⁻¹) ≤ 2 * evenCycles g := by
  obtain ⟨q, _, type_eq, bound⟩ := surgery g
  obtain ⟨h, eq⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr type_eq.symm)
  exact ⟨h, eq ▸ bound⟩

/-- An odd element centralizing `g` allows either parity for the conjugator. -/
theorem exists_even_conjugator_of_odd_centralizer (g c : Perm X)
    (hc : Commute c g) (odd : sign c = -1) :
    ∃ h : alternatingGroup X, distance (g ^ 2) (h.val * g * h.val⁻¹) ≤ 2 * evenCycles g := by
  obtain ⟨h, bound⟩ := exists_conjugator g
  rcases Int.units_eq_one_or (sign h) with plus | minus
  · exact ⟨⟨h, mem_alternatingGroup.mpr plus⟩, bound⟩
  · refine ⟨⟨h * c, mem_alternatingGroup.mpr (by simp [minus, odd])⟩, ?_⟩
    change distance _ ((h * c) * g * (h * c)⁻¹) ≤ _
    have eq : (h * c) * g * (h * c)⁻¹ = h * (c * g * c⁻¹) * h⁻¹ := by group
    rwa [eq, hc.mul_inv_cancel]

/-- In the presence of an even cycle the two-per-cycle bound holds in the alternating group. -/
theorem exists_even_conjugator_of_even_cycle (g : Perm X) (hg : 0 < evenCycles g) :
    ∃ h : alternatingGroup X, distance (g ^ 2) (h.val * g * h.val⁻¹) ≤ 2 * evenCycles g := by
  obtain ⟨n, hn⟩ := Multiset.card_pos_iff_exists_mem.mp hg
  obtain ⟨hn, even⟩ := Multiset.mem_filter.mp hn
  rw [cycleType_def] at hn
  obtain ⟨c, member, size⟩ := Multiset.mem_map.mp hn
  change c ∈ g.cycleFactorsFinset at member
  change c.support.card = n at size
  apply exists_even_conjugator_of_odd_centralizer g c (self_mem_cycle_factors_commute member)
  rw [(mem_cycleFactorsFinset_iff.mp member).1.sign, size, even.neg_one_pow]

private theorem distance_swap_neighbor (q : Perm X) (x : X) :
    distance q (swap x (q x) * q * swap x (q x)) ≤ 3 := by
  rw [distance_eq_card_filter]
  have pair := card_insert_le (q x) ({q⁻¹ x} : Finset X)
  rw [card_singleton] at pair
  apply (card_le_card (t := {x, q x, q⁻¹ x}) ?_).trans
    ((card_insert_le ..).trans (by omega))
  intro y hy
  by_contra outside
  simp only [mem_insert, mem_singleton, not_or] at outside
  obtain ⟨hyx, hyq, hyinv⟩ := outside
  have hqy : q y ≠ x := fun he => hyinv (Perm.inv_eq_iff_eq.mpr he.symm).symm
  apply (mem_filter.mp hy).2
  rw [mul_apply, mul_apply, swap_apply_of_ne_of_ne hyx hyq,
    swap_apply_of_ne_of_ne hqy (fun he => hyx (q.injective he))]

/-- With only odd cycles, an even conjugator can always achieve distance at most three. -/
theorem exists_even_conjugator_of_no_even_cycle (g : Perm X) (hg : evenCycles g = 0) :
    ∃ h : alternatingGroup X, distance (g ^ 2) (h.val * g * h.val⁻¹) ≤ 3 := by
  by_cases trivial : g = 1
  · subst g
    exact ⟨1, by simp [distance]⟩
  obtain ⟨h, bound⟩ := exists_conjugator g
  rw [hg, Nat.mul_zero, Nat.le_zero, distance_eq_card_filter, card_eq_zero] at bound
  have eq : g ^ 2 = h * g * h⁻¹ := by
    ext y
    by_contra diff
    have hy : y ∈ univ.filter (fun z => (g ^ 2) z ≠ (h * g * h⁻¹) z) :=
      mem_filter.mpr ⟨mem_univ y, diff⟩
    rw [bound] at hy
    exact notMem_empty _ hy
  rcases Int.units_eq_one_or (sign h) with plus | minus
  · refine ⟨⟨h, mem_alternatingGroup.mpr plus⟩, ?_⟩
    change distance (g ^ 2) (h * g * h⁻¹) ≤ 3
    rw [← eq, distance, inv_mul_cancel]
    simp
  · let q := h * g * h⁻¹
    obtain ⟨x, moved⟩ : ∃ x, q x ≠ x := by
      by_contra! fixed
      have hq : q = 1 := Perm.ext fixed
      apply trivial
      calc
        g = h⁻¹ * q * h := by dsimp [q]; group
        _ = 1 := by simp [hq]
    let s := swap x (q x)
    refine ⟨⟨s * h, mem_alternatingGroup.mpr (by simp [s, sign_swap moved.symm, minus])⟩, ?_⟩
    change distance (g ^ 2) ((s * h) * g * (s * h)⁻¹) ≤ 3
    have adjust : (s * h) * g * (s * h)⁻¹ = s * q * s⁻¹ := by dsimp [q]; group
    rw [adjust, eq]
    simpa [s, q] using distance_swap_neighbor q x

/-- The parity correction costs at most three when the number of even cycles is zero. -/
theorem exists_even_conjugator (g : Perm X) :
    ∃ h : alternatingGroup X, distance (g ^ 2) (h.val * g * h.val⁻¹) ≤
      if evenCycles g = 0 then 3 else 2 * evenCycles g := by
  by_cases zero : evenCycles g = 0
  · simpa only [if_pos zero] using exists_even_conjugator_of_no_even_cycle g zero
  · simpa only [if_neg zero] using exists_even_conjugator_of_even_cycle g (Nat.pos_of_ne_zero zero)

end BabaiSeressSquareSurgery
