import BabaiSeressSquareSurgery

/-!
# Doubling the positions in blocks of seven

On a cycle of length `7*q + r`, double the residue modulo seven inside each
complete block and fix the final `r` positions. Only residue three in a full
block and the `r` tail positions can violate the square-conjugation equation.
-/

namespace BabaiSeressOrderThreeShuffle

open Equiv Equiv.Perm Finset
open BabaiSeressSquareSurgery (distance distance_eq_card_filter distance_mul)

/-- Budget for a single cycle of length `n`. -/
def cycleBudget (n : ℕ) : ℕ := n / 7 + n % 7

private def position (n i : ℕ) : ℕ :=
  if i / 7 < n / 7 then 7 * (i / 7) + (2 * (i % 7)) % 7 else i

private theorem position_block {n b z : ℕ} (full : b < n / 7) (hz : z < 7) :
    position n (7 * b + z) = 7 * b + (2 * z) % 7 := by
  simp only [position, show (7 * b + z) / 7 = b by omega,
    show (7 * b + z) % 7 = z by omega, if_pos full]

private theorem position_boundary (n b : ℕ) : position n (7 * b) = 7 * b := by
  simp [position]

private theorem position_cube (n i : ℕ) :
    position n (position n (position n i)) = i := by
  by_cases full : i / 7 < n / 7
  · let b := i / 7
    let z := i % 7
    have hi : i = 7 * b + z := by dsimp [b, z]; omega
    have hz : z < 7 := Nat.mod_lt _ (by decide)
    conv_lhs => rw [hi]
    rw [position_block full hz, position_block full (Nat.mod_lt _ (by decide)),
      position_block full (Nat.mod_lt _ (by decide))]
    have triple : (2 * ((2 * ((2 * z) % 7)) % 7)) % 7 = z := by
      interval_cases z <;> decide
    rw [triple, ← hi]
  · simp [position, full]

private def indexMap {n : ℕ} (i : Fin n) : Fin n :=
  ⟨position n i, by have hi := i.isLt; unfold position; split <;> omega⟩

private def shuffle (n : ℕ) : Perm (Fin n) where
  toFun := indexMap
  invFun i := indexMap (indexMap i)
  left_inv i := Fin.ext (position_cube n i)
  right_inv i := Fin.ext (position_cube n i)

private theorem shuffle_cube (n : ℕ) : shuffle n ^ 3 = 1 := by
  apply Perm.ext
  intro i
  apply Fin.ext
  exact position_cube n i

private def successor (n i : ℕ) : ℕ := if i + 1 = n then 0 else i + 1

private def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨successor n i, by have hi := i.isLt; unfold successor; split <;> omega⟩

private def exception {n : ℕ} (u : Fin (cycleBudget n)) : Fin n :=
  ⟨if u.val < n / 7 then 7 * u.val + 3 else 7 * (n / 7) + (u.val - n / 7), by
    have hu := u.isLt
    unfold cycleBudget at hu
    split <;> omega⟩

private theorem regular_index {n : ℕ} (i : Fin n) (good : ∀ u, exception u ≠ i) :
    i.val / 7 < n / 7 ∧ i.val % 7 ≠ 3 := by
  have hi := i.isLt
  have full : i.val / 7 < n / 7 := by
    by_contra h
    let u : Fin (cycleBudget n) := ⟨n / 7 + (i.val - 7 * (n / 7)), by unfold cycleBudget; omega⟩
    apply good u
    apply Fin.ext
    dsimp [exception, u]
    split <;> omega
  refine ⟨full, ?_⟩
  intro h
  let u : Fin (cycleBudget n) := ⟨i.val / 7, by unfold cycleBudget; omega⟩
  apply good u
  apply Fin.ext
  dsimp [exception, u]
  rw [if_pos full]
  omega

private theorem shuffle_next {n : ℕ} (i : Fin n) (good : ∀ u, exception u ≠ i) :
    shuffle n (next i) = next (next (shuffle n i)) := by
  obtain ⟨full, regular⟩ := regular_index i good
  have hi := i.isLt
  let b := i.val / 7
  let z := i.val % 7
  have hi' : i.val = 7 * b + z := by dsimp [b, z]; omega
  have hz : z < 7 := Nat.mod_lt _ (by decide)
  have hb : 7 * b + 7 ≤ n := by dsimp [b]; omega
  have h3 : z ≠ 3 := regular
  apply Fin.ext
  change position n (successor n i.val) = successor n (successor n (position n i.val))
  rw [hi', position_block full hz]
  unfold successor
  by_cases last : z = 6
  · have boundary : position n (7 * b + 6 + 1) = 7 * b + 6 + 1 := by
      rw [show 7 * b + 6 + 1 = 7 * (b + 1) by omega, position_boundary]
    have zero : position n 0 = 0 := by simpa using position_boundary n 0
    rw [last, show (2 * 6) % 7 = 5 by decide]
    split_ifs <;> omega
  · have hz' : z + 1 < 7 := by omega
    rw [if_neg (by omega), Nat.add_assoc, position_block full hz']
    have jump : (2 * (z + 1)) % 7 = (2 * z) % 7 + 2 := by
      interval_cases z <;> omega
    split_ifs <;> omega

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem distance_right (a b c : Perm X) : distance (a * c) (b * c) = distance a b := by
  unfold distance
  have eq : (a * c)⁻¹ * (b * c) = c⁻¹ * (a⁻¹ * b) * (c⁻¹)⁻¹ := by group
  rw [eq, card_support_conj]

private theorem list_shuffle (l : List X) (hl : l.Nodup) (size : 2 ≤ l.length) :
    ∃ j : Perm X, j ^ 3 = 1 ∧ j.support ⊆ l.formPerm.support ∧
      distance (l.formPerm ^ 2) (j * l.formPerm * j⁻¹) ≤ cycleBudget l.length := by
  let embed : Fin l.length ↪ X := ⟨l.get, List.nodup_iff_injective_get.mp hl⟩
  let j := (shuffle l.length).viaFintypeEmbedding embed
  have onList (i) : j (embed i) = embed (shuffle l.length i) :=
    viaFintypeEmbedding_apply_image _ _ _
  have offList {y} (hy : y ∉ Set.range embed) : j y = y :=
    viaFintypeEmbedding_apply_notMem_range _ _ hy
  have inList {y} : y ∈ Set.range embed ↔ y ∈ l := List.mem_iff_get.symm
  have step (i : Fin l.length) : l.formPerm (embed i) = embed (next i) := by
    change l.formPerm l[i.val] = l[(next i).val]
    rw [l.formPerm_apply_getElem hl]
    congr 1
    have hi := i.isLt
    change (i.val + 1) % l.length = if i.val + 1 = l.length then 0 else i.val + 1
    split <;> rename_i h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  refine ⟨j, ?_, ?_, ?_⟩
  · ext y
    change j (j (j y)) = y
    by_cases hy : y ∈ Set.range embed
    · obtain ⟨i, rfl⟩ := hy
      rw [onList, onList, onList]
      exact congrArg embed (DFunLike.congr_fun (shuffle_cube _) i)
    · rw [offList hy, offList hy, offList hy]
  · intro y hy
    have holds : y ∈ Set.range embed := by
      by_contra outside
      exact (mem_support.mp hy) (offList outside)
    rw [List.support_formPerm_of_nodup l hl (by rintro x rfl; simp at size)]
    exact List.mem_toFinset.mpr (inList.mp holds)
  · rw [← distance_right (l.formPerm ^ 2) (j * l.formPerm * j⁻¹) j]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
    rw [distance_eq_card_filter]
    let bad := univ.image fun u : Fin (cycleBudget l.length) => embed (exception u)
    apply (card_le_card (t := bad) ?_).trans (card_image_le.trans (by simp))
    intro y hy
    by_contra outside
    apply (mem_filter.mp hy).2
    by_cases member : y ∈ Set.range embed
    · obtain ⟨i, rfl⟩ := member
      have good (u) : exception u ≠ i := by
        rintro eq
        exact outside (mem_image.mpr ⟨u, mem_univ _, congrArg embed eq⟩)
      simp only [pow_two, mul_apply, onList, step]
      exact congrArg embed (shuffle_next i good).symm
    · have fixed := List.formPerm_apply_of_notMem (l := l) (fun h => member (inList.mpr h))
      simp only [pow_two, mul_apply, offList member, fixed]

private theorem single (g : Perm X) (hg : g.IsCycle) :
    ∃ j : Perm X, j ^ 3 = 1 ∧ j.support ⊆ g.support ∧
      distance (g ^ 2) (j * g * j⁻¹) ≤ cycleBudget g.support.card := by
  obtain ⟨x, moved, _⟩ := (show ∃ _, _ from hg)
  have orbit := hg.cycleOf_eq moved
  have len : (g.toList x).length = g.support.card := by simp [orbit]
  simpa only [formPerm_toList, orbit, len] using
    list_shuffle (g.toList x) (nodup_toList ..) (len ▸ hg.two_le_card_support)

private theorem even_of_cube {j : Perm X} (cube : j ^ 3 = 1) : j ∈ alternatingGroup X := by
  apply mem_alternatingGroup.mpr
  rcases Int.units_eq_one_or (sign j) with h | h
  · exact h
  · have s := congrArg sign cube
    rw [map_pow, map_one, h] at s
    norm_num at s

/-- A single nontrivial cycle, allowing arbitrary fixed points outside its support. -/
theorem exists_cycle_shuffle (g : Perm X) (hg : g.IsCycle) :
    ∃ j : alternatingGroup X, j ^ 3 = 1 ∧
      distance (g ^ 2) (j.val * g * j.val⁻¹) ≤ cycleBudget g.support.card := by
  obtain ⟨j, cube, _, bound⟩ := single g hg
  exact ⟨⟨j, even_of_cube cube⟩, Subtype.ext cube, bound⟩

private theorem assemble (g : Perm X) :
    ∃ j : Perm X, j ^ 3 = 1 ∧ j.support ⊆ g.support ∧
      distance (g ^ 2) (j * g * j⁻¹) ≤ (g.cycleType.map cycleBudget).sum := by
  induction g using cycle_induction_on with
  | base_one => exact ⟨1, by simp, by simp, by simp [distance]⟩
  | base_cycles g hg => simpa [hg.cycleType] using single g hg
  | induction_disjoint a b hab _ ha hb =>
    obtain ⟨j, hj, sj, dj⟩ := ha
    obtain ⟨k, hk, sk, dk⟩ := hb
    have jk := hab.mono sj sk
    have jb := hab.mono sj (show b.support ≤ b.support from le_rfl)
    have ak := hab.mono (show a.support ≤ a.support from le_rfl) sk
    have central := ((jk.mul_right jb).mul_right jk.inv_right).commute
    have conj : (j * k) * (a * b) * (j * k)⁻¹ = (j * a * j⁻¹) * (k * b * k⁻¹) := by
      calc
        _ = j * (k * a * k⁻¹) * (k * b * k⁻¹) * j⁻¹ := by group
        _ = (j * a * j⁻¹) * (j * (k * b * k⁻¹) * j⁻¹) := by
          rw [ak.symm.commute.mul_inv_cancel]
          group
        _ = _ := by rw [central.mul_inv_cancel]
    refine ⟨j * k, by rw [jk.commute.mul_pow, hj, hk, one_mul], ?_, ?_⟩
    · rw [jk.support_mul, hab.support_mul]
      exact union_subset_union sj sk
    · rw [conj, hab.commute.mul_pow, hab.cycleType_mul, Multiset.map_add, Multiset.sum_add]
      exact (distance_mul ..).trans (Nat.add_le_add dj dk)

/-- Sum the quotient-plus-remainder bounds over the nontrivial cycles. -/
theorem exists_shuffle (g : Perm X) :
    ∃ j : alternatingGroup X, j ^ 3 = 1 ∧
      distance (g ^ 2) (j.val * g * j.val⁻¹) ≤ (g.cycleType.map cycleBudget).sum := by
  obtain ⟨j, cube, _, bound⟩ := assemble g
  exact ⟨⟨j, even_of_cube cube⟩, Subtype.ext cube, bound⟩

/-- Convert the sum of cycle budgets to a linear bound in the total length and cycle count. -/
theorem sum_cycleBudget_bound (s : Multiset ℕ) :
    7 * (s.map cycleBudget).sum ≤ s.sum + 36 * s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have singleBound : 7 * cycleBudget a ≤ a + 36 := by unfold cycleBudget; omega
    omega

/-- Seven times the error is at most the support size plus 36 per nontrivial cycle. -/
theorem exists_shuffle_bound (g : Perm X) :
    ∃ j : alternatingGroup X, j ^ 3 = 1 ∧
      7 * distance (g ^ 2) (j.val * g * j.val⁻¹) ≤ g.support.card + 36 * g.cycleType.card := by
  obtain ⟨j, cube, bound⟩ := exists_shuffle g
  refine ⟨j, cube, (Nat.mul_le_mul_left 7 bound).trans ?_⟩
  simpa only [sum_cycleType] using sum_cycleBudget_bound g.cycleType

private theorem three_cycle_in (s : Finset X) (hs : 2 < s.card) :
    ∃ j : alternatingGroup X, orderOf j = 3 ∧ j.val.support ⊆ s := by
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := two_lt_card_iff.mp hs
  have cycle := isThreeCycle_swap_mul_swap_same ab ac bc
  let j : alternatingGroup X := ⟨swap a b * swap a c, mem_alternatingGroup.mpr cycle.sign⟩
  refine ⟨j, ?_, (support_mul_le _ _).trans ?_⟩
  · exact (Subgroup.orderOf_coe j).symm.trans cycle.orderOf
  · rw [support_swap ab, support_swap ac]
    exact union_subset (insert_subset ha (singleton_subset_iff.mpr hb))
      (insert_subset ha (singleton_subset_iff.mpr hc))

/-- With at least three ambient points the same cycle budget allows order exactly three.
If the block shuffle was the identity, its budget already covers the entire support. -/
theorem exists_exact_order_three (g : Perm X) (size : 3 ≤ Fintype.card X) :
    ∃ j : alternatingGroup X, orderOf j = 3 ∧
      distance (g ^ 2) (j.val * g * j.val⁻¹) ≤ (g.cycleType.map cycleBudget).sum := by
  obtain ⟨j, cube, bound⟩ := exists_shuffle g
  by_cases iden : j = 1
  · subst j
    have covered : g.support.card ≤ (g.cycleType.map cycleBudget).sum := by
      change distance (g ^ 2) ((1 : Perm X) * g * 1⁻¹) ≤ _ at bound
      simpa only [distance, one_mul, inv_one, mul_one,
        show (g ^ 2)⁻¹ * g = g⁻¹ by group, support_inv] using bound
    by_cases large : 2 < g.support.card
    · obtain ⟨k, order, sub⟩ := three_cycle_in g.support large
      refine ⟨k, order, le_trans ?_ covered⟩
      rw [distance_eq_card_filter]
      apply card_le_card
      intro x hx
      by_contra outside
      have fixed := notMem_support.mp outside
      have fixedK := notMem_support.mp (fun h => outside (sub h))
      have fixedInv : k.val⁻¹ x = x := Perm.inv_eq_iff_eq.mpr fixedK.symm
      exact (mem_filter.mp hx).2 (by simp only [pow_two, mul_apply, fixed, fixedK, fixedInv])
    · obtain ⟨k, order, _⟩ := three_cycle_in (univ : Finset X) (by rw [card_univ]; omega)
      have invol : g ^ 2 = 1 := by
        by_cases trivial : g = 1
        · simp [trivial]
        · have two := two_le_card_support_of_ne_one trivial
          obtain ⟨a, b, _, rfl⟩ := card_support_eq_two.mp (show g.support.card = 2 by omega)
          simp [pow_two]
      refine ⟨k, order, ?_⟩
      simpa only [invol, distance, inv_one, one_mul, card_support_conj] using covered
  · exact ⟨j, orderOf_eq_prime cube iden, bound⟩

end BabaiSeressOrderThreeShuffle
