import BabaiSeressDiameterTransfer

/-!
# 由支撑交集控制非平凡交换子

记 `I = supp p ∩ supp q`。如果 `p (q x) ≠ q (p x)`，则 `x, p x, q x`
中至少有一个属于 `I`。把这些输入点沿 `q*p` 搬运，便得到交换子的支撑界。
当 `q` 把 `p` 的一个支撑点送出支撑时，交换子必定非平凡。
-/

namespace BabaiSeressSupportReduction

open Equiv Equiv.Perm BabaiSeressDiameterTransfer

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem overlap_witness (p q : Perm X) (x : X) (hne : p (q x) ≠ q (p x)) :
    x ∈ p.support ∩ q.support ∨
    p x ∈ p.support ∩ q.support ∨ q x ∈ p.support ∩ q.support := by
  by_cases hp : x ∈ p.support
  · by_cases hq : x ∈ q.support
    · exact Or.inl (Finset.mem_inter.mpr ⟨hp, hq⟩)
    · right; left
      refine Finset.mem_inter.mpr ⟨p.apply_mem_support.mpr hp, ?_⟩
      rw [mem_support]
      rw [notMem_support.mp hq] at hne
      exact Ne.symm hne
  · have px := notMem_support.mp hp
    right; right
    refine Finset.mem_inter.mpr ⟨?_, q.apply_mem_support.mpr ?_⟩
    · simpa [mem_support, px] using hne
    · by_contra hq
      exact hne (by rw [notMem_support.mp hq, px, notMem_support.mp hq])

theorem card_support_commutator_le (p q : Perm X) :
    (p*q*p⁻¹*q⁻¹).support.card ≤ 3 * (p.support ∩ q.support).card := by
  let I := p.support ∩ q.support
  let T := I ∪ I.map p⁻¹.toEmbedding ∪ I.map q⁻¹.toEmbedding
  have sub : (p*q*p⁻¹*q⁻¹).support ⊆ T.map (q*p).toEmbedding := by
    intro y hy
    let x := p⁻¹ (q⁻¹ y)
    have yx : q (p x) = y := by simp [x]
    have ne : p (q x) ≠ q (p x) := by
      rw [yx]
      exact mem_support.mp hy
    refine Finset.mem_map.mpr ⟨x, ?_, yx⟩
    rcases overlap_witness p q x ne with hx | hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨p x, hx, p.symm_apply_apply x⟩))
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨q x, hx, q.symm_apply_apply x⟩)
  calc
    _ ≤ (T.map (q*p).toEmbedding).card := Finset.card_le_card sub
    _ = T.card := Finset.card_map _
    _ ≤ (I ∪ I.map p⁻¹.toEmbedding).card + (I.map q⁻¹.toEmbedding).card :=
      Finset.card_union_le ..
    _ ≤ (I.card + (I.map p⁻¹.toEmbedding).card) + (I.map q⁻¹.toEmbedding).card :=
      Nat.add_le_add_right (Finset.card_union_le ..) _
    _ = _ := by simp [I]; omega

theorem commutator_ne_one_of_exits {p q : Perm X} {z : X}
    (hz : z ∈ p.support) (hout : q z ∉ p.support) : p*q*p⁻¹*q⁻¹ ≠ 1 := by
  intro eq
  have comm : Commute q p := by
    change q * p = p * q
    calc
      q * p = (p*q*p⁻¹*q⁻¹) * q * p := by rw [eq, one_mul]
      _ = p * q := by group
  exact hout ((mem_support_iff_of_commute comm z).mpr hz)

/-- The same transporter supplies the support intersection, the outside point
and the word-length bound, all for one commutator. -/
theorem short_nontrivial_commutator {S : Set (alternatingGroup X)}
    {K L : ℕ} {p h : alternatingGroup X} (hp : Short S K p) (hh : Short S L h)
    (a : X) (hin : (h : Perm X) a ∈ (p : Perm X).support)
    (hout : (h : Perm X) ((p : Perm X) a) ∉ (p : Perm X).support) :
    ∃ c : alternatingGroup X, c ≠ 1 ∧ Short S (4*K+4*L) c ∧
      (c : Perm X).support.card ≤
        3 * ((p : Perm X).support ∩ (p : Perm X).support.map (h : Perm X).toEmbedding).card := by
  let q := h * p * h⁻¹
  have hq : Short S (L+K+L) q := short_mul (short_mul hh hp) (short_inv hh)
  refine ⟨p*q*p⁻¹*q⁻¹, ?_, ?_, ?_⟩
  · intro eq
    apply commutator_ne_one_of_exits hin (q := (q : Perm X)) _ (congrArg Subtype.val eq)
    simpa [q, mul_apply] using hout
  · convert short_mul (short_mul (short_mul hp hq) (short_inv hp)) (short_inv hq) using 1
    omega
  · have bound := card_support_commutator_le (p : Perm X) (q : Perm X)
    simpa [q, support_conj] using bound

end BabaiSeressSupportReduction
