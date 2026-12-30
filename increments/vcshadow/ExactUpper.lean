import UpperLiftCount

/-!
# At a pair inside a larger member, an exact exchange must be large

The exchange support contains the entire member apart from the two
endpoints. The rank must be strictly larger than this remainder, since
any shorter exchange layer would give a proper submember.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k m : ℕ} {x y : α} {A : Finset α}

theorem exchange_rank (h : ExactSwap k F x y) (hk : 1 ≤ k)
    (hac : IsAC F) (hl : Large (k+1) F) (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A)
    {s : ℕ} {W : Finset α} (he : twins x y F = W.powersetCard s) :
    A.card ≤ s+1 := by
  have hyx := (mem_nbr.mp h.edge).1
  let U := (A.erase x).erase y
  have hsub : U ⊆ W := by
    intro i hi
    obtain ⟨hiy,hi'⟩ := mem_erase.mp hi
    obtain ⟨hix,hia⟩ := mem_erase.mp hi'
    have hh := h.in_support hk hl (in_pair.mpr ⟨A,ha,hx,hy,hia⟩) hix hiy
    obtain ⟨T,ht,hit⟩ := mem_used.mp hh
    rw [he] at ht
    exact (mem_powersetCard.mp ht).1 hit
  have hlower : U.card < s := by
    by_contra! hlarge
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hlarge
    have hmem : T ∈ twins x y F :=
      he.symm ▸ mem_powersetCard.mpr ⟨ht.trans hsub,hc⟩
    obtain ⟨_,hyt,hf,_⟩ := twins_lift hac hmem
    have hh := hac _ hf _ ha (insert_subset_iff.mpr
      ⟨hx,ht.trans ((erase_subset _ _).trans (erase_subset _ _))⟩)
    exact hyt ((mem_insert.mp (hh.symm.subset hy)).resolve_left hyx)
  have hcount : U.card + 2 = A.card := by
    unfold U
    have h1 := card_erase_add_one (mem_erase.mpr ⟨hyx,hy⟩ : y ∈ A.erase x)
    have h2 := card_erase_add_one hx
    omega
  omega

theorem exchange_cost (h : ExactSwap k F x y) (hk : 1 ≤ k)
    (hac : IsAC F) (hl : Large (k+1) F) (ha : A ∈ upper m F) (hx : x ∈ A) (hy : y ∈ A) :
    2 * ((A.card - 1 + k).choose k) ≤ (upper m F).card := by
  obtain ⟨s,W,hs,hw,he⟩ := h.full
  obtain ⟨ha',hma⟩ := upper_iff.mp ha
  have hsize := exchange_rank h hk hac hl ha' hx hy he
  have hsub : W.powersetCard s ⊆ upper (m-1) (twins x y F) := by
    intro T ht
    exact upper_iff.mpr ⟨he.symm ▸ ht,by have := (mem_powersetCard.mp ht).2;omega⟩
  have hle := card_le_card hsub
  rw [card_powersetCard,hw,Nat.choose_symm_add] at hle
  exact (Nat.mul_le_mul_left 2 ((Nat.choose_le_choose k (by omega : A.card-1+k ≤ s+k)).trans
    hle)).trans (count_upper_twins hac x y)

theorem exchange_min_cost (h : ExactSwap k F x y) (hk : 1 ≤ k)
    (hac : IsAC F) (hl : Large (k+1) F) (hdm : k+1 < m)
    (ha : A ∈ upper m F) (hx : x ∈ A) (hy : y ∈ A) :
    2 * (m+1) ≤ (upper m F).card := by
  have h1 := exchange_cost h hk hac hl ha hx hy
  have h2 := (upper_iff.mp ha).2
  have h3 := choose_floor hk (by omega : 1+k ≤ A.card-1+k)
  rw [Nat.choose_one_right] at h3
  omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.exchange_rank
#print axioms VCShadow.FieldProof.exchange_cost
