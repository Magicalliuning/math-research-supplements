import ExactUpper

/-!
# Every pair in any larger member has a strict projection excess
when there are fewer than 2(m+1) larger members at weak overflow.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {k m d : ℕ} {A Q : Finset α} {x y : α}

structure SparseOverflow (k m : ℕ) (F : Finset (Finset α)) : Prop where
  positive : 1 ≤ k
  room : k+1 < m
  ac : IsAC F
  vc : F.vcDim ≤ k+1
  minimum : ∀ A ∈ F, m ≤ A.card
  few : (upper m F).card < 2*(m+1)
  bad : (shadow (k+1) F).card ≤ F.card

theorem SparseOverflow.strict_pair (h : SparseOverflow k m F)
    (ha : A ∈ upper m F) (hx : x ∈ A) (hy : y ∈ A) (hn : x ≠ y) :
    (cut x y (shadow (k+1) F)).card < (cut x y F).card := by
  by_contra! hh
  have hl : Large (k+1) F := fun B hb => h.room.trans_le (h.minimum B hb)
  have hy' := mem_nbr.mpr ⟨hn.symm,A,(upper_iff.mp ha).1,hx,hy⟩
  have he := exact_of_local h.positive h.ac hl h.bad hy' hh
    (few_lower h.positive h.room h.ac h.vc h.minimum h.few)
  exact h.few.not_ge (exchange_min_cost he h.positive h.ac hl h.room ha hx hy)

def Excess (d : ℕ) (F : Finset (Finset α)) (Q : Finset α) : Prop :=
  (traces Q (shadow d F)).card < (traces Q F).card

theorem SparseOverflow.core (h : SparseOverflow k m F)
    (ha : A ∈ upper m F) (hx : x ∈ A) (hy : y ∈ A) (hn : x ≠ y) :
    ∃ Q, x ∉ Q ∧ y ∉ Q ∧ TallCore m F Q ∧ Excess (k+1) F Q := by
  have hh := h.strict_pair ha hx hy hn
  rw [cut_as_trace,cut_as_trace] at hh
  obtain ⟨Q,hq,hc,he,_⟩ := excess_core h.room.le h.vc h.minimum hh
  exact ⟨Q,fun hi => notMem_erase _ _ (mem_erase.mp (hq hi)).2,
    fun hi => notMem_erase _ _ (hq hi),hc,he⟩

omit [Fintype α] in
theorem full_traces_shadow (hv : F.vcDim ≤ d)
    (ha : A ∈ F) (hqa : Q ⊆ A) (hd : d ≤ (A \ Q).card) :
    (traces Q F).card ≤ (traces Q (shadow d F)).card := by
  refine (card_le_card_shatterer _).trans (card_le_card ?_)
  intro S hs
  have hsh := mem_shatterer.mp hs
  have hc := hsh.card_le_vcDim.trans (traces_vc hv Q)
  obtain ⟨X,hx,hsub⟩ := hsh.exists_superset
  obtain ⟨B,_,rfl⟩ := mem_image.mp hx
  have hsQ := hsub.trans inter_subset_left
  exact complete_trace (subset_inter hsQ (hsQ.trans hqa)) hc (by omega) ha

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.SparseOverflow.strict_pair
#print axioms VCShadow.FieldProof.SparseOverflow.core
#print axioms VCShadow.FieldProof.full_traces_shadow
