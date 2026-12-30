import BlockLayer

/-!
# Descending on actual support, with no separation between trace sizes

A cut reduces the problem to inequalities on strictly fewer used
points. At traces of size below d-2 one must control the outside
fiber's VC dimension. This exception is vacuous in dimension three.
-/
namespace VCShadow.High
open Finset Sections FieldProof
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {E T U A : Finset α} {d : ℕ}

def Smaller (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ G : Finset (Finset α), (usedPoints G).card < (usedPoints F).card →
    G.Nonempty → IsAC G → G.vcDim ≤ k → Large k G → G.card ≤ (shadow k G).card

structure Split (d : ℕ) (F : Finset (Finset α)) (E : Finset α) : Prop where
  nonempty : E.Nonempty
  proper : E ⊂ usedPoints F
  traces_ac : IsAC (traces E F)
  small : ∀ U ∈ traces E F, U.card+2 < d → (fiber F E U).vcDim ≤ d-U.card

theorem positive_trace (hne : E.Nonempty) (he : E ⊆ usedPoints F)
    (hp : IsAC (traces E F)) (hu : U ∈ traces E F) : U.Nonempty := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨A,ha,hxa⟩ := mem_used.mp (he hx)
  rcases U.eq_empty_or_nonempty with rfl | hn
  · have hh := hp _ hu _ (mem_image_of_mem _ ha) (empty_subset _)
    exact ⟨x,hh.symm.subset (mem_inter.mpr ⟨hx,hxa⟩)⟩
  exact hn

theorem Split.cross (h : Split d F E) :
    ∃ B ∈ F, (E ∩ B).Nonempty ∧ (B \ E).Nonempty := by
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr h.proper.2
  obtain ⟨hxU,hxE⟩ := mem_sdiff.mp hx
  obtain ⟨B,hb,hxb⟩ := mem_used.mp hxU
  exact ⟨B,hb,positive_trace h.nonempty h.proper.1 h.traces_ac
    (mem_image_of_mem _ hb),x,mem_sdiff.mpr ⟨hxb,hxE⟩⟩

theorem fiber_smaller (hne : E.Nonempty) (he : E ⊆ usedPoints F) (U : Finset α) :
    (usedPoints (fiber F E U)).card < (usedPoints F).card := by
  obtain ⟨x,hx⟩ := hne
  refine lt_of_le_of_lt (card_le_card ?_) (card_erase_lt_of_mem (he hx))
  intro i hi
  obtain ⟨X,hX,hix⟩ := mem_used.mp hi
  obtain ⟨_,hd,hf⟩ := fiber_inside hX
  exact mem_erase.mpr ⟨fun e => disjoint_left.mp hd hx (e ▸ hix),
    in_used hf (mem_union_right _ hix)⟩

theorem Split.balanced (h : Split d F E) (hc : Smaller d F) (hac : IsAC F)
    (hl : Large d F) : Balanced d F E := by
  intro V hv
  by_cases hm : d ≤ V.card+2
  · exact fiber_bound hac hl hm
  have hvc := h.small V hv (by omega)
  have he := hc (d-V.card) (by omega) (by omega) _ (fiber_smaller h.nonempty h.proper.1 V)
    (fiber_ne hv) (fiber_ac hac E V) hvc (fiber_large hl (by omega))
  rw [charges_card]
  refine ⟨by omega,fun hn => ?_⟩
  have := card_pos.mpr hn
  omega

theorem Split.affordable (h : Split d F E) (hc : Smaller d F) (hv : F.vcDim ≤ d) :
    Affordable d F E := by
  intro T
  have hs : upperPosts d F E T ⊆ traces E F :=
    fun _ hU => (post_iff.mp (upper_iff.mp hU).1).1
  have hvc := upper_vc hv E T
  by_cases hk : d-T.card = 0
  · rw [hk] at hvc ⊢
    exact zero_bound hvc
  rcases (upperPosts d F E T).eq_empty_or_nonempty with he | hn
  · simp [he]
  have hsub : usedPoints (upperPosts d F E T) ⊆ E := by
    intro i hi
    obtain ⟨V,hV,hiV⟩ := mem_used.mp hi
    exact (from_post (upper_iff.mp hV).1).1 hiV
  exact hc _ (by omega) (by omega) _ ((card_le_card hsub).trans_lt (card_lt_card h.proper)) hn
    (h.traces_ac.subfamily hs) hvc (fun _ hu => (upper_iff.mp hu).2)

theorem Split.strict [Fintype α] (h : Split d F E) (hc : Smaller d F) (hd : 1 ≤ d)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F) : F.card < (shadow d F).card := by
  obtain ⟨B,hb,hi,ho⟩ := h.cross
  exact strict_cut hd hl hv h.traces_ac hb hi ho (h.balanced hc hac hl) (h.affordable hc hv)

theorem split_three (hne : E.Nonempty) (he : E ⊂ usedPoints F) (hp : IsAC (traces E F)) :
    Split 3 F E := by
  refine ⟨hne,he,hp,?_⟩
  intro V hv hlt
  have := card_pos.mpr (positive_trace hne he.1 hp hv)
  omega

end VCShadow.High
#print axioms VCShadow.High.Split.strict
#print axioms VCShadow.High.split_three
