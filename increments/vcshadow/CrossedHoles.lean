import CorePair

/-!
# Exchanging the two pairs and avoiding a common forbidden third point
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
  {x y z w c : α} {t : ℕ}

theorem four_cross (hac : IsAC F) :
    fourRows F x y z w ⊆ fourRows F z w x y := by
  intro A ha
  obtain ⟨hz,hw,hz',hw',hzw⟩ := (twins_iff (twins_ac hac x y)).mp ha
  obtain ⟨hxz,hyz,hxz',hyz',hxy⟩ := (twins_iff hac).mp hz'
  obtain ⟨hxw,hyw,hxw',hyw',_⟩ := (twins_iff hac).mp hw'
  have hx : x ∉ A := fun hh => hxz (mem_insert_of_mem hh)
  have hy : y ∉ A := fun hh => hyz (mem_insert_of_mem hh)
  refine (twins_iff (twins_ac hac z w)).mpr ⟨hx,hy,?_,?_,hxy⟩
  · refine (twins_iff hac).mpr ⟨?_,?_,?_,?_,hzw⟩
    · exact fun h => (mem_insert.mp h).elim (fun e => hxz (mem_insert.mpr (Or.inl e.symm))) hz
    · exact fun h => (mem_insert.mp h).elim (fun e => hxw (mem_insert.mpr (Or.inl e.symm))) hw
    · rwa [insert_comm]
    · rwa [insert_comm]
  · refine (twins_iff hac).mpr ⟨?_,?_,?_,?_,hzw⟩
    · exact fun h => (mem_insert.mp h).elim (fun e => hyz (mem_insert.mpr (Or.inl e.symm))) hz
    · exact fun h => (mem_insert.mp h).elim (fun e => hyw (mem_insert.mpr (Or.inl e.symm))) hw
    · rwa [insert_comm]
    · rwa [insert_comm]

theorem disjoint_thirds (hac : IsAC F) (ht : HoleCap F t) (hx : x ∈ usedPoints F)
    (hy : y ∈ usedPoints F) (hxy : x ≠ y) (hz : z ∈ usedPoints F)
    (hsize : t*t < (nbr z (twins x y F)).card) :
    ∃ w ∈ nbr z (twins x y F), Disjoint (missingLink F x y) (missingLink F z w) := by
  let P := (missingLink F x y).erase z
  let U := P.biUnion fun c => missingLink F z c
  have hp : P.card ≤ t := (card_le_card (erase_subset _ _)).trans (ht x hx y hy hxy)
  have hu : U.card ≤ t*t := by
    have hsum : U.card ≤ ∑ _c ∈ P, t := by
      refine card_biUnion_le.trans (sum_le_sum ?_)
      intro c hc
      obtain ⟨hcz,hc'⟩ := mem_erase.mp hc
      exact ht z hz c (in_missing.mp hc').1 hcz.symm
    rw [sum_const,smul_eq_mul] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ hp)
  obtain ⟨w,hw⟩ := sdiff_nonempty.mpr (show ¬ nbr z (twins x y F) ⊆ U from
    fun hh => hsize.not_ge ((card_le_card hh).trans hu))
  obtain ⟨hwz,hwn⟩ := mem_sdiff.mp hw
  refine ⟨w,hwz,disjoint_left.mpr ?_⟩
  intro c hc hc'
  obtain ⟨_,hcz,hcw,hmiss⟩ := in_missing.mp hc'
  obtain ⟨_,A,ha,_,hwa⟩ := mem_nbr.mp hwz
  obtain ⟨_,_,hxa,_⟩ := twins_lift (F := F) hac ha
  have hwu := in_used hxa (mem_insert_of_mem hwa)
  exact hwn (mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨hcz,hc⟩,
    in_missing.mpr ⟨hwu,(mem_nbr.mp hwz).1,hcw.symm,hmiss.end_swap⟩⟩)

variable [Fintype α]

theorem crossed_hole (h : Failure3 F) (ht : HoleCap F t)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hz : z ∈ usedPoints F) (hw : w ∈ usedPoints F) (hzw : z ≠ w)
    (hq : 3*t+5 ≤ (usedPoints F).card)
    (hg : G ⊆ fourRows F x y z w) (hc : ∀ A ∈ G, c ∈ A)
    (hbig : 2*(7*t+4)+4 ≤ G.card) :
    c ∈ missingLink F x y ∩ missingLink F z w := by
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < G.card by omega)
  obtain ⟨hxa,hya,hza,hwa,_⟩ := four_lifts h.ac (hg ha)
  have hca := hc A ha
  have hcu := four_supported h.ac (hg ha) hca
  exact mem_inter.mpr ⟨in_missing.mpr ⟨hcu,fun he => hxa (he ▸ hca),
    fun he => hya (he ▸ hca),grid_hole h ht hx hy hxy hq hg hc hbig⟩,
    in_missing.mpr ⟨hcu,fun he => hza (he ▸ hca),fun he => hwa (he ▸ hca),
      grid_hole h ht hz hw hzw hq (hg.trans (four_cross h.ac)) hc hbig⟩⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.crossed_hole
