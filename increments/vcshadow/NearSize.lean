import DistanceCover

/-!
# Near equality forces many missing neighbors in dimension two
We allow one exceptional point without a missing neighbor.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {U : Finset α}
    {z w b a : α} {m : ℕ}

theorem misses_degree (hm : (misses F U z).card ≤ m) :
    U.card ≤ (nbr z F).card + 1 + m := by
  have hsub : U ⊆ insert z (nbr z F) ∪ misses F U z := by
    intro i hi
    by_cases h : i ∈ insert z (nbr z F)
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_insert_le _ _) hm))

theorem near_size [Fintype α] (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card+1) (hs : usedPoints F ⊆ U) (hz : z ∈ U)
    (hm : ∀ a ∈ U, (misses F U a).card ≤ m)
    (hn : ∀ a ∈ U, a ≠ z → (misses F U a).Nonempty) :
    U.card ≤ 2*(m*m)+3 := by
  by_contra! hgt
  have hzD := misses_degree (hm _ hz)
  have hsq : m ≤ m*m := Nat.le_mul_self _
  obtain ⟨a,ha,haz,hdegree⟩ := high_degree hl hgap (by omega : 3 ≤ (nbr z F).card)
  obtain ⟨w,hw⟩ := hn a (hs ha) haz
  obtain ⟨hwu,hwa,hwna⟩ := mem_misses.mp hw
  have h1 := ball_size hm hwu
  obtain ⟨b,hb⟩ := sdiff_nonempty.mpr (show ¬ U ⊆ ball F U w from fun hh => by
    have := card_le_card hh
    omega)
  obtain ⟨hbu,hbn⟩ := mem_sdiff.mp hb
  have hbw : b ≠ w := fun e => hbn (mem_insert.mpr (Or.inl e))
  have hwB : w ∈ nbr b F := by
    by_contra h
    exact hbn (ball_hit (mem_misses.mpr ⟨hbu,hbw,fun hh => h (nbr_symm.mp hh)⟩))
  have hdom := ball_dominates hbu hbn
  have hab : a ≠ b := fun e => hwna (e.symm ▸ hwB)
  have haB := (hdom a (hs ha) hab hwa.symm).resolve_right
    (fun hh => hwna (nbr_symm.mp hh))
  have hc : Complete F (common b w F) := by
    by_contra h
    exact hdegree.not_ge (dominating_degree hac hv hl hgap
      (fun i hi => hdom i (hs hi)) hwB h haB hwa.symm hwna)
  have h2 := ball_size hm hbu
  have h3 := (card_le_card (covered_by_two hn hc)).trans (card_insert_le _ _)
  have h4 := card_union_le (ball F U b) (ball F U w)
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.near_size
