import PetalProbe

/-! Verification of the marked examples, using the true shadow and VC dimension. -/
namespace VCShadow.Probe
open Finset
variable {f : Rows} {I : Finset (Fin 8)}

theorem paired.single_at (h : paired f) : single f := by
  intro i j k hj hk h1 h2
  exact pair_matching i j k hj.symm hk.symm ((h i j hj.symm).mp h1) ((h i k hk.symm).mp h2)

theorem paired.pattern (h : paired f) (hc : 3 ≤ I.card) :
    flower f I ↔ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ (f i ∩ f j).Nonempty := by
  constructor
  · rintro ⟨K,hK⟩ i hi j hj hne hn
    obtain ⟨k,hk⟩ := sdiff_nonempty.mpr (show ¬ I ⊆ {i,j} from fun hs => by
      have := (card_le_card hs).trans card_le_two;omega)
    obtain ⟨hki,hkn⟩ := mem_sdiff.mp hk
    simp only [mem_insert,mem_singleton,not_or] at hkn
    have he : f i ∩ f k = f i ∩ f j := (hK i hi k hki (Ne.symm hkn.1)).trans
      (hK i hi j hj hne).symm
    exact hkn.2 (h.single_at i j k hne.symm hkn.1 hn (he.symm ▸ hn)).symm
  · intro h
    exact ⟨∅,fun i hi j hj hn => not_nonempty_iff_eq_empty.mp (h i hi j hj hn)⟩

theorem same_flowers (I : Finset (Fin 8)) (hc : 3 ≤ I.card) :
    flower leftRows I ↔ flower rightRows I := by
  rw [paired_left.pattern hc,paired_right.pattern hc]
  constructor
  · exact fun h i hi j hj hn hh => h i hi j hj hn
      ((paired_left i j hn).mpr ((paired_right i j hn).mp hh))
  · exact fun h i hi j hj hn hh => h i hi j hj hn
      ((paired_right i j hn).mpr ((paired_left i j hn).mp hh))

theorem paired.vc_le (h : paired f) : (rows f).vcDim ≤ 1 := by
  apply vc_iff.mpr
  intro S hs
  by_contra! hn
  obtain ⟨X,_,hxs,hxc⟩ := exists_subsuperset_card_eq (empty_subset S) (by simp) hn
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hxc
  have hx := hs.mono_right hxs
  obtain ⟨A,ha,hA⟩ := hx.exists_superset
  obtain ⟨B,hb,hB⟩ := hx (singleton_subset_iff.mpr (mem_insert_self _ _))
  obtain ⟨C,hc,hC⟩ := hx (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _)))
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp hc
  have ha' := hA (mem_insert_self _ _)
  have hb' := hA (mem_insert_of_mem (mem_singleton_self _))
  have haj := (mem_inter.mp (show a ∈ ({a,b} : Finset Ground) ∩ f j from
    hB.symm ▸ mem_singleton_self _)).2
  have hbk := (mem_inter.mp (show b ∈ ({a,b} : Finset Ground) ∩ f k from
    hC.symm ▸ mem_singleton_self _)).2
  have hnj : b ∉ f j := fun hh => hab (mem_singleton.mp (show b ∈ ({a} : Finset Ground) from
    hB ▸ mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _),hh⟩)).symm
  have hnk : a ∉ f k := fun hh => hab (mem_singleton.mp (show a ∈ ({b} : Finset Ground) from
    hC ▸ mem_inter.mpr ⟨mem_insert_self _ _,hh⟩))
  have he := h.single_at i j k (fun e => hnj (e.symm ▸ hb')) (fun e => hnk (e.symm ▸ ha'))
    ⟨a,mem_inter.mpr ⟨ha',haj⟩⟩ ⟨b,mem_inter.mpr ⟨hb',hbk⟩⟩
  exact hnk (he ▸ haj)

theorem four_uniform (hr : ∀ i : Fin 8, (f i).card = 4) :
    ∀ A ∈ rows f, A.card = 4 := by
  intro A ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact hr i

theorem probe_admissible (h : paired f) (hr : ∀ i : Fin 8, (f i).card = 4)
    (hi : 0 ∈ f 0) (hn : 0 ∉ f 7) :
    (rows f).Nonempty ∧ IsAC (rows f) ∧ (rows f).vcDim = 1 ∧ Large 3 (rows f) := by
  have hm (i : Fin 8) : f i ∈ rows f := mem_image_of_mem f (mem_univ _)
  have hs : (rows f).Shatters {0} := by
    intro T ht
    rcases T.eq_empty_or_nonempty with rfl | ⟨i,hi'⟩
    · exact ⟨_,hm 7,by simp [hn]⟩
    have he := mem_singleton.mp (ht hi')
    subst i
    have hT := Subset.antisymm ht (singleton_subset_iff.mpr hi')
    exact ⟨_,hm 0,(inter_eq_left.mpr (singleton_subset_iff.mpr hi)).trans hT.symm⟩
  refine ⟨⟨_,hm 0⟩,?_,le_antisymm h.vc_le (by simpa using hs.card_le_vcDim),?_⟩
  · exact fun A ha B hb hs => eq_of_subset_of_card_le hs (by
      rw [four_uniform hr _ ha,four_uniform hr _ hb])
  · exact fun A ha => (four_uniform hr _ ha).ge

theorem both_admissible :
    (rows leftRows).Nonempty ∧ IsAC (rows leftRows) ∧ (rows leftRows).vcDim = 1 ∧
    Large 3 (rows leftRows) ∧ (rows rightRows).Nonempty ∧ IsAC (rows rightRows) ∧
      (rows rightRows).vcDim = 1 ∧ Large 3 (rows rightRows) := by
  obtain ⟨h1,h2,h3,h4⟩ := probe_admissible paired_left raw_left (by decide) (by decide)
  exact ⟨h1,h2,h3,h4,probe_admissible paired_right raw_right (by decide) (by decide)⟩

end VCShadow.Probe
#print axioms VCShadow.Probe.same_flowers
#print axioms VCShadow.Probe.both_admissible
#print axioms VCShadow.Probe.supports
#print axioms VCShadow.Probe.exchanges
