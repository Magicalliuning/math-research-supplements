import NarrowSections

/-! A vertex with five neighbors in a gap-two pair shadow. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {D : Finset (Finset α)} {t w : α} {W : Finset α}

structure FiveSpokes (D : Finset (Finset α)) (t : α) (W : Finset α) : Prop where
  ac : IsAC D
  vc : D.vcDim ≤ 2
  large : Large 2 D
  gap : (shadow 2 D).card ≤ D.card + 2
  neighbors : nbr t D = W
  size : W.card = 5
  missing : ¬ Complete D W

theorem FiveSpokes.link_support (h : FiveSpokes D t W) :
    usedPoints (D.memberSubfamily t) = W := (Sections.link_support D t).trans h.neighbors

theorem FiveSpokes.link_bound (h : FiveSpokes D t W) :
    (D.memberSubfamily t).card ≤ (shadow 2 (D.memberSubfamily t)).card :=
  five_pairs (link_ac h.ac _) (link_min h.large _) (by rw [h.link_support,h.size])

theorem FiveSpokes.off_count (h : FiveSpokes D t W) :
    3 ≤ (D.nonMemberSubfamily t).card := by
  have hs : D.memberSubfamily t ⊆ project t D := fun _ hh =>
    mem_project.mpr ⟨(mem_memberSubfamily.mp hh).2,Or.inr (mem_memberSubfamily.mp hh).1⟩
  have := h.link_bound.trans (card_le_card (shadow_mono hs))
  have := card_memberSubfamily_add_card_nonMemberSubfamily t D
  have := pair_count t D
  have := h.gap
  have hc := (congrArg card h.neighbors).trans h.size
  omega

variable [Fintype α]

theorem FiveSpokes.on_count (h : FiveSpokes D t W) :
    5 ≤ (D.memberSubfamily t).card := by
  let G := D.nonMemberSubfamily t
  have hg : G.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) h.off_count)
  have hs : G ⊆ D := omit_sub D t
  have ha := h.ac.subfamily hs
  have hv := subfamily_vc h.vc hs
  have hl := h.large.subfamily hs
  have hlt : G.card < (shadow 2 G).card := by
    obtain ⟨hle,hiff⟩ := dimension_two_shadow hg ha hv hl
    refine lt_of_le_of_ne hle ?_
    intro he
    obtain ⟨r,Q,hr,hq,hG⟩ := hiff.mp he
    have heq := (eq_of_layer_subset h.ac h.vc hr hq (hG ▸ hs)).trans hG.symm
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < W.card by rw [h.size];decide)
    obtain ⟨_,A,hA,ht,_⟩ := mem_nbr.mp (show i ∈ nbr t D by rw [h.neighbors];exact hi)
    exact (mem_nonMemberSubfamily.mp (show A ∈ G from heq ▸ hA)).2 ht
  by_contra! hsmall
  have h1 := pair_count t D
  have h2 : (D.memberSubfamily t).card + G.card = D.card :=
    card_memberSubfamily_add_card_nonMemberSubfamily t D
  have h3 := h.gap
  have h4 := (congrArg card h.neighbors).trans h.size
  have he : shadow 2 G = shadow 2 (project t D) :=
    eq_of_subset_of_card_le (shadow_mono (omit_project D t)) (by omega)
  have hc := all_gap_one_complete ha hv hl (by rw [he];omega)
  have hw : W ⊆ usedPoints G := by
    intro i hi
    obtain ⟨A,ha',hiA⟩ := mem_used.mp (show i ∈ usedPoints (D.memberSubfamily t) by
      rw [h.link_support];exact hi)
    obtain ⟨E,hiE,hEA,hEc⟩ := exists_subsuperset_card_eq (n := 2)
      (singleton_subset_iff.mpr hiA) (by simp) (link_min h.large t _ ha')
    have hmem : E ∈ shadow 2 G := by
      rw [he]
      exact mem_shadow.mpr ⟨hEc,A,mem_project.mpr
        ⟨(mem_memberSubfamily.mp ha').2,Or.inr (mem_memberSubfamily.mp ha').1⟩,hEA⟩
    obtain ⟨_,B,hB,hEB⟩ := mem_shadow.mp hmem
    exact in_used hB (hEB (singleton_subset_iff.mp hiE))
  exact h.missing fun i hi j hj hne =>
    pair_iff.mpr (shadow_mono hs (pair_iff.mp (hc i (hw hi) j (hw hj) hne)))

omit [Fintype α] in
theorem FiveSpokes.varies_on (h : FiveSpokes D t W) (hw : w ∈ W) :
    w ∈ varying (D.memberSubfamily t) := by
  have hw' : w ∈ nbr t D := by rw [h.neighbors];exact hw
  refine varying_iff.mpr ⟨mem_used.mp (h.link_support.symm ▸ hw),?_⟩
  by_contra! hall
  have h0 : twins t w D = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro A ha
    obtain ⟨ht,hn,hA,_⟩ := twins_lift h.ac ha
    exact hn (hall A (mem_memberSubfamily.mpr ⟨hA,ht⟩))
  have hsub : W.erase w ⊆ common t w D := by
    intro i hi
    obtain ⟨hiw,hiW⟩ := mem_erase.mp hi
    obtain ⟨A,ha,hiA⟩ := mem_used.mp (show i ∈ usedPoints (D.memberSubfamily t) by
      rw [h.link_support];exact hiW)
    refine mem_inter.mpr ⟨h.neighbors.symm ▸ hiW,mem_nbr.mpr ⟨hiw,_,(mem_memberSubfamily.mp ha).1,
      mem_insert_of_mem (hall A ha),mem_insert_of_mem hiA⟩⟩
  have hle := pair_slack h.ac h.vc h.large hw'
  rw [h0,card_empty] at hle
  have := card_le_card hsub
  have := card_erase_add_one hw
  have := h.size
  have := h.gap
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.FiveSpokes.on_count
#print axioms VCShadow.Sections.FiveSpokes.varies_on
