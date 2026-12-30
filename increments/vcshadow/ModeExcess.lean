import ModeState

/-!
# A simultaneous cube of witnesses for every strict projection excess
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F P G : Finset (Finset α)}
    {Q I R X : Finset α} {d k : ℕ} {x : α}

theorem ModeState.obstruction (h : ModeState F Q I k P G)
    (hv : P.vcDim ≤ k) (hl : ∀ A ∈ F, I.card + k ≤ A.card) (he : G.card < P.card) :
    ∃ R J, R ⊆ Q ∧ I ⊆ J ∧ J ⊆ Q ∪ I ∧ Pattern (I.card+k) F R J := by
  induction Q using Finset.strongInductionOn generalizing I k P G with
  | _ Q ih =>
    rcases Q.eq_empty_or_nonempty with rfl | hn
    · exact (he.not_ge (h.basic.empty hl)).elim
    cases k with
    | zero => exact (he.not_ge (h.basic.vc_zero hv)).elim
    | succ k =>
      by_cases hr : ∀ i ∈ Q, Jump F Q I i
      · exact ⟨Q,I,Subset.rfl,Subset.rfl,subset_union_right,hn,h.apart,by omega,hr⟩
      push Not at hr
      obtain ⟨x,hx,hno⟩ := hr
      have hs := erase_ssubset hx
      by_cases hp : (Sections.project x G).card < (Sections.project x P).card
      · obtain ⟨R,J,hR,hI,hJ,hh⟩ := ih _ hs (h.project x) (project_vc hv x) hl hp
        exact ⟨R,J,hR.trans hs.1,hI,hJ.trans (union_subset_union hs.1 Subset.rfl),hh⟩
      have hd : (Sections.double x G).card < (Sections.double x P).card := by
        have := section_count x G
        have := section_count x P
        omega
      have hxi := disjoint_left.mp h.apart hx
      have heq : (insert x I).card+k = I.card+(k+1) := by
        rw [card_insert_of_notMem hxi];omega
      obtain ⟨R,J,hR,hI,hJ,hh⟩ := ih _ hs (h.double hx hno) (double_vc hv x)
        (by rw [heq];exact hl) hd
      rw [heq] at hh
      have hsub : Q.erase x ∪ insert x I ⊆ Q ∪ I :=
        union_subset (hs.1.trans subset_union_left)
          (insert_subset_iff.mpr ⟨mem_union_left _ hx,subset_union_right⟩)
      exact ⟨R,J,hR.trans hs.1,(subset_insert _ _).trans hI,hJ.trans hsub,hh⟩

theorem pattern_of_excess (hv : F.vcDim ≤ d) (hl : ∀ A ∈ F, d ≤ A.card)
    (he : Excess d F Q) :
    ∃ R I, R ⊆ Q ∧ I ⊆ Q ∧ Pattern d F R I := by
  obtain ⟨R,I,hr,_,hi,hp⟩ := (start_modes d F Q).obstruction (traces_vc hv Q)
    (by simpa using hl) he
  rw [union_empty] at hi
  rw [card_empty,zero_add] at hp
  exact ⟨R,I,hr,hi,hp⟩

theorem Jump.rise (h : Jump F Q I x) : Rise F Q I.card x := by
  obtain ⟨X,hx,⟨A,ha,hA,hc⟩,_,h1⟩ := h
  obtain ⟨B,hb,hB,_,hle⟩ := h1 I Subset.rfl
  have hh := card_sdiff_add_card_inter A Q
  rw [inter_comm,hA] at hh
  exact ⟨A,ha,B,hb,fun hxa => hx (hA.subset (mem_inter.mpr
    ⟨(mem_inter.mp (hB.symm.subset (mem_insert_self _ _))).1,hxa⟩)),
    by rw [hA,hB],by omega,by omega⟩

theorem Pattern.rising (h : Pattern d F Q I) : Rising d F Q :=
  ⟨h.live,I.card,h.small,fun i hi => (h.jumps i hi).rise⟩

theorem Pattern.used (h : Pattern d F Q I) : Q ∪ I ⊆ usedPoints F := by
  obtain ⟨i,hi⟩ := h.live
  obtain ⟨X,_,_,h0,_⟩ := h.jumps i hi
  obtain ⟨A,ha,_,he,_⟩ := h0 I Subset.rfl
  exact union_subset h.rising.used ((inter_eq_left.mp he).trans (in_used ha))

theorem Pattern.positive (h : Pattern d F Q I) (hac : IsAC F) : 0 < I.card := by
  obtain ⟨i,hi⟩ := h.live
  obtain ⟨A,ha,B,hb,hl,_,hc,_⟩ := (h.jumps _ hi).rise.close
  have hn : ¬ A ⊆ B := fun hh => hl.ne (congrArg card (hac A ha B hb hh))
  exact (card_pos.mpr (sdiff_nonempty.mpr hn)).trans_le hc

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.ModeState.obstruction
#print axioms VCShadow.FieldProof.pattern_of_excess
