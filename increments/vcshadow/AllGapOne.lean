import QuadraticDeficit
import NoAttach
import SixClassify
import GapNeighborhood

/-! A support-free gap-one classification in dimension two. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}

def NearLayer (F : Finset (Finset α)) : Prop :=
  Layer 2 F ∨ ∃ r X, 3 ≤ r ∧ (usedPoints F).card = r+2 ∧
    X ∈ (usedPoints F).powersetCard r ∧ F = (usedPoints F).powersetCard r \ {X}

theorem NearTwo.complete_of_smaller (h : NearTwo F)
    (hprev : ∀ G : Finset (Finset α), G.Nonempty → NearTwo G →
      (usedPoints G).card < (usedPoints F).card → NearLayer G) :
    Complete F (usedPoints F) := by
  intro y hy
  by_contra hn
  obtain ⟨z,hz,hny,hzy,hle⟩ := h.nonuniversal_deletion hy hn
  have hne : (F.nonMemberSubfamily z).Nonempty := by
    obtain ⟨A,ha,hyA⟩ := mem_used.mp hy
    exact ⟨A,mem_nonMemberSubfamily.mpr ⟨ha,fun hzA =>
      hny (mem_nbr.mpr ⟨hzy.symm,A,ha,hzA,hyA⟩)⟩⟩
  have hclass := hprev (F.nonMemberSubfamily z) hne
    ⟨h.ac.subfamily (omit_sub F z),subfamily_vc h.vc (omit_sub F z),
      h.large.subfamily (omit_sub F z),near_delete h.gap hle⟩
    ((card_le_card (omit_used F z)).trans_lt (card_erase_lt_of_mem hz))
  have hbad := nondeletable_of_layer_minus_one_classify h.ac h.vc h.large h.gap hz
    (hclass.imp id fun ⟨r,X,hr,hq,hX,he⟩ => ⟨r,_,X,hr,hq,hX,he⟩)
  omega

theorem all_gap_one_classify (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ 2)
    (hl : Large 2 F) (hgap : (shadow 2 F).card ≤ F.card+1) :
    Layer 2 F ∨ ∃ r X, 3 ≤ r ∧ (usedPoints F).card = r+2 ∧
      X ∈ (usedPoints F).powersetCard r ∧ F = (usedPoints F).powersetCard r \ {X} := by
  generalize hm : (usedPoints F).card = m
  induction m using Nat.strong_induction_on generalizing F with
  | h m ih =>
    subst m
    by_cases hsmall : (usedPoints F).card ≤ 6
    · exact six_gap_one_classify hne hac hv hl hgap hsmall
    have hprev (G : Finset (Finset α)) (hneG : G.Nonempty) (hh : NearTwo G)
        (hle : (usedPoints G).card < (usedPoints F).card) : NearLayer G :=
      ih _ hle hneG hh.ac hh.vc hh.large hh.gap rfl
    refine gap_one_classify_step (m := (usedPoints F).card) (by omega) ?_ ?_ hne hac hv hl hgap le_rfl
    · intro G hg ha hv' hl' hgap' hle
      exact hprev G hg ⟨ha,hv',hl',hgap'⟩ (by omega)
    · intro G ha hv' hl' hgap' hle x hx y hy hxy
      have hG : NearTwo G := ⟨ha,hv',hl',hgap'⟩
      exact hG.complete_of_smaller
        (fun K hk hn hlt => hprev K hk hn (hlt.trans_le hle)) x hx y hy hxy.symm

theorem all_gap_one_complete (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card+1) : Complete F (usedPoints F) :=
  NearTwo.complete_of_smaller ⟨hac,hv,hl,hgap⟩
    (fun _ hg h _ => all_gap_one_classify hg h.ac h.vc h.large h.gap)

end VCShadow.Sections
#print axioms VCShadow.Sections.all_gap_one_classify
#print axioms VCShadow.Sections.all_gap_one_complete
