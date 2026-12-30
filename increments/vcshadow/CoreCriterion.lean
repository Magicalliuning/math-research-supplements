import CoreLift

/-!
# Solving all ranks in the absence of a large double trace at every point

For the exchange family the threshold drops from m to m-1. The
hypothesis propagates because every obstruction could be lifted.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {d k m : ℕ} {x y : α}

omit [Fintype α] in
theorem exact_of_local (hk : 1 ≤ k) (hac : IsAC F) (hl : Large (k+1) F)
    (hbad : (shadow (k+1) F).card ≤ F.card) (hy : y ∈ nbr x F)
    (hcut : (cut x y F).card ≤ (cut x y (shadow (k+1) F)).card)
    (hlow : (twins x y F).Nonempty →
      (twins x y F).card ≤ (shadow k (twins x y F)).card ∧
      ((twins x y F).card = (shadow k (twins x y F)).card ↔ Layer k (twins x y F))) :
    ExactSwap k F x y := by
  have h1 := cut_identity hac x y
  have h2 := cut_identity (shadow_ac (k+1) F) x y
  have hge : (twins x y (shadow (k+1) F)).card ≤ (twins x y F).card := by omega
  obtain ⟨hyx,A,ha,hxa,hya⟩ := mem_nbr.mp hy
  obtain ⟨w,hw⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ {x,y} from fun hs => by
    have := (hl _ ha).trans ((card_le_card hs).trans card_le_two)
    omega)
  obtain ⟨hwa,hwn⟩ := mem_sdiff.mp hw
  simp only [mem_insert,mem_singleton,not_or] at hwn
  obtain ⟨T,ht,_⟩ := mem_used.mp (shadow_twins_support hk hl hyx.symm ha hxa hya hwa
    hwn.1 hwn.2)
  have hnon := card_pos.mp ((card_pos.mpr (show (twins x y (shadow (k+1) F)).Nonempty from
    ⟨T,ht⟩)).trans_le hge)
  obtain ⟨hle,hiff⟩ := hlow hnon
  have hs := shadow_twins (k := k) hac x y
  have := card_le_card hs
  exact ⟨hy,hiff.mp (by omega),eq_of_subset_of_card_le hs (hge.trans hle)⟩

omit [Fintype α] in
theorem lower_minimum (hac : IsAC F) (hm : ∀ A ∈ F, m ≤ A.card) (x y : α) :
    ∀ T ∈ twins x y F, m-1 ≤ T.card := by
  intro T ht
  obtain ⟨hx,_,hT,_⟩ := twins_lift hac ht
  have h := hm _ hT
  rw [card_insert_of_notMem hx] at h
  omega

theorem no_core_shadow (hd : 1 ≤ d) (hdm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hm : ∀ A ∈ F, m ≤ A.card)
    (hn : NoCore m F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  have hl : Large d F := fun A ha => hdm.trans_le (hm A ha)
  induction d, hd using Nat.le_induction generalizing m F with
  | base =>
    refine noGap_shadow (by decide) hne hac hv hl ?_
    intro S μ hgap
    have := card_pos.mpr hgap.1
    have := hgap.2.1
    omega
  | succ k hk ih =>
    by_cases hlt : F.card < (shadow (k+1) F).card
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
    have hall : ExactAll k F := by
      intro x y hy
      refine exact_of_local hk hac hl (le_of_not_gt hlt) hy ?_ ?_
      · rw [cut_as_trace,cut_as_trace]
        exact traces_of_no_core hdm.le hv hm (fun Q _ => hn Q)
      intro hnon
      have hzero : NoCore (m-1) (twins x y F) := by
        intro Q hQ
        have hc := hQ.exchange_left hac
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hc
        exact hn _ hc
      exact ih (by omega : k < m-1) hnon (twins_ac hac x y)
        (double_vc (project_vc hv x) y) (lower_minimum hac hm x y) hzero (twins_rank hac hl x y)
    have he := hall.layer hk hne hac hv hl
    exact ⟨(layer_eq_card he).le,fun _ => he,layer_eq_card⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.no_core_shadow
