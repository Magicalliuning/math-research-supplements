import SwapRigidity

/-!
# Reducing the conjecture to a numerical test on two-coordinate projections

The sums use ordered pairs, including the harmless diagonal. Projection
means a set image (duplicates removed). The condition is only imposed
on minimal tight families.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d k : ℕ} {x y : α} {T : Finset α}

theorem in_cut :
    T ∈ cut x y F ↔ ∃ A ∈ F, (A.erase x).erase y = T := by
  simp [cut,project]

theorem layer_cut_le (h : Layer d F) (x y : α) :
    (cut x y F).card ≤ (cut x y (shadow d F)).card := by
  obtain ⟨r,Q,hr,hq,rfl⟩ := h
  rw [layer_shadow hr.le (by omega)]
  let U := (Q.erase x).erase y
  have hs (T : Finset α) (ht : T ∈ cut x y (Q.powersetCard r)) : T ⊆ U := by
    obtain ⟨A,ha,rfl⟩ := in_cut.mp ht
    exact erase_subset_erase _ (erase_subset_erase _ (mem_powersetCard.mp ha).1)
  refine card_le_card_of_injOn (fun T => U \ T) ?_ ?_
  · intro T ht
    obtain ⟨A,ha,rfl⟩ := in_cut.mp ht
    obtain ⟨hA,hc⟩ := mem_powersetCard.mp ha
    apply in_cut.mpr
    refine ⟨Q \ A,mem_powersetCard.mpr ⟨sdiff_subset,by
      rw [card_sdiff_of_subset hA,hq,hc];omega⟩,?_⟩
    ext i
    simp only [U,mem_erase,mem_sdiff]
    tauto
  · intro A hA B hB he
    change U \ A = U \ B at he
    have h1 := hs A hA
    have h2 := hs B hB
    ext i
    have hi := Finset.ext_iff.mp he i
    have ha : i ∈ A → i ∈ U := fun h => h1 h
    have hb : i ∈ B → i ∈ U := fun h => h2 h
    simp only [mem_sdiff] at hi
    tauto

variable [Fintype α]

def projections (F : Finset (Finset α)) : ℕ :=
  ∑ p : α × α, (cut p.1 p.2 F).card

def swaps (F : Finset (Finset α)) : ℕ :=
  ∑ p : α × α, (twins p.1 p.2 F).card

theorem cut_sum (hac : IsAC F) :
    projections F + swaps F = Fintype.card (α × α) * F.card := by
  unfold projections swaps
  rw [← sum_add_distrib]
  simp_rw [cut_identity hac]
  simp

theorem cut_swap_iff (hac : IsAC F) (ht : Tight d F) :
    projections F ≤ projections (shadow d F) ↔ swaps (shadow d F) ≤ swaps F := by
  have h1 := cut_sum hac
  have h2 := cut_sum (shadow_ac d F)
  rw [ht.equal] at h1
  omega

omit [Fintype α] in
theorem reverse_cut (h : SolvesAt α k) (hac : IsAC F)
    (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F) (ht : Tight (k+1) F) (x y : α) :
    (cut x y (shadow (k+1) F)).card ≤ (cut x y F).card := by
  have h1 := cut_identity hac x y
  have h2 := cut_identity (shadow_ac (k+1) F) x y
  have h3 := ht.equal
  have h4 := lower_step h hac hv hl x y
  omega

theorem projections_force_layer (hk : 1 ≤ k) (h : SolvesAt α k)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F)
    (ht : Tight (k+1) F) (hs : projections F ≤ projections (shadow (k+1) F)) :
    Layer (k+1) F := by
  apply layer_of_all_cuts hk h hac hv hl ht
  intro x y _
  by_contra! hn
  apply hs.not_gt
  exact sum_lt_sum (fun p _ => reverse_cut h hac hv hl ht p.1 p.2)
    ⟨(x,y),mem_univ _,hn⟩

def ProjectionBound : Prop :=
  ∀ (n d : ℕ), 3 ≤ d → ∀ F : Finset (Finset (Fin n)),
    IsAC F → F.vcDim ≤ d → Large d F → Tight d F →
    projections F ≤ projections (shadow d F)

def SwapBound : Prop :=
  ∀ (n d : ℕ), 3 ≤ d → ∀ F : Finset (Finset (Fin n)),
    IsAC F → F.vcDim ≤ d → Large d F → Tight d F →
    swaps (shadow d F) ≤ swaps F

theorem solve_of_projections (h : ProjectionBound) (n d : ℕ) (hd : 1 ≤ d) :
    SolvesAt (Fin n) d := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro G hg ha hv hl
    refine noGap_shadow (by decide) hg ha hv hl ?_
    intro S μ hgap
    have := card_pos.mpr hgap.1
    have := hgap.2.1
    omega
  | succ k hk ih =>
    intro G hg ha hv hl
    by_cases hh : k = 1
    · subst k
      exact dimension_two_shadow hg ha hv hl
    by_cases hs : G.card < (shadow (k+1) G).card
    · exact ⟨hs.le,fun he => (hs.ne he).elim,layer_eq_card⟩
    obtain ⟨H,hH,ht⟩ := exists_tight (by omega : 1 ≤ k+1) hg hl (le_of_not_gt hs)
    have ha' := ha.subfamily hH
    have hv' := subfamily_vc hv hH
    have hl' := hl.subfamily hH
    have hp := h n (k+1) (by omega) H ha' hv' hl' ht
    obtain ⟨r,Q,hr,hq,he⟩ := projections_force_layer hk ih ha' hv' hl' ht hp
    have lay : Layer (k+1) G :=
      ⟨r,Q,hr,hq,eq_of_layer_subset ha hv hr hq (he ▸ hH)⟩
    exact ⟨(layer_eq_card lay).le,fun _ => lay,layer_eq_card⟩

theorem conjecture_iff_projections : Conjecture ↔ ProjectionBound := by
  constructor
  · intro h n d hd G ha hv hl ht
    have hL := (h n d (by omega) G ht.nonempty ha hv hl).2.mp ht.equal
    exact sum_le_sum fun p _ => layer_cut_le hL p.1 p.2
  · exact fun h n d hd => solve_of_projections h n d hd

theorem conjecture_iff_swaps : Conjecture ↔ SwapBound := by
  rw [conjecture_iff_projections]
  constructor
  · exact fun h n d hd G ha hv hl ht => (cut_swap_iff ha ht).mp (h n d hd G ha hv hl ht)
  · exact fun h n d hd G ha hv hl ht => (cut_swap_iff ha ht).mpr (h n d hd G ha hv hl ht)

end VCShadow.Sections
#print axioms VCShadow.Sections.projections_force_layer
#print axioms VCShadow.Sections.conjecture_iff_projections
#print axioms VCShadow.Sections.conjecture_iff_swaps
