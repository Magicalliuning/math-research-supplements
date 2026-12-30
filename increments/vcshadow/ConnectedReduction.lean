import ConnectedMember

/-!
# A criterion on one member, equivalent to both conclusions

In the least failing dimension, even a spanning tree of pairs with
the desired projection bound on a single member is impossible.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {B : Finset α} {d k : ℕ}

def GoodProjection (d : ℕ) (F : Finset (Finset α)) (x y : α) : Prop :=
  (cut x y F).card ≤ (cut x y (shadow d F)).card

def OneMemberProjection : Prop :=
  ∀ n d : ℕ, 3 ≤ d → ∀ F : Finset (Finset (Fin n)),
    IsAC F → F.vcDim ≤ d → Large d F → Tight d F →
    ∃ B ∈ F, ConnectedOn B (GoodProjection d F)

theorem connected_exact (hb : B ∈ F) (h : ConnectedOn B (GoodProjection (k+1) F))
    (hk : 1 ≤ k) (hs : SolvesAt α k) (hac : IsAC F) (hv : F.vcDim ≤ k+1)
    (hl : Large (k+1) F) (hbad : (shadow (k+1) F).card ≤ F.card) :
    ConnectedOn B (ExactSwap k F) := by
  intro C hc hne
  obtain ⟨x,hx,y,hy,hxy⟩ := h C hc hne
  have he : y ∈ nbr x F :=
    mem_nbr.mpr ⟨fun hh => (mem_sdiff.mp hy).2 (hh.symm ▸ hx),B,hb,hc.1 hx,(mem_sdiff.mp hy).1⟩
  exact ⟨x,hx,y,hy,exact_of_local hk hac hl hbad he hxy
    (fun hn => hs _ hn (twins_ac hac x y) (double_vc (project_vc hv x) y)
      (twins_rank hac hl x y))⟩

theorem split_of_failure [Fintype α] (hk : 1 ≤ k) (hs : SolvesAt α k)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F)
    (hbad : (shadow (k+1) F).card ≤ F.card) (hn : ¬ Layer (k+1) F) (hb : B ∈ F) :
    ∃ C ⊂ B, C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ B \ C,
      (cut x y (shadow (k+1) F)).card < (cut x y F).card := by
  by_contra! h
  have hc : ConnectedOn B (GoodProjection (k+1) F) := fun C hc hh => h C hc hh
  have he := connected_shadow (connected_exact hb hc hk hs hac hv hl hbad) hk hac hv hl hb
  exact hn (he.2.mp (le_antisymm he.1 hbad))

theorem solve_connected (h : OneMemberProjection) (n d : ℕ) (hd : 1 ≤ d) :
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
    obtain ⟨B,hB,hc⟩ := h n (k+1) (by omega) H ha' hv' hl' ht
    have he := connected_exact hB hc hk ih ha' hv' hl' ht.equal.ge
    obtain ⟨r,Q,hr,hq,heq⟩ :=
      (connected_shadow he hk ha' hv' hl' hB).2.mp ht.equal
    have lay : Layer (k+1) G :=
      ⟨r,Q,hr,hq,eq_of_layer_subset ha hv hr hq (heq ▸ hH)⟩
    exact ⟨(layer_eq_card lay).le,fun _ => lay,layer_eq_card⟩

theorem conjecture_iff_connected : Conjecture ↔ OneMemberProjection := by
  constructor
  · intro h n d hd F hac hv hl ht
    have he := (h n d (by omega) F ht.nonempty hac hv hl).2.mp ht.equal
    obtain ⟨B,hB⟩ := ht.nonempty
    refine ⟨B,hB,?_⟩
    intro C hc hne
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy⟩ := sdiff_nonempty.mpr hc.2
    exact ⟨x,hx,y,hy,layer_cut_le he x y⟩
  exact fun h n d hd => solve_connected h n d hd

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.split_of_failure
#print axioms VCShadow.FieldProof.conjecture_iff_connected
