import OmissionBound

/-!
# No limit on the number of larger members with private omissions

Each larger member misses a point present in all other larger members.
There is no such restriction on the bottom rank.
-/
namespace VCShadow
open Finset

theorem choose_floor {n a b : ℕ} (hab : a ≤ b) (h : a+b ≤ n) :
    n.choose a ≤ n.choose b := by
  have step (c : ℕ) (hl : a ≤ c) (hu : 2*c ≤ n) : n.choose a ≤ n.choose c := by
    induction c, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hb : 2*b ≤ n
  · exact step b hab hb
  · rw [← Nat.choose_symm (show b ≤ n by omega)]
    exact step (n-b) (by omega) (by omega)

theorem choose_pair_gt {q : ℕ} (h : 4 ≤ q) : q < q.choose 2 := by
  induction q, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl]
    omega

theorem choose_triple_gt {q : ℕ} (h : 6 ≤ q) :
    q + (q-1).choose 2 < q.choose 3 := by
  induction q, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h2 := choose_pair_gt (show 4 ≤ n-1 by omega)
    rw [Nat.choose_succ_succ (n := n) (k := 2),show Nat.succ 2 = 3 by rfl]
    simp only [Nat.succ_sub_one]
    omega

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} {d : ℕ}
  {Q : Finset α}

theorem Tight.no_many_omissions (ht : Tight d F) (hd : 2 ≤ d) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (h : FrameOn (larger d F) Q)
    (hq : Q.card = (larger d F).card) (hk : d+4 ≤ Q.card) : False := by
  have hc := split_count hl
  have he := ht.equal
  have hbot : (bottom d F).Nonempty := by
    by_contra hn
    have h0 := not_nonempty_iff_eq_empty.mp hn
    have hs : Q.powersetCard d ⊆ shadow d F := by
      intro T hT
      obtain ⟨hs,hc'⟩ := mem_powersetCard.mp hT
      obtain ⟨A,ha,ht'⟩ := h.inside hs (by omega)
      exact mem_shadow.mpr ⟨hc',A,(mem_filter.mp ha).1,ht'⟩
    have hle := card_le_card hs
    rw [card_powersetCard] at hle
    rw [h0,card_empty] at hc
    have := (choose_pair_gt (show 4 ≤ Q.card by omega)).trans_le
      (choose_floor hd (by omega))
    omega
  have hs : bottom d F ⊆ F := filter_subset _ _
  have hlt : bottom d F ⊂ F := by
    refine ⟨hs,fun hsub => ?_⟩
    have := card_le_card hsub
    omega
  have hb := ht.strict _ hlt hbot
  have hM : (unmapped d F).card ≤ Q.card - 1 := by
    unfold unmapped
    have := card_sdiff_add_card_eq_card (shadow_mono (d := d) hs)
    omega
  have hle := h.shadow_defect (by omega) hac hv
  have hsmall := Nat.choose_le_choose 2 hM
  have hbig := (choose_triple_gt (show 6 ≤ Q.card by omega)).trans_le
    (choose_floor (show 3 ≤ d+1 by omega) (by omega))
  omega

def PrivateOmissions (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ B ∈ larger d F, ∃ x, CoPoint (larger d F) B x

omit [Fintype α] [DecidableEq α] in
theorem PrivateOmissions.sub {G : Finset (Finset α)}
    (h : PrivateOmissions d F) (hg : G ⊆ F) : PrivateOmissions d G := by
  intro B hb
  obtain ⟨x,hx,hall⟩ := h B (larger_mono hg hb)
  exact ⟨x,hx,fun C hc => hall C (larger_mono hg hc)⟩

theorem private_omissions_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (h : PrivateOmissions d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hd' : d = 1
  · refine noGap_shadow hd hne hac hv hl ?_
    intro S μ h'
    have := card_pos.mpr h'.1
    have := h'.2.1
    omega
  by_cases hs : F.card < (shadow d F).card
  · exact ⟨hs.le,fun he => (hs.ne he).elim,layer_eq_card⟩
  obtain ⟨G,hg,ht⟩ := exists_tight hd hne hl (le_of_not_gt hs)
  have ha := hac.subfamily hg
  have hv' := subfamily_vc hv hg
  have hl' := hl.subfamily hg
  have hk : (larger d G).card ≤ d+3 := by
    by_contra! hn
    obtain ⟨Q,hq,hQ⟩ := make_frame (h.sub hg)
    exact ht.no_many_omissions (by omega) ha hv' hl' hQ hq (by omega)
  obtain ⟨r,V,hdr,hvc,he⟩ :=
    (few_large_three_shadow hd ht.nonempty ha hv' hl' hk).2.mp ht.equal
  have lay : Layer d F := ⟨r,V,hdr,hvc,eq_of_layer_subset hac hv hdr hvc (he ▸ hg)⟩
  exact ⟨(layer_eq_card lay).le,fun _ => lay,layer_eq_card⟩

end VCShadow
#print axioms VCShadow.Tight.no_many_omissions
#print axioms VCShadow.private_omissions_shadow

namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} {d : ℕ}

theorem fixed_differences_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hf : FixedDifferences (larger d F)) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hk : (larger d F).card ≤ d+3
  · exact few_large_three_shadow hd hne hac hv hl hk
  by_cases hs : ∃ S, IsStar (larger d F) S
  · obtain ⟨S,hS⟩ := hs
    have hlt := star_strict hac hv hl hS (by omega)
    exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  apply private_omissions_shadow hd hne hac hv hl
  intro B hb
  exact (hf.star_or_point (hac.subfamily (filter_subset _ _)) (by omega) hb).resolve_left hs

end VCShadow
#print axioms VCShadow.fixed_differences_shadow
