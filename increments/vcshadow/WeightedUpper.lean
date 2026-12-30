import CrowdedPair

/-!
# Charging larger rows once and rows above m+1 a second time

This gives an unrestricted-support theorem with a sharp cutoff for
the numerical pair-counting step. The cutoff for the conjecture itself
is not asserted to be sharp.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {m k d : ℕ}

theorem Light.impossible (h : Light k m F) : False := by
  obtain ⟨Q,H,hQ,hq,hH,hc,hpair,hall⟩ := h.saturated
  have hm := h.room
  have hk := h.two
  have hb := h.budget
  have hn := h.many
  unfold charge at hb
  obtain ⟨R,hr,hrc⟩ := exists_subset_card_eq (show 2 ≤ Q.card by omega)
  obtain ⟨hs,hyr⟩ := hpair R hr hrc
  obtain ⟨A,ha⟩ := sdiff_nonempty.mpr (show ¬ through m F R ⊆ upper (m+1) F from
    fun hsub => by have := card_le_card hsub;omega)
  obtain ⟨ha',han⟩ := mem_sdiff.mp ha
  obtain ⟨haU,hra⟩ := mem_filter.mp ha'
  have hca : A.card ≤ m+1 := le_of_not_gt fun hh =>
    han (upper_iff.mpr ⟨(upper_iff.mp haU).1,hh⟩)
  obtain ⟨P,hd,hP⟩ := h.avoid_pair hrc ⟨A,ha'⟩
  have hpc := hP.incompatible h.ac hrc hd
  unfold charge at hpc
  have hqr := two_windows h.budget h.ac hQ hP
  have hcount := hP.window_count h.ac
  have hpl := hP.large
  have hsub : window m F P ⊆ H.erase A := by
    intro B hB
    obtain ⟨hu,hpb⟩ := mem_filter.mp hB
    refine mem_erase.mpr ⟨?_,hall B hu ?_⟩
    · intro he
      subst B
      have hdis : Disjoint R (P ∩ A) := disjoint_of_subset_right inter_subset_left hd
      have hle := card_le_card (union_subset hra (inter_subset_right : P ∩ A ⊆ A))
      rw [card_union_of_disjoint hdis,hrc] at hle
      omega
    have h1 := card_union_add_card_inter (Q ∩ P) (P ∩ B)
    have h2 := card_le_card (show Q ∩ P ∪ P ∩ B ⊆ P from
      union_subset inter_subset_right inter_subset_left)
    have h3 := card_le_card (show (Q ∩ P) ∩ (P ∩ B) ⊆ Q ∩ B from
      inter_subset_inter inter_subset_left inter_subset_right)
    omega
  have hsize := card_le_card hsub
  have := card_erase_add_one (hs ha')
  omega

theorem weighted_upper_shadow (hd : 1 ≤ d) (hdm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hm : ∀ A ∈ F, m ≤ A.card)
    (hc : (upper m F).card + (upper (m+1) F).card ≤ 2*m+2) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hsmall : (upper m F).card ≤ m+2
  · exact few_above_two hd hdm hne hac hv hm hsmall
  by_cases hlt : F.card < (shadow d F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  cases d with
  | zero => omega
  | succ k =>
    by_cases hk : 2 ≤ k
    · exact (show Light k m F from ⟨hk,hdm,hac,hv,hm,hc,by omega,le_of_not_gt hlt⟩).impossible.elim
    have he : k = 0 ∨ k = 1 := by omega
    have hl : Large (k+1) F := fun A ha => hdm.trans_le (hm A ha)
    rcases he with rfl | rfl
    · refine noGap_shadow (by decide) hne hac hv hl ?_
      intro S μ hgap
      have := card_pos.mpr hgap.1
      have := hgap.2.1
      omega
    exact dimension_two_shadow hne hac hv hl

theorem adjacent_few_upper (hd : 1 ≤ d) (hdm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hr : ∀ A ∈ F, A.card = m ∨ A.card = m+1)
    (hc : (upper m F).card ≤ 2*m+2) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  have he : upper (m+1) F = ∅ := by
    apply eq_empty_of_forall_notMem
    intro A ha
    obtain ⟨hf,hh⟩ := upper_iff.mp ha
    have := hr A hf
    omega
  exact weighted_upper_shadow hd hdm hne hac hv
    (fun A ha => by have := hr A ha;omega) (by rw [he,card_empty];omega)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Light.impossible
#print axioms VCShadow.FieldProof.weighted_upper_shadow
#print axioms VCShadow.FieldProof.adjacent_few_upper
