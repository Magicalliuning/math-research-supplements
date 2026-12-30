import LiftObstruction

/-!
# A second large overlap is necessary at every retained point

For arbitrary ranks the large-overlap obstruction must be realizable
away from any specified point. For adjacent ranks it requires two
distinct removable points of the same upper member.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {d k m : ℕ} {x : α}

theorem no_forks_shadow (hd : 1 ≤ d) (hdm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hm : ∀ A ∈ F, m ≤ A.card)
    (hn : ∀ Q, ¬ Forks m F Q) :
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
        by_contra! hh
        obtain ⟨Q,_,hq⟩ := excess_forks hdm hac hv hm hh
        exact hn Q hq
      intro hnon
      have hzero : ∀ Q, ¬ Forks (m-1) (twins x y F) Q := by
        intro Q hQ
        have hc := (hQ.raise hac).1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hc
        exact hn _ hc
      exact ih (by omega : k < m-1) hnon (twins_ac hac x y)
        (double_vc (project_vc hv x) y) (lower_minimum hac hm x y) hzero (twins_rank hac hl x y)
    have he := hall.layer hk hne hac hv hl
    exact ⟨(layer_eq_card he).le,fun _ => he,layer_eq_card⟩

theorem shared_forks_shadow (hd : 1 ≤ d) (hdm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hm : ∀ A ∈ F, m ≤ A.card)
    (hn : ∀ Q, Forks m F Q → x ∈ Q) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  have hl : Large d F := fun A ha => hdm.trans_le (hm A ha)
  by_cases hx : x ∈ usedPoints F
  · by_cases hlt : F.card < (shadow d F).card
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
    cases d with
    | zero => omega
    | succ k =>
      by_cases hk : k = 0
      · subst k
        refine noGap_shadow (by decide) hne hac hv hl ?_
        intro S μ hgap
        have := card_pos.mpr hgap.1
        have := hgap.2.1
        omega
      have hkp : 1 ≤ k := by omega
      have hall : ExactAt k F x := by
        intro y hy
        refine exact_of_local hkp hac hl (le_of_not_gt hlt) hy ?_ ?_
        · rw [cut_as_trace,cut_as_trace]
          by_contra! hh
          obtain ⟨Q,hq,hQ⟩ := excess_forks hdm hac hv hm hh
          exact notMem_erase _ _ (mem_erase.mp (hq (hn Q hQ))).2
        intro hnon
        apply no_forks_shadow hkp (by omega : k < m-1) hnon (twins_ac hac x y)
          (double_vc (project_vc hv x) y) (lower_minimum hac hm x y)
        intro Q hQ
        obtain ⟨hc,hx'⟩ := hQ.raise hac
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hc
        exact hx' (hn _ hc)
      have he := hall.layer hkp hx hac hv hl
      exact ⟨(layer_eq_card he).le,fun _ => he,layer_eq_card⟩
  exact no_forks_shadow hd hdm hne hac hv hm (fun Q hQ => hx (hQ.core.used (hn _ hQ)))

theorem fixed_drop_shadow (hd : 1 ≤ d) (hdm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hm : ∀ A ∈ F, m ≤ A.card)
    (h : FixedDrop m F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine no_forks_shadow hd hdm hne hac hv hm ?_
  intro Q hQ
  obtain ⟨i,hi⟩ := hQ.1
  obtain ⟨A,ha,_,hh⟩ := (hQ.2 _ hi).branch hi
  exact h.forbid ha hh

theorem single_drop_away (hd : 1 ≤ d) (hdm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hr : ∀ A ∈ F, A.card = m ∨ A.card = m+1)
    (h : ∀ A ∈ F, x ∉ A → ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C →
      m ≤ (A ∩ B).card → m ≤ (A ∩ C).card → A \ B = A \ C) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  refine shared_forks_shadow hd hdm hne hac hv (fun A ha => by have := hr A ha;omega)
    (x := x) ?_
  intro Q hQ
  obtain ⟨i,hi⟩ := hQ.1
  obtain ⟨A,ha,hc,B,hb,C,hC,hn,hn',h1,h2,hx,hnx,hy⟩ := (hQ.2 _ hi).branch hi
  have hh := hr A ha
  have he := eq_of_subset_of_card_le (show Q ∩ A ⊆ A from inter_subset_right) (by omega)
  by_contra hh'
  have hxa : x ∉ A := fun hx' => hh' ((inter_eq_right.mp he) hx')
  have heq := h A ha hxa B hb C hC hn hn' h1 h2
  exact (mem_sdiff.mp (heq.subset (mem_sdiff.mpr ⟨hx,hnx⟩))).2 hy

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.shared_forks_shadow
#print axioms VCShadow.FieldProof.fixed_drop_shadow
#print axioms VCShadow.FieldProof.single_drop_away
