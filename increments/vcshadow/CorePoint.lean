import CoreCriterion

/-!
# All obstructions may share one point

Every coordinate set avoiding the specified point is tested. This
weakened condition still gives both conclusions on the original family.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {d m : ℕ} {x : α}

theorem shared_core_shadow (hd : 1 ≤ d) (hdm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hm : ∀ A ∈ F, m ≤ A.card)
    (hn : ∀ Q, TallCore m F Q → x ∈ Q) :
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
          refine traces_of_no_core hdm.le hv hm ?_
          intro Q hq hQ
          exact notMem_erase _ _ (mem_erase.mp (hq (hn Q hQ))).2
        intro hnon
        apply no_core_shadow hkp (by omega : k < m-1) hnon (twins_ac hac x y)
          (double_vc (project_vc hv x) y) (lower_minimum hac hm x y)
        intro Q hQ
        obtain ⟨hc,hx'⟩ := hQ.exchange_right hac
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hc
        exact hx' (hn _ hc)
      have he := hall.layer hkp hx hac hv hl
      exact ⟨(layer_eq_card he).le,fun _ => he,layer_eq_card⟩
  exact no_core_shadow hd hdm hne hac hv hm (fun Q hQ => hx (hQ.used (hn _ hQ)))

theorem failure_cores (hd : 1 ≤ d) (hdm : d < m) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hm : ∀ A ∈ F, m ≤ A.card)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F) (x : α) :
    ∃ Q, x ∉ Q ∧ m < Q.card ∧ Q ⊆ usedPoints F ∧ TallCore m F Q := by
  by_contra! hf
  have hc : ∀ Q, TallCore m F Q → x ∈ Q := fun Q hQ => by
    by_contra hx
    exact hf Q hx hQ.large hQ.used hQ
  have hh := shared_core_shadow hd hdm hne hac hv hm hc
  exact hn (hh.2.mp (le_antisymm hh.1 hbad))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.shared_core_shadow
#print axioms VCShadow.FieldProof.failure_cores
