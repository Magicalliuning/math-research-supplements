import TwinAttachment

/-!
# The actual-shadow inequality and its equality case on at most ten used points

There is no restriction on the size of the ambient finite type. Dimension
three uses the fan obstruction. Larger dimensions use the two distinct
interior ranks required by the one-middle-rank theorem.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}

theorem no_ten_fan {T Z W : Finset α} (h : TenFan F T Z W) : False := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Z.card by rw [h.two];decide)
  obtain ⟨t,ht,htz⟩ := h.meets_core hz
  obtain ⟨x,y,w,ho⟩ := h.order ht hz
  exact ho.impossible_contact (nbr_symm.mp htz)

theorem ten_no_failure (h : Failure3 F) (hq : (usedPoints F).card ≤ 10) : False := by
  obtain ⟨_,_,_,_,_,_,hf⟩ := ten_fan_obstruction h hq
  exact no_ten_fan hf

theorem Failure3.support_ge_eleven (h : Failure3 F) : 11 ≤ (usedPoints F).card := by
  by_contra! hh
  exact ten_no_failure h (by omega)

theorem ten_all_shadow {d : ℕ} (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F) (hq : (usedPoints F).card ≤ 10) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hd1 : d = 1
  · subst d
    refine noGap_shadow (by decide) hne hac hv hl ?_
    intro S μ h
    have := card_pos.mpr h.1
    have := h.2.1
    omega
  by_cases hd2 : d = 2
  · subst d;exact dimension_two_shadow hne hac hv hl
  by_cases hlt : F.card < (shadow d F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  have hbad := le_of_not_gt hlt
  have hL : Layer d F := by
    by_contra hn
    obtain ⟨A,_,B,_,h1,h2,h3⟩ := counter_two_middle (Q := usedPoints F)
      (fun _ ha => in_used ha) hd hne hac hv hl hbad hn
    have hd3 : d = 3 := by omega
    subst d
    exact ten_no_failure ⟨hne,hac,hv,hl,hbad,hn⟩ hq
  exact ⟨(layer_eq_card hL).le,fun _ => hL,layer_eq_card⟩

def WindowEleven (t : ℕ) : Prop :=
  ∀ n : Fin (limit3 t + 1), 11 ≤ n.val →
    ∀ F : Finset (Finset (Fin n.val)), usedPoints F = univ → HoleCap F t →
      7 ≤ (larger 3 F).card → ¬ SparseOverlap 3 F → MissingOne F (usedPoints F) →
      ¬ MissingAtMostOne F (usedPoints F) → ¬ Failure3 F

theorem cap_iff_window_eleven (t : ℕ) : AtCap t ↔ WindowEleven t := by
  rw [cap_iff_window_ten]
  constructor
  · intro h n hn
    exact h n (by omega)
  intro h n _ G hu hc hk hs hm hh hf
  have hle := hf.support_ge_eleven
  rw [hu,card_univ,Fintype.card_fin] at hle
  exact h n hle G hu hc hk hs hm hh hf

theorem dimension_three_iff_windows_eleven :
    (∀ n : ℕ, SolvesAt (Fin n) 3) ↔ ∀ t : ℕ, WindowEleven t := by
  rw [dimension_three_iff_windows_ten]
  exact forall_congr' fun t => (cap_iff_window_ten t).symm.trans (cap_iff_window_eleven t)

end VCShadow.Sections
#print axioms VCShadow.Sections.no_ten_fan
#print axioms VCShadow.Sections.ten_no_failure
#print axioms VCShadow.Sections.ten_all_shadow
#print axioms VCShadow.Sections.cap_iff_window_eleven
#print axioms VCShadow.Sections.dimension_three_iff_windows_eleven
