import FewLarge

/-!
# A private trace gives an independent row on an arbitrary uniform layer

If every trace on T is recorded by F, then a dependence of m-rows with
vanishing d-moments has zero T-moment, even if T has more than d points.
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {d m : ℕ} {F H G : Finset (Finset α)}
  {T X Y B : Finset α}

theorem shadow_uniform_id (hr : ∀ R ∈ G, R.card = m) : shadow m G = G := by
  ext R
  constructor
  · intro h
    obtain ⟨hc,A,ha,hs⟩ := mem_shadow.mp h
    rwa [eq_of_subset_of_card_le hs ((hr A ha).trans hc.symm).le]
  · exact fun h => mem_shadow.mpr ⟨hr _ h,R,h,Subset.rfl⟩

variable [Fintype α]

theorem Active.no_pivot (h : Active d G) (hdm : d ≤ m) (hr : ∀ R ∈ G, R.card = m)
    (hv : F.vcDim ≤ d) (hrec : ∀ R ∈ G, Recorded F T R)
    (hx : X ∈ G) (htx : T ⊆ X) (hu : ∀ R ∈ G, T ⊆ R → R = X) : False := by
  obtain ⟨_,μ,hμ,hz⟩ := h
  have low : ∀ S : Finset α, S.card ≤ d → moment μ S = 0 := by
    have hh : ∀ ν : shadow m G → ℚ, (∀ S : Finset α, S.card = d → moment ν S = 0) →
        ∀ S : Finset α, S.card ≤ d → moment ν S = 0 :=
      fun _ hn => uniform_moments hdm hn
    rw [shadow_uniform_id hr] at hh
    exact hh μ (exact_moments_zero hz)
  have hall (S : Finset α) (hs : S ⊆ T) : moment μ S = 0 := by
    generalize he : S.card = k
    induction k using Nat.strong_induction_on generalizing S with
    | h k ih =>
      by_contra hn
      have hsh := shatters_of_min_moment hn (fun U hu hlt =>
        ih U.card (by omega) U (hu.trans hs) rfl)
      have hf : F.Shatters S := by
        intro P hp
        obtain ⟨R,hr',heq⟩ := hsh hp
        obtain ⟨A,ha,hA⟩ := (hrec R hr').restrict hs
        exact ⟨A,ha,hA.trans heq⟩
      exact hn (low S (hf.card_le_vcDim.trans hv))
  have hzero := hall T Subset.rfl
  unfold moment at hzero
  rw [sum_eq_single (⟨X,hx⟩ : G)] at hzero
  · exact hμ ⟨X,hx⟩ ((if_pos htx).symm.trans hzero)
  · intro R _ hr'
    exact if_neg fun hs => hr' (Subtype.ext (hu R.val R.property hs))
  · exact fun hn => (hn (mem_univ _)).elim

theorem insert_pivot (hdm : d ≤ m) (hr : ∀ R ∈ H, R.card = m) (hv : F.vcDim ≤ d)
    (hrec : ∀ R ∈ H, Recorded F T R) (huniq : ∀ R ∈ H, ¬ T ⊆ R)
    (htx : T ⊆ X) (hxc : X.card = m) (hxb : X ⊆ B) (hb : B ∈ F)
    (hi : Function.Injective (incidence d H)) :
    Function.Injective (incidence d (insert X H)) := by
  by_contra hn
  obtain ⟨G,hg,h⟩ := active_subset hn
  have hnx : X ∉ G := by
    intro hx
    refine h.no_pivot hdm ?_ hv ?_ hx htx ?_
    · intro R hR
      rcases mem_insert.mp (hg hR) with rfl | hh
      · exact hxc
      · exact hr _ hh
    · intro R hR
      rcases mem_insert.mp (hg hR) with rfl | hh
      · exact ⟨B,hb,(inter_eq_left.mpr (htx.trans hxb)).trans (inter_eq_left.mpr htx).symm⟩
      · exact hrec R hh
    · intro R hR hs
      exact (mem_insert.mp (hg hR)).resolve_right (fun hh => huniq R hh hs)
  exact h.contradicts (fun R hR => (mem_insert.mp (hg hR)).resolve_left
    (fun e => hnx (e ▸ hR))) hi

/-- On any subfamily of actual m-faces it suffices to have an order
in which each face sees the earlier faces through realized traces. -/
theorem ordered_independent (hdm : d ≤ m) (hr : ∀ R ∈ H, R.card = m)
    (hv : F.vcDim ≤ d) (w : Finset α → ℕ)
    (he : ∀ X ∈ H, ∀ R ∈ H, w R ≤ w X → Recorded F X R) :
    Function.Injective (incidence d H) := by
  by_contra hn
  obtain ⟨G,hg,h⟩ := active_subset hn
  obtain ⟨X,hx,hmax⟩ := G.exists_max_image w h.1
  exact h.no_pivot hdm (fun R hR => hr R (hg hR)) hv
    (fun R hR => he X (hg hx) R (hg hR) (hmax R hR)) hx Subset.rfl
    (fun R hR hs => (eq_of_subset_of_card_le hs (by rw [hr R (hg hR),hr X (hg hx)])).symm)

end VCShadow
#print axioms VCShadow.insert_pivot
#print axioms VCShadow.ordered_independent
