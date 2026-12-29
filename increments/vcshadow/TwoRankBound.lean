import ExteriorSplit

/-!
# Full incidence rank with a separate upper support

All rows have size d+1 or b, b>d+1. The hypotheses concern the two
original ranks. No shattering hypothesis on a derived shadow is used.
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
  {d b : ℕ} {Q : Finset α}

theorem two_rank_cut_injective (hac : IsAC F) (hv : F.vcDim ≤ d) (hb : d+1 < b)
    (hr : ∀ A ∈ F, A.card = d+1 ∨ A.card = b)
    (hs : ∀ A ∈ F, A.card = b → A ⊆ Q)
    (he : ∀ A ∈ F, A.card = d+1 → ¬ A ⊆ Q) :
    Function.Injective (incidence d F) := by
  intro u v huv
  let ρ := u - v
  let μ : F → ℚ := fun A => if A.val.card = d+1 then ρ A else 0
  let ν := ρ - μ
  have hz : incidence d F ρ = 0 := by unfold ρ; rw [map_sub,huv,sub_self]
  have hu : AtSize (d+1) μ := by
    intro A hn
    by_contra h
    exact hn (if_neg h)
  have hw : AtSize b ν := by
    intro A hn
    rcases hr _ A.property with h | h
    · exact (hn (by simp [ν,μ,h])).elim
    · exact h
  have hsum (T : Finset α) (ht : T.card = d) : moment μ T + moment ν T = 0 := by
    unfold ν
    rw [moment_sub,exact_moments_zero hz T ht]
    simp
  have hm := split_lower_zero hac hv hu hw (by omega : d ≤ b)
    (Q := Q) (fun A hn => he _ A.property (hu A hn))
    (fun A hn => hs _ A.property (hw A hn)) hsum
  have hn : ν = 0 := low_moments_injective hac hv (fun S hc =>
    (hu.transfer hw (Nat.le_succ _) (by omega : d ≤ b) hsum hc).mp
      (by rw [hm];simp [moment]))
  unfold ν at hn
  rw [hm,sub_zero] at hn
  exact sub_eq_zero.mp hn

theorem two_rank_cut_bound (hac : IsAC F) (hv : F.vcDim ≤ d) (hb : d+1 < b)
    (hr : ∀ A ∈ F, A.card = d+1 ∨ A.card = b)
    (hs : ∀ A ∈ F, A.card = b → A ⊆ Q)
    (he : ∀ A ∈ F, A.card = d+1 → ¬ A ⊆ Q) :
    F.card ≤ (shadow d F).card :=
  card_le_shadow_of_injective (two_rank_cut_injective hac hv hb hr hs he)

theorem two_rank_dependence (hac : IsAC F) (hv : F.vcDim ≤ d) (hb : d+1 < b)
    (hr : ∀ A ∈ F, A.card = d+1 ∨ A.card = b)
    (hn : ¬ Function.Injective (incidence d F)) :
    ∃ G ⊆ F, Active d G ∧ ∃ A ∈ G, A.card = d+1 ∧
      ∀ i ∈ A, ∃ B ∈ G, B.card = b ∧ i ∈ B := by
  obtain ⟨G,hg,h⟩ := active_subset hn
  refine ⟨G,hg,h,?_⟩
  by_contra! hno
  let Q := (G.filter (fun B => B.card = b)).biUnion id
  have hs (B : Finset α) (hB : B ∈ G) (hc : B.card = b) : B ⊆ Q :=
    fun i hi => mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,hc⟩,hi⟩
  have he (A : Finset α) (ha : A ∈ G) (hc : A.card = d+1) : ¬ A ⊆ Q := by
    intro hh
    obtain ⟨i,hi,hmiss⟩ := hno A ha hc
    obtain ⟨B,hB,hib⟩ := mem_biUnion.mp (hh hi)
    exact hmiss B (mem_filter.mp hB).1 (mem_filter.mp hB).2 hib
  exact h.contradicts Subset.rfl (two_rank_cut_injective (hac.subfamily hg)
    (subfamily_vc hv hg) hb (fun A ha => hr _ (hg ha)) hs he)

end VCShadow
#print axioms VCShadow.two_rank_cut_injective
#print axioms VCShadow.two_rank_cut_bound
#print axioms VCShadow.two_rank_dependence
