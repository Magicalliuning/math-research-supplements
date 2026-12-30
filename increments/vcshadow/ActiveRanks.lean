import TraceCore

/-!
# Active subfamilies for the actual-shadow matrix
Liuning Peng, with AI assistance. See the accompanying note.

The support of a dependence is taken *before* testing for shattering.
The restrictions on the ranks are used only for the opposite-pair step.
-/
namespace VCShadow
open Finset

variable {α : Type*} [DecidableEq α] {Q : Finset α}
    {F G : Finset (Finset α)} {d : ℕ}

/-- Nonzero dependence with every coefficient nonzero. -/
def Active (d : ℕ) (G : Finset (Finset α)) : Prop :=
  G.Nonempty ∧ ∃ μ : G → ℚ, (∀ A, μ A ≠ 0) ∧ incidence d G μ = 0

theorem active_subset (hn : ¬ Function.Injective (incidence d F)) :
    ∃ G ⊆ F, Active d G := by
  classical
  have hex : ∃ μ ν : F → ℚ, incidence d F μ = incidence d F ν ∧ μ ≠ ν := by
    by_contra! h
    exact hn fun _ _ e => h _ _ e
  obtain ⟨μ,ν,he,hne⟩ := hex
  let ρ := μ - ν
  have hz : incidence d F ρ = 0 := by unfold ρ; rw [map_sub,he,sub_self]
  let f : Finset α → ℚ := fun A => if ha : A ∈ F then ρ ⟨A,ha⟩ else 0
  let G := F.filter fun A => f A ≠ 0
  have hgf : G ⊆ F := filter_subset _ _
  have hg : G.Nonempty := by
    by_contra h
    apply hne
    funext A
    apply sub_eq_zero.mp
    change ρ A = 0
    by_contra hu
    exact h ⟨A.val,mem_filter.mpr ⟨A.property,by simpa only [f,dif_pos A.property] using hu⟩⟩
  refine ⟨G,hgf,hg,(fun A => f A.val),fun A => (mem_filter.mp A.property).2,?_⟩
  funext S
  let g (X : Finset α) := if S.val ⊆ X then f X else 0
  change (∑ A : G, g A.val) = (0 : ℚ)
  rw [sum_coe_sort G g, sum_subset hgf (f := g) (by
    intro A ha hn
    have he' : f A = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨ha,h⟩)
    simp [g,he']), ← sum_coe_sort F g]
  refine Eq.trans ?_ (exact_moments_zero hz S.val (mem_shadow.mp S.property).1)
  refine sum_congr rfl fun A _ => ?_
  simp only [g,f,dif_pos A.property]

theorem Active.covered_twice (h : Active d G) {S A : Finset α}
    (hc : S.card = d) (ha : A ∈ G) (hs : S ⊆ A) :
    ∃ B ∈ G, S ⊆ B ∧ B ≠ A := by
  obtain ⟨_,μ,hμ,hz⟩ := h
  by_contra! hn
  have he := exact_moments_zero hz S hc
  unfold moment at he
  rw [sum_eq_single (⟨A,ha⟩ : G)] at he
  · exact hμ ⟨A,ha⟩ ((if_pos hs).symm.trans he)
  · intro B _ hb
    exact if_neg fun hsb => hb (Subtype.ext (hn B.val B.property hsb))
  · exact fun hnot => (hnot (mem_univ _)).elim

variable [Fintype α]

/-- No rank restriction on the other members. -/
theorem Active.shatters_min (h : Active d G) (hac : IsAC G) (hl : Large d G)
    {A : Finset α} (ha : A ∈ G) (hc : A.card = d+1) :
    (shadow (d+1) G).Shatters A := by
  obtain ⟨_,μ,hμ,hz⟩ := h
  let T : (univ : Finset α).powersetCard (d+1) :=
    ⟨A,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩
  have hv := all_layer_moments (Nat.le_succ d) (spread univ d μ)
    (fun S hs => (spread_exact (fun X _ => subset_univ X) hl μ hs).trans
      (exact_moments_zero hz S hs))
  refine null_active hv (spread_support (μ := μ)) T ?_
  rw [spread_member hac T ha]
  exact hμ _

/-- A purely combinatorial necessary condition. -/
structure Collision (d : ℕ) (Q : Finset α) (G : Finset (Finset α)) : Prop where
  opposite : ∃ A ∈ G, A.card = d+1 ∧ Q \ A ∈ G
  traces : ∀ A ∈ G, A.card = d+1 → (shadow (d+1) G).Shatters A
  repeated : ∀ S : Finset α, S.card = d → ∀ A ∈ G, S ⊆ A → ∃ B ∈ G, S ⊆ B ∧ B ≠ A

theorem dependence_collision (hq : 2*(d+1) < Q.card) (hs : ∀ A ∈ F, A ⊆ Q)
    (hac : IsAC F) (hl : EndLevels d Q F) (hv : F.vcDim ≤ d) (hm : Large d F)
    (hn : ¬ Function.Injective (incidence d F)) :
    ∃ G ⊆ F, Collision d Q G := by
  obtain ⟨G,hgf,h⟩ := active_subset hn
  have ha := hac.subfamily hgf
  have hg := hm.subfamily hgf
  refine ⟨G,hgf,?_,fun A hA hc => h.shatters_min ha hg hA hc,
    fun S hc A hA hsA => h.covered_twice hc hA hsA⟩
  by_contra! hno
  have hi := end_injective hq (fun A hA => hs A (hgf hA)) ha (fun A hA => hl A (hgf hA))
    hno (subfamily_vc hv hgf) hg
  obtain ⟨⟨A,hA⟩,μ,hμ,hz⟩ := h
  exact hμ ⟨A,hA⟩ (congrFun (hi (hz.trans (map_zero _).symm)) _)

theorem traceSafe_injective (hq : 2*(d+1) < Q.card) (hs : ∀ A ∈ F, A ⊆ Q)
    (hac : IsAC F) (hl : EndLevels d Q F) (hv : F.vcDim ≤ d) (hm : Large d F)
    (ht : TraceSafe d Q F) : Function.Injective (incidence d F) := by
  by_contra hn
  obtain ⟨G,hgf,h⟩ := dependence_collision hq hs hac hl hv hm hn
  obtain ⟨A,ha,hc,hb⟩ := h.opposite
  exact ht A (hgf ha) hc (hgf hb) ((h.traces A ha hc).mono_left (shadow_mono hgf))

theorem short_traceSafe_bound (hq : Q.card = 2*d+3) (hs : ∀ A ∈ F, A ⊆ Q)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hm : Large d F)
    (ht : TraceSafe d Q F) : F.card ≤ (shadow d F).card := by
  refine card_le_shadow_of_injective (traceSafe_injective (by omega) hs hac ?_ hv hm ht)
  intro A ha hlt
  rw [card_sdiff_of_subset (hs A ha)]
  omega

end VCShadow
#print axioms VCShadow.dependence_collision
#print axioms VCShadow.traceSafe_injective
#print axioms VCShadow.short_traceSafe_bound
