import Mathlib.Tactic

/-! Minimum-weight decoding for spatial plaquette syndromes. -/
namespace YangMillsFluxDecoder
variable {α : Type*} [DecidableEq α]

/-- Toggling H in the minimum keeps the rest fixed. Its new contribution
on H is exactly the number of actual weak faces there. -/
theorem half_actual (H actual best : Finset α)
    (disagree : ∀ p ∈ H, p ∈ actual ↔ p ∉ best)
    (minimal : best.card ≤ ((best \ H) ∪ (H \ best)).card) :
    H.card ≤ 2*(H ∩ actual).card := by
  have eqn : H ∩ actual = H \ best := by
    ext p
    by_cases hp : p ∈ H <;> simp [hp,disagree]
  rw [eqn]
  have old := Finset.card_sdiff_add_card_inter best H
  have hH := Finset.card_sdiff_add_card_inter H best
  rw [Finset.inter_comm best H] at old
  have le := Finset.card_union_le (best \ H) (H \ best)
  omega

/-- Components meet each incident cube either on all of its marked faces
or on none. Hence the component of a mod-two cycle is a cycle. -/
theorem component_closed (cube D H : Finset α) (hH : H ⊆ D)
    (closed : Even (cube ∩ D).card)
    (adjacent : ∀ p ∈ H, p ∈ cube → ∀ q ∈ D, q ∈ cube → q ∈ H) :
    Even (cube ∩ H).card := by
  by_cases h : (cube ∩ H).Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨hc,hh⟩ := Finset.mem_inter.mp hp
    have same : cube ∩ H = cube ∩ D := by
      ext q
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨a,b⟩ => ⟨a,hH b⟩,fun ⟨a,b⟩ => ⟨a,adjacent p hh hc q b a⟩⟩
    rwa [same]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- The inferred residual minimizes in the same affine set after a change
of link representatives by a closed correction. A fixed tie-break on
residuals can therefore be used without choosing a physical lift. -/
theorem translated_coset {G : Type*} [AddCommGroup G] (Z : AddSubgroup G)
    (t e : G) (he : e ∈ Z) :
    {r : G | r - (t+e) ∈ Z} = {r : G | r-t ∈ Z} := by
  ext r
  change r-(t+e) ∈ Z ↔ r-t ∈ Z
  rw [show r-(t+e) = (r-t)-e by abel]
  constructor
  · intro h
    simpa using Z.add_mem h he
  · intro h
    exact Z.sub_mem h he

end YangMillsFluxDecoder
