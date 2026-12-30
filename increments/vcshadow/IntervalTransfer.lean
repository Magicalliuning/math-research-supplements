import IntervalPeel

/-!
# Lifting different trace rows to different intermediate sizes

The same projected shadow pays for every row. A strict excess needs
a nonempty subsystem on which the intervals conflict at each point.
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] {F P : Finset (Finset α)} {Q X : Finset α}
    {m d : ℕ}

theorem Allows.row (h : Allows d F Q X m) :
    ∃ v : traces Q (shadow d F) → ℚ, ∀ S : Finset α, S.card ≤ d →
      moment v S = if S ⊆ X then rankCoeff d m S else 0 := by
  obtain ⟨_,hl,A,ha,he,hc⟩ := h
  have hh := fit_inside (Q := Q) (A := A) (m := m) (by rwa [he]) hc
  obtain ⟨L,hla,hm,he'⟩ := hh
  have hL : InHull F L := ⟨A,ha,hla⟩
  have hxl := (he'.trans he).symm
  refine ⟨pushTrace Q (VCShadow.row d F L),?_⟩
  intro S hs
  rw [pushTrace_moment,hxl]
  by_cases hsq : S ⊆ Q
  · rw [if_pos hsq]
    have ht (U : shadow d F) :
        (if S ⊆ U.val then VCShadow.row d F L U else 0) =
        (if S ⊆ U.val ∧ U.val ⊆ L then (1:ℚ) else 0) := by
      by_cases hh' : S ⊆ U.val <;> simp [hh',VCShadow.row]
    unfold moment
    simp_rw [ht]
    by_cases hsl : S ⊆ L
    · rw [if_pos (subset_inter hsq hsl),← sum_filter,sum_const,nsmul_eq_mul,mul_one,
        fibre_card hL hsl d hs,hm]
      rfl
    rw [if_neg (fun hh' => hsl (hh'.trans inter_subset_right))]
    exact sum_eq_zero fun _ _ => if_neg fun hh' => hsl (hh'.1.trans hh'.2)
  simp [hsq,subset_inter_iff]

variable [Fintype α]

theorem interval_bound (hv : P.vcDim ≤ d) (hl : ∀ A ∈ F, d ≤ A.card)
    (hp : P ⊆ traces Q F) (hn : ∀ G ⊆ P, ¬ Conflicts F Q G) :
    P.card ≤ (traces Q (shadow d F)).card := by
  obtain ⟨r,hr,hpeel⟩ := choose_sizes hl hp hn
  have hrow (X : P) := (hr _ X.property).row
  choose v hv' using hrow
  have hnz : TestNZ P r (rankCoeff d) := by
    intro A ha S hs
    have := hs.card_le_vcDim.trans hv
    have := (hr A ha).1
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hlin := hpeel.independent (v := v) hnz
    (fun A S hs => hv' A S (hs.card_le_vcDim.trans hv))
  have hcount := hlin.fintype_card_le_finrank
  simpa only [Module.finrank_pi,Fintype.card_coe] using hcount

theorem interval_excess (hv : F.vcDim ≤ d) (hl : ∀ A ∈ F, d ≤ A.card)
    (he : Excess d F Q) :
    ∃ G ⊆ traces Q F, Conflicts F Q G := by
  by_contra! hh
  exact (show (traces Q (shadow d F)).card < (traces Q F).card from he).not_ge
    (interval_bound (traces_vc hv Q) hl Subset.rfl hh)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.interval_bound
#print axioms VCShadow.FieldProof.interval_excess
