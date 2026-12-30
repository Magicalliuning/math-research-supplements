import TwoRankBound
import ShadowOneMiddle

/-!
# An equivalent remaining problem for the actual-shadow conjecture

The new criterion has the quantifiers of VCShadow.Conjecture. No restriction
of the ambient type to the support is made. It is a reduction, not a proof
of nonexistence.
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {d : ℕ}

def usedPoints (F : Finset (Finset α)) := F.biUnion id
theorem in_used {A : Finset α} (ha : A ∈ F) : A ⊆ usedPoints F :=
  fun _ hi => mem_biUnion.mpr ⟨A,ha,hi⟩

def SquareBasis (d : ℕ) (F : Finset (Finset α)) : Prop :=
  Function.Bijective (incidence d F)

/-- The smaller-rank subfamily of a dependence has a member with no
point of its own outside the union of the active larger members. -/
def InternalRow (d b : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ G ⊆ F, Active d G ∧ ∃ A ∈ G, A.card = d+1 ∧
    ∀ i ∈ A, ∃ B ∈ G, B.card = b ∧ i ∈ B

structure ResidualFamily (d : ℕ) (F : Finset (Finset α)) : Prop where
  ac : IsAC F
  vc : F.vcDim ≤ d
  large : Large d F
  tight : Tight d F
  middle : ∃ A ∈ F, ∃ B ∈ F, d < A.card ∧ A.card < B.card ∧ B.card+d < (usedPoints F).card
  gap : ∃ S : Finset α, ∃ μ : F → ℚ, LowGap d F S μ
  count : d+4 ≤ (larger d F).card
  cover : ∀ G ⊆ F, ThinAt (d+1) G → d+1 ≤ (F \ G).card
  overlap : ∀ m : ℕ, d < m → (∀ A ∈ F, m ≤ A.card) →
    ∃ A ∈ F, m < A.card ∧ ∃ B ∈ F, m < B.card ∧ A ≠ B ∧ m ≤ (A ∩ B).card
  triple : ∃ B ∈ larger d F, ∃ C ∈ larger d F, 2 ≤ (B \ C).card ∧
    ∃ D ∈ larger d F, D ≠ C ∧ ¬ B \ C ⊆ D
  window : ∀ B ∈ larger d F, ∀ q ≤ B.card, q.choose (d+1) ≤ (larger d F).card * (q-d+1)
  adjacent : 4 * (larger d F).card < (d+3).choose 2 →
    ∀ B ∈ F, B.card = d+1 ∨ B.card = d+2
  twoSizes : ∀ b : ℕ, d+1 < b → (∀ A ∈ F, A.card = d+1 ∨ A.card = b) →
    SquareBasis d F ∨ InternalRow d b F
  twoEnds : EndLevels d (usedPoints F) F → SquareBasis d F ∨
    ∃ G ⊆ F, Collision d (usedPoints F) G

theorem ResidualFamily.not_layer (h : ResidualFamily d F) : ¬ Layer d F := by
  obtain ⟨A,ha,B,hb,_,hlt,_⟩ := h.middle
  rintro ⟨r,Q,_,_,he⟩
  rw [he] at ha hb
  rw [(mem_powersetCard.mp ha).2,(mem_powersetCard.mp hb).2] at hlt
  exact lt_irrefl _ hlt

theorem ResidualFamily.dimension (h : ResidualFamily d F) : 2 ≤ d := by
  obtain ⟨S,μ,hs,hl,_⟩ := h.gap
  have := card_pos.mpr hs
  omega

theorem ResidualFamily.support (h : ResidualFamily d F) :
    2*d+3 ≤ (usedPoints F).card := by
  obtain ⟨A,_,B,_,h1,h2,h3⟩ := h.middle
  omega

theorem Tight.basis_of_injective (h : Tight d F)
    (hi : Function.Injective (incidence d F)) : SquareBasis d F := by
  refine ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := incidence d F) ?_).mp hi⟩
  simpa only [Module.finrank_pi, Fintype.card_coe] using h.equal

theorem Tight.residual [Fintype α] (h : Tight d F)
    (hd : 1 ≤ d) (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hn : ¬ Layer d F) : ResidualFamily d F := by
  classical
  have hmid := counter_two_middle (Q := usedPoints F) (fun _ ha => in_used ha)
    hd h.nonempty hac hv hl h.equal.ge hn
  have hnot : ¬ FixedDifferences (larger d F) := fun hf =>
    hn ((fixed_differences_shadow hd h.nonempty hac hv hl hf).2.mp h.equal)
  unfold FixedDifferences at hnot
  push Not at hnot
  have hfail : ¬ NoGap d F := fun hg =>
    hn ((noGap_shadow hd h.nonempty hac hv hl hg).2.mp h.equal)
  unfold NoGap at hfail
  push Not at hfail
  refine ⟨hac,hv,hl,h,hmid,hfail,?_,?_,?_,?_,fun _ hb _ hq =>
    bad_rank_window hac hv hl h.equal.ge hb hq, bad_forces_adjacent hac hv hl h.equal.ge,?_,?_⟩
  · by_contra! hh
    exact hn ((few_large_three_shadow hd h.nonempty hac hv hl (by omega)).2.mp h.equal)
  · intro G hg ht
    by_contra! hk
    exact hn ((overlap_cover_shadow hd h.nonempty hac hv hl ⟨G,hg,by omega,ht⟩).2.mp h.equal)
  · intro m hdm hm
    by_contra! hh
    exact hn ((disjoint_m_faces_shadow hd hdm h.nonempty hac hv hm hh).2.mp h.equal)
  · obtain ⟨B,hb,C,hc,hh,D,hd',hne,hns⟩ := hnot
    exact ⟨B,hb,C,hc,hh,D,hd',hne,hns⟩
  · intro b hb hr
    by_cases hi : Function.Injective (incidence d F)
    · exact Or.inl (h.basis_of_injective hi)
    · exact Or.inr (two_rank_dependence hac hv hb hr hi)
  · intro he
    by_cases hi : Function.Injective (incidence d F)
    · exact Or.inl (h.basis_of_injective hi)
    obtain ⟨A,_,B,_,h1,h2,h3⟩ := hmid
    exact Or.inr (dependence_collision (by omega) (fun _ ha => in_used ha) hac he hv hl hi)

/-- A single equivalence for the original problem. In particular it also
reduces strict failures, by passing to a minimal tight subfamily. -/
theorem conjecture_iff_no_residual : Conjecture ↔
    ¬ ∃ n d : ℕ, ∃ F : Finset (Finset (Fin n)), ResidualFamily d F := by
  rw [conjecture_iff_tight]
  constructor
  · rintro h ⟨n,d,F,hr⟩
    exact hr.not_layer (h n d (le_trans (by decide : 1 ≤ 2) hr.dimension)
      F hr.ac hr.vc hr.large hr.tight)
  · intro h n d hd F hac hv hl ht
    by_contra hn
    exact h ⟨n,d,F,ht.residual hd hac hv hl hn⟩

end VCShadow
#print axioms VCShadow.one_middle_shadow
#print axioms VCShadow.ResidualFamily.support
#print axioms VCShadow.Tight.residual
#print axioms VCShadow.conjecture_iff_no_residual
