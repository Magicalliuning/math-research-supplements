import ShadowEndWeights
import ShadowOutsideRank

/-!
# Two extreme interior ranks without an opposite pair

Let r = d+1 and n > 2r. Every member has size r or at least n-r.
If no r-member has its complement among the members, the inclusion
rows on the actual d-shadow are linearly independent.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
variable {Q : Finset α} {d : ℕ} {μ : F → ℚ}

theorem null_all_traces {f : Q.powersetCard (d+1) → ℚ}
    (hz : ∀ S : Finset α, S.card ≤ d → moment f S = 0)
    (T : Q.powersetCard (d+1)) (hne : f T ≠ 0)
    {P : Finset α} (hp : P ⊆ T.val) :
    ∃ X : Q.powersetCard (d+1), f X ≠ 0 ∧ T.val ∩ X.val = P := by
  have hc := (mem_powersetCard.mp T.property).2
  have hcell : cell f P (T.val \ P) ≠ 0 := by
    rw [cell_formula f P _ disjoint_sdiff (by
      rw [union_sdiff_of_subset hp]
      exact fun U _ hu => hz U (by omega)), union_sdiff_of_subset hp, moment_on_layer]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne
  by_contra hn
  apply hcell
  refine sum_eq_zero ?_
  intro X _
  by_cases he : f X = 0
  · simp [he]
  · apply if_neg
    rintro ⟨hpx,hd⟩
    apply hn
    refine ⟨X,he,Subset.antisymm ?_ (subset_inter hp hpx)⟩
    intro i hi
    by_contra hni
    exact disjoint_left.mp hd (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,hni⟩) (mem_inter.mp hi).2

theorem null_on_members (hvc : F.vcDim ≤ d) {f : Q.powersetCard (d+1) → ℚ}
    (hz : ∀ S : Finset α, S.card ≤ d → moment f S = 0)
    (hs : ∀ T : Q.powersetCard (d+1), f T ≠ 0 → T.val ∈ F) : f = 0 := by
  funext T
  by_contra hn
  have hsh : F.Shatters T.val := by
    intro P hp
    obtain ⟨X,hx,he⟩ := null_all_traces hz T hn hp
    exact ⟨X.val,hs X hx,he⟩
  have hle := hsh.card_le_vcDim.trans hvc
  rw [(mem_powersetCard.mp T.property).2] at hle
  omega

theorem null_on_complements (hvc : F.vcDim ≤ d) {f : Q.powersetCard (d+1) → ℚ}
    (hz : ∀ S : Finset α, S.card ≤ d → moment f S = 0)
    (hs : ∀ T : Q.powersetCard (d+1), f T ≠ 0 → Q \ T.val ∈ F) : f = 0 := by
  funext T
  by_contra hn
  have hsh : F.Shatters T.val := by
    intro P hp
    obtain ⟨X,hx,he⟩ := null_all_traces hz T hn
      (show T.val \ P ⊆ T.val from sdiff_subset)
    refine ⟨Q \ X.val,hs X hx,?_⟩
    ext i
    have h1 := Finset.ext_iff.mp he i
    have h2 : i ∈ T.val → i ∈ Q := fun hi => (mem_powersetCard.mp T.property).1 hi
    have h3 : i ∈ P → i ∈ T.val := fun hi => hp hi
    simp only [mem_inter,mem_sdiff] at h1 ⊢
    tauto
  have hle := hsh.card_le_vcDim.trans hvc
  rw [(mem_powersetCard.mp T.property).2] at hle
  omega

theorem spread_member (hac : IsAC F) (T : Q.powersetCard (d+1)) (ht : T.val ∈ F) :
    spread Q d μ T = μ ⟨T.val,ht⟩ := by
  unfold spread
  rw [sum_eq_single (⟨T.val,ht⟩ : F)]
  · change (if T.val ⊆ T.val then
      μ ⟨T.val,ht⟩ / ((T.val.card-d).choose (d+1-d) : ℚ) else 0) = _
    simp [(mem_powersetCard.mp T.property).2]
  · intro A _ hn
    exact if_neg fun h => hn (Subtype.ext (hac _ ht _ A.property h).symm)
  · exact fun hn => (hn (mem_univ _)).elim

variable [Fintype α]

theorem spread_zero (hq : 2*(d+1) < Q.card) (hs : ∀ A ∈ F, A ⊆ Q)
    (hac : IsAC F) (hlevels : EndLevels d Q F) (hno : NoOpposite (d+1) Q F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) (hz : incidence d F μ = 0) :
    spread Q d μ = 0 := by
  have hv := all_layer_moments (Nat.le_succ d) (spread Q d μ)
    (fun T ht => (spread_exact hs hsize μ ht).trans (exact_moments_zero hz T ht))
  obtain ⟨he,hzero⟩ := boundary_eq hq hs hac hlevels hno hv
  have hc : upperLift Q d μ = 0 := by
    refine null_on_complements hvc (all_layer_moments (Nat.le_succ d) _ hzero) ?_
    intro T hn
    by_contra hnot
    exact hn ((congrFun he T).trans (if_neg hnot))
  apply null_on_members hvc hv
  intro T hn
  by_contra ht
  apply hn
  rw [upper_off hq.le hlevels _ ht,hc]
  simp [avoid]

theorem end_injective (hq : 2*(d+1) < Q.card) (hs : ∀ A ∈ F, A ⊆ Q)
    (hac : IsAC F) (hlevels : EndLevels d Q F) (hno : NoOpposite (d+1) Q F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) :
    Function.Injective (incidence d F) := by
  intro μ ν he
  let ρ := μ - ν
  have hz : incidence d F ρ = 0 := by unfold ρ;rw [map_sub,he,sub_self]
  have hsp := spread_zero hq hs hac hlevels hno hvc hsize hz
  suffices h0 : ρ = 0 from sub_eq_zero.mp h0
  funext A
  generalize hk : A.val.card = k
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    rcases (hsize _ A.property).eq_or_lt with hmin | hbig
    · let T : Q.powersetCard (d+1) :=
        ⟨A.val,mem_powersetCard.mpr ⟨hs _ A.property,hmin.symm⟩⟩
      exact (spread_member hac T A.property).symm.trans (congrFun hsp T)
    have hsm (B : F) (hb : B.val.card < A.val.card) : ρ B = 0 :=
      ih B.val.card (by omega) B rfl
    have hext (B : Finset α) (hb : B ∈ F) (hlt : A.val.card < B.card) :
        OutsideVC d A.val.card F B := by
      have hl := hlevels A.val A.property hbig
      rw [card_sdiff_of_subset (hs _ A.property)] at hl
      apply outside_of_few hs
      rw [card_sdiff_of_subset (hs _ hb)]
      omega
    have ha : A.val ∈ shadow A.val.card F :=
      mem_shadow.mpr ⟨rfl,A.val,A.property,Subset.rfl⟩
    have hdr := Nat.le_of_succ_le (hsize _ A.property)
    let g := lowerFamily d A.val.card ρ
    have hn (T : Finset α) (ht : T.card = d) : moment g T = 0 :=
      (lowerFamily_moment hdr hsm ht).trans (exact_moments_zero hz T ht)
    have hm := either_zero (A := A.val) hvc (Or.inr (residual_dot_family hac hdr hext ρ g hn))
      hdr hn
    exact (lowerFamily_at_member hac ρ A ha (d := d)).symm.trans
      ((moment_member g (shadow_ac _ _) ⟨A.val,ha⟩).symm.trans hm)

theorem end_shadow_bound (hq : 2*(d+1) < Q.card) (hs : ∀ A ∈ F, A ⊆ Q)
    (hac : IsAC F) (hlevels : EndLevels d Q F) (hno : NoOpposite (d+1) Q F)
    (hvc : F.vcDim ≤ d) (hsize : Large d F) :
    F.card ≤ (shadow d F).card :=
  card_le_shadow_of_injective (end_injective hq hs hac hlevels hno hvc hsize)

theorem short_failure_opposite (hq : Q.card = 2*d+3) (hs : ∀ A ∈ F, A ⊆ Q)
    (hac : IsAC F) (hvc : F.vcDim ≤ d) (hsize : Large d F)
    (hbad : (shadow d F).card < F.card) :
    ∃ A ∈ F, A.card = d+1 ∧ Q \ A ∈ F := by
  by_contra! hn
  have hl : EndLevels d Q F := by
    intro A ha hlt
    rw [card_sdiff_of_subset (hs A ha)]
    omega
  exact hbad.not_ge (end_shadow_bound (by omega) hs hac hl hn hvc hsize)

end VCShadow
