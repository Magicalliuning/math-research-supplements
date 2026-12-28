import ShadowNullEnergy

/-!
# Lowering to d+1 and expressing larger rows through disjointness
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
variable {Q S B : Finset α} {d r : ℕ}

theorem layer_count (hb : B ⊆ Q) (hs : S ⊆ B) (hr : S.card ≤ r) :
    (univ.filter (fun X : Q.powersetCard r => S ⊆ X.val ∧ X.val ⊆ B)).card =
    (B.card-S.card).choose (r-S.card) := by
  rw [← card_sdiff_of_subset hs, ← card_powersetCard]
  refine card_bij (fun X _ => X.val \ S) ?_ ?_ ?_
  · intro X hx
    obtain ⟨_, hsx, hxb⟩ := mem_filter.mp hx
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left S hxb, by
      rw [card_sdiff_of_subset hsx,(mem_powersetCard.mp X.property).2]⟩
  · intro X hx Y hy he
    apply Subtype.ext
    rw [← union_sdiff_of_subset (mem_filter.mp hx).2.1, he,
      union_sdiff_of_subset (mem_filter.mp hy).2.1]
  · intro Y hy
    obtain ⟨hys,hyc⟩ := mem_powersetCard.mp hy
    have hd := (subset_sdiff.mp hys).2.symm
    have hsub := union_subset hs (hys.trans sdiff_subset)
    have hc : (S ∪ Y).card = r := by rw [card_union_of_disjoint hd]; omega
    refine ⟨⟨S ∪ Y,mem_powersetCard.mpr ⟨hsub.trans hb,hc⟩⟩,
      mem_filter.mpr ⟨mem_univ _,subset_union_left,hsub⟩,?_⟩
    exact (union_sdiff_left S Y).trans (sdiff_eq_self_of_disjoint hd.symm)

theorem layer_count_scaled (hb : B ⊆ Q) (hs : S ⊆ B) (hr : S.card ≤ r)
    (hrb : r ≤ B.card) (q : ℚ) :
    (∑ X : Q.powersetCard r, if S ⊆ X.val ∧ X.val ⊆ B then
      q / ((B.card-S.card).choose (r-S.card) : ℚ) else 0) = q := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,layer_count hb hs hr]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

def portion (d : ℕ) (μ : F → ℚ) (A : F) : ℚ :=
  μ A / ((A.val.card-d).choose (d+1-d) : ℚ)

def spread (Q : Finset α) (d : ℕ) (μ : F → ℚ) (R : Q.powersetCard (d+1)) : ℚ :=
  ∑ A : F, if R.val ⊆ A.val then portion d μ A else 0

theorem spread_exact (hs : ∀ A ∈ F, A ⊆ Q) (hl : Large d F)
    (μ : F → ℚ) (ht : S.card = d) : moment (spread Q d μ) S = moment μ S := by
  unfold moment spread
  simp_rw [show ∀ R : Q.powersetCard (d+1),
    (if S ⊆ R.val then ∑ A : F, if R.val ⊆ A.val then portion d μ A else 0 else 0) =
      ∑ A : F, if S ⊆ R.val ∧ R.val ⊆ A.val then portion d μ A else 0 from
        fun R => by by_cases h : S ⊆ R.val <;> simp [h]]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro A _
  by_cases hsa : S ⊆ A.val
  · rw [if_pos hsa]
    have he := layer_count_scaled (hs A.val A.property) hsa (by omega : S.card ≤ d+1)
      (hl _ A.property) (μ A)
    rw [ht] at he
    exact he
  · rw [if_neg hsa]
    exact sum_eq_zero fun R _ => if_neg fun h => hsa (h.1.trans h.2)

theorem full_layer_shadow (Q : Finset α) (r : ℕ) :
    shadow r ({Q} : Finset (Finset α)) = Q.powersetCard r := by
  simp [shadow]

theorem all_layer_moments [Fintype α] (hdr : d ≤ r) (ν : Q.powersetCard r → ℚ)
    (hz : ∀ T : Finset α, T.card = d → moment ν T = 0) :
    ∀ T : Finset α, T.card ≤ d → moment ν T = 0 := by
  have hh : ∀ ρ : shadow r ({Q} : Finset (Finset α)) → ℚ,
      (∀ T : Finset α, T.card = d → moment ρ T = 0) →
      ∀ T : Finset α, T.card ≤ d → moment ρ T = 0 := fun _ h => uniform_moments hdr h
  rw [full_layer_shadow] at hh
  exact hh ν hz

def topPiece (Q : Finset α) (d : ℕ) (A : Finset α) (q : ℚ)
    (T : Q.powersetCard (d+1)) : ℚ :=
  if Q \ A ⊆ T.val then
    q / (((Q.card-(d+1)) - (Q \ A).card).choose ((d+1)-(Q \ A).card) : ℚ)
  else 0

theorem topPiece_avoid (hq : 2*(d+1) ≤ Q.card) 
    (hs : (Q \ B).card ≤ d+1) (q : ℚ) (R : Q.powersetCard (d+1)) :
    avoid (topPiece Q d B q) R = if R.val ⊆ B then q else 0 := by
  obtain ⟨hr,hrc⟩ := mem_powersetCard.mp R.property
  have hc : (Q \ R.val).card = Q.card-(d+1) := by rw [card_sdiff_of_subset hr, hrc]
  by_cases hrb : R.val ⊆ B
  · rw [if_pos hrb]
    have he := layer_count_scaled (show Q \ R.val ⊆ Q from sdiff_subset)
      (sdiff_subset_sdiff_right Q hrb) hs (by omega) q
    rw [hc] at he
    refine Eq.trans ?_ he
    refine sum_congr rfl ?_
    intro T _
    have hi : T.val ⊆ Q \ R.val ↔ Disjoint R.val T.val := by
      rw [subset_sdiff,and_iff_right (mem_powersetCard.mp T.property).1,disjoint_comm]
    by_cases hd : Disjoint R.val T.val <;> simp [topPiece,hi,hd]
  · rw [if_neg hrb]
    refine sum_eq_zero ?_
    intro T _
    by_cases hd : Disjoint R.val T.val
    · have hn : ¬ Q \ B ⊆ T.val := by
        intro hsub
        apply hrb
        intro i hi
        by_contra hnot
        exact disjoint_left.mp hd hi (hsub (mem_sdiff.mpr ⟨hr hi,hnot⟩))
      rw [if_pos hd]
      exact if_neg hn
    · exact if_neg hd

def upperLift (Q : Finset α) (d : ℕ) (μ : F → ℚ) (T : Q.powersetCard (d+1)) : ℚ :=
  ∑ A : F, if d+1 < A.val.card then topPiece Q d A.val (portion d μ A) T else 0

theorem upperLift_avoid (hq : 2*(d+1) ≤ Q.card)
    (hlevels : ∀ A ∈ F, d+1 < A.card → (Q \ A).card ≤ d+1)
    (μ : F → ℚ) (R : Q.powersetCard (d+1)) :
    avoid (upperLift Q d μ) R =
      ∑ A : F, if d+1 < A.val.card ∧ R.val ⊆ A.val then portion d μ A else 0 := by
  unfold avoid upperLift
  let g := fun (A : F) (T : Q.powersetCard (d+1)) =>
    if d+1 < A.val.card then
      (if Disjoint R.val T.val then topPiece Q d A.val (portion d μ A) T else 0)
    else 0
  have he (T : Q.powersetCard (d+1)) :
      (if Disjoint R.val T.val then ∑ A : F, if d+1 < A.val.card then
        topPiece Q d A.val (portion d μ A) T else 0 else 0) = ∑ A : F, g A T := by
    by_cases h : Disjoint R.val T.val <;> simp [h,g]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro A _
  by_cases ha : d+1 < A.val.card
  · simp only [g,ha,if_true,true_and]
    exact topPiece_avoid hq (hlevels _ A.property ha) _ R
  · simp [g,ha]

end VCShadow
