import PatternSlices

/-!
# Summing the independent slice bounds

All patterns on I occur in the upper part. Each pattern obtained by
omitting fewer than r elements has at least |Q| further upper witnesses.
-/
namespace VCShadow.FieldProof
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q I J : Finset α} {d m r : ℕ}

def denseLabels (I : Finset α) (r : ℕ) :=
  I.powerset.filter fun J => (I \ J).card < r

theorem dense_label_count (hi : r ≤ I.card) :
    2^r - 1 ≤ (denseLabels I r).card := by
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hi
  let W := T.powerset.erase T
  have hs (U : Finset α) (hu : U ∈ W) : U ⊆ I :=
    (mem_powerset.mp (mem_erase.mp hu).2).trans ht
  have hh (U : Finset α) (hu : U ∈ W) : I \ (I \ U) = U := by
    ext a
    have h : a ∈ U → a ∈ I := fun ha => hs U hu ha
    simp only [mem_sdiff]
    tauto
  have hinj : Set.InjOn (fun U : Finset α => I \ U) W := by
    intro U hu V hv he
    exact (hh U hu).symm.trans ((congrArg (I \ ·) he).trans (hh V hv))
  have hst : W.image (fun U => I \ U) ⊆ denseLabels I r := by
    intro X hx
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨hne,hmem⟩ := mem_erase.mp hu
    refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩
    rw [hh U hu,← hc]
    exact card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp hmem) hne)
  have hle := card_le_card hst
  rw [card_image_of_injOn hinj] at hle
  unfold W at hle
  rwa [card_erase_of_mem (mem_powerset.mpr Subset.rfl),card_powerset,hc] at hle

theorem Pattern.total (h : Pattern d F Q I) (hl : ∀ A ∈ F, m ≤ A.card)
    (hr : CrossDistance r F) :
    2^I.card + (denseLabels I r).card * Q.card ≤ (upper m F).card := by
  have he : (upper m F).card = ∑ J ∈ I.powerset, (upperSlice m F I J).card :=
    card_eq_sum_card_fiberwise (f := fun A => I ∩ A)
      (fun _ _ => mem_powerset.mpr inter_subset_left)
  have hh : (∑ J ∈ I.powerset, (1 + if (I \ J).card < r then Q.card else 0)) ≤
      ∑ J ∈ I.powerset, (upperSlice m F I J).card := by
    refine sum_le_sum ?_
    intro J hj
    by_cases hmiss : (I \ J).card < r
    · rw [if_pos hmiss,add_comm]
      exact h.dense_slice hl hr (mem_powerset.mp hj) hmiss
    rw [if_neg hmiss,add_zero]
    exact card_pos.mpr (h.slice_nonempty hl (mem_powerset.mp hj))
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_powerset,
    sum_const,nsmul_eq_mul] at hh
  rw [he]
  exact hh

theorem power_growth {s t : ℕ} (h : s ≤ t) :
    2^s + (2^s-1)*(t-s) ≤ 2^t := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [Nat.succ_sub ht,Nat.mul_succ,pow_succ]
    have hle : 2^s ≤ 2^s + (2^s-1)*(t-s) := Nat.le_add_right _ _
    omega

theorem Pattern.exponential (h : Pattern d F Q I) (hl : ∀ A ∈ F, m ≤ A.card)
    (hr : CrossDistance r F) :
    2^r + (2^r-1)*(m+1-r) ≤ (upper m F).card := by
  have hi := h.min_distance hr
  have hsize := h.min_size hl
  have hsum := h.total hl hr
  have h1 := Nat.mul_le_mul_right Q.card (dense_label_count hi)
  have h2 := Nat.mul_le_mul_left (2^r-1)
    (show m+1-r ≤ I.card-r+Q.card by omega)
  rw [mul_add] at h2
  have h3 := power_growth hi
  omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Pattern.total
#print axioms VCShadow.FieldProof.Pattern.exponential
