import PermFactor

/-! The sign sum over the pointwise stabilizer vanishes unless at
most one position is free. Useful for determinants and all functions of
the number of fixed points. -/
namespace OMA.S_half_connected_spanning_subgraphs.PermutationCore
open Finset Equiv

variable {α : Type} [Fintype α] [DecidableEq α]

def Fixes (S : Finset α) (σ : Perm α) : Prop := ∀ i ∈ S, σ i = i

instance (S : Finset α) (σ : Perm α) : Decidable (Fixes S σ) := by
  unfold Fixes
  infer_instance

lemma sign_right (i j : α) (hne : i ≠ j) (σ : Perm α) :
    orientation (σ * Equiv.swap i j) = - orientation σ := by
  simp [orientation,Perm.sign_swap hne]

theorem free_two (S : Finset α) (i j : α) (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) :
    (∑ σ : Perm α, if Fixes S σ then orientation σ else 0) = 0 := by
  let f := fun σ : Perm α => if Fixes S σ then orientation σ else 0
  let e := Equiv.mulRight (Equiv.swap i j)
  have he (σ : Perm α) : f (e σ) = - f σ := by
    have hx : Fixes S (σ * Equiv.swap i j) ↔ Fixes S σ := by
      unfold Fixes
      apply forall_congr'
      intro x
      apply forall_congr'
      intro h
      rw [Perm.mul_apply,swap_apply_of_ne_of_ne (fun ht => hi (ht ▸ h))
                                      (fun ht => hj (ht ▸ h))]
    change (if Fixes S (σ * Equiv.swap i j) then orientation (σ * Equiv.swap i j) else 0) =
           -(if Fixes S σ then orientation σ else 0)
    rw [hx,sign_right i j hne]
    split <;> simp
  have ht := Equiv.sum_comp e f
  simp only [he,sum_neg_distrib] at ht
  change ∑ σ, f σ = 0
  linarith

lemma forced (S : Finset α) (i : α) (hi : ∀ x, x ≠ i → x ∈ S)
    (σ : Perm α) (h : Fixes S σ) : σ = 1 := by
  ext x
  change σ x = x
  by_cases hx : x = i
  · subst x
    by_contra hne
    exact hne (σ.injective (h (σ i) (hi _ hne)))
  exact h x (hi x hx)

theorem stabilizer (S : Finset α) :
    (∑ σ : Perm α, if Fixes S σ then orientation σ else 0) =
      if (univ \ S).card ≤ 1 then (1:ℤ) else 0 := by
  by_cases hs : (univ \ S).card ≤ 1
  · rw [if_pos hs,sum_eq_single (1 : Perm α)]
    · simp [Fixes,orientation]
    · intro σ _ he
      apply if_neg
      intro hf
      apply he
      by_cases h : ∃ i, i ∉ S
      · obtain ⟨i,hi⟩ := h
        apply forced S i _ σ hf
        intro x hx
        by_contra hn
        exact hx ((card_le_one.mp hs)
          (mem_sdiff.mpr ⟨mem_univ _,hn⟩) (mem_sdiff.mpr ⟨mem_univ _,hi⟩))
      · push Not at h
        ext x
        exact hf x (h x)
    · simp
  rw [if_neg hs]
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp (lt_of_not_ge hs)
  exact free_two S i j (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2 hne

lemma univ_erase {S : Finset α} (hs : (univ \ S).card ≤ 1) (hne : S ≠ univ) :
    ∃ i, S = univ.erase i := by
  have h : ∃ i, i ∉ S := by
    by_contra! hn
    exact hne (eq_univ_of_forall hn)
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  ext x
  rw [mem_erase,mem_univ,and_true]
  constructor
  · exact fun hx e => hi (e ▸ hx)
  intro hxi
  by_contra hnx
  exact hxi ((card_le_one.mp hs)
    (mem_sdiff.mpr ⟨mem_univ _,hnx⟩) (mem_sdiff.mpr ⟨mem_univ _,hi⟩))

theorem top_sum {G : Type*} [AddCommMonoid G] (f : Finset α → G) :
    (∑ s ∈ (univ : Finset α).powerset with (univ \ s).card ≤ 1, f s) =
      f univ + ∑ i : α, f (univ.erase i) := by
  have he : (univ : Finset α).powerset.filter (fun s => (univ \ s).card ≤ 1) =
      insert univ (univ.image (fun i => (univ : Finset α).erase i)) := by
    ext s
    simp only [mem_filter,mem_powerset,subset_univ,true_and,mem_insert,mem_image,mem_univ]
    constructor
    · intro hs
      by_cases hx : s = univ
      · exact Or.inl hx
      obtain ⟨i,hi⟩ := univ_erase hs hx
      exact Or.inr ⟨i,hi.symm⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · simp
      · rw [card_le_one]
        intro a ha b hb
        simp at ha hb
        exact ha.trans hb.symm
  have hn : (univ : Finset α) ∉ univ.image (fun i => (univ : Finset α).erase i) := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact notMem_erase i _ (hi.symm ▸ mem_univ i)
  have hu : Set.InjOn (fun i => (univ : Finset α).erase i) (↑univ : Set α) := by
    intro i _ j _ hij
    by_contra hne
    have hm := mem_erase.mpr ⟨hne,mem_univ i⟩
    rw [←hij] at hm
    exact notMem_erase i _ hm
  rw [he,sum_insert hn,sum_image hu]

#print axioms stabilizer
#print axioms top_sum
end OMA.S_half_connected_spanning_subgraphs.PermutationCore
