import SparseRight

namespace Tri286.Advance
open Finset Tri286.Parity OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical
variable {v : ℕ} {r : ℕ → ℕ} {K : ℕ}

lemma excursion_length (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (h : rightBound r K) (hk : 0 < K) (x z : ℕ) (le : x ≤ z)
    (dense : ∀ i, x ≤ i → i < z → 8*i+17*(rights r x).card ≤ 8*x+17*(rights r i).card) :
    (rights r z).card ≤ (rights r x).card+68*K+1 := by
  let b := (rights r x).card
  let m := (rights r z).card-b
  let F := rights r z \ rights r x
  let S := F.filter fun i => b < i-r i
  have sub : rights r x ⊆ rights r z := filter_subset_filter _ (range_mono le)
  have c : F.card=m := card_sdiff_of_subset sub
  have mem (i : ℕ) (hi : i ∈ F) : x ≤ i ∧ i < z ∧ r i < i := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    exact ⟨le_of_not_gt (fun e => h₂ (mem_filter.mpr ⟨mem_range.mpr e,h₄⟩)),mem_range.mp h₃,h₄⟩
  have cut : S ⊆ F := filter_subset _ _
  have loss := old_right hr h hk x (F \ S) (by
    intro i hi
    obtain ⟨u,w⟩ := mem_sdiff.mp hi
    exact ⟨(mem i u).1,(mem i u).2.2,le_of_not_gt (fun e => w (mem_filter.mpr ⟨u,e⟩))⟩)
  rw [card_sdiff_of_subset cut,c] at loss
  let t (i : ℕ) := (rights r i).card-b
  let A (i : ℕ) := r i+b+K-x
  let B (i : ℕ) := i-r i-b
  have eq (i : ℕ) (hi : i ∈ S) : t i+b=(rights r i).card ∧
      A i+x=r i+b+K ∧ B i+r i+b=i ∧ r i < i := by
    obtain ⟨l,_,u⟩ := mem i (cut hi)
    have := (mem_filter.mp hi).2
    have br := between r x i l
    have := h i u
    dsimp [t,A,B,b] at *
    omega
  have bound : m ≤ 68*K+1 := by
    apply pack_cost S A B t m K (by omega) (c ▸ card_le_card cut)
    · intro i hi j hj e
      have := eq i hi
      have := eq j hj
      exact row_inj_Y r hr (by omega)
    · intro i hi j hj e
      have := eq i hi
      have := eq j hj
      exact projection_inj_Y r hr i j (Or.inl (by omega))
    · intro i hi j hj e
      have p := eq i hi
      have q := eq j hj
      rcases lt_trichotomy i j with lt|same|lt
      · have := before p.2.2.2 lt;omega
      · exact same
      have := before q.2.2.2 lt;omega
    · intro i hi j hj e
      have := eq i hi
      have := eq j hj
      exact projection_inj_Y r hr i j (Or.inr (by omega))
    intro i hi
    obtain ⟨l,u,w⟩ := mem i (cut hi)
    have e := eq i hi
    have q := dense i l u
    have := before w u
    have := h i w
    dsimp only [m,b] at *
    omega
  dsimp only [m,b] at bound
  omega

/-- Every input interval has positive-side density strictly below one half
up to a boundary term controlled only by the advance. -/
theorem right_window (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (h : rightBound r K) (hk : 0 < K) (x z : ℕ) (le : x ≤ z) :
    17*(rights r z).card+8*x ≤ 17*(rights r x).card+8*z+17*(68*K+1) := by
  let p (i : ℕ) := 17*(rights r i).card+(8*z-8*i)
  obtain ⟨u,hu,b⟩ := exists_min_image (Icc x z) p ⟨x,mem_Icc.mpr ⟨le_rfl,le⟩⟩
  obtain ⟨l,m⟩ := mem_Icc.mp hu
  have a := b x (mem_Icc.mpr ⟨le_rfl,le⟩)
  have bound := excursion_length hr h hk u z m (by
    intro i hi lt
    have e := b i (mem_Icc.mpr ⟨by omega,lt.le⟩)
    dsimp [p] at e
    omega)
  dsimp [p] at a
  omega

lemma barrier (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (h : rightBound r K) (hk : 0 < K) (x i : ℕ) (le : x ≤ i) (hi : r i < i) :
    x ≤ 2*(rights r x).card+(2*r i-i)+4*(35*K)+1 := by
  have := right_window hr h hk x i le
  have := h i hi
  have := (hr i).1
  omega

end Tri286.Advance
