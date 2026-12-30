import ShadowProjection

/-!
# Swapping two points outside a chosen set

A minimum support test on the slice stays supported on the occupied
shadow under each transposition away from the chosen set.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {d r : ℕ}
variable {Q E S B : Finset α} {i j : α} {l : SumRule α} {f : Finset α → ℚ}

def flipSet (i j : α) (A : Finset α) := A.image (Equiv.swap i j)

theorem flip_twice (i j : α) (A : Finset α) : flipSet i j (flipSet i j A) = A := by
  simp [flipSet, image_image, Function.comp_def, Equiv.swap_apply_self]

theorem flip_card (i j : α) (A : Finset α) : (flipSet i j A).card = A.card :=
  card_image_of_injective _ (Equiv.swap i j).injective

theorem flip_mem {x : α} {A : Finset α} :
    x ∈ flipSet i j A ↔ Equiv.swap i j x ∈ A := by
  constructor
  · intro hx
    obtain ⟨y, hy, h⟩ := mem_image.mp hx
    rw [← h, Equiv.swap_apply_self]
    exact hy
  · intro hx
    exact mem_image.mpr ⟨_,hx,Equiv.swap_apply_self i j x⟩

theorem flip_subset : flipSet i j S ⊆ B ↔ S ⊆ flipSet i j B := by
  constructor
  · intro h
    have hh : flipSet i j (flipSet i j S) ⊆ flipSet i j B := image_subset_image h
    rwa [flip_twice] at hh
  · intro h
    have hh : flipSet i j S ⊆ flipSet i j (flipSet i j B) := image_subset_image h
    rwa [flip_twice] at hh

theorem flip_fixed (hi : i ∈ Q) (hj : j ∈ Q) : flipSet i j Q = Q := by
  ext x
  rw [flip_mem, Equiv.swap_apply_def]
  split
  · subst x; simp [hi,hj]
  · split
    · subst x; simp [hi,hj]
    · rfl

theorem flip_trace (hi : i ∉ E) (hj : j ∉ E) (A : Finset α) :
    E ∩ flipSet i j A = E ∩ A := by
  ext x
  rw [mem_inter,mem_inter]
  by_cases hx : x ∈ E
  · have hxi : x ≠ i := fun h => hi (h ▸ hx)
    have hxj : x ≠ j := fun h => hj (h ▸ hx)
    rw [flip_mem,Equiv.swap_apply_of_ne_of_ne hxi hxj]
  · simp [hx]

theorem flip_away (hi : i ∉ E) (hj : j ∉ E) : flipSet i j E = E := by
  have he : E ⊆ flipSet i j E := inter_eq_right.mp (by
    rw [inter_comm, flip_trace hi hj,inter_self])
  exact (eq_of_subset_of_card_le he (flip_card _ _ _).le).symm

def flipRule (l : SumRule α) (i j : α) : SumRule α where
  toFun f := l (f ∘ flipSet i j)
  map_add' f g := map_add l (f ∘ flipSet i j) (g ∘ flipSet i j)
  map_smul' a f := map_smul l a (f ∘ flipSet i j)

theorem OnLayer.flip (hl : OnLayer Q r l) (hi : i ∈ Q) (hj : j ∈ Q) :
    OnLayer Q r (flipRule l i j) := by
  intro g hg
  apply hl
  intro X hx hc
  exact hg _ (flip_subset.mpr (by rwa [flip_fixed hi hj])) ((flip_card i j _).trans hc)

theorem NullThrough.flip (hz : NullThrough d l) (i j : α) :
    NullThrough d (flipRule l i j) := by
  intro S hs
  have he : incFn S ∘ flipSet i j = incFn (flipSet i j S) := by
    ext X
    simp [incFn,flip_subset]
  change l (incFn S ∘ flipSet i j) = 0
  rw [he]
  exact hz _ ((flip_card i j _).le.trans hs)

theorem Degree.flip (hf : Degree d r Q f) (hi : i ∈ Q) (hj : j ∈ Q) :
    Degree d r Q (f ∘ flipSet i j) :=
  fun _ hl hz => hf _ (hl.flip hi hj) (hz.flip i j)

structure SeparatesAt (d r : ℕ) (Q E : Finset α) (F : Finset (Finset α))
    (f : Finset α → ℚ) : Prop where
  low : Degree d r Q f
  one : f E = 1
  avoids : ∀ A ∈ F, A.card = r → ∀ X ⊆ Q, X.card = r → E ∩ X = E ∩ A → f X = 0

def active (Q : Finset α) (r : ℕ) (f : Finset α → ℚ) : Finset (Finset α) :=
  (Q.powersetCard r).filter (fun A => f A ≠ 0)

theorem Middle.separate (h : Middle d r F Q) (he : E ∈ shadow r F) (hn : E ∉ F) :
    ∃ f : Finset α → ℚ, SeparatesAt d r Q E F f := by
  obtain ⟨g,hg,hdep,hrep⟩ := vc_models h.vc r Q E
  obtain ⟨hc,B,hb,heb⟩ := mem_shadow.mp he
  have hone : g E = 1 := by
    rw [hdep E B (by rw [inter_self,inter_eq_left.mpr heb]), hrep B hb]
    exact if_pos heb
  refine ⟨g,hg,hone,?_⟩
  intro A ha hca X _ _ htr
  have hnot : ¬E ⊆ A := fun hea => hn ((eq_of_subset_of_card_le hea (by omega)).symm ▸ ha)
  rw [hdep _ _ htr,hrep A ha]
  exact if_neg hnot

theorem Middle.min_test (h : Middle d r F Q) (he : E ∈ shadow r F) (hn : E ∉ F) :
    ∃ f : Finset α → ℚ, SeparatesAt d r Q E F f ∧
      ∀ g : Finset α → ℚ, SeparatesAt d r Q E F g →
        (active Q r f).card ≤ (active Q r g).card := by
  classical
  have hex : ∃ k : ℕ, ∃ f : Finset α → ℚ, SeparatesAt d r Q E F f ∧ (active Q r f).card = k := by
    obtain ⟨f,hf⟩ := h.separate he hn
    exact ⟨_,f,hf,rfl⟩
  obtain ⟨f,hf,hk⟩ := Nat.find_spec hex
  refine ⟨f,hf,?_⟩
  intro g hg
  rw [hk]
  exact Nat.find_min' hex ⟨g,hg,rfl⟩

variable [Fintype α]

theorem Middle.test_swapped (h : Middle d r F Q) (he : E ∈ shadow r F)
    (hf : SeparatesAt d r Q E F f)
    (hmin : ∀ g : Finset α → ℚ, SeparatesAt d r Q E F g →
        (active Q r f).card ≤ (active Q r g).card)
    (hi : i ∈ Q \ E) (hj : j ∈ Q \ E)
    (hl : OnLayer Q r l) (hk : ∀ B ∈ F, r < B.card → l (belowFn B) = 0) :
    l (f ∘ flipSet i j) = 0 := by
  obtain ⟨hiq,hie⟩ := mem_sdiff.mp hi
  obtain ⟨hjq,hje⟩ := mem_sdiff.mp hj
  let g := f ∘ flipSet i j
  have hg : SeparatesAt d r Q E F g := by
    refine ⟨hf.low.flip hiq hjq, ?_, ?_⟩
    · unfold g
      rw [Function.comp_apply, flip_away hie hje,hf.one]
    intro A ha hc X hx hcx htr
    exact hf.avoids A ha hc (flipSet i j X) (flip_subset.mpr (by rwa [flip_fixed hiq hjq]))
      ((flip_card _ _ _).trans hcx) ((flip_trace hie hje X).trans htr)
  have hv : Vanishes r F g := fun A ha hc => hg.avoids _ ha hc A (h.supp _ ha) hc rfl
  let g' := mask (shadow r F) g
  have hg' : SeparatesAt d r Q E F g' := by
    refine ⟨h.mask_closed hg.low hv, ?_, ?_⟩
    · simp [g',mask,he,hg.one]
    intro A ha hc X hx hcx htr
    simp [g',mask,hg.avoids _ ha hc X hx hcx htr]
  have hle : (active Q r g).card ≤ (active Q r f).card := by
    refine card_le_card_of_injOn (flipSet i j) ?_
      (image_injective (Equiv.swap i j).injective).injOn
    intro X hx
    obtain ⟨hx',hn⟩ := mem_filter.mp hx
    obtain ⟨hxq,hxc⟩ := mem_powersetCard.mp hx'
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨flip_subset.mpr (by rwa [flip_fixed hiq hjq]),(flip_card _ _ _).trans hxc⟩,hn⟩
  have hh : active Q r g' ⊆ active Q r g := by
    intro X hx
    obtain ⟨hx',hn⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx',fun hz => hn (by simp [g',mask,hz])⟩
  have hsame := eq_of_subset_of_card_le hh (hle.trans (hmin g' hg'))
  refine (hl.congr (f := g) (g := g') ?_).trans (h.transfer_test hg.low hv hl hk)
  intro X hx hc
  by_cases hm : X ∈ shadow r F
  · simp [g',mask,hm]
  · have hz : g X = 0 := by
      by_contra hn
      have hxg : X ∈ active Q r g := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hx,hc⟩,hn⟩
      rw [← hsame] at hxg
      exact (mem_filter.mp hxg).2 (by simp [g',mask,hm])
    simp [g',mask,hz]

end VCShadow
