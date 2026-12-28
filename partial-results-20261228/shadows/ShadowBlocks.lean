import ShadowBase
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
# Two exchangeable blocks, possibly with unused ground elements

A block profile records only the two intersection sizes. Each occupied
profile contains all choices of these sizes. There is no assumption of
a common total size.
-/

namespace VCShadow.Blocks

open Finset

variable {α : Type*} [DecidableEq α]
variable {X Y S T A B : Finset α} {F : Finset (Finset α)} {d a b : ℕ}

def prof (X Y A : Finset α) : ℕ × ℕ :=
  ((A ∩ X).card, (A ∩ Y).card)

def grid (F : Finset (Finset α)) (X Y : Finset α) :=
  F.image (prof X Y)

structure System (F : Finset (Finset α)) (X Y : Finset α) : Prop where
  disj : Disjoint X Y
  supp : ∀ A ∈ F, A ⊆ X ∪ Y
  full : ∀ P ∈ grid F X Y, ∀ A ⊆ X, ∀ B ⊆ Y,
    A.card = P.1 → B.card = P.2 → A ∪ B ∈ F

theorem split_set (hs : S ⊆ X ∪ Y) : (S ∩ X) ∪ (S ∩ Y) = S := by
  ext i
  simp only [mem_union, mem_inter]
  have hh : i ∈ S → i ∈ X ∨ i ∈ Y := fun hi => mem_union.mp (hs hi)
  tauto

omit [DecidableEq α] in
theorem sub_disj (hd : Disjoint X Y) (hs : S ⊆ X) (ht : T ⊆ Y) : Disjoint S T :=
  disjoint_left.mpr fun _ hi hj => disjoint_left.mp hd (hs hi) (ht hj)

theorem split_size (hd : Disjoint X Y) (hs : S ⊆ X ∪ Y) :
    (S ∩ X).card + (S ∩ Y).card = S.card := by
  have hh := card_union_of_disjoint
    (sub_disj hd (inter_subset_right (s₁ := S)) (inter_subset_right (s₁ := S)))
  rw [split_set hs] at hh
  exact hh.symm

theorem split_profile (hd : Disjoint X Y) (ha : A ⊆ X) (hb : B ⊆ Y) :
    prof X Y (A ∪ B) = (A.card, B.card) := by
  have h1 : (A ∪ B) ∩ X = A := by
    ext i
    simp only [mem_union, mem_inter]
    have hl := fun h : i ∈ A => ha h
    have hr := fun h : i ∈ B => disjoint_left.mp hd.symm (hb h)
    tauto
  have h2 : (A ∪ B) ∩ Y = B := by
    ext i
    simp only [mem_union, mem_inter]
    have hl := fun h : i ∈ B => hb h
    have hr := fun h : i ∈ A => disjoint_left.mp hd (ha h)
    tauto
  simp [prof, h1, h2]

omit [DecidableEq α] in
theorem pick_count (hle : a ≤ X.card) : ∃ A ⊆ X, A.card = a := by
  obtain ⟨A, _, ha, hc⟩ := exists_subsuperset_card_eq (empty_subset X) (by simp) hle
  exact ⟨A, ha, hc⟩

theorem grid_bounds {P : ℕ × ℕ} (hp : P ∈ grid F X Y) :
    P.1 ≤ X.card ∧ P.2 ≤ Y.card := by
  obtain ⟨A, _, rfl⟩ := mem_image.mp hp
  exact ⟨card_le_card inter_subset_right, card_le_card inter_subset_right⟩

theorem System.grid_large (h : System F X Y) (hl : Large d F)
    {P : ℕ × ℕ} (hp : P ∈ grid F X Y) : d < P.1 + P.2 := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
  change d < (A ∩ X).card + (A ∩ Y).card
  rw [split_size h.disj (h.supp A ha)]
  exact hl A ha

theorem System.grid_ac (h : System F X Y) (hac : IsAC F) :
    IsAntichain (· ≤ ·) (grid F X Y : Set (ℕ × ℕ)) := by
  intro P hp Q hq hne hle
  obtain ⟨A, ha, he⟩ := mem_image.mp (show Q ∈ grid F X Y from hq)
  subst Q
  obtain ⟨L, hl, hlc⟩ := pick_count (show P.1 ≤ (A ∩ X).card from hle.1)
  obtain ⟨R, hr, hrc⟩ := pick_count (show P.2 ≤ (A ∩ Y).card from hle.2)
  have hlx := hl.trans inter_subset_right
  have hry := hr.trans inter_subset_right
  have hf := h.full P hp L hlx R hry hlc hrc
  have hu : L ∪ R = A := hac _ hf _ ha
    (union_subset (hl.trans inter_subset_left) (hr.trans inter_subset_left))
  apply hne
  rw [← hu, split_profile h.disj hlx hry, hlc, hrc]

theorem System.lower_profile (h : System F X Y) {P : ℕ × ℕ} (hp : P ∈ grid F X Y)
    (ha : a ≤ P.1) (hb : b ≤ P.2) (hs : a + b = d) :
    (a,b) ∈ grid (shadow d F) X Y := by
  obtain ⟨A, hA, he⟩ := mem_image.mp hp
  subst P
  obtain ⟨L, hl, hlc⟩ := pick_count (show a ≤ (A ∩ X).card from ha)
  obtain ⟨R, hr, hrc⟩ := pick_count (show b ≤ (A ∩ Y).card from hb)
  have hlx := hl.trans inter_subset_right
  have hry := hr.trans inter_subset_right
  refine mem_image.mpr ⟨L ∪ R, mem_shadow.mpr ⟨?_, A, hA,
    union_subset (hl.trans inter_subset_left) (hr.trans inter_subset_left)⟩, ?_⟩
  · rw [card_union_of_disjoint (sub_disj h.disj hlx hry), hlc, hrc, hs]
  · rw [split_profile h.disj hlx hry, hlc, hrc]

theorem System.down (h : System F X Y) (d : ℕ) : System (shadow d F) X Y := by
  refine ⟨h.disj, ?_, ?_⟩
  · intro T ht
    obtain ⟨_, A, ha, hta⟩ := mem_shadow.mp ht
    exact hta.trans (h.supp _ ha)
  · intro P hp L hl R hr hlc hrc
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hp
    obtain ⟨hc, A, ha, hta⟩ := mem_shadow.mp ht
    have hx : L.card ≤ (A ∩ X).card := by
      rw [hlc]
      exact card_le_card (inter_subset_inter hta Subset.rfl)
    have hy : R.card ≤ (A ∩ Y).card := by
      rw [hrc]
      exact card_le_card (inter_subset_inter hta Subset.rfl)
    obtain ⟨U, hlu, hux, hu⟩ := exists_subsuperset_card_eq hl hx (card_le_card inter_subset_right)
    obtain ⟨V, hrv, hvy, hv⟩ := exists_subsuperset_card_eq hr hy (card_le_card inter_subset_right)
    refine mem_shadow.mpr ⟨?_, U ∪ V, h.full (prof X Y A) (mem_image_of_mem _ ha)
      U hux V hvy hu hv, union_subset_union hlu hrv⟩
    rw [card_union_of_disjoint (sub_disj h.disj hl hr), hlc, hrc]
    exact (split_size h.disj (hta.trans (h.supp _ ha))).trans hc

theorem System.shadow_size (h : System F X Y) {P : ℕ × ℕ}
    (hp : P ∈ grid (shadow d F) X Y) : P.1 + P.2 = d := by
  obtain ⟨A, ha, rfl⟩ := mem_image.mp hp
  exact (split_size h.disj ((h.down d).supp _ ha)).trans (mem_shadow.mp ha).1

theorem choose_trace (hs : S ⊆ X) (ht : T ⊆ S) (ha : T.card ≤ a)
    (hc : S.card - T.card ≤ X.card - a) (hax : a ≤ X.card) :
    ∃ U ⊆ X, U.card = a ∧ S ∩ U = T := by
  have hts := card_le_card ht
  have hxs := card_le_card hs
  obtain ⟨W, hw, hwc⟩ := pick_count (X := X \ S)
    (a := a - T.card) (by rw [card_sdiff_of_subset hs]; omega)
  have hd : Disjoint T W := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hw hj)).2 (ht hi)
  refine ⟨T ∪ W, union_subset (ht.trans hs) (hw.trans sdiff_subset), ?_, ?_⟩
  · rw [card_union_of_disjoint hd, hwc]
    omega
  · ext i
    simp only [mem_inter, mem_union]
    have h1 : i ∈ T → i ∈ S := fun hi => ht hi
    have h2 : i ∈ W → i ∉ S := fun hi => (mem_sdiff.mp (hw hi)).2
    tauto

theorem System.box (h : System F X Y) (hvc : F.vcDim ≤ d) (ha : a ≤ X.card)
    (hb : b ≤ Y.card)
    (hp : ∀ s ≤ a, ∀ t ≤ b, ∃ P ∈ grid F X Y, s ≤ P.1 ∧ a - s ≤ X.card - P.1 ∧
      t ≤ P.2 ∧ b - t ≤ Y.card - P.2) : a + b ≤ d := by
  obtain ⟨L, hl, hlc⟩ := pick_count ha
  obtain ⟨R, hr, hrc⟩ := pick_count hb
  have hd := sub_disj h.disj hl hr
  have hsh : F.Shatters (L ∪ R) := by
    intro Z hz
    have hlz := card_le_card (show Z ∩ L ⊆ L from inter_subset_right)
    have hrz := card_le_card (show Z ∩ R ⊆ R from inter_subset_right)
    obtain ⟨P, hpf, h1, h2, h3, h4⟩ := hp (Z ∩ L).card (by omega)
      (Z ∩ R).card (by omega)
    obtain ⟨hx, hy⟩ := grid_bounds hpf
    obtain ⟨U, hu, huc, htu⟩ := choose_trace hl (inter_subset_right (s₁ := Z))
      h1 (by rwa [hlc]) hx
    obtain ⟨V, hv, hvc', htv⟩ := choose_trace hr (inter_subset_right (s₁ := Z))
      h3 (by rwa [hrc]) hy
    refine ⟨U ∪ V, h.full P hpf U hu V hv huc hvc', ?_⟩
    have hLV := sub_disj h.disj hl hv
    have hRU := sub_disj h.disj.symm hr hu
    calc
      (L ∪ R) ∩ (U ∪ V) = (L ∩ U) ∪ (R ∩ V) := by
        ext i
        simp only [mem_union, mem_inter]
        have hn := fun hi : i ∈ L => disjoint_left.mp hLV hi
        have hn' := fun hi : i ∈ R => disjoint_left.mp hRU hi
        tauto
      _ = Z := by rw [htu, htv, split_set hz]
  have hc := hsh.card_le_vcDim.trans hvc
  rwa [card_union_of_disjoint hd, hlc, hrc] at hc

end VCShadow.Blocks
