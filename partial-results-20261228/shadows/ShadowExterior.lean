import ShadowReduction

/-!
# Testing a lowered family on complements

A test for X asks whether every signed measure on the r-shadow with
zero d-moments has total zero on the r-subsets of X. It suffices to
control shattering outside X. The test also holds when X misses at
most d ground elements. The Gram identity below only uses real finite
sums over the rationals.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α] {d r : ℕ} {F : Finset (Finset α)}
variable {X T : Finset α}

def OutsideVC (d r : ℕ) (F : Finset (Finset α)) (X : Finset α) : Prop :=
  ∀ S : Finset α, Disjoint S X → (shadow r F).Shatters S → S.card ≤ d

def sumInside (F : Finset (Finset α)) (r : ℕ) (X : Finset α)
    (ν : shadow r F → ℚ) : ℚ :=
  ∑ R : shadow r F, if R.val ⊆ X then ν R else 0

def Test (d r : ℕ) (F : Finset (Finset α)) (X : Finset α) : Prop :=
  ∀ ν : shadow r F → ℚ,
    (∀ S : Finset α, S.card = d → moment ν S = 0) → sumInside F r X ν = 0

/-- Test either outside each larger member or outside each of its
    single deletions. The two versions serve different purposes. -/
def Exterior (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → OutsideVC d A.card F B

def ExteriorPlus (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → ∀ i : α, OutsideVC d A.card F (B.erase i)

theorem OutsideVC.mono {G : Finset (Finset α)} {Y : Finset α}
    (h : OutsideVC d r F X) (hgf : G ⊆ F) (hxy : X ⊆ Y) :
    OutsideVC d r G Y :=
  fun S hs hsh => h S (disjoint_of_subset_right hxy hs)
    (hsh.mono_left (shadow_mono hgf))

theorem ExteriorPlus.subfamily {G : Finset (Finset α)}
    (h : ExteriorPlus d F) (hgf : G ⊆ F) : ExteriorPlus d G :=
  fun A ha B hb hlt i => (h A (hgf ha) B (hgf hb) hlt i).mono hgf Subset.rfl

theorem ExteriorPlus.weak (h : ExteriorPlus d F) : Exterior d F := by
  intro A ha B hb hlt
  obtain ⟨i, _⟩ := card_pos.mp (show 0 < B.card by omega)
  exact (h A ha B hb hlt i).mono Subset.rfl (erase_subset _ _)

theorem outside_of_few {Q : Finset α} (hs : ∀ B ∈ F, B ⊆ Q)
    (hx : (Q \ X).card ≤ d) : OutsideVC d r F X := by
  intro S hd hsh
  obtain ⟨R, hr, hsr⟩ := hsh.exists_superset
  obtain ⟨_, B, hb, hrb⟩ := mem_shadow.mp hr
  have hsub : S ⊆ Q \ X := subset_sdiff.mpr ⟨hsr.trans (hrb.trans (hs B hb)), hd⟩
  exact (card_le_card hsub).trans hx

theorem row_no_original (hac : IsAC F) {B : Finset α} (hb : B ∈ F)
    (hr : r < B.card) (hx : X ⊆ B) (R : shadow r F) (hrx : R.val ⊆ X) :
    R.val ∉ F := by
  intro hrF
  have he := hac _ hrF B hb (hrx.trans hx)
  have hc := (mem_shadow.mp R.property).1
  rw [he] at hc
  omega

variable [Fintype α]

theorem OutsideVC.test (h : OutsideVC d r F X) (hdr : d ≤ r) : Test d r F X := by
  intro ν hz
  let Y := univ \ X
  have hall : ∀ S ⊆ Y, moment ν S = 0 := by
    intro S hs
    generalize hk : S.card = k
    induction k using Nat.strong_induction_on generalizing S with
    | h k ih =>
      by_contra hn
      have hsh := shatters_of_min_moment hn
        (fun U hu huc => ih U.card (by omega) U (hu.trans hs) rfl)
      exact hn (uniform_moments hdr hz S (h S (subset_sdiff.mp hs).2 hsh))
  have he : sumInside F r X ν = cell ν ∅ Y := by
    unfold sumInside cell
    refine sum_congr rfl ?_
    intro R _
    have hd : Disjoint Y R.val ↔ R.val ⊆ X := by
      constructor
      · intro hdis i hi
        by_contra hiX
        exact disjoint_left.mp hdis (mem_sdiff.mpr ⟨mem_univ _, hiX⟩) hi
      · intro hr
        exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (hr hj)
    simp [hd]
  rw [he, cell_formula ν _ _ (by simp) (by
    rw [empty_union]; exact fun U hu _ => hall U hu), empty_union, hall Y Subset.rfl, mul_zero]

def residual (F : Finset (Finset α)) (r : ℕ) : Finset (shadow r F) :=
  univ.filter (fun R => R.val ∉ F)

omit [Fintype α] in
theorem residual_dot_zero (ν : shadow r F → ℚ)
    (q : ℚ) (hx : ∀ R : shadow r F, R.val ⊆ X → R.val ∉ F)
    (hz : sumInside F r X ν = 0) :
    ∑ R ∈ residual F r, ν R * lowerRow d r F X q R = 0 := by
  rw [sum_subset (show residual F r ⊆ univ from subset_univ _) (by
    intro R _ hn
    have hnot : ¬R.val ⊆ X := fun hsub => hn (mem_filter.mpr ⟨mem_univ _, hx R hsub⟩)
    simp [lowerRow, hnot])]
  let l := q / ((X.card - d).choose (r - d) : ℚ)
  calc
    _ = (sumInside F r X ν) * l := by
      unfold sumInside
      rw [sum_mul]
      exact sum_congr rfl fun R _ => by by_cases hr : R.val ⊆ X <;> simp [lowerRow, hr, l]
    _ = 0 := by rw [hz, zero_mul]

omit [Fintype α] in
theorem residual_dot_small (ν : shadow r F → ℚ) (q : ℚ) (hx : X ∈ F)
    (hxr : X.card ≤ r) :
    ∑ R ∈ residual F r, ν R * lowerRow d r F X q R = 0 := by
  refine sum_eq_zero ?_
  intro R hr
  have hc := (mem_shadow.mp R.property).1
  have hn : ¬ R.val ⊆ X := by
    intro h
    have he := eq_of_subset_of_card_le h (by omega)
    exact (mem_filter.mp hr).2 (he.symm ▸ hx)
  simp [lowerRow, hn]

theorem residual_dot_family (hac : IsAC F) (hdr : d ≤ r)
    (he : ∀ B ∈ F, r < B.card → OutsideVC d r F B) (μ : F → ℚ)
    (ν : shadow r F → ℚ) (hz : ∀ S : Finset α, S.card = d → moment ν S = 0) :
    ∑ R ∈ residual F r, ν R * lowerFamily d r μ R = 0 := by
  unfold lowerFamily
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro B _
  rcases le_or_gt B.val.card r with hle | hlt
  · exact residual_dot_small ν (μ B) B.property hle
  · exact residual_dot_zero ν (μ B) (row_no_original hac B.property hlt Subset.rfl)
      ((he _ B.property hlt).test hdr ν hz)

omit [Fintype α] in
theorem residual_vanish {ν : shadow r F → ℚ}
    (h : ∑ R ∈ residual F r, ν R * ν R = 0)
    (R : shadow r F) (hne : R.val ∉ F) : ν R = 0 := by
  have hh := (sum_eq_zero_iff_of_nonneg (s := residual F r)
    (f := fun Y => ν Y * ν Y) (fun _ _ => mul_self_nonneg _)).mp h R
      (mem_filter.mpr ⟨mem_univ _, hne⟩)
  exact mul_self_eq_zero.mp hh

end VCShadow
