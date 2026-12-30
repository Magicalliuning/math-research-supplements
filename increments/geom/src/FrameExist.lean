import FrameTurn

/- Construct a finite Parseval frame for arbitrary prescribed row energies in
[0,1] of integer total m. No measurable choice of a family of frames is used. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {m n : ℕ}

def middles (w : Vec n) := Finset.univ.filter fun i => 0 < w i ∧ w i < 1

lemma middle_iff (w : Vec n) (i : Fin n) : i ∈ middles w ↔ 0 < w i ∧ w i < 1 := by
  simp [middles]

lemma zero_or_one {w : Vec n} (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) {t : Fin n}
    (ht : t ∉ middles w) : w t = 0 ∨ w t = 1 := by
  rw [middle_iff] at ht
  rcases (hw t).1.eq_or_lt with h|h
  · exact Or.inl h.symm
  exact Or.inr (le_antisymm (hw t).2 (not_lt.mp fun k => ht ⟨h,k⟩))

lemma single_middle {w : Vec n} (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) (hs : ∑ i, w i = m)
    (hc : (middles w).card ≤ 1) (i : Fin n) : w i = 0 ∨ w i = 1 := by
  apply zero_or_one hw
  intro hi
  let u := Finset.univ.erase i
  have h₁ (j) (hj : j ∈ u) : w j = 0 ∨ w j = 1 := by
    apply zero_or_one hw
    intro hj'
    exact (Finset.mem_erase.mp hj).1 (Finset.card_le_one.mp hc j hj' i hi)
  let r := (u.filter fun j => w j = 1).card
  have he : ∑ j ∈ u, w j = (r:ℝ) := by
    unfold r
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro j hj
    rcases h₁ j hj with h|h <;> simp [h]
  have hsum : (r:ℝ) + w i = m := by
    rw [← he, ← hs, show u = Finset.univ.erase i from rfl]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
  obtain ⟨h0,h1⟩ := (middle_iff w i).mp hi
  have hlt : r < m := by exact_mod_cast (show (r:ℝ) < m by linarith)
  have he' : (r:ℝ) + 1 ≤ m := by exact_mod_cast hlt
  linarith

lemma binary_frame (w : Vec n) (h : ∀ i, w i = 0 ∨ w i = 1) (hs : ∑ i, w i = m) :
    ∃ v : Fin n → H m, Frame w v := by
  let s := Finset.univ.filter fun i => w i = 1
  have hi (i) : i ∈ s ↔ w i = 1 := by simp [s]
  have hc : Fintype.card (↥s) = m := by
    rw [Fintype.card_coe]
    apply (Nat.cast_inj (R := ℝ)).mp
    rw [← hs]
    unfold s
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h i with hw|hw <;> simp [hw]
  let e := Fintype.equivFinOfCardEq hc
  let b := EuclideanSpace.basisFun (Fin m) ℂ
  let v := fun i => if hi : i ∈ s then b (e ⟨i,hi⟩) else (0 : H m)
  refine ⟨v, ?_, ?_⟩
  · intro i
    by_cases ht : i ∈ s
    · rw [show v i = b (e ⟨i,ht⟩) from dif_pos ht, b.orthonormal.1, (hi i).mp ht, one_pow]
    · have hw := (h i).resolve_right (mt (hi i).mpr ht)
      simp [v,ht,hw]
  · intro x
    have hsup (i : Fin n) (_ : i ∈ Finset.univ) (hn : ‖inner ℂ x (v i)‖^2 ≠ 0) : w i = 1 := by
      apply (hi i).mp
      by_contra hn'
      simp [v,hn'] at hn
    rw [← Finset.sum_filter_of_ne hsup]
    change (∑ i ∈ s, ‖inner ℂ x (v i)‖^2) = _
    rw [← Finset.sum_attach s (fun i => ‖inner ℂ x (v i)‖^2)]
    change (∑ i : ↥s, ‖inner ℂ x (v i.val)‖^2) = _
    rw [← b.sum_sq_norm_inner_left x, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ => by rw [show v i.val = b (e i) from dif_pos i.property]

lemma closer_pair {w : Vec n} (hw : ∀ i, w i ∈ Icc (0:ℝ) 1)
    {i j : Fin n} (hi : i ∈ middles w) (hj : j ∈ middles w) (hij : i ≠ j) :
    ∃ a b : ℝ, w i ≤ a ∧ b ≤ w i ∧ w i + w j = a+b ∧
      (∀ t, changePair w i j a b t ∈ Icc (0:ℝ) 1) ∧
      (∑ t, changePair w i j a b t) = ∑ t, w t ∧
      (middles (changePair w i j a b)).card < (middles w).card := by
  let a := min (w i + w j) 1
  let b := w i + w j - a
  have h₀ := (middle_iff w i).mp hi
  have h₁ := (middle_iff w j).mp hj
  have ha : w i ≤ a := le_min (le_add_of_nonneg_right h₁.1.le) h₀.2.le
  have hb : 0 ≤ b := sub_nonneg.mpr (min_le_left _ _)
  have hb' : b ≤ w i := sub_le_iff_le_add.mpr
    (add_le_add_right (le_min (le_add_of_nonneg_left h₀.1.le) h₁.2.le : w j ≤ a) _)
  have ha' : a ≤ 1 := min_le_right _ _
  have he : w i+w j = a+b := (add_sub_cancel _ _).symm
  let z := changePair w i j a b
  have hz (t) (ht : t ≠ i) (ht' : t ≠ j) : z t = w t := by simp [z,changePair,ht,ht']
  have hzi : z i = a := by simp [z,changePair]
  have hzj : z j = b := by simp [z,changePair,hij.symm]
  refine ⟨a,b,ha,hb',he,?_,sum_pair z w i j hij (by rw [hzi,hzj,he]) hz,?_⟩
  · intro t
    change z t ∈ _
    by_cases ht : t = i
    · rw [ht,hzi]; exact ⟨h₀.1.le.trans ha,ha'⟩
    by_cases ht' : t = j
    · rw [ht',hzj]; exact ⟨hb,hb'.trans h₀.2.le⟩
    rw [hz t ht ht']; exact hw t
  · have hsub : middles z ⊆ middles w := by
      intro t ht
      by_cases ht₁ : t = i
      · exact ht₁.symm ▸ hi
      by_cases ht₂ : t = j
      · exact ht₂.symm ▸ hj
      rwa [middle_iff, hz t ht₁ ht₂, ← middle_iff] at ht
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset hsub).mpr
    rcases le_total (w i+w j) 1 with hl|hr
    · refine ⟨j,hj,?_⟩
      rw [middle_iff, hzj, show b = 0 by simp [b,a,min_eq_left hl]]
      simp
    · refine ⟨i,hi,?_⟩
      rw [middle_iff, hzi, show a = 1 from min_eq_right hr]
      simp

theorem frame_exists (w : Vec n) (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) (hs : ∑ i, w i = m) :
    ∃ v : Fin n → H m, Frame w v := by
  suffices ∀ l : ℕ, ∀ p : Vec n, (∀ i, p i ∈ Icc (0:ℝ) 1) → ∑ i, p i = m →
      (middles p).card = l → ∃ v : Fin n → H m, Frame p v from
    this _ w hw hs rfl
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro p hp hs' hc
    rcases le_or_gt (middles p).card 1 with hl|hl
    · exact binary_frame p (single_middle hp hs' hl) hs'
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hl
    obtain ⟨a,b,ha,hb,he,hz,ht,hd⟩ := closer_pair hp hi hj hij
    obtain ⟨v,hv⟩ := ih _ (hd.trans_eq hc) _ hz (ht.trans hs') rfl
    exact turn_frame hij hv ha hb he

end SimplexCone
