import Mathlib.Tactic

namespace Erdos564OrderCuts

private theorem separate (l r : Finset ℚ) (hl : l.Nonempty) (hr : r.Nonempty)
    (h : ∀ a ∈ l, ∀ b ∈ r, a < b) :
    ∃ t : ℚ, (∀ a ∈ l, a < t) ∧ (∀ b ∈ r, t < b) := by
  have gap := h _ (l.max'_mem hl) _ (r.min'_mem hr)
  obtain ⟨t, ht, hu⟩ := exists_between gap
  exact ⟨t, fun a ha => lt_of_le_of_lt (l.le_max' a ha) ht,
    fun b hb => lt_of_lt_of_le hu (r.min'_le b hb)⟩

/-- An increasing middle comparison on every ordered triple is exactly
an edgewise system of open intervals between vertex cuts. -/
theorem increasing_iff_cuts {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → V → ℚ) (hw : ∀ x y, x < y → 0 < w x y ∧ w x y < 1) :
    (∀ x y z, x < y → y < z → w x y < w y z) ↔
    ∃ t : V → ℚ, ∀ x y, x < y → t x < w x y ∧ w x y < t y := by
  classical
  constructor
  · intro h
    have cuts (y : V) : ∃ t : ℚ,
        (∀ x, x < y → w x y < t) ∧ (∀ z, y < z → t < w y z) := by
      let l := (Finset.univ.filter fun x : V => x < y).image fun x => w x y
      let r := (Finset.univ.filter fun z : V => y < z).image fun z => w y z
      have left (a : ℚ) : a ∈ l ↔ ∃ x, x < y ∧ w x y = a := by simp [l]
      have right (b : ℚ) : b ∈ r ↔ ∃ z, y < z ∧ w y z = b := by simp [r]
      obtain ⟨t, lo, hi⟩ := separate (insert 0 l) (insert 1 r)
        (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) (by
          intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl | ha <;>
            rcases Finset.mem_insert.mp hb with rfl | hb
          · norm_num
          · obtain ⟨z, hz, rfl⟩ := (right _).mp hb
            exact (hw _ _ hz).1
          · obtain ⟨x, hx, rfl⟩ := (left _).mp ha
            exact (hw _ _ hx).2
          · obtain ⟨x, hx, rfl⟩ := (left _).mp ha
            obtain ⟨z, hz, rfl⟩ := (right _).mp hb
            exact h _ _ _ hx hz)
      exact ⟨t, fun x hx => lo _ (Finset.mem_insert_of_mem ((left _).mpr ⟨x,hx,rfl⟩)),
        fun z hz => hi _ (Finset.mem_insert_of_mem ((right _).mpr ⟨z,hz,rfl⟩))⟩
    choose t ht using cuts
    exact ⟨t, fun x y hxy => ⟨(ht x).2 y hxy, (ht y).1 x hxy⟩⟩
  · rintro ⟨t, ht⟩ x y z hxy hyz
    exact lt_trans (ht x y hxy).2 (ht y z hyz).1

#print axioms increasing_iff_cuts
/-- Each marked subset can be destroyed by deleting one of its vertices. -/
theorem marked_sets_cost {V : Type*} [DecidableEq V] (q : Finset V)
    (marks : Finset (Finset V)) (n : ℕ)
    (hne : ∀ e ∈ marks, e.Nonempty)
    (hit : ∀ u ⊆ q, n ≤ u.card → ∃ e ∈ marks, e ⊆ u) :
    q.card < n + marks.card := by
  classical
  let picked (e : Finset V) (he : e ∈ marks) := (hne e he).choose
  let used := marks.attach.image (fun e => picked e.val e.property)
  have hu : used.card ≤ marks.card := by
    simpa [used] using (Finset.card_image_le (s := marks.attach)
      (f := fun e => picked e.val e.property))
  have small : (q \ used).card < n := by
    by_contra! large
    obtain ⟨e, he, sub⟩ := hit _ Finset.sdiff_subset large
    have rem := sub ((hne e he).choose_spec)
    have mem : picked e he ∈ used := by
      exact Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp rem).2 mem
  have lower := Finset.le_card_sdiff used q
  omega

/-- The sum of consecutive two-step spans has only four boundary terms. -/
theorem sum_two_spans (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (f (i + 2) - f i) =
      f m + f (m + 1) - f 0 - f 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

#print axioms marked_sets_cost
#print axioms sum_two_spans
end Erdos564OrderCuts
