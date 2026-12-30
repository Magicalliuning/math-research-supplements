import Mathlib.Tactic

namespace Erdos564NestedWindows

/-- Equal pairs of increasing/decreasing chain ranks force strict nesting. -/
theorem nested_of_same_ranks {L U l u e : ℚ} (hL : L ≠ l) (hU : U ≠ u)
    (hLo : L ≤ e) (hHi : e ≤ U) (outside : e < l ∨ u < e)
    (noUp : ¬ (L < l ∧ U < u)) (noDown : ¬ (l < L ∧ u < U)) :
    L < l ∧ u < U := by
  rcases outside with eb | ea <;> constructor <;> rcases lt_or_gt_of_ne hL with ll | ll <;>
    rcases lt_or_gt_of_ne hU with uu | uu <;> first | assumption | exact False.elim (noUp ⟨ll,uu⟩) | exact False.elim (noDown ⟨ll,uu⟩) | linarith

/-- Every threshold in the later row window reproduces its stabilized comparison. -/
theorem threshold_reads_row {lo hi e w t : ℚ} (outside : e < lo ∨ hi < e)
    (hw : lo ≤ w ∧ w ≤ hi) (ht : lo ≤ t ∧ t ≤ hi) :
    e < w ↔ e < t := by rcases outside with h | h <;> constructor <;> intro h' <;> linarith

/-- Correct-size induction for the reservoir with at most j outcomes on step j. -/
theorem factorial_reservoir (s : ℕ → ℕ) (hs : ∀ i, s i ≤ (i+1)*s (i+1) + 1) (m : ℕ) :
    s 0 ≤ m.factorial * s m + ∑ i ∈ Finset.range m, i.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    have h := Nat.mul_le_mul_left m.factorial (hs m)
    nlinarith [h]

/-- A transitive relation increasing in the natural index has longest-chain ranks.
Every rank k is attained by an increasing chain of k indices ending at that vertex. -/
theorem chain_ranks (rel : ℕ → ℕ → Prop) (htrans : ∀ {a b c}, rel a b → rel b c → rel a c) :
    ∃ r : ℕ → ℕ, (∀ i j, i < j → rel i j → r i < r j) ∧
      ∀ i, ∃ s : Finset ℕ, i ∈ s ∧ (∀ a ∈ s, a ≤ i) ∧
        s.card = r i ∧ ∀ a ∈ s, ∀ b ∈ s, a < b → rel a b := by
  classical
  let fits (i : ℕ) (s : Finset ℕ) := i ∈ s ∧ (∀ a ∈ s, a ≤ i) ∧
    ∀ a ∈ s, ∀ b ∈ s, a < b → rel a b
  let fam (i : ℕ) := (Finset.range (i+1)).powerset.filter (fits i)
  have single (i : ℕ) : {i} ∈ fam i := by simp [fam, fits]
  let sizes (i : ℕ) := (fam i).image Finset.card
  have ne (i : ℕ) : (sizes i).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (single i)⟩
  let r (i : ℕ) := (sizes i).max' (ne i)
  have attain (i : ℕ) : ∃ s ∈ fam i, s.card = r i :=
    Finset.mem_image.mp ((sizes i).max'_mem (ne i))
  refine ⟨r, ?_, ?_⟩
  · intro i j hij hedge
    obtain ⟨s, hs, hcard⟩ := attain i
    obtain ⟨hi, bound, chain⟩ := (Finset.mem_filter.mp hs).2
    have ext : insert j s ∈ fam j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha <;> simp only [Finset.mem_range] <;> first | omega | have := bound a ha; omega
      · refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact le_rfl
          · exact (bound _ ha).trans hij.le
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haOld
          · rcases Finset.mem_insert.mp hb with rfl | hb
            · omega
            · have := bound b hb; omega
          · rcases Finset.mem_insert.mp hb with hbEq | hbOld
            · subst b
              rcases (bound a haOld).lt_or_eq with hai | rfl
              · exact htrans (chain a haOld i hi hai) hedge
              · exact hedge
            · exact chain a haOld b hbOld hab
    have hle := (sizes j).le_max' _ (Finset.mem_image_of_mem _ ext)
    have hj : j ∉ s := fun h => (Nat.not_le_of_lt hij) (bound _ h)
    simpa [Finset.card_insert_of_notMem hj, hcard, r, Nat.succ_le_iff] using hle
  · intro i
    obtain ⟨s, hs, hc⟩ := attain i
    obtain ⟨h, bound, chain⟩ := (Finset.mem_filter.mp hs).2
    exact ⟨s, h, bound, hc, chain⟩

#print axioms nested_of_same_ranks
#print axioms threshold_reads_row
#print axioms factorial_reservoir
#print axioms chain_ranks
end Erdos564NestedWindows
