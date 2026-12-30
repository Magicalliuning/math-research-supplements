import FloorWeightEight
import FloorSumMinimum

/-! A strict winner among the members of least slope remains a winner in the
whole finite family after a sufficiently large positive integer translation. -/
open OMA.S_mo_487180 FloorSumResearch
namespace FloorWeightEight

private theorem value_one (ns : List ℕ) : floorSum ns 1 = (ns.sum : ℤ) := by
  induction ns with
  | nil => simp [floorSum]
  | cons n ns ih =>
    change ⌊(n : ℝ) * 1⌋ + floorSum ns 1 = _
    simp [ih]

def layer (S : Finset (ℝ → ℤ)) (m : ℤ) : Finset (ℝ → ℤ) := S.filter fun f => f 1 = m

/-- A losing full family must already lack a unique winner among the members of
minimum slope. This holds for arbitrary slopes and arbitrary finite cardinality. -/
theorem least_layer_bad (S : Finset (ℝ → ℤ)) (m : ℤ)
    (rep : ∀ g ∈ S, isFloorSum g) (lo : ∀ g ∈ S, m ≤ g 1)
    (bad : ¬ Winner S) : ¬ Winner (layer S m) := by
  rintro ⟨x,hx,f,hf,minimum⟩
  have hfS := (Finset.mem_filter.mp hf).1
  have hfm := (Finset.mem_filter.mp hf).2
  let N := S.sup (fun g => (f x - g x).toNat) + 1
  have shifted (g : ℝ → ℤ) (hg : g ∈ S) :
      g (x + (N : ℤ)) = g x + g 1 * (N : ℤ) := by
    obtain ⟨ns,_,rfl⟩ := rep g hg
    rw [floorSum_add_int, value_one]
  apply bad
  refine ⟨x + (N : ℤ), by positivity, f, hfS, ?_⟩
  intro g hg ne
  rw [shifted f hfS, shifted g hg]
  by_cases eq : g 1 = m
  · have strict := minimum g (Finset.mem_filter.mpr ⟨hg,eq⟩) ne
    simpa only [hfm,eq,add_lt_add_iff_right] using strict
  · have diff : f x - g x < (N : ℤ) := by
      have hi := Finset.le_sup (f := fun j => (f x - j x).toNat) hg
      dsimp [N]
      omega
    have lower : f 1 + 1 ≤ g 1 := by have := lo g hg; omega
    have gap := mul_le_mul_of_nonneg_right lower (Int.natCast_nonneg N)
    linarith

/-- If the minimum slope is eight, its whole layer obeys the weight-eight
classification, even when functions of greater slope occur. -/
theorem least_eight_classification (S : Finset (ℝ → ℤ))
    (rep : ∀ f ∈ S, isFloorSum f) (lo : ∀ f ∈ S, 8 ≤ f 1)
    (attained : ∃ f ∈ S, f 1 = 8) (bad : ¬ Winner S) :
    family core ⊆ layer S 8 ∧ layer S 8 ⊆ family allowed := by
  obtain ⟨f,hf,he⟩ := attained
  have hn : (layer S 8).Nonempty := ⟨f,Finset.mem_filter.mpr ⟨hf,he⟩⟩
  apply (classification _ hn ?_).mp (least_layer_bad S 8 rep lo bad)
  intro g hg
  obtain ⟨hs,h8⟩ := Finset.mem_filter.mp hg
  obtain ⟨ns,hp,rfl⟩ := rep _ hs
  rw [value_one] at h8
  exact ⟨ns,hp,by exact_mod_cast h8,rfl⟩

/-- Even with mixed slopes permitted, a four-member counterexample of minimum
slope eight is exactly the family of PRs 37833 and 97096. -/
theorem unique_minimum_slope_eight_four (S : Finset (ℝ → ℤ)) (size : S.card = 4)
    (rep : ∀ f ∈ S, isFloorSum f) (lo : ∀ f ∈ S, 8 ≤ f 1)
    (attained : ∃ f ∈ S, f 1 = 8) (bad : ¬ Winner S) : S = family core := by
  classical
  have hc := (least_eight_classification S rep lo attained bad).1
  have sub : family core ⊆ S := fun _ hg => (Finset.mem_filter.mp (hc hg)).1
  apply (Finset.eq_of_subset_of_card_le sub ?_).symm
  rw [family, Finset.card_image_of_injective _ row_injective, size]
  decide +kernel

#print axioms least_layer_bad
#print axioms least_eight_classification
#print axioms unique_minimum_slope_eight_four
end FloorWeightEight
