import FloorWeightEightMixed

/-! The slope-eight classification also gives a universal lower bound.
At one half, the compulsory member with four twos takes the value four.
Padding a smaller common slope to eight with ones cannot reach this value. -/
open OMA.S_mo_487180 FloorSumResearch
namespace FloorWeightEight

private theorem slope_one (ns : List ℕ) : floorSum ns 1 = (ns.sum : ℤ) := by
  induction ns with
  | nil => simp [floorSum]
  | cons n ns ih =>
    change ⌊(n : ℝ)*1⌋ + floorSum ns 1 = _
    simp [ih]

private noncomputable def pad (k : ℕ) (f : ℝ → ℤ) (x : ℝ) : ℤ := (k : ℤ)*⌊x⌋ + f x

private theorem pad_injective (k : ℕ) : Function.Injective (pad k) := by
  intro f g he
  funext x
  exact add_left_cancel (congrFun he x : (k : ℤ)*⌊x⌋ + f x = (k : ℤ)*⌊x⌋ + g x)

private theorem pad_rep (k : ℕ) (ns : List ℕ) :
    pad k (floorSum ns) = floorSum (List.replicate k 1 ++ ns) := by
  funext x
  induction k with
  | zero => simp [pad]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    change ((k+1 : ℕ) : ℤ)*⌊x⌋ + floorSum ns x =
      ⌊((1 : ℕ) : ℝ)*x⌋ + floorSum (List.replicate k 1 ++ ns) x
    rw [← ih]
    simp only [pad, one_mul, Nat.cast_add, Nat.cast_one]
    ring

private theorem grid_half (ns : List ℕ) : 2 * gridValue ns 1 2 ≤ ns.sum := by
  induction ns with
  | nil => decide
  | cons n ns ih =>
    change 2 * (n*1/2 + gridValue ns 1 2) ≤ n + ns.sum
    simp only [Nat.mul_one]
    omega

/-- Every member of a counterexample has total coefficient at least eight,
even when larger slopes are present. -/
theorem minimum_slope_bound (S : Finset (ℝ → ℤ)) (rep : ∀ f ∈ S, isFloorSum f)
    (bad : ¬ Winner S) : ∀ f ∈ S, 8 ≤ f 1 := by
  classical
  intro f hf
  obtain ⟨g,hg,lo⟩ := Finset.exists_min_image S (fun q => q 1) ⟨f,hf⟩
  by_contra! small
  obtain ⟨as',_,eg⟩ := rep g hg
  have gn : 0 ≤ g 1 := by rw [eg,slope_one]; positivity
  have gs : g 1 < 8 := lt_of_le_of_lt (lo f hf) small
  let k := 8 - (g 1).toNat
  let L := layer S (g 1)
  let G := L.image (pad k)
  have hn : G.Nonempty := ⟨pad k g,Finset.mem_image_of_mem _
    (show g ∈ L from Finset.mem_filter.mpr ⟨hg,rfl⟩)⟩
  have hW (F : ℝ → ℤ) (hF : F ∈ G) : WeightEight F := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨huS,ue⟩ := Finset.mem_filter.mp hu
    obtain ⟨ns,hp,rfl⟩ := rep _ huS
    change floorSum ns 1 = g 1 at ue
    rw [slope_one] at ue
    refine ⟨List.replicate k 1 ++ ns, ?_, ?_, pad_rep k ns⟩
    · intro n hm
      rcases List.mem_append.mp hm with hr | hr
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hr
        decide
      · exact hp n hr
    · simp [k]
      omega
  have hb : ¬ Winner G := by
    rintro ⟨x,hx,F,hF,w⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hF
    apply least_layer_bad S (g 1) rep lo bad
    refine ⟨x,hx,u,hu,?_⟩
    intro v hv ne
    have hs := w _ (Finset.mem_image_of_mem _ hv) (fun h => ne (pad_injective k h))
    exact (add_lt_add_iff_left _).mp hs
  have inside := ((classification G hn hW).mp hb).1
  have h15 : (15 : Row) ∈ core := by decide +kernel
  obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp (inside (Finset.mem_image_of_mem rowFn h15))
  obtain ⟨us,ue⟩ := Finset.mem_filter.mp hu
  obtain ⟨ns,_,rfl⟩ := rep _ us
  change floorSum ns 1 = g 1 at ue
  rw [slope_one] at ue
  have ev := congrFun eq ((1 : ℝ)/2)
  change (k : ℤ)*⌊(1 : ℝ)/2⌋ + floorSum ns ((1 : ℝ)/2) =
    floorSum (terms (15 : Row)) ((1 : ℝ)/2) at ev
  have calc_value (a : List ℕ) : floorSum a ((1 : ℝ)/2) = (gridValue a 1 2 : ℤ) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using (floorSum_gridValue a 1 2)
  rw [calc_value,calc_value] at ev
  have dv : gridValue (terms (15 : Row)) 1 2 = 4 := by decide +kernel
  rw [dv] at ev
  norm_num at ev
  have hh := grid_half ns
  omega

#print axioms minimum_slope_bound
end FloorWeightEight
