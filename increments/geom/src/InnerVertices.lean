import SimplexCore

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (V d))

def shorten (a : Vec (d+1)) : V d →ᵃ[ℝ] V d :=
  AffineMap.const ℝ (V d) (point b a) +
    (1 - ∑ j, a j) • AffineMap.id ℝ (V d)

lemma shorten_formula (a : Vec (d+1)) (x : V d) :
    shorten b a x = point b a + (1 - ∑ j, a j) • x := rfl

lemma vertex_coordinate (a : Vec (d+1)) (i j : Fin (d+1)) :
    coords b (shorten b a (b i)) j = a j + (1 - ∑ t, a t) * (if j = i then 1 else 0) := by
  have he : coords b (b i) j = if j = i then 1 else 0 := b.coord_apply j i
  rw [← he,shorten_formula,split_coord,map_add,map_smul,smul_eq_mul,coord_point_aux,
    split_coord b (b i)]
  ring

theorem inner_vertices (hd : 1 ≤ d) (a : Vec (d+1))
    (ha : ∀ j, 0 < a j) (hu : ∀ j, a j < ((d+1:ℕ):ℝ)⁻¹) (hs : ∑ j, a j < 1) :
    ∃ A : Finset (V d), InteriorSimplex (body b) A ∧
      ∀ x ∈ A, ∃ i : Fin (d+1), ∀ j, coords b x j =
        a j + (1 - ∑ t, a t) * (if j = i then 1 else 0) := by
  classical
  let v (i : Fin (d+1)) := shorten b a (b i)
  let A := Finset.univ.image v
  have ht : (A : Set (V d)) = range v := by rw [Finset.coe_image,Finset.coe_univ,image_univ]
  have hn : 0 ≤ a := fun j => (ha j).le
  have hi : Function.Injective (shorten b a) := by
    intro x y h
    rw [shorten_formula,shorten_formula] at h
    exact smul_right_injective _ (sub_pos.mpr hs).ne' (add_left_cancel h)
  have hj : AffineIndependent ℝ v := b.ind.map' (shorten b a) hi
  have hind : AffineIndependent ℝ ((↑) : A → V d) :=
    Eq.mp (congrArg (fun S : Set (V d) => AffineIndependent ℝ ((↑) : S → V d)) ht.symm) hj.range
  have hcard : A.card = d+1 := by
    rw [show A = Finset.univ.image v from rfl,Finset.card_image_of_injective _ hj.injective,
      Finset.card_univ,Fintype.card_fin]
  have hcore : convexHull ℝ (A : Set (V d)) = core b a := by
    rw [ht,show v = shorten b a ∘ b from rfl,range_comp,← AffineMap.image_convexHull,
      core,section_image b a hn hs.le]
    rfl
  have hcent : center (body b) ∈ interior (convexHull ℝ (A : Set (V d))) := by
    rw [hcore]
    exact core_interior b hn fun j => by rw [simplex_center_coord b hd]; exact hu j
  have hc : (A : Set (V d)) ⊆ interior (body b) := by
    rw [ht]
    rintro _ ⟨i,rfl⟩
    apply interior_mono (show core b 0 ⊆ body b from inter_subset_right)
    apply core_interior b le_rfl
    intro j
    change 0 < coords b (shorten b a (b i)) j
    rw [vertex_coordinate]
    exact add_pos_of_pos_of_nonneg (ha j) (mul_nonneg (sub_pos.mpr hs).le
      (by split <;> norm_num))
  refine ⟨A,⟨⟨hc.trans interior_subset,interior_subset hcent,hind,hcard.le⟩,hc,hcard,hcent⟩,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := (show x ∈ range v from ht ▸ (show x ∈ (A : Set (V d)) from hx))
  exact ⟨i,vertex_coordinate b a i⟩

end Wang
