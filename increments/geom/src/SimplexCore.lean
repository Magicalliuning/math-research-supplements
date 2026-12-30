import Cover

/-!
A diagnostic for the common-cover reduction. Even for a simplex, which
has an exact coupling, the required cover can have arbitrarily small mass.
-/

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open OMA.S_finance_convex_body_complete_mixability
namespace Wang
variable {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (V d))

lemma simplex_sum_center (hd : 1 ≤ d) :
    (d+1) • center (body b) = ∑ j, b j := by
  let w : Vec (d+1) := fun _ => 1
  have hm : 2 ≤ d+1 := by omega
  have h := frame_joint hm w (T := 1) one_pos
    (fun _ => ⟨zero_le_one,le_rfl⟩) (by simp [w])
  have hc : MeasurableSet {x : Fin (d+1) → V d | ∑ i, x i = ∑ j, b j} :=
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const).measurableSet
  have hj : Joint {x : Fin (d+1) → V d | ∑ i, x i = ∑ j, b j} (fun _ => volumeLaw b) := by
    rw [← volume_eq b (simple_law hm)]
    apply h.push (fun _ => point b) (fun _ => (cont_point b).measurable) hc
    intro x hx
    have he (j) : ∑ i, x i j = 1 := by
      have he' := congrFun (show ∑ i, w i • x i = fun _ => (1:ℝ) from hx) j
      simpa only [w,one_smul,Finset.sum_apply] using he'
    change ∑ i, point b (x i) = ∑ j, b j
    unfold point
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul,he,one_smul]
  obtain ⟨π,hπ,hs,hm'⟩ := hj
  exact (forced_sum (id_int (simplex_body b)) hm' (s := ∑ j, b j) hs).symm

lemma simplex_center_coord (hd : 1 ≤ d) (j : Fin (d+1)) :
    coords b (center (body b)) j = ((d+1:ℕ):ℝ)⁻¹ := by
  have he := simplex_sum_center b hd
  have hc : center (body b) = Finset.univ.centroid ℝ b := by
    rw [Finset.centroid_eq_centerMass _ Finset.univ_nonempty, Finset.centerMass,
      Finset.sum_centroidWeights_eq_one_of_nonempty _ _ Finset.univ_nonempty, inv_one, one_smul]
    simp only [Finset.centroidWeights_apply,Finset.card_univ,Fintype.card_fin,
      ← Finset.smul_sum,← he]
    rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity)]
  rw [hc]
  simpa only [coords,Finset.card_univ,Fintype.card_fin] using
    b.coord_apply_centroid (Finset.mem_univ j)

lemma simplex_coord_total (hd : 1 ≤ d) (j : Fin (d+1)) {n : ℕ} (hn : n = d+1)
    (x : Fin n → V d) (hx : (∑ i, x i) = n • center (body b)) :
    ∑ i, coords b (x i) j = 1 := by
  subst n
  rw [simplex_sum_center b hd] at hx
  have ha (y) : coords b y j = (b.coord j).linear y + b.coord j 0 := split_coord b _ _
  calc
    _ = ∑ i, coords b (b i) j := by
      simp only [ha,Finset.sum_add_distrib,← map_sum,hx]
    _ = 1 := by simp [coords,b.coord_apply]

def core (b : AffineBasis (Fin (d+1)) ℝ (V d)) (a : Vec (d+1)) :=
  coords b ⁻¹' Ici a ∩ body b

lemma core_interior {a : Vec (d+1)} {x : V d} (ha : 0 ≤ a)
    (hx : ∀ j, a j < coords b x j) : x ∈ interior (core b a) := by
  let S := ⋂ j, {y | a j < coords b y j}
  have ho : IsOpen S := isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
    ((continuous_apply j).comp (cont_coords b))
  have hs : S ⊆ core b a := by
    intro y hy
    have ht : a ≤ coords b y := fun j => (show a j < coords b y j from
      mem_iInter.mp hy j).le
    refine ⟨ht,?_⟩
    rw [body,b.convexHull_eq_nonneg_coord]
    exact ha.trans ht
  exact interior_maximal hs ho (mem_iInter.mpr hx)

lemma core_measure {a : Vec (d+1)} (ha : 0 ≤ a) (hs : ∑ j, a j ≤ 1) :
    (uniformOn (body b)).real (core b a) = (1 - ∑ j, a j)^d := by
  have he := (volume_law b).tail a ha hs
  rw [SimplexCone.map_real (cont_coords b).measurable measurableSet_Ici,
    Nat.add_sub_cancel] at he
  have eq : (core b a : Set (V d)) =ᵐ[volumeLaw b] (coords b ⁻¹' Ici a) := by
    filter_upwards [uniformOn_ae (simplex_body b).1] with x hx
    exact propext (show x ∈ core b a ↔ x ∈ coords b ⁻¹' Ici a by simp only [core,mem_inter_iff,and_iff_left hx])
  exact (measureReal_congr eq).trans he

end Wang
