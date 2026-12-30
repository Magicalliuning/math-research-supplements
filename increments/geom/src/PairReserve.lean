import CentroidDepth
import VertexReserve

/- Geometric lower bounds on the volume of the admissible reflected
pair at a displaced centre. -/
noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d n k j : ℕ} {K : Set (V d)} {A : Finset (V d)} {g : V d → ℝ}

def centralPart (K : Set (V d)) := lens K (center K + center K)

lemma central_fraction (hk : IsConvexBody K) (hd : 0 < d) :
    ((d:ℝ)⁻¹)^d * volume.real K ≤ volume.real (centralPart K) := by
  let r : ℝ := (d:ℝ)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  let a := (1-r) • center K
  let T (x : V d) := a + r • x
  have hs : T '' K ⊆ centralPart K := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hk.2.1 (center_mem hk) hx (sub_nonneg.mpr hr') hr (sub_add_cancel _ _),?_⟩
    change center K + center K - (a + r • x) ∈ K
    have he : center K + center K - (a + r • x) = center K + r • (center K - x) := by
      unfold a
      rw [sub_smul,one_smul,smul_sub]
      abel
    rw [he]
    exact centroid_reflection hk hd hx
  have he := measureReal_mono (μ := volume) hs (lens_compact hk.1 _).measure_lt_top.ne
  unfold T at he
  rw [Measure.real,SimplexCone.scaled_volume _ _ hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)] at he
  exact he

lemma displaced_fraction (hk : IsConvexBody K) {y : V d} (hy : y ∈ K)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let w := t • y + (1-t) • center K
    (1-t)^d * volume.real (centralPart K) ≤ volume.real (lens K (w+w)) := by
  intro w
  let T (x : V d) := t • y + (1-t) • x
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hmem (x) (hx : x ∈ K) : T x ∈ K := hk.2.1 hy hx ht.1 h1 (add_sub_cancel _ _)
  have hs : T '' centralPart K ⊆ lens K (w+w) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hmem _ hx.1,?_⟩
    change w+w-T x ∈ K
    have he : w+w-T x = T (center K+center K-x) := by
      unfold w T
      rw [smul_sub,smul_add]
      abel
    rw [he]
    exact hmem _ hx.2
  have hh := measureReal_mono (μ := volume) hs (lens_compact hk.1 _).measure_lt_top.ne
  unfold T at hh
  rw [Measure.real,SimplexCone.scaled_volume _ _ h1,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg h1 _)] at hh
  exact hh

lemma pair_rows {p : Fin k → V d} (hp : ∀ i, p i ∈ K) {s x : V d} (hx : x ∈ lens K s)
    (hs : (∑ i, p i) + j • s = n • center K) (he : n = k+(j+j))
    {m : ℝ} (hmin : ∀ u ∈ fixedSum n K (n • center K), m ≤ ∑ i, g (u i))
    (h0 : ∀ i, g (p i) = 0) :
    m ≤ (j:ℝ) * (g x + g (s-x)) := by
  subst n
  let q := Fin.append (fun _ : Fin j => x) (fun _ : Fin j => s-x)
  let u := Fin.append p q
  have hq (i) : q i ∈ K := by
    unfold q
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hx.1
    · rw [Fin.append_right]; exact hx.2
  have hu : u ∈ fixedSum (k+(j+j)) K ((k+(j+j)) • center K) := by
    refine ⟨?_,?_⟩
    · intro i
      unfold u
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact hp _
      · rw [Fin.append_right]; exact hq _
    · unfold u
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left,Fin.append_right]
      unfold q
      rw [Fin.sum_univ_add (a := j) (b := j)]
      simp only [Fin.append_left,Fin.append_right,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,← smul_add,add_sub_cancel]
      simpa only [add_comm x,sub_add_cancel] using hs
  have ht := hmin _ hu
  unfold u at ht
  rw [Fin.sum_univ_add] at ht
  simp only [Fin.append_left,Fin.append_right,h0,Finset.sum_const_zero,zero_add] at ht
  rw [Fin.sum_univ_add] at ht
  unfold q at ht
  simpa only [Fin.append_left,Fin.append_right,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add] using ht

theorem pair_volume_bound (hk : IsConvexBody K) (hg : Continuous g) (hnn : ∀ x, 0 ≤ g x)
    {m : ℝ} (hs : ∀ u ∈ fixedSum n K (n • center K), m ≤ ∑ i, g (u i))
    {p : Fin k → V d} (hp : ∀ i, p i ∈ K) (h0 : ∀ i, g (p i) = 0)
    {s : V d} (he : (∑ i, p i) + j • s = n • center K) (hn : n = k+(j+j)) :
    m * volume.real (lens K s) ≤ ((j+j:ℕ):ℝ) * ∫ x in K, g x := by
  have hl := lens_compact hk.1 s
  have hi : IntegrableOn g K := hg.continuousOn.integrableOn_compact hk.1
  have hj : IntegrableOn g (lens K s) := hi.mono_set inter_subset_left
  have hr : IntegrableOn (fun x => g (s-x)) (lens K s) :=
    (hg.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact hl
  have hf : IntegrableOn (fun x => (j:ℝ) * (g x + g (s-x))) (lens K s) :=
    (hj.add hr).const_mul _
  have ht := setIntegral_mono_on (integrableOn_const hl.measure_lt_top.ne) hf
    hl.measurableSet (fun x hx => pair_rows hp hx he hn hs h0)
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,integral_add hj hr,lens_integral,
    mul_comm] at ht
  have hle : (∫ x in lens K s, g x) ≤ ∫ x in K, g x :=
    integral_mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
      (Eventually.of_forall hnn) hi
  refine ht.trans ?_
  rw [Nat.cast_add,add_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

end Wang
