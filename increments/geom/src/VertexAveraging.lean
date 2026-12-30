import OrthantBase

/-! Average a move towards a uniformly chosen coordinate vertex.
On a solid simplex its face law is invariant. On any containing
body in the orthant, the cone law dominates one step. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open Wang.Steiner
namespace Wang.Radial

variable {d k : ℕ}

def move (i : Fin d) (x : Vec d) (r : ℝ) :=
  r • x + (1-r) • (Pi.single i 1 : Vec d)

def oneStep (hd : 0 < d) (i : Fin d) (f : Test (Vec d)) :=
  letI := radius_prob hd
  avg (radius d) (move i) (by intros; unfold move; fun_prop)
    (by intros; unfold move; fun_prop) f

def walk (hd : 0 < d) (f : Test (Vec d)) : Test (Vec d) :=
  (d:ℝ)⁻¹ • ∑ i, oneStep hd i f

lemma walk_apply (hd : 0 < d) (f : Test (Vec d)) (x : Vec d) :
    walk hd f x = (d:ℝ)⁻¹ * ∑ i, ∫ r, f (move i x r) ∂radius d := by
  simp only [walk,BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sum_apply,
    smul_eq_mul]
  rfl

lemma walk_mono (hd : 0 < d) (f : Test (Vec d)) (hm : Monotone f) :
    Monotone (walk hd f) := by
  have := radius_prob hd
  intro x y h
  rw [walk_apply,walk_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  have hi (z : Vec d) := pull_int (radius d) f (g := move i z) (by unfold move; fun_prop)
  apply integral_mono_ae (hi x) (hi y)
  filter_upwards [radius_mem d] with r hr
  apply hm
  intro j
  exact add_le_add (mul_le_mul_of_nonneg_left (h j) hr.1.le) le_rfl

lemma walk_sum (hd : 0 < d) (ν : Measure (Vec d)) [IsProbabilityMeasure ν]
    (f : Test (Vec d)) :
    (d:ℝ) * (∫ x, walk hd f x ∂ν) =
      ∑ i, ∫ p, f (move i p.2 p.1) ∂(radius d).prod ν := by
  have := radius_prob hd
  simp only [walk,BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sum_apply,
    smul_eq_mul,integral_const_mul]
  rw [mul_inv_cancel_left₀ (by positivity : (d:ℝ) ≠ 0),
    integral_finsetSum _ (fun i _ => (oneStep hd i f).integrable ν)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_prod_symm _ (pull_int _ f
    (show Continuous fun p : ℝ × Vec d => move i p.2 p.1 by unfold move; fun_prop))]
  rfl

variable {K : Set (Vec (k+1))} {ν : Measure (Vec (k+1))}

lemma roof_integral (hk : IsCompact K) (hp : Polar (k+1) K (uniform volume K) ν)
    (f : Test (Vec (k+1))) (i : Fin (k+1)) :
    (∫ x, f (roof K i x) ∂uniform volume K) =
      ∫ p, f (roof K i (mulRay p)) ∂(radius (k+1)).prod ν := by
  rw [← hp.law]
  exact integral_map mulRay_cont.measurable.aemeasurable
    (f.continuous.measurable.comp (roof_meas hk i)).aestronglyMeasurable

lemma roof_int (hk : IsCompact K) (hp : Polar (k+1) K (uniform volume K) ν)
    (f : Test (Vec (k+1))) (i : Fin (k+1)) :
    Integrable (fun p => f (roof K i (mulRay p))) ((radius (k+1)).prod ν) := by
  have := hp.prob
  have := radius_prob (show 0 < k+1 by omega)
  exact Integrable.of_bound
    (f.continuous.measurable.comp ((roof_meas hk i).comp mulRay_cont.measurable)).aestronglyMeasurable
    ‖f‖ (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

lemma move_mem (hv : Convex ℝ K) (hb : base (k+1) ⊆ K) (i : Fin (k+1))
    {x : Vec (k+1)} (hx : x ∈ K) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    move i x r ∈ K := hv hx (hb (base_unit i)) hr.1 (sub_nonneg.mpr hr.2) (by ring)

lemma move_other (i : Fin (k+1)) (x : Vec (k+1)) (r : ℝ) :
    omitCoord i (r • x) = omitCoord i (move i x r) := by
  funext j
  simp [omitCoord,move,i.succAbove_ne j]

theorem walk_decreases (hk : IsCompact K) (hv : Convex ℝ K)
    (hn : ∀ x ∈ K, 0 ≤ x) (hb : base (k+1) ⊆ K)
    (hp : Polar (k+1) K (uniform volume K) ν) (f : Test (Vec (k+1))) (hm : Monotone f) :
    (∫ x, walk (by omega : 0 < k+1) f x ∂ν) ≤ ∫ x, f x ∂ν := by
  have := hp.prob
  have := uniform_prob hk hb
  have hd : 0 < k+1 := by omega
  have := radius_prob hd
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hd)
  rw [walk_sum]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (roof_sum hk hv hn hp f hm).1
  rw [roof_integral hk hp]
  apply integral_mono_ae (pull_int _ f
    (show Continuous fun p : ℝ × Vec (k+1) => move i p.2 p.1 by unfold move; fun_prop))
    (roof_int hk hp f i)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (radius_mem (k+1)),
    Measure.quasiMeasurePreserving_snd.ae hp.inside] with p hr hx
  exact hm (roof_bound hk i (move_mem hv hb i hx (Ioo_subset_Icc_self hr))
    (move_other i p.2 p.1))

lemma base_grounded (k : ℕ) : Grounded (base (k+1)) := by
  intro i u t h
  refine ⟨?_,?_⟩
  · intro j
    refine i.succAboveCases ?_ (fun l => ?_) j
    · rw [same]; exact le_rfl
    · rw [other]
      have hh := h.1 (i.succAbove l)
      rwa [other] at hh
  · have ht := h.1 i
    rw [same] at ht
    exact (Finset.sum_le_sum (fun j _ => line_mono i u ht j)).trans h.2

lemma base_roof (i : Fin (k+1)) {x : Vec (k+1)} (hx : x ∈ Δ (k+1))
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    roof (base (k+1)) i (r • x) = move i x r := by
  have hy := move_mem (base_convex _) Subset.rfl i (x := x) ⟨hx.1,hx.2.le⟩ hr
  have he := move_other i x r
  have hle := roof_bound (base_compact _) i hy he
  have hsum : ∑ j, move i x r j = 1 := by
    simp only [move,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,hx.2]
    simp [Pi.single_apply]
  have hn : (line i (omitCoord i (r • x)) ⁻¹' base (k+1)).Nonempty := by
    refine ⟨move i x r i,?_⟩
    rwa [mem_preimage,he,restore]
  obtain ⟨a,_,ha,h⟩ := slice_bounds (base_compact _) (base_convex _) (fun _ hz => hz.1) i _ hn
  have hh : roof (base (k+1)) i (r • x) ∈ base (k+1) := by
    apply (show ∀ t ∈ line i (omitCoord i (r • x)) ⁻¹' base (k+1),
      line i (omitCoord i (r • x)) t ∈ base (k+1) from fun _ h => h) _
    rw [h]
    exact ⟨ha,le_rfl⟩
  have hsum' := le_antisymm ((Finset.sum_le_sum fun j _ => hle j))
    (hh.2.trans_eq hsum.symm)
  exact (funext fun j => (Finset.sum_eq_sum_iff_of_le
    (fun l _ => hle l)).mp hsum' j (Finset.mem_univ _)).symm

lemma walk_increases (h : Law ν) (f : Test (Vec (k+1))) (hm : Monotone f) :
    (∫ x, f x ∂ν) ≤ ∫ x, walk (by omega : 0 < k+1) f x ∂ν := by
  have hd : 0 < k+1 := by omega
  have := radius_prob hd
  have := h.prob
  have hk := base_compact (k+1)
  have := uniform_prob hk Subset.rfl
  have hp := base_polar h hd
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hd)
  rw [walk_sum]
  refine le_trans ((roof_sum hk (base_convex _) (fun _ h => h.1) hp f hm).2
    (base_grounded k)) (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [roof_integral hk hp]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (radius_mem (k+1)),
    Measure.quasiMeasurePreserving_snd.ae h.support] with p hr hx
  exact congrArg f (base_roof i hx (Ioo_subset_Icc_self hr))

end Wang.Radial
