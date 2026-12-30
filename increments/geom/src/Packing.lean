import Reflection

noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d k l : ℕ} {K : Set (V d)} {A : Finset (V d)} {g : V d → ℝ}

def Packed (K : Set (V d)) (S : Fin l → Set (V d)) (a : Fin l → ℝ) :=
  (∀ j, 0 ≤ a j) ∧
    ∀ᵐ x ∂volume.restrict K, ∑ j, (S j).indicator (fun _ => a j) x ≤ 1

lemma Packed.integral (hk : IsCompact K) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    {S : Fin l → Set (V d)} {a : Fin l → ℝ} (h : Packed K S a)
    (hm : ∀ j, MeasurableSet (S j)) (hs : ∀ j, S j ⊆ K) :
    (∑ j, a j * ∫ x in S j, g x) ≤ ∫ x in K, g x := by
  let F := fun j => (S j).indicator (fun x => a j * g x)
  have hi : Integrable g (volume.restrict K) := hg.continuousOn.integrableOn_compact hk
  have hj (j) : Integrable (F j) (volume.restrict K) := (hi.const_mul _).indicator (hm j)
  have he (j) : a j * (∫ x in S j, g x) = ∫ x in K, F j x := by
    unfold F
    rw [setIntegral_indicator (hm j),inter_eq_self_of_subset_right (hs j),integral_const_mul]
  simp only [he]
  rw [← integral_finsetSum _ (fun j _ => hj j)]
  apply integral_mono_ae (integrable_finsetSum _ fun j _ => hj j) hi
  filter_upwards [h.2] with x hx
  change ∑ j, F j x ≤ g x
  have he' (j) : F j x = (S j).indicator (fun _ => a j) x * g x :=
    indicator_mul_left _ (fun _ => a j) g
  simp only [he', ← Finset.sum_mul]
  exact mul_le_of_le_one_left (hn x) hx

/-- A residual configuration consists entirely of geometric data.
Even prefixes chosen in an open neighbourhood of the vertices must
have too little total packing capacity, with a common strict margin. -/
def Scarce (k : ℕ) (K : Set (V d)) (A : Finset (V d)) : Prop :=
  ∃ (U : Set (V d)) (B : ℝ), IsOpen U ∧ (A : Set (V d)) ⊆ U ∧
    ((k+2:ℕ):ℝ) * B < 2 * volume.real K ∧
    (∀ x ∈ fixedSum (k+2) K ((k+2) • center K), ¬ ∀ i, x i ∈ U) ∧
    ∀ (l : ℕ) (p : Fin l → Fin k → V d) (a : Fin l → ℝ),
      (∀ j i, p j i ∈ K ∩ U) →
      Packed K (fun j => lens K (remainder K (p j))) a →
      ∑ j, a j * volume.real (lens K (remainder K (p j))) ≤ B

theorem Gap.scarce (hk : IsConvexBody K) (h : Gap (k+2) K A g) : Scarce k K A := by
  obtain ⟨m,hm,hb,hmin⟩ := h.minimum hk
  let U := interior {x | g x = 0}
  have hu {x} (hx : x ∈ U) : g x = 0 := (show x ∈ {y | g y = 0} from interior_subset hx)
  refine ⟨U,2 * (∫ x in K, g x) / m,isOpen_interior,
    fun x hx => mem_interior_iff_mem_nhds.mpr (h.vanish x hx),?_,?_,?_⟩
  · rw [← mul_div_assoc,div_lt_iff₀ hm]
    linarith
  · intro x hx hz
    have hle := hmin x hx
    simp only [fun i => hu (hz i),Finset.sum_const_zero] at hle
    exact hm.not_ge hle
  intro l p a hp ha
  let S := fun j => lens K (remainder K (p j))
  have hi := ha.integral hk.1 h.cont h.nn
    (fun j => (lens_compact hk.1 _).measurableSet) (fun _ => inter_subset_left)
  have hpair (j) : volume.real (S j) * m ≤ 2 * ∫ x in S j, g x := by
    have ht := pair_bound hk h.cont hmin (p j) (fun i => (hp j i).1)
    simp only [fun i => hu (hp j i).2,Finset.sum_const_zero,sub_zero] at ht
    rw [mul_comm]
    exact ht
  rw [le_div_iff₀ hm,Finset.sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ 2 by norm_num))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_assoc, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (hpair j) (ha.1 j)

/-- Only the geometrically scarce contact simplexes require a relaxed law.
Neither a full marginal nor a prescribed atomic mass is required there. -/
def Residual (k : ℕ) (K : Set (V d)) : Prop :=
  ∀ A : Finset (V d), ContactSet K A → Scarce k K A →
    ∃ ν : Measure (V d), IsProbabilityMeasure ν ∧
      ν.restrict (A : Set (V d))ᶜ ≤ uniformOn K ∧
      Joint (fixedSum (k+2) K ((k+2) • center K)) (fun _ => ν)

theorem residual_iff (hk : IsConvexBody K) :
    Residual k K ↔ CompletelyMixable (k+2) (uniformOn K) := by
  constructor
  · intro hr
    by_contra hf
    obtain ⟨A,g,h⟩ := gap_of_failure hk (by omega) hf
    obtain ⟨ν,hν,hdom,hj⟩ := hr A h.contact (h.scarce hk)
    exact h.no_relaxed hk hdom hj
  · exact fun hm A hA _ => (free_vertices_iff hk (by omega)).mpr hm A hA

end Wang
