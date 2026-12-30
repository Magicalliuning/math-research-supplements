import Obstruction

noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang

variable {d k : ℕ} {K : Set (V d)} {A : Finset (V d)} {g : V d → ℝ}

def lens (K : Set (V d)) (s : V d) := K ∩ (fun x => s-x) ⁻¹' K

lemma lens_compact (hk : IsCompact K) (s : V d) : IsCompact (lens K s) :=
  hk.inter_right (hk.isClosed.preimage (continuous_const.sub continuous_id))

theorem lens_integral (g : V d → ℝ) (s : V d) :
    (∫ x in lens K s, g (s-x)) = ∫ x in lens K s, g x := by
  let f := MeasurableEquiv.subLeft s
  have hp : MeasurePreserving f volume volume :=
    (measurePreserving_add_left volume s).comp (Measure.measurePreserving_neg volume)
  have he : f ⁻¹' lens K s = lens K s := by
    ext x
    change (s-x ∈ K ∧ s-(s-x) ∈ K) ↔ x ∈ K ∧ s-x ∈ K
    rw [sub_sub_cancel,and_comm]
  have hi := hp.setIntegral_preimage_emb f.measurableEmbedding g (lens K s)
  rwa [he] at hi

def remainder (K : Set (V d)) (p : Fin k → V d) :=
  (k+2) • center K - ∑ i, p i

lemma pair_completion {p : Fin k → V d} (hp : ∀ i, p i ∈ K)
    {x : V d} (hx : x ∈ lens K (remainder K p)) :
    Fin.append p ![x,remainder K p - x] ∈ fixedSum (k+2) K ((k+2) • center K) := by
  constructor
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact hp j
    · rw [Fin.append_right]
      refine Fin.cases hx.1 (fun j => ?_) j
      rw [Subsingleton.elim j 0]
      exact hx.2
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,remainder]
    abel

lemma body_real_pos (hk : IsConvexBody K) : 0 < volume.real K :=
  ENNReal.toReal_pos_iff.mpr ⟨(isOpen_interior.measure_pos volume hk.2.2).trans_le
    (measure_mono interior_subset),hk.1.measure_lt_top⟩

/-- Any failure gives a common threshold that works for all prefixes. -/
theorem Gap.minimum (hk : IsConvexBody K) (h : Gap (k+2) K A g) :
    ∃ m : ℝ, 0 < m ∧ ((k+2:ℕ):ℝ) * (∫ x in K, g x) < m * volume.real K ∧
      ∀ x ∈ fixedSum (k+2) K ((k+2) • center K), m ≤ ∑ i, g (x i) := by
  have hne : (fixedSum (k+2) K ((k+2) • center K)).Nonempty :=
    ⟨fun _ => center K,fun _ => center_mem hk,by simp⟩
  obtain ⟨p,hp,hl⟩ := (fixedSum_compact hk.1 _).exists_isMinOn hne
    (show Continuous (fun x : Fin (k+2) → V d => ∑ i, g (x i)) from
      continuous_finsetSum _ fun i _ => h.cont.comp (continuous_apply i)).continuousOn
  have he := h.strict p hp
  have ht : 0 ≤ ∫ y, g y ∂uniformOn K := integral_nonneg h.nn
  refine ⟨_,lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) ht) he,?_,fun _ hx => hl hx⟩
  rw [uniformOn,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] at he
  rw [← div_lt_iff₀ (body_real_pos hk),div_eq_mul_inv,Measure.real,mul_assoc,
    mul_comm (∫ x in K, g x)]
  exact he

lemma pair_bound (hk : IsConvexBody K) (hg : Continuous g) {m : ℝ}
    (hm : ∀ x ∈ fixedSum (k+2) K ((k+2) • center K), m ≤ ∑ i, g (x i))
    (p : Fin k → V d) (hp : ∀ i, p i ∈ K) :
    (m - ∑ i, g (p i)) * volume.real (lens K (remainder K p)) ≤
      2 * ∫ x in lens K (remainder K p), g x := by
  let s := remainder K p
  have hl := lens_compact hk.1 s
  have hg1 : IntegrableOn g (lens K s) := hg.continuousOn.integrableOn_compact hl
  have hg2 : IntegrableOn (fun x => g (s-x)) (lens K s) :=
    (hg.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact hl
  have hle (x : V d) (hx : x ∈ lens K s) : m - ∑ i, g (p i) ≤ g x + g (s-x) := by
    have h := hm _ (pair_completion hp hx)
    rw [Fin.sum_univ_add] at h
    simp only [Fin.append_left,Fin.append_right,Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    exact sub_le_iff_le_add'.mpr h
  have hi : IntegrableOn (fun _ => m - ∑ i, g (p i)) (lens K s) :=
    integrableOn_const hl.measure_lt_top.ne
  have hj : IntegrableOn (fun x => g x + g (s-x)) (lens K s) := hg1.add hg2
  have h := setIntegral_mono_on hi hj hl.measurableSet hle
  rw [setIntegral_const,smul_eq_mul,integral_add hg1 hg2,lens_integral,mul_comm,← two_mul] at h
  exact h

end Wang
