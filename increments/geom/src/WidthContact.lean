import FiniteWidths

/-! The fixed negative quadratic forces strict decrease along any
nonzero balanced motion that preserves the active cuts locally. -/
noncomputable section
open MeasureTheory Set Filter Topology
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Width

variable {d n : ℕ} {I : Type} {K : Set (V d)} {x v : V d}

def tangent (K : Set (V d)) (q : I → Cut d) (x v : V d) : Prop :=
  (∀ᶠ t in 𝓝 (0:ℝ), x + t • v ∈ K) ∧
  ∀ j, (q j).1 x = (q j).2 → (q j).1 v = 0

lemma tangent.scale {q : I → Cut d} (h : tangent K q x v) (s : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), x + (t*s) • v ∈ K := by
  have ht : Tendsto (fun t : ℝ => t*s) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using (show Continuous (fun t : ℝ => t*s) by fun_prop).tendsto 0
  exact ht.eventually h.1

def space (h : Convex ℝ K) (q : I → Cut d) (x : V d) (hx : x ∈ K) :
    Submodule ℝ (V d) where
  carrier := {v | tangent K q x v}
  zero_mem' := ⟨Eventually.of_forall fun t => by simp [hx],fun _ _ => map_zero _⟩
  add_mem' := by
    intro v w hv hw
    change tangent K q x v at hv
    change tangent K q x w at hw
    refine ⟨?_,fun i hi => by rw [map_add,hv.2 i hi,hw.2 i hi,add_zero]⟩
    filter_upwards [hv.scale 2,hw.scale 2] with t hv' hw'
    have hh := h hv' hw' (a := (1:ℝ)/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [smul_add,smul_add,smul_smul,smul_smul,show (1:ℝ)/2 * (t*2) = t by ring,
      add_add_add_comm,← add_smul,show (1:ℝ)/2+1/2 = 1 by ring,one_smul,← smul_add] at hh
    exact hh
  smul_mem' := by
    intro s v hv
    change tangent K q x v at hv
    exact ⟨by simpa only [smul_smul] using hv.scale s,fun i hi => by
      rw [map_smul,hv.2 i hi,smul_zero]⟩

lemma width_line (a : Cut d) (h : a.1 x = a.2 → a.1 v = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), width a (x+t • v) + width a (x-t • v) = 2 * width a x := by
  have hp : Continuous fun t : ℝ => a.1 (x+t • v) := by fun_prop
  have hm : Continuous fun t : ℝ => a.1 (x-t • v) := by fun_prop
  rcases lt_trichotomy (a.1 x) a.2 with hl|he|hg
  · have h₁ : ∀ᶠ t in 𝓝 (0:ℝ), a.1 (x+t • v) < a.2 :=
      hp.continuousAt.eventually_lt continuousAt_const (by simpa using hl)
    have h₂ : ∀ᶠ t in 𝓝 (0:ℝ), a.1 (x-t • v) < a.2 :=
      hm.continuousAt.eventually_lt continuousAt_const (by simpa using hl)
    filter_upwards [h₁,h₂] with t h1 h2
    unfold width
    rw [abs_of_nonpos (sub_nonpos.mpr h1.le),abs_of_nonpos (sub_nonpos.mpr h2.le),
      abs_of_nonpos (sub_nonpos.mpr hl.le),map_add,map_sub]
    ring
  · filter_upwards with t
    simp [width,map_add,map_sub,map_smul,h he,he]
  · have h₁ : ∀ᶠ t in 𝓝 (0:ℝ), a.2 < a.1 (x+t • v) :=
      continuousAt_const.eventually_lt hp.continuousAt (by simpa using hg)
    have h₂ : ∀ᶠ t in 𝓝 (0:ℝ), a.2 < a.1 (x-t • v) :=
      continuousAt_const.eventually_lt hm.continuousAt (by simpa using hg)
    filter_upwards [h₁,h₂] with t h1 h2
    unfold width
    rw [abs_of_nonneg (sub_nonneg.mpr h1.le),abs_of_nonneg (sub_nonneg.mpr h2.le),
      abs_of_nonneg (sub_nonneg.mpr hg.le),map_add,map_sub]
    ring

variable [Fintype I] {q : I → Cut d}

lemma score_line (h : tangent K q x v) :
    ∀ᶠ t in 𝓝 (0:ℝ), x+t • v ∈ K ∧ x-t • v ∈ K ∧
      score q (x+t • v) + score q (x-t • v) =
        2 * score q x - 2 * energy (t • v) := by
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i,
      width (q i) (x+t • v) + width (q i) (x-t • v) = 2 * width (q i) x :=
    eventually_all.mpr fun i => width_line (q i) (h.2 i)
  filter_upwards [h.1,h.scale (-1),hh] with t ht ht' hm
  refine ⟨ht,by simpa only [mul_neg_one,neg_smul,sub_eq_add_neg] using ht',?_⟩
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hm i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at he
  unfold score energy
  linarith [parallelogram_law_with_norm ℝ x (t • v)]

def totalCost (q : I → Cut d) (x : Fin n → V d) := ∑ i, score q (x i)

def Rigid (K : Set (V d)) (q : I → Cut d) (x : Fin n → V d) :=
  ∀ (v : Fin n → V d), (∀ i, tangent K q (x i) (v i)) → ∑ i, v i = 0 → v = 0

theorem minimizer_rigid {z : V d} {p : Fin n → V d} (hp : p ∈ fixedSum n K z)
    (hm : IsMinOn (totalCost q) (fixedSum n K z) p) : Rigid K q p := by
  intro v hv hs
  have hh := eventually_all.mpr (fun i => score_line (hv i))
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,he⟩ := (hpos.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  have plus : (fun i => p i+t • v i) ∈ fixedSum n K z := by
    refine ⟨fun i => (he i).1,?_⟩
    rw [Finset.sum_add_distrib,← Finset.smul_sum,hs,smul_zero,add_zero]
    exact hp.2
  have minus : (fun i => p i-t • v i) ∈ fixedSum n K z := by
    refine ⟨fun i => (he i).2.1,?_⟩
    rw [Finset.sum_sub_distrib,← Finset.smul_sum,hs,smul_zero,sub_zero]
    exact hp.2
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (he i).2.2)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
  have h1 := hm plus
  have h2 := hm minus
  change (∑ i, score q (p i)) ≤ ∑ i, score q (p i + t • v i) at h1
  change (∑ i, score q (p i)) ≤ ∑ i, score q (p i - t • v i) at h2
  have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ energy (t • v i) := sq_nonneg _
  have hz : ∑ i, energy (t • v i) = 0 := le_antisymm (by linarith) (Finset.sum_nonneg hn)
  funext i
  have hh := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i (Finset.mem_univ i)
  exact (smul_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))).resolve_left ht.ne'

end Wang.Width
