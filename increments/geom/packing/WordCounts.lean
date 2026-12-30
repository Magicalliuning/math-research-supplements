import PhaseWords
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! A word is recorded by its integer multiplicities. Carathéodory
compression is performed on the alphabet, not on the space of words. -/
noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open scoped ENNReal
namespace Wang.Grid

variable {d n : ℕ} {B : Finset (Site d)} {v : ℝ}

def copies (x : Fin n → Site d) (a : Site d) : ℕ :=
  ∑ i, if x i = a then 1 else 0

lemma count_price (x : Fin n → Site d) (hx : ∀ i, x i ∈ B) (f : Site d → ℤ) :
    ∑ a ∈ B, (copies x a:ℤ) * f a = ∑ i, f (x i) := by
  simp only [copies,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp [hx i]

def hist (B : Finset (Site d)) (x : Fin n → Site d) : B → ℝ :=
  fun a => (copies x a:ℝ)

def freq (B : Finset (Site d)) (n : ℕ) (s : Site d) : Set (B → ℝ) :=
  hist B '' {x : Fin n → Site d | (∀ i, x i ∈ B) ∧ ∑ i, x i = s}

lemma freq_finite (B : Finset (Site d)) (n : ℕ) (s : Site d) :
    (freq B n s).Finite := by
  apply Set.Finite.image
  exact (Set.Finite.pi (fun _ : Fin n => B.finite_toSet)).subset fun _ h i _ => h.1 i

section Random
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → Fin n → Site d}

lemma count_integral (hm : ∀ i, Measurable (fun w => Y w i)) (a : Site d) :
    Integrable (fun w => (copies (Y w) a:ℝ)) P ∧
    (∫ w, (copies (Y w) a:ℝ) ∂P) = ∑ i, P.real {w | Y w i = a} := by
  let T (i : Fin n) := {w | Y w i = a}
  have ht (i : Fin n) : MeasurableSet (T i) := hm i (measurableSet_singleton a)
  let f (i : Fin n) := (T i).indicator (1 : Ω → ℝ)
  have hi (i : Fin n) : Integrable (f i) P := (integrable_const (1:ℝ)).indicator (ht i)
  have he : (fun w => (copies (Y w) a:ℝ)) = fun w => ∑ i, f i w := by
    funext w
    simp only [copies,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
      f,Set.indicator,Pi.one_apply,T,mem_ofPred_eq]
  rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_one (ht i)

lemma mean_in_hull (hm : ∀ i, Measurable (fun w => Y w i))
    (hb : ∀ w i, Y w i ∈ B) (s : Site d) (hs : ∀ w, ∑ i, Y w i = s) :
    (fun a : B => ∫ w, (copies (Y w) a:ℝ) ∂P) ∈ convexHull ℝ (freq B n s) := by
  have hY (w : Ω) : hist B (Y w) ∈ freq B n s := ⟨Y w,⟨hb w,hs w⟩,rfl⟩
  have hc : IsClosed (convexHull ℝ (freq B n s)) :=
    ((freq_finite B n s).isCompact_convexHull ℝ).isClosed
  have hi : Integrable (fun w => hist B (Y w)) P := by
    apply integrable_pi_iff.mpr
    exact fun a => (count_integral hm a).1
  have he : (fun a : B => ∫ w, (copies (Y w) a:ℝ) ∂P) = ∫ w, hist B (Y w) ∂P := by
    funext a
    let L : (B → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a
    exact L.integral_comp_comm hi
  rw [he]
  exact (convex_convexHull ℝ _).integral_mem hc
    (Eventually.of_forall fun w => subset_convexHull ℝ _ (hY w)) hi

end Random

theorem compress_allocation (h : Allocation B n v) :
    ∃ (s : Site d) (x : Fin (B.card+1) → Fin n → Site d)
        (w : Fin (B.card+1) → ℝ), w ∈ stdSimplex ℝ (Fin (B.card+1)) ∧
      (∀ j, (∀ i, x j i ∈ B) ∧ ∑ i, x j i = s) ∧
      ∀ a ∈ B, ∑ j, w j * (copies (x j) a:ℝ) ≤ n * v⁻¹ := by
  obtain ⟨Ω,m,P,Y,s,hP,hb,hs,hm,hc⟩ := h
  have ht := mean_in_hull (P := P) hm hb s hs
  have hh : (freq B n s).Nonempty := by
    obtain ⟨w,_⟩ := (show ∀ᵐ _w ∂P, True from Eventually.of_forall fun _ => trivial).exists
    exact ⟨hist B (Y w),Y w,⟨hb w,hs w⟩,rfl⟩
  obtain ⟨z,u,hz,hu,he⟩ := finite_hull (m := B.card + 1)
    (by rw [Module.finrank_pi,Fintype.card_coe]) hh ht
  have hz' (j : Fin (B.card+1)) : ∃ x : Fin n → Site d,
      ((∀ i, x i ∈ B) ∧ ∑ i, x i = s) ∧ hist B x = z j := hz j
  choose x hx hx' using hz'
  refine ⟨s,x,u,hu,hx,fun a ha => ?_⟩
  have hv := congrFun he (⟨a,ha⟩ : B)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hx',hist] at hv
  change ∑ j, u j * (copies (x j) a:ℝ) = ∫ w, (copies (Y w) a:ℝ) ∂P at hv
  rw [hv,(count_integral hm a).2]
  simpa only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n)) (fun i => P.real {w | Y w i = a})
      (v⁻¹) (fun i _ => hc i a)

end Wang.Grid
