import Hull
import Singular
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.Order.Rearrangement

/-!
The full finite-product cone is tested against real linear functionals on complex
matrices. Prices are increasing diagonals in freely chosen frames. They need not
be eigenvalues. Sorting the diagonal only permutes the columns of a frame.
-/
noncomputable section
open Matrix
namespace Qutrit

def prices (F : TestFn) (U : Frame) : Spec := fun i => F (outer (U.col i))

theorem eval_orbit (F : TestFn) (U : Frame) (x : Spec) :
    F (orbit U x) = ∑ i, x i * prices F U i := by
  rw [expansion, map_sum]
  simp only [map_smul, smul_eq_mul, prices]

theorem trace_orbit {U : Frame} (hu : Unitary U) (x : Spec) : tr (orbit U x) = ∑ i, x i := by
  simp [eval_orbit, prices, tr_outer, column_mass hu]

theorem total_prices {U : Frame} (hu : Unitary U) {F : TestFn} (h1 : F 1 = 1) :
    (∑ i, prices F U i) = 1 := by
  simp only [prices, ← map_sum, full_frame hu, h1]

theorem price_cap {U : Frame} (hu : Unitary U) {F : TestFn} (hf : PositiveOnProducts F)
    (h1 : F 1 = 1) (i : Fin 9) : prices F U i ≤ 1 := by
  have h := (column_complement hu i).evaluate hf
  rw [map_sub, h1] at h
  exact sub_nonneg.mp h

theorem Unitary.reorder {U : Frame} (hu : Unitary U) (σ : Equiv.Perm (Fin 9)) :
    Unitary (U.submatrix id σ) := by
  constructor
  · change Uᴴ.submatrix σ id * U.submatrix id σ = 1
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hu.1, submatrix_one_equiv]
  · change U.submatrix id σ * Uᴴ.submatrix σ id = 1
    rw [submatrix_mul_equiv, hu.2, submatrix_id_id]

theorem sort_prices (F : TestFn) {x : Spec} (ho : Antitone x) {U : Frame} (hu : Unitary U) :
    ∃ V : Frame, Unitary V ∧ Monotone (prices F V) ∧
      (∑ i, x i * prices F V i) ≤ F (orbit U x) := by
  let σ := Tuple.sort (prices F U)
  have hs : Monotone (prices F U ∘ σ) := Tuple.monotone_sort (prices F U)
  refine ⟨_, hu.reorder σ, hs, ?_⟩
  rw [eval_orbit]
  have h := (ho.antivary hs).sum_mul_le_sum_mul_comp_perm (σ := σ.symm)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
  exact h

theorem dual_bad {x : Spec} (hx : Feasible x) (hbad : ¬ ASep x) :
    ∃ (F : TestFn) (U : Frame), PositiveOnProducts F ∧ F 1 = 1 ∧ Unitary U ∧
      Monotone (prices F U) ∧ (∑ i, x i * prices F U i) < 0 := by
  unfold ASep at hbad
  push Not at hbad
  obtain ⟨U,hu,hb⟩ := hbad
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hb (by simpa [orbit] using Sep.zero)
  have ht : 0 < ∑ i, x i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    exact Finset.sum_pos' (fun i _ => hx.2.1 i)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hx.2.1 i) (Ne.symm hi)⟩
  let r := ∑ i, x i
  have hn : ¬ Sep (r⁻¹ • orbit U x) := by
    intro h
    exact hb (by simpa [smul_smul, mul_inv_cancel₀ ht.ne', r] using Sep.scale ht.le h)
  have htr : tr (r⁻¹ • orbit U x) = 1 := by
    rw [map_smul, trace_orbit hu, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  obtain ⟨F,hf,h1,hneg⟩ := separate htr hn
  rw [map_smul, smul_eq_mul] at hneg
  have hlt : F (orbit U x) < 0 := by
    by_contra! hge
    exact hneg.not_ge (mul_nonneg (inv_pos.mpr ht).le hge)
  obtain ⟨V,hv,hmono,hvle⟩ := sort_prices F hx.1 hu
  exact ⟨F,V,hf,h1,hv,hmono,hvle.trans_lt hlt⟩

def PriceTest : Prop :=
  ∀ x : Spec, Feasible x → Residual x →
  ∀ (F : TestFn) (U : Frame), PositiveOnProducts F → F 1 = 1 → Unitary U →
    Monotone (prices F U) → (∑ i, prices F U i) = 1 →
    (∀ i, prices F U i ≤ 1) → prices F U 0 < 0 →
    0 ≤ ∑ i, x i * prices F U i

theorem price_iff : Problem ↔ PriceTest := by
  constructor
  · intro h x hx _ F U hf _ hu _ _ _ _
    rw [← eval_orbit]
    exact (homogeneous.mp h x hx U hu).evaluate hf
  · intro h
    apply residual_iff.mpr
    intro x hx hr
    by_contra hb
    obtain ⟨F,U,hf,h1,hu,ho,hn⟩ := dual_bad hx hb
    have h0 : prices F U 0 < 0 := by
      by_contra! hge
      exact hn.not_ge (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hx.2.1 i) (hge.trans (ho (Fin.zero_le i))))
    exact hn.not_ge (h x hx hr F U hf h1 hu ho (total_prices hu h1) (price_cap hu hf h1) h0)

#print axioms dual_bad
#print axioms price_iff
end Qutrit
