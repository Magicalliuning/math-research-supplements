import RankGap

/-!
A full-dimensional list in the normalized cube contains a fixed
three-dimensional cube. Moving the raw labels by at most δ in each
coordinate gives an explicit homothetic inclusion of the whole solid.
The affine integral comparison takes the true volume change into account.
-/
open Set MeasureTheory Filter
noncomputable section
namespace V13.Orbit.Motion

def base : E := WithLp.toLp 2 fun _ => (1:ℝ)/6
def scale (δ : ℝ) := (1+6*δ)⁻¹

variable {ι : Type} {v w : ι → E} {r : ι} {δ : ℝ}

def close (v w : ι → E) (δ : ℝ) := ∀ i k, |v i k - w i k| ≤ δ

theorem close.symm (q : close v w δ) : close w v δ :=
  fun i k => by rw [abs_sub_comm]; exact q i k

theorem scalePos (h : 0 ≤ δ) : 0 < scale δ := by unfold scale;positivity

theorem scaleOne (h : 0 ≤ δ) : scale δ ≤ 1 := by
  unfold scale
  exact inv_le_one_of_one_le₀ (by linarith only [h])

theorem shiftScale (h : 0 ≤ δ) : 1 - scale δ = 6*δ * scale δ := by
  have p : 0 < 1 + 6*δ := by positivity
  unfold scale
  field_simp
  ring

theorem innerCube (bv : box v r) {x : E} (inside : ∀ k, 0 ≤ x k ∧ x k ≤ 1/3) :
    x ∈ hull v := by
  have mem (k) : axis k ∈ hull v := subset_convexHull ℝ _ (bv.2.1 k)
  have o : (0:E) ∈ hull v := subset_convexHull ℝ _ ⟨r,bv.1⟩
  have eq : x = x 0 • axis 0 + x 1 • axis 1 + x 2 • axis 2 := by
    ext k
    fin_cases k <;> simp [axis,Fin.ext_iff]
  have small : x 0+x 1+x 2 ≤ 1 := by linarith only [(inside 0).2,(inside 1).2,(inside 2).2]
  exact eq.symm ▸ Tet.combo (convex_convexHull _ _) o (mem 0) (mem 1) (mem 2)
    (inside 0).1 (inside 1).1 (inside 2).1 small

theorem shrunkLabel (bv : box v r) (pos : 0 < δ) (q : close v w δ) (i : ι) :
    H (base,scale δ) (w i) ∈ hull v := by
  let u := base + (6*δ)⁻¹ • (w i - v i)
  have hu : u ∈ hull v := by
    apply innerCube bv
    intro k
    have p : 0 < 6*δ := by positivity
    have bound := abs_le.mp (q.symm i k)
    change 0 ≤ 1/6 + (6*δ)⁻¹ * (w i k - v i k) ∧ 1/6 + (6*δ)⁻¹ * (w i k - v i k) ≤ 1/3
    constructor <;> field_simp <;> linarith only [bound.1,bound.2]
  have eq : H (base,scale δ) (w i) = (1-scale δ) • u + scale δ • v i := by
    change (1-scale δ) • base + scale δ • w i = _
    unfold u
    rw [smul_add,smul_smul,shiftScale pos.le,
      show 6*δ*scale δ*(6*δ)⁻¹ = scale δ by field_simp,smul_sub]
    abel
  rw [eq]
  exact (convex_convexHull ℝ _ ) hu (subset_convexHull ℝ _ (mem_range_self i))
    (sub_nonneg.mpr (scaleOne pos.le)) (scalePos pos.le).le (sub_add_cancel _ _)

theorem shrunkHull (bv : box v r) (pos : 0 < δ) (q : close v w δ) :
    tile (hull w) (base,scale δ) ⊆ hull v := by
  let C := {x | H (base,scale δ) x ∈ hull v}
  have cv : Convex ℝ C := by
    intro x hx y hy a b ha hb e
    have h : H (base,scale δ) (a • x + b • y) =
        a • H (base,scale δ) x + b • H (base,scale δ) y := by
      ext k
      simp only [H,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      linear_combination -(1-scale δ) * base k * e
    change H (base,scale δ) (a • x + b • y) ∈ hull v
    rw [h]
    exact (convex_convexHull ℝ _) hx hy ha hb e
  have sub : range w ⊆ C := by
    rintro _ ⟨i,rfl⟩
    exact shrunkLabel bv pos q i
  rintro _ ⟨x,hx,rfl⟩
  exact convexHull_min sub cv hx

theorem inCube (bv : box v r) {x : E} (mem : x ∈ hull v) (k : Fin 3) : |x k| ≤ 1 := by
  have sub : range v ⊆ {y : E | |y k| ≤ 1} := by
    rintro _ ⟨i,rfl⟩
    exact bv.2.2 i k
  apply convexHull_min sub _ mem
  intro y hy z hz a b ha hb h
  change |a*(y k)+b*(z k)| ≤ 1
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hy ha)
    (mul_le_mul_of_nonneg_left hz hb)).trans (by simpa using h.le)

variable [Fintype ι]

theorem movedMean (bv : box v r) (bw : box w r) (pos : 0 < δ) (q : close v w δ)
    {b : ℝ} {u : E} (non : ∀ x ∈ hull v, 0 ≤ aff b u x) :
    mass (hull w) * ((scale δ)^3 * ((1-scale δ)*aff b u base +
      scale δ*aff b u (centroid (hull w)))) ≤ mass (hull v) * aff b u (centroid (hull v)) := by
  rw [← affMean (fullBox bv)]
  have h := pieceMean (fullBox bw) (base,scale δ) (scalePos pos.le) b u
  refine h.ge.trans ?_
  exact setIntegral_mono_set (affInt (fullBox bv).compact _ _)
    ((ae_restrict_mem (fullBox bv).compact.measurableSet).mono non)
    (Eventually.of_forall fun _ hx => shrunkHull bv pos q hx)

end V13.Orbit.Motion

#print axioms V13.Orbit.Motion.shrunkHull
#print axioms V13.Orbit.Motion.movedMean
