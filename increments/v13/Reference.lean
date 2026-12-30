import Tiles
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

open MeasureTheory Set
noncomputable section
namespace V13.Tet

def pt (a b c : ℝ) : E := WithLp.toLp 2 ![a,b,c]
def X := pt 1 0 0
def Y := pt 0 1 0
def Z := pt 0 0 1
def cell (a b c : E) := convexHull ℝ ({0,a,b,c} : Set E)
def ref := cell X Y Z

theorem compact (a b c : E) : IsCompact (cell a b c) :=
  (show ({0,a,b,c} : Set E).Finite by simp).isCompact_convexHull ℝ

def mat (a b c : E) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => ![a i,b i,c i]
def lin (a b c : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap ((mat a b c).toEuclideanLin)
theorem eval (a b c x : E) :
    lin a b c x = x 0 • a + x 1 • b + x 2 • c := by
  change (mat a b c).toLpLin 2 2 x = _
  ext i
  simp [Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,mat]
  ring

theorem det (a b c : E) : (lin a b c).det = (mat a b c).det :=
  LinearMap.det_toLpLin 2 _

theorem integralChange {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (v a b c : E) (d : (mat a b c).det ≠ 0) (f : E → F) :
    (∫ x in (fun x => v + lin a b c x) '' ref, f x) =
      |(mat a b c).det| • ∫ x in ref, f (v + lin a b c x) := by
  let L := lin a b c
  have nz : L.toLinearMap.det ≠ 0 := by rw [show L.toLinearMap.det = _ from det a b c]; exact d
  have inj : Function.Injective L.toLinearMap :=
    LinearMap.ker_eq_bot.mp (by_contra fun z => nz (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr z))
  change (∫ x in (fun x => v + L x) '' ref, f x) = _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (f' := fun _ => L)
    (show MeasurableSet ref from (compact X Y Z).measurableSet) (fun _ _ => (L.hasFDerivAt.const_add v).hasFDerivWithinAt)
    (fun _ _ _ _ e => inj (add_left_cancel e)) f]
  simp only [L,det,integral_smul]

theorem imageRef (v a b c : E) :
    (fun x => v + lin a b c x) '' ref =
    convexHull ℝ ({v,v+a,v+b,v+c} : Set E) := by
  let f : E →ᵃ[ℝ] E :=
    { toFun := fun x => v + lin a b c x
      linear := (lin a b c).toLinearMap
      map_vadd' := by intro x y; simp [add_left_comm,add_comm] }
  change f '' (convexHull ℝ {0,X,Y,Z}) = _
  rw [AffineMap.image_convexHull]
  have fx : f X = v+a := by change v + lin a b c X = _; simp [eval,X,pt]
  have fy : f Y = v+b := by change v + lin a b c Y = _; simp [eval,Y,pt]
  have fz : f Z = v+c := by change v + lin a b c Z = _; simp [eval,Z,pt]
  have fo : f 0 = v := by change v + lin a b c 0 = _; simp
  simp only [image_insert_eq,image_singleton,fx,fy,fz,fo]

theorem refMoment :
    (∫ x in ref, x) = (mass ref/4) • (X+Y+Z) := by
  let a := Y-X
  let b := Z-X
  let c := -X
  have detOne : (mat a b c).det = -1 := by
    simp [Matrix.det_fin_three,mat,a,b,c,X,Y,Z,pt]
  have e := integralChange X a b c (by rw [detOne]; norm_num) (fun x => x)
  rw [imageRef,detOne] at e
  have perm : ({X,X+a,X+b,X+c} : Set E) = {0,X,Y,Z} := by
    simp only [a,b,c,add_sub_cancel,add_neg_cancel]
    ext x
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  rw [perm] at e
  have iK : IsCompact ref := compact X Y Z
  have ic : Integrable (fun _ : E => X) (volume.restrict ref) :=
    continuous_const.continuousOn.integrableOn_compact iK
  have il : Integrable (fun x : E => lin a b c x) (volume.restrict ref) :=
    (lin a b c).continuous.continuousOn.integrableOn_compact iK
  have ii : Integrable (fun x : E => x) (volume.restrict ref) :=
    continuous_id.continuousOn.integrableOn_compact iK
  change (∫ x in ref, x) = |(-1:ℝ)| • (∫ x in ref, X + lin a b c x) at e
  rw [abs_neg,abs_one,one_smul,integral_add ic il,setIntegral_const,
    (lin a b c).integral_comp_comm ii, eval] at e
  have h0 := congrArg (fun x : E => x 0) e
  have h1 := congrArg (fun x : E => x 1) e
  have h2 := congrArg (fun x : E => x 2) e
  ext i; fin_cases i <;>
    simp [a,b,c,X,Y,Z,pt,mass] at h0 h1 h2 ⊢ <;> linarith


theorem imageZero (a b c : E) :
    (fun x => 0 + lin a b c x) '' ref = cell a b c := by
  rw [imageRef]; simp [cell]

theorem cellMass (a b c : E) (d : 0 < (mat a b c).det) :
    mass (cell a b c) = (mat a b c).det * mass ref := by
  have eq := integralChange 0 a b c d.ne' (fun _ => (1:ℝ))
  rw [imageZero,abs_of_pos d] at eq
  simpa [mass,setIntegral_const] using eq

theorem cellMoment (a b c : E) (d : 0 < (mat a b c).det) :
    (∫ x in cell a b c, x) = (mass ref/4) • ((mat a b c).det • (a+b+c)) := by
  have eq := integralChange 0 a b c d.ne' (fun x => x)
  have ii : Integrable (fun x : E => x) (volume.restrict ref) :=
    continuous_id.continuousOn.integrableOn_compact (compact X Y Z)
  rw [imageZero,abs_of_pos d] at eq
  simp only [zero_add] at eq
  rw [eq,(lin a b c).integral_comp_comm ii,refMoment,map_smul,smul_comm,
    eval a b c (X+Y+Z)]
  simp [X,Y,Z,pt,add_assoc]

theorem combo {K : Set E} (h : Convex ℝ K) (o : (0:E) ∈ K)
    {a b c : E} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (le : x+y+z ≤ 1) :
    x • a + y • b + z • c ∈ K := by
  have point (X Y Z : E) (hX : X ∈ K) (hY : Y ∈ K) (hZ : Z ∈ K)
      (u v w : ℝ) (p : 0 ≤ u) (q : 0 ≤ v) (r : 0 ≤ w) (sum : u+v+w=1) :
      u • X + v • Y + w • Z ∈ K := by
    rcases (add_nonneg p q).eq_or_lt with e|e
    · have u0 : u=0 := by linarith
      have v0 : v=0 := by linarith
      simpa [u0,v0,show w=1 by linarith] using hZ
    have A := h hX hY (div_nonneg p e.le) (div_nonneg q e.le)
      (by rw [← add_div,div_self e.ne'])
    have B := h A hZ e.le r sum
    rwa [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ e.ne',mul_div_cancel₀ _ e.ne'] at B
  rcases (add_nonneg hx hy).eq_or_lt with e|e
  · have xx : x=0 := by linarith
    have yy : y=0 := by linarith
    have p := h hc o hz (show 0 ≤ 1-z by linarith) (by ring)
    simpa [xx,yy] using p
  have A := h ha hb (div_nonneg hx e.le) (div_nonneg hy e.le)
    (by rw [← add_div,div_self e.ne'])
  have B := point _ _ _ A hc o (x+y) z (1-(x+y+z)) e.le hz (by linarith) (by ring)
  rwa [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ e.ne',mul_div_cancel₀ _ e.ne',
    smul_zero,add_zero] at B

theorem cellMem {a b c : E} {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (le : x+y+z ≤ 1) : x • a + y • b + z • c ∈ cell a b c :=
  combo (convex_convexHull _ _) (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp)) hx hy hz le

theorem refFull : (interior ref).Nonempty := by
  let U : Set E := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 0+x 1+x 2 < 1}
  have op : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous).inter
      (isOpen_lt (((EuclideanSpace.proj 0).continuous.add
        (EuclideanSpace.proj 1).continuous).add (EuclideanSpace.proj 2).continuous) continuous_const)))
  have sub : U ⊆ ref := by
    rintro x ⟨a,b,c,d⟩
    have eq : x 0 • X + x 1 • Y + x 2 • Z = x := by
      ext i; fin_cases i <;> simp [X,Y,Z,pt]
    exact eq ▸ (cellMem a.le b.le c.le d.le : x 0 • X + x 1 • Y + x 2 • Z ∈ ref)
  exact ⟨pt (1/4) (1/4) (1/4), interior_maximal sub op (by simp [U,pt]; norm_num)⟩

theorem refPos : 0 < mass ref :=
  Body.pos ⟨compact X Y Z,convex_convexHull _ _,refFull⟩

end V13.Tet
