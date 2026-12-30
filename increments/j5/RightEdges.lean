import RightBoxes
import RightTakagi
import SignedLeft

/-! Matrix assembly and rank-one-negative selection for the right half
1/2 < b < 1 of the signed 1,7,1 family, given the Schmidt parameters
t < 1/6, pq > 4/25, and balanced third-row mass u ≤ (1-6t)/3. -/
noncomputable section
open Matrix Set
open scoped ComplexOrder MatrixOrder ComplexConjugate Real Kronecker Matrix.Norms.Elementwise
namespace Qutrit.U171
open U117 U711 Ray

/-! ### 1. Elementary inequalities on the Schmidt parameters -/

structure RightParams (b p q t u : ℝ) : Prop where
  b_lo : 1/2 < b
  b_hi : b < 1
  t_nn : 0 ≤ t
  tq : t ≤ q
  qp : q ≤ p
  sum1 : p + q + t = 1
  pq_gt : 4/25 < p * q
  u_nn : 0 ≤ u
  u_hi : u ≤ (1 - 6*t) / 3

theorem RightParams.t_lt_sixth {b p q t u : ℝ} (h : RightParams b p q t u) : t < 1/6 ∨ (t = 1/6 ∧ u = 0) := by
  have ht : t ≤ 1/6 := by linarith [h.u_nn,h.u_hi]
  rcases ht.eq_or_lt with he|hlt
  · right; exact ⟨he,by linarith [h.u_nn,h.u_hi,he]⟩
  · left; exact hlt

theorem RightParams.t_le_sixth {b p q t u : ℝ} (h : RightParams b p q t u) : t ≤ 1/6 := by
  linarith [h.u_nn,h.u_hi]

theorem RightParams.p_upper {b p q t u : ℝ} (h : RightParams b p q t u) :
    p ≤ 4/5 - 4*t/3 := by
  by_contra! hp
  let p0 := 4/5 - 4*t/3
  let q0 := 1/5 + t/3
  have hdiff : 0 < p0 - q0 := by unfold p0 q0; linarith [h.t_le_sixth]
  have hsum : p0 + q0 = p + q := by unfold p0 q0; linarith [h.sum1]
  have hprod : p * q = p0 * q0 - (p - p0) * (p - q0) := by
    have hq : q = p0 + q0 - p := by linarith
    rw [hq]; ring
  have hp0q0 : p0 * q0 ≤ 4/25 := by unfold p0 q0; nlinarith [sq_nonneg t]
  have hp1 : 0 < p - p0 := by unfold p0; linarith
  have hp2 : 0 < p - q0 := by linarith [hdiff,hp1]
  have hneg : 0 < (p - p0) * (p - q0) := mul_pos hp1 hp2
  linarith [h.pq_gt]

theorem RightParams.p_le_four_fifths {b p q t u : ℝ} (h : RightParams b p q t u) :
    p ≤ 4/5 * (1 - t) := by
  linarith [h.p_upper,h.t_nn]

theorem RightParams.q_pos {b p q t u : ℝ} (h : RightParams b p q t u) : 0 < q := by
  have hp : 0 ≤ p := h.t_nn.trans (h.tq.trans h.qp)
  nlinarith [h.pq_gt]

theorem RightParams.pq_le_sq {b p q t u : ℝ} (h : RightParams b p q t u) :
    p * q ≤ (1 - t)^2 / 4 := by
  have hpq : p + q = 1 - t := by linarith [h.sum1]
  have h1 : (p + q)^2 - (p - q)^2 = 4 * (p * q) := by ring
  rw [hpq] at h1
  linarith [sq_nonneg (p - q)]

theorem RightParams.H_pos {b p q t u : ℝ} (h : RightParams b p q t u) :
    0 < 1 - 16*t/5 - (1 - b^2) * u := by
  have hA0 : 0 ≤ 1 - b^2 := by nlinarith [h.b_lo,h.b_hi]
  have hA1 : 1 - b^2 ≤ 3/4 := by nlinarith [h.b_lo]
  have hu1 : u ≤ 1/3 := by linarith [h.u_hi,h.t_nn]
  nlinarith [h.t_le_sixth,h.u_nn]

theorem RightParams.scalar_bounds {b p q t u : ℝ} (h : RightParams b p q t u) :
    let A := 1 - b^2
    let v := 1 - u
    let H := 1 - 16*t/5 - A*u
    let L := A^2 * u * v / H
    let ℓ := 1 - L
    let d := ℓ - A*v
    0 < H ∧ 0 ≤ L ∧ b^2 * (1 - t) ≤ d ∧ b^2 * (1 - t)^2 ≤ d * ℓ ∧ d ≤ ℓ := by
  intro A v H L ℓ d
  have hH : 0 < H := h.H_pos
  have hA0 : 0 ≤ A := by unfold A; nlinarith [h.b_lo,h.b_hi]
  have hv0 : 0 ≤ v := by unfold v; linarith [h.u_hi,h.t_nn]
  have hL0 : 0 ≤ L := div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg A) h.u_nn) hv0) hH.le
  have hP0 : 1/4 ≤ b^2 := by nlinarith [h.b_lo]
  have hP1 : b^2 ≤ 1 := by nlinarith [h.b_lo,h.b_hi]
  have hQ : ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ rTau t w = u := by
    rcases h.t_lt_sixth with hlt|⟨he,hu0⟩
    · refine ⟨3*u/(1-6*t),div_nonneg (by linarith [h.u_nn]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [h.u_hi]),?_⟩
      unfold rTau; field_simp [(show 0 < 1 - 6*t by linarith).ne']
    · exact ⟨0,le_rfl,zero_le_one,by simp [rTau,hu0]⟩
  obtain ⟨w,hw0,hw1,htau⟩ := hQ
  have hrH : rH t w (b^2) = H := by unfold rH H A; rw [htau]
  have h1 := rQ1_nonneg h.t_nn h.t_le_sixth hw0 hw1 hP0 hP1
  have he1 : rQ1 t w (b^2) = H * (d - b^2 * (1 - t)) := by
    unfold rQ1 d ℓ L v A
    rw [hrH,htau]; field_simp [hH.ne']
  rw [he1] at h1
  have hd : b^2 * (1 - t) ≤ d := sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 hH)
  have h2 := rQ2_nonneg h.t_nn h.t_le_sixth hw0 hw1 hP0 hP1
  have he2 : rQ2 t w (b^2) = H^2 * (d * ℓ - b^2 * (1 - t)^2) := by
    unfold rQ2 d ℓ L v A
    rw [hrH,htau]; field_simp [hH.ne']
  rw [he2] at h2
  have hdl : b^2 * (1 - t)^2 ≤ d * ℓ := sub_nonneg.mp (nonneg_of_mul_nonneg_right h2 (sq_pos_of_pos hH))
  have hdle : d ≤ ℓ := by unfold d; linarith [mul_nonneg hA0 hv0]
  exact ⟨hH,hL0,hd,hdl,hdle⟩

/-! ### 2. Canonical Schmidt vector Y and rank-one-negative property -/

def planeY (p q : ℝ) : PlaneVec :=
  fun i => if i = (0,0) then (√p : ℂ) else if i = (1,1) then (√q : ℂ) else 0

def fullY (p q t : ℝ) : Ket :=
  Zeta2.joinRows (planeY p q) (fun j => if j = 2 then (√t : ℂ) else 0)

def e2 : LocalVec := Pi.single 2 1

def zMat (z : PlaneVec) : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of fun i j => z (i,j)
def wMat (z : PlaneVec) : Axis := Matrix.of fun i j => z (i,j.castSucc)
def gMat (p q : ℝ) (z : PlaneVec) : Axis :=
  Matrix.of fun i j => star (z (i,j.castSucc)) * if j = 0 then (√p : ℂ) else (√q : ℂ)

theorem planeY_len {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : sqLen (planeY p q) = p + q := by
  rw [sqLen_sum]
  simp [Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three,planeY,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hp,Real.sq_sqrt hq]

theorem rev_mark_planeY {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (z : PlaneVec) :
    energy (rev (mark (planeY p q))) z = yTrace (gMat p q z) := by
  rw [yTrace_expand]
  have hsq (r : ℝ) (hr : 0 ≤ r) (w : ℂ) : ‖star w * (r : ℂ)‖^2 = r^2 * ‖w‖^2 := by
    rw [norm_mul,mul_pow,norm_star,Complex.norm_real,Real.norm_eq_abs,sq_abs]; ring
  have hre : ((star (z (0,1)) * (√q : ℂ)) * star (star (z (1,0)) * (√p : ℂ))).re =
      √p * √q * (star (z (0,1)) * z (1,0)).re := by
    rw [star_mul,star_star,Complex.star_def,Complex.conj_ofReal]
    have he : conj (z (0,1)) * (√q : ℂ) * ((√p : ℂ) * z (1,0)) =
        ((√p * √q : ℝ) : ℂ) * (conj (z (0,1)) * z (1,0)) := by push_cast; ring
    rw [he,Complex.re_ofReal_mul]
  have hrev : energy (rev (mark (planeY p q))) z =
      p * ‖z (0,0)‖^2 + q * ‖z (1,1)‖^2 + 2 * √p * √q * (star (z (0,1)) * z (1,0)).re := by
    simp only [energy,dotProduct,mulVec,rev,Zeta2.rowPT,mark,vecMulVec_apply,Pi.star_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three,planeY,LinearMap.coe_mk,AddHom.coe_mk,
      of_apply,Fin.isValue,Prod.mk.injEq,Fin.reduceEq,and_self,and_false,false_and,↓reduceIte,
      star_zero,map_zero,mul_zero,zero_mul,add_zero,zero_add,sub_zero,neg_zero,
      Complex.zero_re,Complex.zero_im,← Complex.ofReal_mul,Complex.add_re,Complex.mul_re,
      Complex.mul_im,Complex.star_def,Complex.conj_ofReal,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im]
    rw [show √p * √p = p from Real.mul_self_sqrt hp,show √q * √q = q from Real.mul_self_sqrt hq]
    have hz (w : ℂ) : w.re * w.re + w.im * w.im = ‖w‖^2 := by
      rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    linear_combination p * hz (z (0,0)) + q * hz (z (1,1))
  rw [hrev]
  simp only [gMat,of_apply,Fin.isValue,Fin.castSucc_zero,Fin.castSucc_one,Fin.reduceEq,↓reduceIte,
    norm_mul,mul_pow,norm_star,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt hp,Real.sq_sqrt hq,hre]
  ring

theorem planeY_one_neg {p q B : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hB : 0 ≤ B) :
    ∃ φ : PlaneVec, ∀ w : PlaneVec, star φ ⬝ᵥ w = 0 → 0 ≤ energy (B • rev (mark (planeY p q))) w := by
  let φ : PlaneVec := fun i => if i = (0,1) then 1 else if i = (1,0) then -1 else 0
  refine ⟨φ,fun w hw => ?_⟩
  have h01 : w (0,1) = w (1,0) := by
    simp [φ,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three] at hw
    exact eq_of_sub_eq_zero (by linear_combination hw)
  rw [energy_scale,rev_mark_planeY hp hq,yTrace_expand]
  apply mul_nonneg hB
  have hre : (gMat p q w 0 1 * star (gMat p q w 1 0)).re = √p * √q * ‖w (1,0)‖^2 := by
    simp only [gMat,of_apply,Fin.isValue,Fin.castSucc_zero,Fin.castSucc_one,Fin.reduceEq,↓reduceIte,
      h01,star_mul,Complex.star_def,Complex.conj_ofReal,starRingEnd_self_apply]
    rw [show conj (w (1,0)) * (√q : ℂ) * ((√p : ℂ) * w (1,0)) =
        ((√p * √q : ℝ) : ℂ) * (w (1,0) * conj (w (1,0))) by push_cast; ring]
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [hre]
  positivity

theorem rev_mark_planeY_psd_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (A : Two) (hA : A.PosSemidef) {B : ℝ} (hB : 0 ≤ B) :
    OneNeg (A + B • rev (mark (planeY p q))) := by
  obtain ⟨φ,hφ⟩ := planeY_one_neg hp hq hB
  refine ⟨φ,fun w hw => ?_⟩
  rw [energy_add]
  exact add_nonneg (energy_nonneg hA w) (hφ w hw)

/-! ### 3. Swap identity and singular-value interlacing on 2×3 -/

theorem energy_rev_swap (x z : PlaneVec) :
    energy (rev (mark x)) z = energy (rev (mark z)) x := by
  simp only [energy,dotProduct,mulVec,rev,Zeta2.rowPT,mark,vecMulVec_apply,
    Pi.star_apply,LinearMap.coe_mk,AddHom.coe_mk,of_apply,Finset.mul_sum]
  rw [← Complex.conj_re (∑ i : Plane, ∑ j : Plane, star (z i) * (x (j.1,i.2) * star (x (i.1,j.2)) * z j))]
  apply congrArg Complex.re
  simp only [map_sum,map_mul,Complex.star_def,starRingEnd_self_apply,← Fintype.sum_prod_type']
  let e : (Plane × Plane) ≃ (Plane × Plane) :=
    { toFun := fun p => ((p.2.1,p.1.2),(p.1.1,p.2.2))
      invFun := fun p => ((p.2.1,p.1.2),(p.1.1,p.2.2))
      left_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl
      right_inv := fun ⟨⟨_,_⟩,⟨_,_⟩⟩ => rfl }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  rintro ⟨⟨i1,i2⟩,⟨j1,j2⟩⟩ _
  simp only [e,Equiv.coe_fn_mk]; ring

theorem rev_mark_le_top {z x : PlaneVec} (hz : z ∈ unitSet Plane) :
    ∃ σ₁ σ₂ : ℝ, 0 ≤ σ₂ ∧ σ₂ ≤ σ₁ ∧ σ₁ + σ₂ = 1 ∧
      energy (rev (mark x)) z ≤ σ₁ * sqLen x ∧
      (∀ (γ : ℝ), γ = ‖z (0,2)‖^2 + ‖z (1,2)‖^2 →
        ∃ ξ η : ℝ, 0 ≤ η ∧ η ≤ ξ ∧ ξ + η = 1 - γ ∧ η ≤ σ₂ ∧
          ‖(gMat 1 1 z).det‖^2 = ξ * η) := by
  have hw_trace (z' : PlaneVec) : (wMat z' * (wMat z')ᴴ).trace.re =
      sqLen z' - (‖z' (0,2)‖^2 + ‖z' (1,2)‖^2) := by
    have hs : sqLen z' = ‖z' (0,0)‖^2 + ‖z' (0,1)‖^2 + ‖z' (0,2)‖^2 +
        ‖z' (1,0)‖^2 + ‖z' (1,1)‖^2 + ‖z' (1,2)‖^2 := by
      rw [sqLen_sum]; simp [Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three]; ring
    have hnorm (c : ℂ) : (c * star c).re = ‖c‖^2 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
    rw [hs]; simp [wMat,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,Complex.ofReal_re]; ring
  have hw_det (z' : PlaneVec) : ((wMat z' * (wMat z')ᴴ).det).re = ‖(gMat 1 1 z').det‖^2 := by
    have hdetW : (wMat z' * (wMat z')ᴴ).det = ((‖(wMat z').det‖^2 : ℝ) : ℂ) := by
      rw [det_mul,det_conjTranspose,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have hg : (gMat 1 1 z').det = star (wMat z').det := by
      simp [gMat,wMat,Matrix.det_fin_two,star_sub,star_mul]; ring
    rw [hdetW,Complex.ofReal_re,hg,norm_star]
  have heig_w (z' : PlaneVec) (γ : ℝ) (hγ : γ = ‖z' (0,2)‖^2 + ‖z' (1,2)‖^2) (hz1 : sqLen z' = 1) :
      ∃ ξ η : ℝ, 0 ≤ η ∧ η ≤ ξ ∧ ξ + η = 1 - γ ∧
        ‖(gMat 1 1 z').det‖^2 = ξ * η ∧
        (∀ u : Fin 2 → ℂ, sqLen u = 1 → η ≤ energy (wMat z' * (wMat z')ᴴ) u) := by
    let M : Axis := wMat z' * (wMat z')ᴴ
    have hM : M.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
    let V : Axis := hM.1.eigenvectorUnitary
    have hV : IsFrame V := ⟨hM.1.eigenvectorUnitary.property.1,hM.1.eigenvectorUnitary.property.2⟩
    have hd : Vᴴ * M * V = diagR hM.1.eigenvalues := by
      simpa only [Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose] using!
        hM.1.conjStarAlgAut_star_eigenvectorUnitary
    let ξ := max (hM.1.eigenvalues 0) (hM.1.eigenvalues 1)
    let η := min (hM.1.eigenvalues 0) (hM.1.eigenvalues 1)
    have hsum : ξ + η = 1 - γ := by
      have ht : M.trace = (diagR hM.1.eigenvalues).trace := by
        rw [← hd,trace_mul_cycle,hV.2,one_mul]
      have ht' : (wMat z' * (wMat z')ᴴ).trace.re = (diagR hM.1.eigenvalues).trace.re :=
        congrArg Complex.re ht
      rw [hw_trace,hz1,← hγ] at ht'
      simp [diagR,Matrix.trace,Fin.sum_univ_two] at ht'
      linarith [max_add_min (hM.1.eigenvalues 0) (hM.1.eigenvalues 1)]
    have hprod : ξ * η = ‖(gMat 1 1 z').det‖^2 := by
      have hdt : M.det = (diagR hM.1.eigenvalues).det := by
        have hVdet : Vᴴ.det * V.det = 1 := by rw [← det_mul,hV.1,det_one]
        calc M.det = M.det * (Vᴴ.det * V.det) := by rw [hVdet,mul_one]
          _ = Vᴴ.det * M.det * V.det := by ring
          _ = (Vᴴ * M * V).det := (by rw [det_mul,det_mul] : (Vᴴ * M * V).det = _).symm
          _ = (diagR hM.1.eigenvalues).det := congrArg Matrix.det hd
      have hr : (wMat z' * (wMat z')ᴴ).det.re = (diagR hM.1.eigenvalues).det.re :=
        congrArg Complex.re hdt
      have hdiag_det : (diagR hM.1.eigenvalues).det.re = hM.1.eigenvalues 0 * hM.1.eigenvalues 1 := by
        simp [diagR]
      rw [hw_det,hdiag_det] at hr
      rw [hr]
      rcases le_total (hM.1.eigenvalues 0) (hM.1.eigenvalues 1) with h|h <;>
        simp [ξ,η,max_eq_right h,max_eq_left h,min_eq_left h,min_eq_right h,mul_comm]
    refine ⟨ξ,η,le_min (hM.eigenvalues_nonneg 0) (hM.eigenvalues_nonneg 1),min_le_max,hsum,hprod.symm,?_⟩
    intro u hu
    let v : Fin 2 → ℂ := Vᴴ *ᵥ u
    have hv_sq : ‖v 0‖^2 + ‖v 1‖^2 = 1 := by
      have hh : star v ⬝ᵥ v = 1 := by
        change star (Vᴴ *ᵥ u) ⬝ᵥ (Vᴴ *ᵥ u) = 1
        rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,hV.2,one_mulVec,
          sqLen_dot,hu,Complex.ofReal_one]
      have hr : sqLen v = 1 := by rw [sqLen_dot] at hh; exact_mod_cast hh
      rw [sqLen_sum,Fin.sum_univ_two] at hr; exact hr
    have he : energy M u = hM.1.eigenvalues 0 * ‖v 0‖^2 + hM.1.eigenvalues 1 * ‖v 1‖^2 := by
      have h1 : energy M u = energy (Vᴴ * M * V) v := by
        rw [energy,energy]
        change (star u ⬝ᵥ (M *ᵥ u)).re = (star (Vᴴ *ᵥ u) ⬝ᵥ ((Vᴴ * M * V) *ᵥ (Vᴴ *ᵥ u))).re
        rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec]
        rw [show V * (Vᴴ * M * V) * Vᴴ = (V * Vᴴ) * M * (V * Vᴴ) by simp only [Matrix.mul_assoc],
          hV.2,Matrix.one_mul,Matrix.mul_one]
      rw [h1,hd]
      have hnv (c : ℂ) : c.re^2 + c.im^2 = ‖c‖^2 := by
        rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
      simp [diagR,energy,dotProduct,mulVec,Fin.sum_univ_two]
      linear_combination hM.1.eigenvalues 0 * hnv (v 0) + hM.1.eigenvalues 1 * hnv (v 1)
    rw [he]
    have h0 := mul_le_mul_of_nonneg_right (min_le_left (hM.1.eigenvalues 0) (hM.1.eigenvalues 1)) (sq_nonneg ‖v 0‖)
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (hM.1.eigenvalues 0) (hM.1.eigenvalues 1)) (sq_nonneg ‖v 1‖)
    linarith [mul_le_mul_of_nonneg_left (show 1 = ‖v 0‖^2 + ‖v 1‖^2 from hv_sq.symm).le (le_min (hM.eigenvalues_nonneg 0) (hM.eigenvalues_nonneg 1))]
  have hzw_le (z' : PlaneVec) (u : Fin 2 → ℂ) :
      energy (wMat z' * (wMat z')ᴴ) u ≤ energy (zMat z' * (zMat z')ᴴ) u := by
    let c : Fin 2 → ℂ := fun i => z' (i,2)
    have he : zMat z' * (zMat z')ᴴ = wMat z' * (wMat z')ᴴ + vecMulVec c (star c) := by
      ext i j; simp [zMat,wMat,c,Matrix.mul_apply,Fin.sum_univ_three,Fin.sum_univ_two,vecMulVec_apply]
    rw [he,energy_add]
    exact le_add_of_nonneg_right (energy_nonneg (posSemidef_vecMulVec_self_star c) u)
  rcases Zeta2.schmidt_columns z (Ray.unit_dot hz) with ⟨a,b,he⟩|⟨U,m,n,p1,q1,hU1,hU2,hm,hn,hmn,he,hp1,hq1,hsum,_⟩
  · have hz1 : sqLen z = 1 := hz
    have hlen : sqLen a * sqLen b = 1 := by
      have h1 : sqLen (Zeta2.tensorCol a b) = sqLen a * sqLen b := by
        rw [sqLen_sum,sqLen_sum,sqLen_sum]
        simp only [Zeta2.tensorCol,norm_mul,mul_pow,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]
      rw [← h1,← he,hz1]
    have hswap : energy (rev (mark x)) z ≤ sqLen x := by
      rw [he]
      change (star (Zeta2.tensorCol a b) ⬝ᵥ (Zeta2.rowPT (mark x) *ᵥ Zeta2.tensorCol a b)).re ≤ _
      rw [← Zeta2.trace_form,Zeta2.pt_pair,Zeta2.tensor_ket_pt,Zeta2.trace_form]
      change energy (mark x) (Zeta2.tensorCol (star a) b) ≤ _
      rw [mark_energy]
      have hs : sqLen (Zeta2.tensorCol (star a) b) = 1 := by
        rw [sqLen_sum]; simp only [Zeta2.tensorCol,norm_mul,mul_pow,Fintype.sum_prod_type,
          ← Finset.mul_sum,← Finset.sum_mul,← sqLen_sum]
        have hsa : sqLen (star a) = sqLen a := by simp [sqLen_sum]
        rw [hsa]; exact hlen
      exact (dot_sq_le _ _).trans_eq (by rw [hs,mul_one])
    refine ⟨1,0,le_rfl,zero_le_one,add_zero _,by simpa using hswap,fun γ hγ => ?_⟩
    obtain ⟨ξ,η,hη,hηξ,hs,hd,hmin⟩ := heig_w z γ hγ hz1
    have hη0 : η = 0 := by
      apply le_antisymm _ hη
      have hex : ∃ u : Fin 2 → ℂ, sqLen u = 1 ∧ star u ⬝ᵥ a = 0 := by
        by_cases ha0 : a 0 = 0
        · exact ⟨![1,0],by simp [sqLen_sum,Fin.sum_univ_two],by simp [dotProduct,Fin.sum_univ_two,ha0]⟩
        · let v : Fin 2 → ℂ := ![-(star (a 1)),star (a 0)]
          have hvne : v ≠ 0 := fun h => ha0 (by
            have := congrArg (fun f => f 1) h; simp [v] at this; exact this)
          obtain ⟨u,hu,c,hc,hv⟩ := normalize_ne hvne
          refine ⟨u,hu,?_⟩
          have hd0 : star v ⬝ᵥ a = 0 := by simp [v,dotProduct,Fin.sum_univ_two]; ring
          rw [hv,star_smul,smul_dotProduct,smul_eq_mul] at hd0
          exact (mul_eq_zero.mp hd0).resolve_left (star_ne_zero.mpr hc)
      obtain ⟨u,hu,hua⟩ := hex
      have hzu : (zMat z * (zMat z)ᴴ) *ᵥ u = 0 := by
        funext i
        have hi : star u ⬝ᵥ a = 0 := hua
        have hia : star a ⬝ᵥ u = 0 := by rw [Matrix.star_dotProduct a u,hi,star_zero]
        simp only [he,zMat,Zeta2.tensorCol,Matrix.mul_apply,conjTranspose_apply,mulVec,dotProduct,of_apply,
          star_mul,Pi.zero_apply]
        have hcalc' : ∑ j : Fin 2, (∑ k : Fin 3, a i * b k * (star (b k) * star (a j))) * u j =
            a i * (∑ k : Fin 3, b k * star (b k)) * (∑ j : Fin 2, star (a j) * u j) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
        rw [hcalc',show ∑ j : Fin 2, star (a j) * u j = 0 from hia,mul_zero]
      exact (hmin u hu).trans ((hzw_le z u).trans_eq (by simp [energy,hzu]))
    exact ⟨ξ,η,hη,hηξ,hs,hη0.le,hd⟩
  · have hU : IsFrame U := ⟨hU1,hU2⟩
    have hmn' : U711.Pair m n := ⟨hm,hn,hmn⟩
    have hz_form : z = Zeta2.move U (twoTest p1 q1 m n) := he.trans (canonical_test ..).symm
    let σ₁ := max p1 q1
    let σ₂ := min p1 q1
    have hbound : energy (rev (mark x)) z ≤ σ₁ * sqLen x := by
      rw [energy_rev_swap,hz_form]
      have htr : rev (mark (Zeta2.move U (twoTest p1 q1 m n))) =
          Zeta2.rowMap (mirror U) (rev (mark (twoTest p1 q1 m n))) := by
        rw [show mark (Zeta2.move U (twoTest p1 q1 m n)) =
          Zeta2.rowMap U (mark (twoTest p1 q1 m n)) from (Zeta2.rowMap_ket ..).symm,
          transport_rev]
      rw [htr]
      let x' := Zeta2.move (mirror U)ᴴ x
      have hx' : x = Zeta2.move (mirror U) x' :=
        (Zeta2.move_inverse (mirror_iso hU).2 x).symm
      rw [hx',eval_move (mirror_iso hU),energy_rev_swap]
      have hlen : sqLen x' = sqLen x := by
        have hx1 : star x' ⬝ᵥ x' = star x ⬝ᵥ x :=
          Zeta2.move_dot (inverse_iso (mirror_iso hU)).1 x x
        rw [sqLen_dot,sqLen_dot] at hx1
        exact_mod_cast hx1
      rw [show sqLen (Zeta2.move (mirror U) x') = sqLen x' by rw [← hx',hlen]]
      let α := star m ⬝ᵥ fiber x' 0
      let β := star n ⬝ᵥ fiber x' 0
      let γ' := star m ⬝ᵥ fiber x' 1
      let δ' := star n ⬝ᵥ fiber x' 1
      have hval : energy (rev (mark x')) (twoTest p1 q1 m n) =
          p1 * ‖α‖^2 + q1 * ‖δ'‖^2 + 2 * √p1 * √q1 * (star β * γ').re := by
        have hdot (u v : LocalVec) : (star u ⬝ᵥ v) = ∑ k : Fin 3, star (u k) * v k := rfl
        have hnorm (c : ℂ) : (c * star c).re = ‖c‖^2 := by
          rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
        have hrev_eq : energy (rev (mark x')) (twoTest p1 q1 m n) =
            (p1 * (α * star α) + q1 * (δ' * star δ') +
              (√p1 * √q1 : ℂ) * (γ' * star β + β * star γ')).re := by
          have hpair : rev (mark x') = Zeta2.pairBlocks (mark (fiber x' 0))
              (dy (fiber x' 1) (fiber x' 0)) (dy (fiber x' 0) (fiber x' 1)) (mark (fiber x' 1)) := by
            apply Zeta2.sect_ext; intro i j; ext r s
            fin_cases i <;> fin_cases j <;> rfl
          have hqform (u v w1 w2 : LocalVec) :
              star w1 ⬝ᵥ (dy u v *ᵥ w2) = (star w1 ⬝ᵥ u) * (star v ⬝ᵥ w2) := by
            simp only [dotProduct,mulVec,dy,vecMulVec_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
            exact Finset.sum_comm
          have hpair_en (A B C D : RowOp) (w : PlaneVec) :
              energy (Zeta2.pairBlocks A B C D) w =
              (star (fiber w 0) ⬝ᵥ (A *ᵥ fiber w 0) +
               star (fiber w 0) ⬝ᵥ (B *ᵥ fiber w 1) +
               star (fiber w 1) ⬝ᵥ (C *ᵥ fiber w 0) +
               star (fiber w 1) ⬝ᵥ (D *ᵥ fiber w 1)).re := by
            apply congrArg Complex.re
            simp only [dotProduct,mulVec,Zeta2.pairBlocks,Zeta2.pairSide,submatrix_apply,
              fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
              Fintype.sum_prod_type,Fin.sum_univ_two,Fin.isValue,
              ↓reduceIte,Fin.reduceEq,mul_add,Finset.sum_add_distrib]
            change ∑ x, star w (0, x) * ∑ x_1, A x x_1 * w (0, x_1) +
                ∑ x, star w (1, x) * ∑ x_1, C x x_1 * w (0, x_1) +
              (∑ x, star w (0, x) * ∑ x_1, B x x_1 * w (1, x_1) +
                ∑ x, star w (1, x) * ∑ x_1, D x x_1 * w (1, x_1)) =
              ∑ x, star w (0, x) * ∑ x_1, A x x_1 * w (0, x_1) +
                ∑ x, star w (0, x) * ∑ x_1, B x x_1 * w (1, x_1) +
                ∑ x, star w (1, x) * ∑ x_1, C x x_1 * w (0, x_1) +
                ∑ x, star w (1, x) * ∑ x_1, D x x_1 * w (1, x_1)
            ring
          have hf0 : fiber (twoTest p1 q1 m n) 0 = (√p1 : ℂ) • m := by
            funext k; simp [fiber,Zeta2.slice,twoTest,singleRow,Complex.real_smul]
          have hf1 : fiber (twoTest p1 q1 m n) 1 = (√q1 : ℂ) • n := by
            funext k; simp [fiber,Zeta2.slice,twoTest,singleRow,Complex.real_smul]
          have hsp : (√p1 : ℂ) * (√p1 : ℂ) = (p1 : ℂ) := by exact_mod_cast Real.mul_self_sqrt hp1.le
          have hsq : (√q1 : ℂ) * (√q1 : ℂ) = (q1 : ℂ) := by exact_mod_cast Real.mul_self_sqrt hq1.le
          have hαs : star (fiber x' 0) ⬝ᵥ m = star α := by
            rw [show α = star m ⬝ᵥ fiber x' 0 from rfl,Matrix.star_dotProduct]
          have hβs : star (fiber x' 0) ⬝ᵥ n = star β := by
            rw [show β = star n ⬝ᵥ fiber x' 0 from rfl,Matrix.star_dotProduct]
          have hγs : star (fiber x' 1) ⬝ᵥ m = star γ' := by
            rw [show γ' = star m ⬝ᵥ fiber x' 1 from rfl,Matrix.star_dotProduct]
          have hδs : star (fiber x' 1) ⬝ᵥ n = star δ' := by
            rw [show δ' = star n ⬝ᵥ fiber x' 1 from rfl,Matrix.star_dotProduct]
          rw [hpair,hpair_en,hf0,hf1,show mark (fiber x' 0) = dy (fiber x' 0) (fiber x' 0) from rfl,
            show mark (fiber x' 1) = dy (fiber x' 1) (fiber x' 1) from rfl,
            hqform,hqform,hqform,hqform]
          simp only [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
            Complex.star_def,Complex.conj_ofReal,hαs,hβs,hγs,hδs]
          congr 1
          change (√p1 : ℂ) * α * ((√p1 : ℂ) * (starRingEnd ℂ) α) +
            (√p1 : ℂ) * γ' * ((√q1 : ℂ) * (starRingEnd ℂ) β) +
            (√q1 : ℂ) * β * ((√p1 : ℂ) * (starRingEnd ℂ) γ') +
            (√q1 : ℂ) * δ' * ((√q1 : ℂ) * (starRingEnd ℂ) δ') =
            (p1 : ℂ) * (α * (starRingEnd ℂ) α) + (q1 : ℂ) * (δ' * (starRingEnd ℂ) δ') +
            ((√p1 : ℂ) * (√q1 : ℂ)) * (γ' * (starRingEnd ℂ) β + β * (starRingEnd ℂ) γ')
          linear_combination α * (starRingEnd ℂ) α * hsp + δ' * (starRingEnd ℂ) δ' * hsq
        rw [hrev_eq]
        have hbg : (γ' * star β + β * star γ').re = 2 * (star β * γ').re := by
          have hc : (β * star γ').re = (star β * γ').re := by
            rw [← Complex.conj_re (β * star γ'),map_mul,Complex.star_def,starRingEnd_self_apply,mul_comm]
          rw [Complex.add_re,hc,mul_comm γ']; ring
        have hp_re : ((p1 : ℂ) * (α * star α)).re = p1 * ‖α‖^2 := by
          rw [Complex.re_ofReal_mul,hnorm]
        have hq_re : ((q1 : ℂ) * (δ' * star δ')).re = q1 * ‖δ'‖^2 := by
          rw [Complex.re_ofReal_mul,hnorm]
        have hc_re : (((√p1 : ℂ) * (√q1 : ℂ)) * (γ' * star β + β * star γ')).re =
            2 * √p1 * √q1 * (star β * γ').re := by
          rw [← Complex.ofReal_mul,Complex.re_ofReal_mul,hbg]; ring
        rw [Complex.add_re,Complex.add_re,hp_re,hq_re,hc_re]
      rw [hval]
      have hcs : 2 * √p1 * √q1 * (star β * γ').re ≤ p1 * ‖β‖^2 + q1 * ‖γ'‖^2 := by
        have hr : (star β * γ').re ≤ ‖β‖ * ‖γ'‖ := by
          have := Complex.abs_re_le_norm (star β * γ')
          rw [norm_mul,norm_star] at this
          exact (le_abs_self _).trans this
        have hsq : 0 ≤ (√p1 * ‖β‖ - √q1 * ‖γ'‖)^2 := sq_nonneg _
        have hr' := mul_le_mul_of_nonneg_left hr (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_nonneg p1)) (Real.sqrt_nonneg q1))
        nlinarith [Real.sq_sqrt hp1.le,Real.sq_sqrt hq1.le]
      have hb0 : ‖α‖^2 + ‖β‖^2 ≤ sqLen (fiber x' 0) := hmn'.bessel _
      have hb1 : ‖γ'‖^2 + ‖δ'‖^2 ≤ sqLen (fiber x' 1) := hmn'.bessel _
      have hsm : sqLen (fiber x' 0) + sqLen (fiber x' 1) = sqLen x' := split_mass x'
      have hp1m : p1 ≤ σ₁ := le_max_left _ _
      have hq1m : q1 ≤ σ₁ := le_max_right _ _
      nlinarith [sqLen_nn (fiber x' 0),sqLen_nn (fiber x' 1)]
    refine ⟨σ₁,σ₂,le_min hp1.le hq1.le,min_le_max,(max_add_min p1 q1).trans hsum,hbound,fun γ hγ => ?_⟩
    obtain ⟨ξ,η,hη,hηξ,hs,hd,hmin⟩ := heig_w z γ hγ hz
    have hη_le : η ≤ σ₂ := by
      let u : Fin 2 → ℂ := if p1 ≤ q1 then U.col 0 else U.col 1
      have hu : sqLen u = 1 := by
        have hcol (i : Fin 2) : star (U.col i) ⬝ᵥ U.col i = 1 := by
          have := congrArg (fun M : Axis => M i i) hU.1
          simpa [Matrix.mul_apply,dotProduct,conjTranspose_apply,one_apply] using this
        unfold u; split_ifs
        · have hc := hcol 0; rw [sqLen_dot] at hc; exact_mod_cast hc
        · have hc := hcol 1; rw [sqLen_dot] at hc; exact_mod_cast hc
      have hzu : energy (zMat z * (zMat z)ᴴ) u = σ₂ := by
        have hZZ : zMat z * (zMat z)ᴴ = U * !![(p1 : ℂ),0;0,(q1 : ℂ)] * Uᴴ := by
          ext i j
          have h00 : star m ⬝ᵥ m = 1 := hm
          have h11 : star n ⬝ᵥ n = 1 := hn
          have h01 : star m ⬝ᵥ n = 0 := hmn
          have h10 : star n ⬝ᵥ m = 0 := hmn'.reverse
          have hsp : (√p1 : ℂ) * (√p1 : ℂ) = (p1 : ℂ) := by exact_mod_cast Real.mul_self_sqrt hp1.le
          have hsq : (√q1 : ℂ) * (√q1 : ℂ) = (q1 : ℂ) := by exact_mod_cast Real.mul_self_sqrt hq1.le
          have hlhs : (zMat z * (zMat z)ᴴ) i j =
              ∑ k : Fin 3, (U i 0 * ((√p1 : ℂ) * m k) + U i 1 * ((√q1 : ℂ) * n k)) *
                star (U j 0 * ((√p1 : ℂ) * m k) + U j 1 * ((√q1 : ℂ) * n k)) := by
            simp only [hz_form,zMat,Zeta2.move_apply,twoTest,singleRow,of_apply,
              Matrix.mul_apply,conjTranspose_apply,Fin.sum_univ_two,Pi.add_apply,
              add_zero,zero_add,↓reduceIte,Fin.isValue,Fin.reduceEq]
            apply Finset.sum_congr rfl; intro k _; rfl
          rw [hlhs]
          have hexp : ∑ k : Fin 3, (U i 0 * ((√p1 : ℂ) * m k) + U i 1 * ((√q1 : ℂ) * n k)) *
                star (U j 0 * ((√p1 : ℂ) * m k) + U j 1 * ((√q1 : ℂ) * n k))
              = U i 0 * star (U j 0) * (p1 : ℂ) * (star m ⬝ᵥ m) +
                U i 1 * star (U j 1) * (q1 : ℂ) * (star n ⬝ᵥ n) +
                U i 0 * star (U j 1) * (√p1 * √q1 : ℂ) * (star n ⬝ᵥ m) +
                U i 1 * star (U j 0) * (√p1 * √q1 : ℂ) * (star m ⬝ᵥ n) := by
            simp only [dotProduct,Pi.star_apply,star_add,star_mul,Complex.star_def,
              Complex.conj_ofReal]
            simp_rw [mul_add,add_mul,Finset.sum_add_distrib]
            have t1 : ∑ k : Fin 3, U i 0 * ((√p1 : ℂ) * m k) * (conj (m k) * (√p1 : ℂ) * conj (U j 0)) =
                U i 0 * conj (U j 0) * (p1 : ℂ) * ∑ k : Fin 3, conj (m k) * m k := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
              linear_combination U i 0 * conj (U j 0) * conj (m k) * m k * hsp
            have t2 : ∑ k : Fin 3, U i 1 * ((√q1 : ℂ) * n k) * (conj (n k) * (√q1 : ℂ) * conj (U j 1)) =
                U i 1 * conj (U j 1) * (q1 : ℂ) * ∑ k : Fin 3, conj (n k) * n k := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
              linear_combination U i 1 * conj (U j 1) * conj (n k) * n k * hsq
            have t3 : ∑ k : Fin 3, U i 0 * ((√p1 : ℂ) * m k) * (conj (n k) * (√q1 : ℂ) * conj (U j 1)) =
                U i 0 * conj (U j 1) * (√p1 * √q1) * ∑ k : Fin 3, conj (n k) * m k := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
            have t4 : ∑ k : Fin 3, U i 1 * ((√q1 : ℂ) * n k) * (conj (m k) * (√p1 : ℂ) * conj (U j 0)) =
                U i 1 * conj (U j 0) * (√p1 * √q1) * ∑ k : Fin 3, conj (m k) * n k := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
            rw [t1,t2,t3,t4]; ring
          rw [hexp,h00,h11,h01,h10]
          simp [Matrix.mul_apply,conjTranspose_apply,Fin.sum_univ_two]; ring
        rw [hZZ]
        have hdot_adj (v w : Fin 2 → ℂ) : star v ⬝ᵥ (U *ᵥ w) = star (Uᴴ *ᵥ v) ⬝ᵥ w := by
          rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec]
        unfold u; split_ifs with hpq
        · have hc0 : star (U.col 0) ⬝ᵥ U.col 0 = 1 := by
            have := congrArg (fun M : Axis => M 0 0) hU.1
            simpa [Matrix.mul_apply,dotProduct,conjTranspose_apply,one_apply] using this
          have hc1 : star (U.col 1) ⬝ᵥ U.col 0 = 0 := by
            have := congrArg (fun M : Axis => M 1 0) hU.1
            simpa [Matrix.mul_apply,dotProduct,conjTranspose_apply,one_apply] using this
          have he' : Uᴴ *ᵥ U.col 0 = ![1,0] := by
            funext i; fin_cases i; exact hc0; exact hc1
          rw [energy,← mulVec_mulVec,← mulVec_mulVec,hdot_adj,he']
          simp [σ₂,min_eq_left hpq,dotProduct,mulVec,Fin.sum_univ_two]
        · have hc0 : star (U.col 0) ⬝ᵥ U.col 1 = 0 := by
            have := congrArg (fun M : Axis => M 0 1) hU.1
            simpa [Matrix.mul_apply,dotProduct,conjTranspose_apply,one_apply] using this
          have hc1 : star (U.col 1) ⬝ᵥ U.col 1 = 1 := by
            have := congrArg (fun M : Axis => M 1 1) hU.1
            simpa [Matrix.mul_apply,dotProduct,conjTranspose_apply,one_apply] using this
          have he' : Uᴴ *ᵥ U.col 1 = ![0,1] := by
            funext i; fin_cases i; exact hc0; exact hc1
          rw [energy,← mulVec_mulVec,← mulVec_mulVec,hdot_adj,he']
          simp [σ₂,min_eq_right (le_of_not_ge hpq),dotProduct,mulVec,Fin.sum_univ_two]
      exact (hmin u hu).trans ((hzw_le z u).trans_eq hzu)
    exact ⟨ξ,η,hη,hηξ,hs,hη_le,hd⟩

#print axioms RightParams.scalar_bounds
#print axioms planeY_one_neg
#print axioms rev_mark_planeY

/-! ### 4. Weak row, four weak edges, and the right-half matrix theorem -/

def rightMade (b p q t : ℝ) (x : PlaneVec) (x2 : LocalVec) : Op :=
  1 - (1 - b^2) • mark (Zeta2.joinRows x x2) + (2*b) • mark (fullY p q t)

theorem neg_weak_sep {A H u v : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (hu : 0 ≤ u) (hv : 0 < v)
    {x : PlaneVec} {x2 : LocalVec} (hx : sqLen x = v) (hx2 : sqLen x2 = u) :
    let L := A^2 * u * v / H
    let C (i : Fin 2) := (-A) • dy (fiber x i) x2
    let D (i : Fin 2) := (H * sqLen (fiber x i) / v) • (1 : RowOp)
    (0 < H →
      Sep (Zeta2.edge 0 2 (Zeta2.pairBlocks (L • 1) (C 0) (C 0)ᴴ (D 0)) +
           Zeta2.edge 1 2 (Zeta2.pairBlocks (L • 1) (C 1) (C 1)ᴴ (D 1)) +
           Zeta2.tailBlock (A • (u • (1 : RowOp) - mark x2)))) := by
  intro L C D hHpos
  have hL0 : 0 ≤ L := div_nonneg (by positivity) hHpos.le
  have hpair (i : Fin 2) : LocalPPT (L • (1 : RowOp)) (C i) (D i) := by
    have hD0 : 0 ≤ H * sqLen (fiber x i) / v := div_nonneg (mul_nonneg hH (sqLen_nn _)) hv.le
    have hprod : A^2 * sqLen (fiber x i) * u ≤ L * (H * sqLen (fiber x i) / v) := by
      unfold L; field_simp [hHpos.ne',hv.ne']; exact le_rfl
    have hbound (z w : LocalVec) :
        ‖U126.evalC (C i) z w‖^2 ≤ energy (L • (1 : RowOp)) z * energy (D i) w := by
      dsimp only [C,D]
      rw [U126.eval_smul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,neg_sq,
        small_identity,small_identity]
      have hd : ‖U126.evalC (dy (fiber x i) x2) z w‖^2 =
          ‖star (fiber x i) ⬝ᵥ z‖^2 * ‖star x2 ⬝ᵥ w‖^2 := by
        have he : U126.evalC (dy (fiber x i) x2) z w = (star z ⬝ᵥ fiber x i) * (star x2 ⬝ᵥ w) := by
          simp only [U126.evalC,dy,vecMulVec_apply,dotProduct,mulVec,Pi.star_apply,
            Finset.mul_sum,Finset.sum_mul,mul_assoc]
          exact Finset.sum_comm
        rw [he,norm_mul,mul_pow]
        have hs : ‖star z ⬝ᵥ fiber x i‖ = ‖star (fiber x i) ⬝ᵥ z‖ := by
          rw [← norm_star,Matrix.star_dotProduct,star_star]
        rw [hs]
      rw [hd]
      have h1 := dot_sq_le (fiber x i) z
      have h2 := dot_sq_le x2 w
      rw [hx2] at h2
      have h12 := mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (sqLen_nn _) (sqLen_nn _))
      have h12' := mul_le_mul_of_nonneg_left h12 (sq_nonneg A)
      have hp' := mul_le_mul_of_nonneg_right hprod (mul_nonneg (sqLen_nn z) (sqLen_nn w))
      linarith only [h12',hp']
    have hbound' (z w : LocalVec) :
        ‖U126.evalC (C i)ᴴ z w‖^2 ≤ energy (L • (1 : RowOp)) z * energy (D i) w := by
      have he : U126.evalC (C i)ᴴ z w = star (U126.evalC (C i) w z) := by
        rw [U126.evalC,U126.evalC,adjoint_inner,conjTranspose_conjTranspose,Matrix.star_dotProduct]
      rw [he,norm_star,small_identity,small_identity]
      have hh := hbound w z
      rw [small_identity,small_identity] at hh
      linarith only [show ‖U126.evalC (C i) w z‖^2 ≤ L * sqLen w * (H * sqLen (fiber x i) / v * sqLen z) from hh]
    refine ⟨U126.edge_pos (PosSemidef.one.smul hL0) (PosSemidef.one.smul hD0) hbound,?_⟩
    have hs := U126.edge_pos (PosSemidef.one.smul hL0) (PosSemidef.one.smul hD0) hbound'
    rwa [conjTranspose_conjTranspose] at hs
  have hrow : (A • (u • (1 : RowOp) - mark x2)).PosSemidef := by
    have h1 := mark_cap x2
    rw [hx2] at h1
    exact h1.smul hA
  exact sep_of_old (Zeta2.Sep.add (Zeta2.Sep.add (edge_sep (hpair 0) 0 2) (edge_sep (hpair 1) 1 2))
    (Zeta2.sep_tail hrow))

theorem planeY_row_sum {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {U : Axis} (hU : IsFrame U) :
    let YU := Zeta2.move U (planeY p q)
    mark (fiber YU 0) + mark (fiber YU 1) = !![(p : ℂ),0,0;0,(q : ℂ),0;0,0,0] := by
  intro YU
  ext a b
  have h0 (i : Fin 2) (j : Fin 3) : YU (i,j) =
      U i 0 * (if j = 0 then (√p : ℂ) else 0) + U i 1 * (if j = 1 then (√q : ℂ) else 0) := by
    simp [YU,Zeta2.move_apply,planeY,Fin.sum_univ_two]
  have hcol (r s : Fin 2) : U 0 r * starRingEnd ℂ (U 0 s) + U 1 r * starRingEnd ℂ (U 1 s) = if r = s then 1 else 0 := by
    have := congrArg (fun M : Axis => M s r) hU.1
    simp [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,one_apply,mul_comm,Complex.star_def] at this ⊢
    convert this using 1
    by_cases hrs : r = s <;> simp [hrs,eq_comm]
  simp only [Matrix.add_apply,mark,vecMulVec_apply,Pi.star_apply,fiber,Zeta2.slice,h0]
  have hsp : (√p : ℂ)^2 = (p : ℂ) := by rw [sq]; exact_mod_cast Real.mul_self_sqrt hp
  have hsq : (√q : ℂ)^2 = (q : ℂ) := by rw [sq]; exact_mod_cast Real.mul_self_sqrt hq
  fin_cases a <;> fin_cases b <;>
    simp [Complex.star_def,Complex.conj_ofReal,hsp,hsq]
  · calc U 0 0 * (√p : ℂ) * (starRingEnd ℂ (U 0 0) * (√p : ℂ)) +
          U 1 0 * (√p : ℂ) * (starRingEnd ℂ (U 1 0) * (√p : ℂ))
        = (√p : ℂ)^2 * (U 0 0 * starRingEnd ℂ (U 0 0) + U 1 0 * starRingEnd ℂ (U 1 0)) := by ring
      _ = (p : ℂ) * 1 := by rw [hsp,hcol 0 0]; simp
      _ = (p : ℂ) := mul_one _
  · calc U 0 0 * (√p : ℂ) * (starRingEnd ℂ (U 0 1) * (√q : ℂ)) +
          U 1 0 * (√p : ℂ) * (starRingEnd ℂ (U 1 1) * (√q : ℂ))
        = (√p : ℂ) * (√q : ℂ) * (U 0 0 * starRingEnd ℂ (U 0 1) + U 1 0 * starRingEnd ℂ (U 1 1)) := by ring
      _ = 0 := by rw [hcol 0 1]; simp
  · calc U 0 1 * (√q : ℂ) * (starRingEnd ℂ (U 0 0) * (√p : ℂ)) +
          U 1 1 * (√q : ℂ) * (starRingEnd ℂ (U 1 0) * (√p : ℂ))
        = (√q : ℂ) * (√p : ℂ) * (U 0 1 * starRingEnd ℂ (U 0 0) + U 1 1 * starRingEnd ℂ (U 1 0)) := by ring
      _ = 0 := by rw [hcol 1 0]; simp
  · calc U 0 1 * (√q : ℂ) * (starRingEnd ℂ (U 0 1) * (√q : ℂ)) +
          U 1 1 * (√q : ℂ) * (starRingEnd ℂ (U 1 1) * (√q : ℂ))
        = (√q : ℂ)^2 * (U 0 1 * starRingEnd ℂ (U 0 1) + U 1 1 * starRingEnd ℂ (U 1 1)) := by ring
      _ = (q : ℂ) * 1 := by rw [hsq,hcol 1 1]; simp
      _ = (q : ℂ) := mul_one _

theorem planeY_row_masses {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hqp : q ≤ p)
    {U : Axis} (hU : IsFrame U) :
    let YU := Zeta2.move U (planeY p q)
    let μ0 := sqLen (fiber YU 0)
    let μ1 := sqLen (fiber YU 1)
    μ0 + μ1 = p + q ∧ p * q ≤ μ0 * μ1 ∧ q ≤ μ0 ∧ q ≤ μ1 := by
  intro YU μ0 μ1
  have hmass (i : Fin 2) : sqLen (fiber YU i) = p * ‖U i 0‖^2 + q * ‖U i 1‖^2 := by
    rw [sqLen_sum,Fin.sum_univ_three]
    simp [YU,fiber,Zeta2.slice,Zeta2.move_apply,planeY,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hp,Real.sq_sqrt hq]
    ring
  have hs0 : ‖U 0 0‖^2 + ‖U 0 1‖^2 = 1 := by
    have := congrArg (fun M : Axis => (M 0 0).re) hU.2
    simp [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,Complex.ofReal_re] at this
    exact this
  have hs1 : ‖U 1 0‖^2 + ‖U 1 1‖^2 = 1 := by
    have := congrArg (fun M : Axis => (M 1 1).re) hU.2
    simp [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,Complex.ofReal_re] at this
    exact this
  have hc0 : ‖U 0 0‖^2 + ‖U 1 0‖^2 = 1 := by
    have := congrArg (fun M : Axis => (M 0 0).re) hU.1
    simp [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,
      mul_comm (conj _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,Complex.ofReal_re] at this
    exact this
  have h00 : ‖U 1 1‖^2 = ‖U 0 0‖^2 := by linarith
  have h01 : ‖U 1 0‖^2 = ‖U 0 1‖^2 := by linarith
  have hμ0 : μ0 = p * ‖U 0 0‖^2 + q * ‖U 0 1‖^2 := hmass 0
  have hμ1 : μ1 = p * ‖U 0 1‖^2 + q * ‖U 0 0‖^2 := by
    rw [show μ1 = sqLen (fiber YU 1) from rfl,hmass 1,h00,h01]
  have hprod : μ0 * μ1 = p * q + (p - q)^2 * (‖U 0 0‖^2 * ‖U 0 1‖^2) := by
    rw [hμ0,hμ1]
    have h1 : ‖U 0 1‖^2 = 1 - ‖U 0 0‖^2 := by linarith
    rw [h1]; ring
  have hsq_pq : 0 ≤ (p - q)^2 * (‖U 0 0‖^2 * ‖U 0 1‖^2) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine ⟨by rw [hμ0,hμ1]; linear_combination (p + q) * hs0,by linarith [hprod,hsq_pq],
    by rw [hμ0]; nlinarith [sq_nonneg ‖U 0 0‖],
    by rw [hμ1]; nlinarith [sq_nonneg ‖U 0 1‖]⟩

theorem local_ppt_of_rank1 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {u v : LocalVec} (h1 : a * b = c * d) :
    LocalPPT (a • mark u + c • mark v) (√(a * b) • dy u v) (d • mark u + b • mark v) := by
  have hr1 : √a * √b = √(a * b) := (Real.sqrt_mul ha b).symm
  have hr2 : √c * √d = √(a * b) := by rw [← Real.sqrt_mul hc d,← h1]
  let z1 : Fin 2 × Fin 3 → ℂ := fun p => if p.1 = 0 then (√a : ℂ) * u p.2 else (√b : ℂ) * v p.2
  let z2 : Fin 2 × Fin 3 → ℂ := fun p => if p.1 = 0 then (√c : ℂ) * v p.2 else (√d : ℂ) * u p.2
  let sideInv : Fin 3 ⊕ Fin 3 → Fin 2 × Fin 3 := Sum.elim (fun r => (0,r)) (fun r => (1,r))
  have hfrom (A B C D : RowOp) : fromBlocks A B C D = (Zeta2.pairBlocks A B C D).submatrix sideInv sideInv := by
    ext (r|r) (s|s) <;> rfl
  have hblock (A B : RowOp) (w : Fin 2 × Fin 3 → ℂ) :
      energy (Zeta2.pairBlocks A 0 0 B) w = energy A (fiber w 0) + energy B (fiber w 1) := by
    simp [energy,dotProduct,mulVec,Zeta2.pairBlocks,Zeta2.pairSide,
      Fintype.sum_prod_type,Fin.sum_univ_two,fiber,Zeta2.slice]
  have hsa : (√a : ℂ) * (√a : ℂ) = (a : ℂ) := by exact_mod_cast Real.mul_self_sqrt ha
  have hsb : (√b : ℂ) * (√b : ℂ) = (b : ℂ) := by exact_mod_cast Real.mul_self_sqrt hb
  have hsc : (√c : ℂ) * (√c : ℂ) = (c : ℂ) := by exact_mod_cast Real.mul_self_sqrt hc
  have hsd : (√d : ℂ) * (√d : ℂ) = (d : ℂ) := by exact_mod_cast Real.mul_self_sqrt hd
  constructor
  · have he : Zeta2.pairBlocks (a • mark u + c • mark v) (√(a * b) • dy u v)
        (√(a * b) • dy u v)ᴴ (d • mark u + b • mark v) =
        mark z1 + Zeta2.pairBlocks (c • mark v) 0 0 (d • mark u) := by
      apply Zeta2.sect_ext; intro i j; ext r s
      fin_cases i <;> fin_cases j <;>
        simp [z1,Zeta2.sect,Zeta2.pairBlocks,Zeta2.pairSide,mark,dy,vecMulVec_apply,
          Complex.conj_ofReal,← hr1,← hsa,← hsb] <;> ring
    change (fromBlocks _ _ _ _).PosSemidef
    rw [hfrom,he]
    have hd_psd : (Zeta2.pairBlocks (c • mark v) 0 0 (d • mark u)).PosSemidef := by
      have hhe : (Zeta2.pairBlocks (c • mark v) 0 0 (d • mark u)).IsHermitian := by
        rw [IsHermitian]; apply Zeta2.sect_ext; intro i j; ext r s
        fin_cases i <;> fin_cases j <;>
          simp [Zeta2.sect,Zeta2.pairBlocks,Zeta2.pairSide,mark,vecMulVec_apply,conjTranspose_apply,
            Complex.conj_ofReal,mul_comm]
      apply psd_of_energy hhe; intro w
      rw [hblock,energy_scale,energy_scale,mark_energy,mark_energy]; positivity
    exact ((posSemidef_vecMulVec_self_star z1).add hd_psd).submatrix sideInv
  · have he : Zeta2.pairBlocks (a • mark u + c • mark v) (√(a * b) • dy u v)ᴴ
        (√(a * b) • dy u v) (d • mark u + b • mark v) =
        mark z2 + Zeta2.pairBlocks (a • mark u) 0 0 (b • mark v) := by
      apply Zeta2.sect_ext; intro i j; ext r s
      fin_cases i <;> fin_cases j <;>
        simp [z2,Zeta2.sect,Zeta2.pairBlocks,Zeta2.pairSide,mark,dy,vecMulVec_apply,
          Complex.conj_ofReal,← hr2,← hsc,← hsd] <;> ring
    change (fromBlocks _ _ _ _).PosSemidef
    rw [hfrom,he]
    have hd_psd : (Zeta2.pairBlocks (a • mark u) 0 0 (b • mark v)).PosSemidef := by
      have hhe : (Zeta2.pairBlocks (a • mark u) 0 0 (b • mark v)).IsHermitian := by
        rw [IsHermitian]; apply Zeta2.sect_ext; intro i j; ext r s
        fin_cases i <;> fin_cases j <;>
          simp [Zeta2.sect,Zeta2.pairBlocks,Zeta2.pairSide,mark,vecMulVec_apply,conjTranspose_apply,
            Complex.conj_ofReal,mul_comm]
      apply psd_of_energy hhe; intro w
      rw [hblock,energy_scale,energy_scale,mark_energy,mark_energy]; positivity
    exact ((posSemidef_vecMulVec_self_star z2).add hd_psd).submatrix sideInv

theorem sep_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Op) (hf : ∀ i ∈ s, Sep (f i)) :
    Sep (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Sep.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Sep.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem compact_axis_frame : IsCompact { U : Axis | IsFrame U } := by
  have hcl : IsClosed { U : Axis | IsFrame U } :=
    (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine (isCompact_closedBall (0 : Axis) 1).of_isClosed_subset hcl fun U hU => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  have hd := congrArg (fun M : Axis => (M j j).re) hU.1
  simp [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,
    mul_comm (conj _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,Complex.ofReal_re] at hd
  have hsq : ‖U i j‖^2 ≤ 1 := by
    fin_cases i
    · change ‖U 0 j‖^2 ≤ 1; linarith [sq_nonneg ‖U 1 j‖]
    · change ‖U 1 j‖^2 ≤ 1; linarith [sq_nonneg ‖U 0 j‖]
  nlinarith [norm_nonneg (U i j)]

private theorem compact_convexHull_two {S : Set Two} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  have he : convexHull ℝ S = ⋃ m : Fin (Module.finrank ℝ Two + 2),
      (fun p : (Fin m → ℝ) × (Fin m → Two) => ∑ i, p.1 i • p.2 i) ''
        (stdSimplex ℝ (Fin m) ×ˢ { z | ∀ i, z i ∈ S }) := by
    ext M; constructor
    · intro hM
      obtain ⟨ι,fi,z,w,hz,hi,hp,hw,hm⟩ := eq_pos_convex_span_of_mem_convexHull hM
      let _ : Fintype ι := fi
      have hc : Fintype.card ι ≤ Module.finrank ℝ Two + 1 :=
        hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin ι).symm
      refine Set.mem_iUnion.mpr ⟨⟨Fintype.card ι,Nat.lt_succ_of_le hc⟩,(w ∘ e,z ∘ e),?_,?_⟩
      · exact ⟨⟨fun i => (hp (e i)).le,(e.sum_comp w).trans hw⟩,fun i => hz (Set.mem_range_self (e i))⟩
      · exact (e.sum_comp fun j => w j • z j).trans hm
    · intro hM
      obtain ⟨m,⟨w,z⟩,⟨hw,hz⟩,rfl⟩ := Set.mem_iUnion.mp hM
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw.1 i) hw.2
        fun i _ => subset_convexHull ℝ S (hz i)
  rw [he]
  exact isCompact_iUnion fun m =>
    ((isCompact_stdSimplex ℝ (Fin m)).prod
      (isCompact_pi_infinite (s := fun _ : Fin m => S) fun _ => hS)).image (by fun_prop)

private theorem right_t0_sum {b p q t u : ℝ} (ht_eq : t = 0)
    (hv0 : 0 < 1 - u) (h : RightParams b p q t u)
    {x : PlaneVec} {x2 : LocalVec} (hx : sqLen x = 1 - u) :
    let A := 1 - b^2
    let B := 2 * b
    let v := 1 - u
    let δ := 16 * t / 5
    let H := 1 - δ - A * u
    let L := A^2 * u * v / H
    let ℓ := 1 - L
    let Q : Two := ℓ • (1 : Two) - A • mark x + B • mark (planeY p q)
    let negOp : Op :=
      Zeta2.edge 0 2 (Zeta2.pairBlocks (L • 1) ((-A) • dy (fiber x 0) x2) ((-A) • dy (fiber x 0) x2)ᴴ ((H * sqLen (fiber x 0) / v) • 1)) +
      Zeta2.edge 1 2 (Zeta2.pairBlocks (L • 1) ((-A) • dy (fiber x 1) x2) ((-A) • dy (fiber x 1) x2)ᴴ ((H * sqLen (fiber x 1) / v) • 1)) +
      Zeta2.tailBlock (A • (u • (1 : RowOp) - mark x2))
    rightMade b p q t x x2 = includeTwo Q + negOp := by
  intro A B v δ H L ℓ Q negOp
  have h0 : sqLen (fiber x 0) + sqLen (fiber x 1) = v := (split_mass x).trans hx
  have hdiv : H * sqLen (fiber x 0) / v + H * sqLen (fiber x 1) / v = H := by
    rw [← add_div,← mul_add,h0,mul_div_cancel_right₀ _ hv0.ne']
  have hℓL : ℓ + L = 1 := by unfold ℓ; ring
  have hHu : H + A * u = 1 := by unfold H δ; rw [ht_eq]; ring
  have hzero : (fun j : Fin 3 => if j = 2 then (√t : ℂ) else 0) = 0 := by
    funext j; simp [ht_eq]
  have hinc (M : Two) : includeTwo M = Zeta2.edge 0 1 M := rfl
  have hjoin0 : Zeta2.strand (Zeta2.joinRows x x2) 0 = Zeta2.strand x 0 := rfl
  have hjoin1 : Zeta2.strand (Zeta2.joinRows x x2) 1 = Zeta2.strand x 1 := rfl
  have hjoin2 : Zeta2.strand (Zeta2.joinRows x x2) 2 = x2 := rfl
  have hY0 : Zeta2.strand (fullY p q t) 0 = Zeta2.strand (planeY p q) 0 := rfl
  have hY1 : Zeta2.strand (fullY p q t) 1 = Zeta2.strand (planeY p q) 1 := rfl
  have hY2 : Zeta2.strand (fullY p q t) 2 = 0 := by
    change (fun j : Fin 3 => if j = 2 then (√t : ℂ) else 0) = 0; exact hzero
  have hsum_tail : (H * sqLen (fiber x 0) / v : ℝ) + (H * sqLen (fiber x 1) / v) + A * u = 1 := by
    linarith [hdiv,hHu]
  have hℓL_c : (ℓ : ℂ) + (L : ℂ) = 1 := by exact_mod_cast hℓL
  have hA_c : (A : ℂ) = 1 - (b : ℂ)^2 := by simp [A]
  have hB_c : (B : ℂ) = 2 * (b : ℂ) := by simp [B]
  have htail_c : ((H * sqLen (fiber x 0) / v : ℝ) : ℂ) +
      ((H * sqLen (fiber x 1) / v : ℝ) : ℂ) + ((1 - b^2) : ℂ) * (u : ℂ) = 1 := by
    exact_mod_cast (by unfold A at hsum_tail; linarith [hsum_tail])
  simp only [div_eq_mul_inv,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_inv] at htail_c
  apply Zeta2.sect_ext; intro i j
  have hsec_add (M N : RowOp) (r s : Fin 3) : (M + N) r s = M r s + N r s := rfl
  have hsec_sub (M N : RowOp) (r s : Fin 3) : (M - N) r s = M r s - N r s := rfl
  have hsec_smul (c : ℝ) (M : RowOp) (r s : Fin 3) : (c • M) r s = (c : ℂ) * M r s := by
    simp [Complex.real_smul]
  have hsec_zero (r s : Fin 3) : (0 : RowOp) r s = 0 := rfl
  have hstr0 : Zeta2.strand (Zeta2.joinRows x x2) 0 = fiber x 0 := rfl
  have hstr1 : Zeta2.strand (Zeta2.joinRows x x2) 1 = fiber x 1 := rfl
  have hstr2 : Zeta2.strand (Zeta2.joinRows x x2) 2 = x2 := rfl
  have hystr0 : Zeta2.strand (fullY p q t) 0 = fiber (planeY p q) 0 := rfl
  have hystr1 : Zeta2.strand (fullY p q t) 1 = fiber (planeY p q) 1 := rfl
  have hystr2 : Zeta2.strand (fullY p q t) 2 = 0 := hY2
  have hpair_zero : (Zeta2.pairBlocks (L • (1 : RowOp)) ((-A) • dy (fiber x 0) x2) ((-A) • dy (fiber x 0) x2)ᴴ ((H * sqLen (fiber x 0) / v) • 1)) = Zeta2.pairBlocks (L • (1 : RowOp)) ((-A) • dy (fiber x 0) x2) ((-(A) • dy x2 (fiber x 0))) ((H * sqLen (fiber x 0) / v) • 1) := by
    simp [dy_adj,conjTranspose_smul,star_trivial]
  have hpair_zero1 : (Zeta2.pairBlocks (L • (1 : RowOp)) ((-A) • dy (fiber x 1) x2) ((-A) • dy (fiber x 1) x2)ᴴ ((H * sqLen (fiber x 1) / v) • 1)) = Zeta2.pairBlocks (L • (1 : RowOp)) ((-A) • dy (fiber x 1) x2) ((-(A) • dy x2 (fiber x 1))) ((H * sqLen (fiber x 1) / v) • 1) := by
    simp [dy_adj,conjTranspose_smul,star_trivial]
  fin_cases i <;> fin_cases j <;>
    (simp only [rightMade,hinc,negOp,hpair_zero,hpair_zero1,Zeta2.sect_add,section_sub,Zeta2.sect_one,
      Zeta2.sect_scale,Zeta2.sect_edge,Zeta2.sect_pair,Zeta2.sect_tail,section_mark,
      Q,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,Fin.mk.injEq,
      Nat.reduceEqDiff,and_self,and_false,false_and,↓reduceIte,
      hstr0,hstr1,hstr2,hystr0,hystr1,hystr2,
      dy,vecMulVec_apply,Pi.zero_apply,mul_zero,zero_mul,smul_zero,add_zero,zero_add,sub_zero]
     ext r s
     simp only [hsec_add,hsec_sub,hsec_smul,hsec_zero,Matrix.zero_apply,one_apply,
       show Zeta2.strand x 0 = fiber x 0 from rfl,show Zeta2.strand x 1 = fiber x 1 from rfl,
       show Zeta2.strand (planeY p q) 0 = fiber (planeY p q) 0 from rfl,
       show Zeta2.strand (planeY p q) 1 = fiber (planeY p q) 1 from rfl,
       hstr0,hstr1,hstr2,hystr0,hystr1,hystr2,dy,vecMulVec_apply,Pi.zero_apply,
       mul_zero,zero_mul,add_zero,zero_add,sub_zero]
     by_cases hrs : r = s
     · subst hrs
       try simp only [↓reduceIte]
       try simp only [one_apply_eq]
       try simp [Matrix.zero_apply,Matrix.smul_apply,Complex.real_smul,Pi.zero_apply,star_zero,
         mark,vecMulVec_apply,Pi.star_apply,map_mul,Complex.star_def,starRingEnd_self_apply,
         and_false,false_and,hA_c,hB_c]
       try first
         | exact Or.inl (mul_comm _ _)
         | ring1
         | (linear_combination (norm := ring1) -htail_c)
         | (linear_combination (norm := ring1) hℓL_c)
         | (linear_combination (norm := ring1) -hℓL_c)
     · try simp only [hrs,↓reduceIte]
       try simp only [one_apply_ne hrs]
       try simp [Matrix.zero_apply,Matrix.smul_apply,Complex.real_smul,Pi.zero_apply,star_zero,
         mark,vecMulVec_apply,Pi.star_apply,map_mul,Complex.star_def,starRingEnd_self_apply,
         and_false,false_and,one_apply_ne hrs,hA_c,hB_c]
       try first
         | exact Or.inl (mul_comm _ _)
         | ring1)

private theorem right_rev_x_psd {v : ℝ} (hv0 : 0 < v) {x : PlaneVec} (hx : sqLen x = v) :
    (v • (1 : Two) - rev (mark x)).PosSemidef := by
  have hh : (v • (1 : Two) - rev (mark x)).IsHermitian :=
    (isHermitian_one.smul (by rfl)).sub (Zeta2.pt_hermitian (posSemidef_vecMulVec_self_star x).1)
  apply psd_of_energy hh; intro z
  by_cases hz0 : z = 0
  · simp [hz0,energy]
  obtain ⟨w,hw,c,_,rfl⟩ := normalize_ne hz0
  rw [energy_scaled]
  apply mul_nonneg (sq_nonneg _)
  obtain ⟨σ₁,σ₂,hσ2,_,hσs,hxle,_⟩ := rev_mark_le_top (x := x) hw
  have hw1 : energy (1 : Two) w = 1 := by
    rw [energy,one_mulVec,sqLen_dot,show sqLen w = 1 from hw,Complex.ofReal_one,Complex.one_re]
  rw [energy_sub,energy_scale,hw1,mul_one]
  rw [hx] at hxle
  nlinarith [hv0.le]

private theorem right_q_decomp {b p q t u : ℝ} (h : RightParams b p q t u)
    {x : PlaneVec} (hx : sqLen x = 1 - u) (z : PlaneVec) (hz : z ∈ unitSet Plane) :
    let A := 1 - b^2
    let v := 1 - u
    let H := 1 - 16 * t / 5 - A * u
    let L := A^2 * u * v / H
    let ℓ := 1 - L
    let d := ℓ - A * v
    ∃ σ₁ σ₂ ξ η γ : ℝ,
      0 ≤ σ₂ ∧ σ₂ ≤ σ₁ ∧ σ₁ + σ₂ = 1 ∧
      0 ≤ η ∧ η ≤ ξ ∧ ξ + η = 1 - γ ∧ 0 ≤ γ ∧ η ≤ σ₂ ∧
      γ = ‖z (0,2)‖^2 + ‖z (1,2)‖^2 ∧
      ‖(gMat p q z).det‖ = √(p * q * ξ * η) ∧
      energy (rev (ℓ • (1 : Two) - A • mark x)) z ≥ d * σ₁ + ℓ * σ₂ ∧
      d * ξ + ℓ * η + (d - 0) * γ ≤ d * σ₁ + ℓ * σ₂ := by
  intro A v H L ℓ d
  obtain ⟨_,_,_,_,hdle⟩ := h.scalar_bounds
  have hp0 : 0 ≤ p := h.t_nn.trans (h.tq.trans h.qp)
  have hq0 : 0 ≤ q := h.t_nn.trans h.tq
  have hA0 : 0 ≤ A := by unfold A; nlinarith [h.b_lo,h.b_hi]
  obtain ⟨σ₁,σ₂,hσ2,hσ21,hσs,hxle,hint⟩ := rev_mark_le_top (x := x) hz
  obtain ⟨ξ,η,hη,hηξ,hξs,hηle,hdet⟩ := hint (‖z (0,2)‖^2 + ‖z (1,2)‖^2) rfl
  have hg_det : ‖(gMat p q z).det‖ = √(p * q * ξ * η) := by
    have hd1 : (gMat p q z).det = ((√p * √q : ℝ) : ℂ) * (gMat 1 1 z).det := by
      simp [gMat,Matrix.det_fin_two]; push_cast; ring
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [hd1,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      mul_pow,Real.sq_sqrt hp0,Real.sq_sqrt hq0,hdet,
      Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg hp0 hq0) (hη.trans hηξ)) hη)]
    ring
  have hw1 : energy (1 : Two) z = 1 := by
    rw [energy,one_mulVec,sqLen_dot,show sqLen z = 1 from hz,Complex.ofReal_one,Complex.one_re]
  have hrx : A * energy (rev (mark x)) z ≤ A * v * σ₁ := by
    rw [hx] at hxle; linarith only [mul_le_mul_of_nonneg_left hxle hA0]
  have he1 : energy (rev (ℓ • (1 : Two) - A • mark x)) z ≥ d * σ₁ + ℓ * σ₂ := by
    rw [map_sub,map_smul,map_smul,rev_id,energy_sub,energy_scale,energy_scale,hw1,mul_one]
    have : σ₂ = 1 - σ₁ := by linarith
    rw [this]; unfold d; ring_nf; linarith
  have he2 : d * ξ + ℓ * η + d * (‖z (0,2)‖^2 + ‖z (1,2)‖^2) ≤ d * σ₁ + ℓ * σ₂ := by
    have he' : σ₁ = ξ + η + (‖z (0,2)‖^2 + ‖z (1,2)‖^2) - σ₂ := by linarith
    rw [he']
    have := mul_le_mul_of_nonneg_left hηle (sub_nonneg.mpr hdle)
    linarith
  exact ⟨σ₁,σ₂,ξ,η,‖z (0,2)‖^2 + ‖z (1,2)‖^2,hσ2,hσ21,hσs,hη,hηξ,hξs,by positivity,hηle,rfl,hg_det,he1,by simpa using he2⟩

private def rightPosWeak (b p q t : ℝ) (U0 : Axis) : Op :=
  let B := 2 * b
  let δ := 16 * t / 5
  let k := 4 * b^2 * (1 - t) / (16/5 + 2*b)
  let j := 4 * b^2 * p / (16/5)
  let YU0 := Zeta2.move U0 (planeY p q)
  let e1 : LocalVec := Pi.single 1 1
  let E (i : Fin 2) :=
    Zeta2.pairBlocks ((k / sqLen (fiber YU0 i)) • mark (fiber YU0 i) + j • mark e2)
      ((B * √t) • dy (fiber YU0 i) e2) ((B * √t) • dy (fiber YU0 i) e2)ᴴ
      ((δ / p) • mark (fiber YU0 i) + ((δ + B * t) * sqLen (fiber YU0 i) / (1 - t)) • mark e2)
  Zeta2.rowMap (Zeta2.extendPair U0ᴴ) (Zeta2.edge 0 2 (E 0) + Zeta2.edge 1 2 (E 1)) +
    Zeta2.tailBlock ((δ * (1 - q / p)) • mark e1)

private theorem right_pos_weak_sep {b p q t u : ℝ} (h : RightParams b p q t u) (htpos : 0 < t)
    {U0 : Axis} (hU0 : IsFrame U0) : Sep (rightPosWeak b p q t U0) := by
  let B := 2 * b
  let δ := 16 * t / 5
  let k := 4 * b^2 * (1 - t) / (16/5 + 2*b)
  let j := 4 * b^2 * p / (16/5)
  let e1 : LocalVec := Pi.single 1 1
  let YU0 := Zeta2.move U0 (planeY p q)
  have hp0 : 0 ≤ p := h.t_nn.trans (h.tq.trans h.qp)
  have hq0 : 0 ≤ q := h.t_nn.trans h.tq
  have hppos : 0 < p := h.q_pos.trans_le h.qp
  have hB0 : 0 ≤ B := by unfold B; linarith [h.b_lo]
  have hδpos : 0 < δ := by unfold δ; linarith
  have h1mt : 0 < 1 - t := by linarith [h.t_le_sixth]
  have hk0 : 0 ≤ k := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg b)) h1mt.le) (by linarith [h.b_lo])
  have hj0 : 0 ≤ j := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg b)) hppos.le) (by norm_num)
  obtain ⟨_,_,hμ0,hμ1⟩ := planeY_row_masses hp0 hq0 h.qp hU0
  have hE (i : Fin 2) : LocalPPT
      ((k / sqLen (fiber YU0 i)) • mark (fiber YU0 i) + j • mark e2)
      ((B * √t) • dy (fiber YU0 i) e2)
      ((δ / p) • mark (fiber YU0 i) + ((δ + B * t) * sqLen (fiber YU0 i) / (1 - t)) • mark e2) := by
    have hμp : 0 < sqLen (fiber YU0 i) := h.q_pos.trans_le (by fin_cases i; exact hμ0; exact hμ1)
    have hprod_eq : (k / sqLen (fiber YU0 i)) * ((δ + B * t) * sqLen (fiber YU0 i) / (1 - t)) =
        j * (δ / p) := by
      have hden10 : (16 : ℝ) + b * 5 * 2 ≠ 0 := by linarith [h.b_lo]
      unfold k j δ B
      field_simp [hμp.ne',h1mt.ne',hppos.ne',hden10,(show 0 < 16/5 + 2*b by linarith [h.b_lo]).ne']
    have hsqrt_eq : √((k / sqLen (fiber YU0 i)) * ((δ + B * t) * sqLen (fiber YU0 i) / (1 - t))) =
        B * √t := by
      have hlhs : (k / sqLen (fiber YU0 i)) * ((δ + B * t) * sqLen (fiber YU0 i) / (1 - t)) =
          B^2 * t := by
        have hden10 : (16 : ℝ) + b * 5 * 2 ≠ 0 := by linarith [h.b_lo]
        unfold k δ B
        field_simp [hμp.ne',h1mt.ne',hden10,(show 0 < 16/5 + 2*b by linarith [h.b_lo]).ne']
        ring
      rw [hlhs,Real.sqrt_mul (sq_nonneg B),Real.sqrt_sq hB0]
    rw [← hsqrt_eq]
    exact local_ppt_of_rank1 (div_nonneg hk0 hμp.le)
      (div_nonneg (mul_nonneg (add_nonneg hδpos.le (mul_nonneg hB0 htpos.le)) hμp.le) h1mt.le)
      hj0 (div_nonneg hδpos.le hppos.le) hprod_eq
  have htail : ((δ * (1 - q / p)) • mark e1).PosSemidef :=
    (posSemidef_vecMulVec_self_star e1).smul
      (mul_nonneg hδpos.le (sub_nonneg.mpr ((div_le_one hppos).mpr h.qp)))
  exact Sep.add (row_sep _ (sep_of_old (Zeta2.Sep.add (edge_sep (hE 0) 0 2) (edge_sep (hE 1) 1 2))))
    (sep_of_old (Zeta2.sep_tail htail))

private theorem right_pos_weak_sec {b p q t u : ℝ} (h : RightParams b p q t u) (htpos : 0 < t)
    {U0 : Axis} (hU0 : IsFrame U0) :
    let B := 2 * b
    let δ := 16 * t / 5
    let k := 4 * b^2 * (1 - t) / (16/5 + 2*b)
    let j := 4 * b^2 * p / (16/5)
    let YU0 := Zeta2.move U0 (planeY p q)
    let Kpair : Two :=
      Zeta2.pairBlocks
        ((k / sqLen (fiber YU0 0)) • mark (fiber YU0 0) + j • mark e2) 0 0
        ((k / sqLen (fiber YU0 1)) • mark (fiber YU0 1) + j • mark e2)
    rightPosWeak b p q t U0 =
      includeTwo (Zeta2.rowMap U0ᴴ Kpair) +
      (B • (mark (fullY p q t) - includeTwo (mark (planeY p q))) +
       Zeta2.tailBlock (δ • (1 : RowOp))) := by
  intro B δ k j YU0 Kpair
  have hp0 : 0 ≤ p := h.t_nn.trans (h.tq.trans h.qp)
  have hq0 : 0 ≤ q := h.t_nn.trans h.tq
  have hppos : 0 < p := h.q_pos.trans_le h.qp
  have h1mt : 0 < 1 - t := by linarith [h.t_le_sixth]
  obtain ⟨hμsum,_,_,_⟩ := planeY_row_masses hp0 hq0 h.qp hU0
  have hμs : sqLen (fiber YU0 0) + sqLen (fiber YU0 1) = 1 - t := by linarith [hμsum,h.sum1]
  have hrow_back : Zeta2.move U0ᴴ YU0 = planeY p q := Zeta2.move_back hU0.1 (planeY p q)
  have hYsum := planeY_row_sum hp0 hq0 hU0
  have hcross (a : Fin 2) : ∑ c : Fin 2, star (U0 c a) • fiber YU0 c = fiber (planeY p q) a := by
    funext r
    have := congrArg (fun f : PlaneVec => f (a,r)) hrow_back
    simpa [Zeta2.move_apply,conjTranspose_apply,fiber,Zeta2.slice] using this
  let e1 : LocalVec := Pi.single 1 1
  let E (i : Fin 2) :=
    Zeta2.pairBlocks ((k / sqLen (fiber YU0 i)) • mark (fiber YU0 i) + j • mark e2)
      ((B * √t) • dy (fiber YU0 i) e2) ((B * √t) • dy (fiber YU0 i) e2)ᴴ
      ((δ / p) • mark (fiber YU0 i) + ((δ + B * t) * sqLen (fiber YU0 i) / (1 - t)) • mark e2)
  let tailD : RowOp :=
    (δ / p) • (mark (fiber YU0 0) + mark (fiber YU0 1)) +
    ((δ + B * t) * sqLen (fiber YU0 0) / (1 - t) +
      (δ + B * t) * sqLen (fiber YU0 1) / (1 - t)) • mark e2
  have htail_eq : tailD + (δ * (1 - q / p)) • mark e1 = δ • (1 : RowOp) + (B * t) • mark e2 := by
    unfold tailD; rw [hYsum]
    have hcoef : (δ + B * t) * sqLen (fiber YU0 0) / (1 - t) +
        (δ + B * t) * sqLen (fiber YU0 1) / (1 - t) = δ + B * t := by
      rw [← add_div,← mul_add,hμs,mul_div_cancel_right₀ _ h1mt.ne']
    rw [hcoef]
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [e1,e2,mark,vecMulVec_apply,one_apply,Complex.real_smul,
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hppos.ne')] <;>
      try (field_simp [hppos.ne']; ring)
  let diff : Op := Zeta2.edge 0 2 (E 0) + Zeta2.edge 1 2 (E 1) - includeTwo Kpair
  have hdiff_sec (m l : Fin 3) : Zeta2.sect diff m l =
      if m = 0 ∧ l = 2 then (B * √t) • dy (fiber YU0 0) e2
      else if m = 1 ∧ l = 2 then (B * √t) • dy (fiber YU0 1) e2
      else if m = 2 ∧ l = 0 then (B * √t) • dy e2 (fiber YU0 0)
      else if m = 2 ∧ l = 1 then (B * √t) • dy e2 (fiber YU0 1)
      else if m = 2 ∧ l = 2 then tailD
      else 0 := by
    have hinc (M : Two) : includeTwo M = Zeta2.edge 0 1 M := rfl
    fin_cases m <;> fin_cases l <;>
      (simp only [diff,hinc,E,Kpair,tailD,Zeta2.sect_add,section_sub,Zeta2.sect_edge,
          Zeta2.sect_pair,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,Fin.reduceEq,
          Fin.mk.injEq,Nat.reduceEqDiff,and_self,and_false,false_and,↓reduceIte,
          dy_adj,conjTranspose_smul,star_trivial,add_zero,zero_add,sub_zero,sub_self]
       try (ext r s; simp [Complex.real_smul,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
         Matrix.zero_apply]; ring))
  have hm : includeTwo (Zeta2.rowMap U0ᴴ Kpair) =
      Zeta2.rowMap (Zeta2.extendPair U0ᴴ) (includeTwo Kpair) := (map_include U0ᴴ Kpair).symm
  have hmap_sub : rightPosWeak b p q t U0 - includeTwo (Zeta2.rowMap U0ᴴ Kpair) =
      Zeta2.rowMap (Zeta2.extendPair U0ᴴ) diff + Zeta2.tailBlock ((δ * (1 - q / p)) • mark e1) := by
    rw [hm,show rightPosWeak b p q t U0 =
      Zeta2.rowMap (Zeta2.extendPair U0ᴴ) (Zeta2.edge 0 2 (E 0) + Zeta2.edge 1 2 (E 1)) +
        Zeta2.tailBlock ((δ * (1 - q / p)) • mark e1) from rfl,
      show diff = Zeta2.edge 0 2 (E 0) + Zeta2.edge 1 2 (E 1) - includeTwo Kpair from rfl,
      row_sub]
    abel
  suffices hgoal : Zeta2.rowMap (Zeta2.extendPair U0ᴴ) diff +
      Zeta2.tailBlock ((δ * (1 - q / p)) • mark e1) =
      B • (mark (fullY p q t) - includeTwo (mark (planeY p q))) +
      Zeta2.tailBlock (δ • (1 : RowOp)) by
    exact eq_add_of_sub_eq' (hmap_sub.trans hgoal)
  have hY2 : Zeta2.strand (fullY p q t) 2 = (√t : ℂ) • e2 := by
    funext s; fin_cases s <;> simp [fullY,Zeta2.joinRows,Zeta2.strand,e2]
  have hst : (√t : ℂ) * (√t : ℂ) = (t : ℂ) := by exact_mod_cast Real.mul_self_sqrt h.t_nn
  have hExt (i m : Fin 3) : Zeta2.extendPair U0ᴴ i m =
      if hi : i.val < 2 then if hm' : m.val < 2 then star (U0 ⟨m.val,hm'⟩ ⟨i.val,hi⟩) else 0
      else if m = 2 then 1 else 0 := by
    fin_cases i <;> fin_cases m <;>
      simp [Zeta2.extendPair,Zeta2.keepRow,Zeta2.third_ne,conjTranspose_apply]
  have hcross_rs (a : Fin 2) (r s : Fin 3) :
      starRingEnd ℂ (U0 0 a) * (fiber YU0 0 r * starRingEnd ℂ (e2 s)) +
        starRingEnd ℂ (U0 1 a) * (fiber YU0 1 r * starRingEnd ℂ (e2 s)) =
      fiber (planeY p q) a r * starRingEnd ℂ (e2 s) := by
    have hc := congrFun (hcross a) r
    simp only [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.star_def] at hc
    rw [← mul_assoc,← mul_assoc,← add_mul,hc]
  have hcross_sr (a : Fin 2) (r s : Fin 3) :
      (e2 r * starRingEnd ℂ (fiber YU0 0 s)) * U0 0 a +
        (e2 r * starRingEnd ℂ (fiber YU0 1 s)) * U0 1 a =
      e2 r * starRingEnd ℂ (fiber (planeY p q) a s) := by
    have hc := congrArg star (congrFun (hcross a) s)
    simp only [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul,star_add,star_mul,
      star_star,Complex.star_def,starRingEnd_self_apply] at hc
    calc (e2 r * starRingEnd ℂ (fiber YU0 0 s)) * U0 0 a +
          (e2 r * starRingEnd ℂ (fiber YU0 1 s)) * U0 1 a
        = e2 r * (starRingEnd ℂ (fiber YU0 0 s) * U0 0 a +
            starRingEnd ℂ (fiber YU0 1 s) * U0 1 a) := by ring
      _ = e2 r * starRingEnd ℂ (fiber (planeY p q) a s) := by rw [hc]
  apply Zeta2.sect_ext; intro a c; ext r s
  have hrm : (Zeta2.rowMap (Zeta2.extendPair U0ᴴ) diff) (a,r) (c,s) =
      ∑ l : Fin 3, (∑ m : Fin 3, Zeta2.extendPair U0ᴴ a m * (Zeta2.sect diff m l) r s) *
        star (Zeta2.extendPair U0ᴴ c l) := Zeta2.rowMap_entry _ _ a c r s
  change (Zeta2.rowMap (Zeta2.extendPair U0ᴴ) diff) (a,r) (c,s) +
      (Zeta2.sect (Zeta2.tailBlock ((δ * (1 - q / p)) • mark e1)) a c) r s =
    (Zeta2.sect (B • (mark (fullY p q t) - includeTwo (mark (planeY p q))) +
      Zeta2.tailBlock (δ • (1 : RowOp))) a c) r s
  rw [hrm]
  have hinc (M : Two) : includeTwo M = Zeta2.edge 0 1 M := rfl
  simp only [hdiff_sec,hExt,Fin.sum_univ_three,Zeta2.sect_add,section_sub,Zeta2.sect_scale,
    Zeta2.sect_edge,Zeta2.sect_tail,section_mark,hinc]
  fin_cases a <;> fin_cases c
  · simp [Zeta2.strand,fullY,Zeta2.joinRows,dy,vecMulVec_apply,Complex.real_smul]
  · simp [Zeta2.strand,fullY,Zeta2.joinRows,dy,vecMulVec_apply,Complex.real_smul]
  · simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,Fin.val_zero,Fin.val_one,
      Fin.val_two,Nat.lt_add_left_iff_pos,Nat.ofNat_pos,lt_self_iff_false,Nat.one_lt_two,↓reduceDIte,
      Fin.reduceEq,Nat.reduceEqDiff,and_self,and_false,false_and,↓reduceIte,
      zero_mul,mul_zero,add_zero,zero_add,star_one,mul_one,one_mul,Matrix.zero_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
      Complex.ofReal_mul,dy,vecMulVec_apply,hY2,Pi.smul_apply,Pi.star_apply,star_smul,
      Complex.star_def,Complex.conj_ofReal,show Zeta2.strand (fullY p q t) 0 = fiber (planeY p q) 0 from rfl,
      show Zeta2.strand (fullY p q t) 1 = fiber (planeY p q) 1 from rfl,sub_zero]
    linear_combination (B : ℂ) * (√t : ℂ) * hcross_rs 0 r s
  · simp [Zeta2.strand,fullY,Zeta2.joinRows,dy,vecMulVec_apply,Complex.real_smul]
  · simp [Zeta2.strand,fullY,Zeta2.joinRows,dy,vecMulVec_apply,Complex.real_smul]
  · simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,Fin.val_zero,Fin.val_one,
      Fin.val_two,Nat.lt_add_left_iff_pos,Nat.ofNat_pos,lt_self_iff_false,Nat.one_lt_two,↓reduceDIte,
      Fin.reduceEq,Nat.reduceEqDiff,and_self,and_false,false_and,↓reduceIte,
      zero_mul,mul_zero,add_zero,zero_add,star_one,mul_one,one_mul,Matrix.zero_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
      Complex.ofReal_mul,dy,vecMulVec_apply,hY2,Pi.smul_apply,Pi.star_apply,star_smul,
      Complex.star_def,Complex.conj_ofReal,show Zeta2.strand (fullY p q t) 0 = fiber (planeY p q) 0 from rfl,
      show Zeta2.strand (fullY p q t) 1 = fiber (planeY p q) 1 from rfl,sub_zero]
    linear_combination (B : ℂ) * (√t : ℂ) * hcross_rs 1 r s
  · simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,Fin.val_zero,Fin.val_one,
      Fin.val_two,Nat.lt_add_left_iff_pos,Nat.ofNat_pos,lt_self_iff_false,Nat.one_lt_two,↓reduceDIte,
      Fin.reduceEq,Nat.reduceEqDiff,and_self,and_false,false_and,↓reduceIte,
      zero_mul,mul_zero,add_zero,zero_add,star_one,mul_one,one_mul,Matrix.zero_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
      Complex.ofReal_mul,dy,vecMulVec_apply,hY2,Pi.smul_apply,Pi.star_apply,star_star,
      Complex.star_def,starRingEnd_self_apply,map_zero,
      show Zeta2.strand (fullY p q t) 0 = fiber (planeY p q) 0 from rfl,
      show Zeta2.strand (fullY p q t) 1 = fiber (planeY p q) 1 from rfl,sub_zero]
    linear_combination (B : ℂ) * (√t : ℂ) * hcross_sr 0 r s
  · simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,Fin.val_zero,Fin.val_one,
      Fin.val_two,Nat.lt_add_left_iff_pos,Nat.ofNat_pos,lt_self_iff_false,Nat.one_lt_two,↓reduceDIte,
      Fin.reduceEq,Nat.reduceEqDiff,and_self,and_false,false_and,↓reduceIte,
      zero_mul,mul_zero,add_zero,zero_add,star_one,mul_one,one_mul,Matrix.zero_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
      Complex.ofReal_mul,dy,vecMulVec_apply,hY2,Pi.smul_apply,Pi.star_apply,star_star,
      Complex.star_def,starRingEnd_self_apply,map_zero,
      show Zeta2.strand (fullY p q t) 0 = fiber (planeY p q) 0 from rfl,
      show Zeta2.strand (fullY p q t) 1 = fiber (planeY p q) 1 from rfl,sub_zero]
    linear_combination (B : ℂ) * (√t : ℂ) * hcross_sr 1 r s
  · simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,Fin.val_zero,Fin.val_one,
      Fin.val_two,Nat.lt_add_left_iff_pos,Nat.ofNat_pos,lt_self_iff_false,Nat.one_lt_two,↓reduceDIte,
      Fin.reduceEq,Nat.reduceEqDiff,and_self,and_false,false_and,↓reduceIte,
      zero_mul,mul_zero,add_zero,zero_add,star_one,mul_one,one_mul,Matrix.zero_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,
      Complex.ofReal_mul,dy,mark,vecMulVec_apply,hY2,Pi.smul_apply,Pi.star_apply,star_smul,
      Complex.star_def,Complex.conj_ofReal,map_zero,sub_zero]
    have ht_rs := congrArg (fun M : RowOp => M r s) htail_eq
    simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,mark,vecMulVec_apply,
      Pi.star_apply,Complex.star_def,Complex.ofReal_mul] at ht_rs
    linear_combination ht_rs + ((B : ℂ) * e2 r * (starRingEnd ℂ) (e2 s)) * hst.symm

private theorem right_tpos_neg_sec {b p q t u : ℝ} (h : RightParams b p q t u)
    {x : PlaneVec} {x2 : LocalVec} (hx : sqLen x = 1 - u) :
    let A := 1 - b^2
    let B := 2 * b
    let v := 1 - u
    let δ := 16 * t / 5
    let H := 1 - δ - A * u
    let L := A^2 * u * v / H
    let ℓ := 1 - L
    let Q : Two := ℓ • (1 : Two) - A • mark x + B • mark (planeY p q)
    let negOp : Op :=
      Zeta2.edge 0 2 (Zeta2.pairBlocks (L • 1) ((-A) • dy (fiber x 0) x2) ((-A) • dy (fiber x 0) x2)ᴴ ((H * sqLen (fiber x 0) / v) • 1)) +
      Zeta2.edge 1 2 (Zeta2.pairBlocks (L • 1) ((-A) • dy (fiber x 1) x2) ((-A) • dy (fiber x 1) x2)ᴴ ((H * sqLen (fiber x 1) / v) • 1)) +
      Zeta2.tailBlock (A • (u • (1 : RowOp) - mark x2))
    includeTwo Q + (B • (mark (fullY p q t) - includeTwo (mark (planeY p q))) +
      Zeta2.tailBlock (δ • (1 : RowOp))) + negOp =
      rightMade b p q t x x2 := by
  intro A B v δ H L ℓ Q negOp
  have hv0 : 0 < v := by unfold v; linarith [h.u_hi,h.t_nn]
  have h0 : sqLen (fiber x 0) + sqLen (fiber x 1) = v := (split_mass x).trans hx
  have hdiv : H * sqLen (fiber x 0) / v + H * sqLen (fiber x 1) / v = H := by
    rw [← add_div,← mul_add,h0,mul_div_cancel_right₀ _ hv0.ne']
  have htail_sum : H * sqLen (fiber x 0) / v + H * sqLen (fiber x 1) / v + A * u + δ = 1 := by
    unfold H at hdiv ⊢; linarith
  have hpair_zero : Zeta2.pairBlocks (L • (1 : RowOp)) ((-A) • dy (fiber x 0) x2) ((-A) • dy (fiber x 0) x2)ᴴ ((H * sqLen (fiber x 0) / v) • 1) =
      Zeta2.pairBlocks (L • (1 : RowOp)) ((-A) • dy (fiber x 0) x2) ((-A) • dy x2 (fiber x 0)) ((H * sqLen (fiber x 0) / v) • 1) := by
    simp [dy_adj,conjTranspose_smul,star_trivial]
  have hpair_zero1 : Zeta2.pairBlocks (L • (1 : RowOp)) ((-A) • dy (fiber x 1) x2) ((-A) • dy (fiber x 1) x2)ᴴ ((H * sqLen (fiber x 1) / v) • 1) =
      Zeta2.pairBlocks (L • (1 : RowOp)) ((-A) • dy (fiber x 1) x2) ((-A) • dy x2 (fiber x 1)) ((H * sqLen (fiber x 1) / v) • 1) := by
    simp [dy_adj,conjTranspose_smul,star_trivial]
  have hstr0 : Zeta2.strand (Zeta2.joinRows x x2) 0 = fiber x 0 := rfl
  have hstr1 : Zeta2.strand (Zeta2.joinRows x x2) 1 = fiber x 1 := rfl
  have hstr2 : Zeta2.strand (Zeta2.joinRows x x2) 2 = x2 := rfl
  have hystr0 : Zeta2.strand (fullY p q t) 0 = fiber (planeY p q) 0 := rfl
  have hystr1 : Zeta2.strand (fullY p q t) 1 = fiber (planeY p q) 1 := rfl
  have hystr2 : Zeta2.strand (fullY p q t) 2 = (√t : ℂ) • e2 := by
    funext s; fin_cases s <;> simp [fullY,Zeta2.joinRows,Zeta2.strand,e2]
  have hst : (√t : ℂ) * (√t : ℂ) = (t : ℂ) := by exact_mod_cast Real.mul_self_sqrt h.t_nn
  have htail_c : ((H * sqLen (fiber x 0) / v : ℝ) : ℂ) +
      ((H * sqLen (fiber x 1) / v : ℝ) : ℂ) + ((1 - b^2) : ℂ) * (u : ℂ) + (16 * (t : ℂ) / 5) = 1 := by
    exact_mod_cast (by unfold A δ at htail_sum; linarith [htail_sum])
  simp only [div_eq_mul_inv,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_inv] at htail_c
  have hinc (M : Two) : includeTwo M = Zeta2.edge 0 1 M := rfl
  have hℓL_c : (ℓ : ℂ) + (L : ℂ) = 1 := by simp [ℓ]
  have hA_c : (A : ℂ) = 1 - (b : ℂ)^2 := by simp [A]
  have hB_c : (B : ℂ) = 2 * (b : ℂ) := by simp [B]
  have hδ_c : (δ : ℂ) = 16 * (t : ℂ) / 5 := by simp [δ]
  apply Zeta2.sect_ext; intro a c
  fin_cases a <;> fin_cases c
  all_goals
    simp only [rightMade,hinc,negOp,hpair_zero,hpair_zero1,
        Zeta2.sect_add,section_sub,Zeta2.sect_one,Zeta2.sect_scale,
        Zeta2.sect_edge,Zeta2.sect_pair,Zeta2.sect_tail,section_mark,
        Q,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,Fin.reduceEq,Fin.mk.injEq,
        Nat.reduceEqDiff,and_self,and_false,false_and,↓reduceIte,
        hstr0,hstr1,hstr2,hystr0,hystr1,hystr2]
    ext r s
    simp [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,
      Matrix.zero_apply,Pi.zero_apply,one_apply,dy,mark,vecMulVec_apply,
      Complex.conj_ofReal,Complex.star_def,starRingEnd_self_apply,
      show Zeta2.strand x 0 = fiber x 0 from rfl,
      show Zeta2.strand x 1 = fiber x 1 from rfl,
      show Zeta2.strand (planeY p q) 0 = fiber (planeY p q) 0 from rfl,
      show Zeta2.strand (planeY p q) 1 = fiber (planeY p q) 1 from rfl,
      hA_c,hB_c,hδ_c]
    first
      | done
      | (by_cases hrs : r = s
         · subst hrs
           try simp only [↓reduceIte]
           try simp only [one_apply_eq]
           try first
             | ring1
             | (linear_combination (norm := ring1) hℓL_c)
             | (linear_combination (norm := ring1) -hℓL_c)
             | (linear_combination (norm := ring1) htail_c)
             | (linear_combination (norm := ring1) -htail_c)
         · try simp only [hrs,↓reduceIte]
           try simp only [one_apply_ne hrs]
           try ring1)

private theorem right_made_sep_zero {b p q t u : ℝ} (h : RightParams b p q t u) (ht_eq : t = 0)
    {x : PlaneVec} {x2 : LocalVec} (hx : sqLen x = 1 - u) (hx2 : sqLen x2 = u) :
    Sep (rightMade b p q t x x2) := by
  let A := 1 - b^2
  let B := 2 * b
  let v := 1 - u
  let δ := 16 * t / 5
  let H := 1 - δ - A * u
  let L := A^2 * u * v / H
  let ℓ := 1 - L
  let r := A * v
  let d := ℓ - r
  obtain ⟨hH,_,hd_lo,hdl,hdle⟩ := h.scalar_bounds
  have hp0 : 0 ≤ p := h.t_nn.trans (h.tq.trans h.qp)
  have hq0 : 0 ≤ q := h.t_nn.trans h.tq
  have hA0 : 0 ≤ A := by unfold A; nlinarith [h.b_lo,h.b_hi]
  have hB0 : 0 ≤ B := by unfold B; linarith [h.b_lo]
  have hv0 : 0 < v := by unfold v; linarith [h.u_hi,h.t_nn]
  have hd0 : 0 ≤ d := (mul_nonneg (sq_nonneg b) (by linarith [h.t_le_sixth])).trans hd_lo
  have hℓ0 : 0 ≤ ℓ := hd0.trans hdle
  have hB2pq_dl : B^2 * (p * q) ≤ d * ℓ :=
    (by unfold B; linarith only [mul_le_mul_of_nonneg_left h.pq_le_sq (show 0 ≤ 4*b^2 by positivity)] :
      B^2 * (p * q) ≤ b^2 * (1 - t)^2).trans hdl
  have hneg_part := neg_weak_sep hA0 hH.le h.u_nn hv0 hx hx2 hH
  let negOp : Op :=
    Zeta2.edge 0 2 (Zeta2.pairBlocks (L • 1) ((-A) • dy (fiber x 0) x2) ((-A) • dy (fiber x 0) x2)ᴴ ((H * sqLen (fiber x 0) / v) • 1)) +
    Zeta2.edge 1 2 (Zeta2.pairBlocks (L • 1) ((-A) • dy (fiber x 1) x2) ((-A) • dy (fiber x 1) x2)ᴴ ((H * sqLen (fiber x 1) / v) • 1)) +
    Zeta2.tailBlock (A • (u • (1 : RowOp) - mark x2))
  let Q : Two := ℓ • (1 : Two) - A • mark x + B • mark (planeY p q)
  have hQpsd : Q.PosSemidef := by
    have he : Q = d • (1 : Two) + A • (v • (1 : Two) - mark x) + B • mark (planeY p q) := by
      unfold Q d r; module
    rw [he]
    have h1 := mark_cap x; rw [hx] at h1
    exact ((PosSemidef.one.smul hd0).add (h1.smul hA0)).add
      ((posSemidef_vecMulVec_self_star _).smul hB0)
  have hQppt : (rev Q).PosSemidef := by
    have hQh : (rev Q).IsHermitian := Zeta2.pt_hermitian hQpsd.1
    apply psd_of_energy hQh
    intro z
    by_cases hz0 : z = 0
    · simp [hz0,energy]
    obtain ⟨w,hw,c,_,rfl⟩ := normalize_ne hz0
    rw [energy_scaled]
    apply mul_nonneg (sq_nonneg _)
    obtain ⟨σ₁,σ₂,ξ,η,γ,_,_,_,hη,hηξ,_,hγ,_,_,hg_det,he1,he2⟩ := right_q_decomp h hx w hw
    obtain ⟨_,dT,_,_,_,_,hTK⟩ := takagi_turn (gMat p q w)
    have hy_ge : -2 * √(p * q * ξ * η) ≤ energy (rev (mark (planeY p q))) w := by
      rw [rev_mark_planeY hp0 hq0,← hg_det]; linarith
    have hQ_en : energy (rev Q) w =
        energy (rev (ℓ • (1 : Two) - A • mark x)) w +
        B * energy (rev (mark (planeY p q))) w := by
      unfold Q; rw [map_add,map_smul,energy_add,energy_scale]
    rw [hQ_en]
    have hby := mul_le_mul_of_nonneg_left hy_ge hB0
    have ham : 2 * B * √(p * q * ξ * η) ≤ d * ξ + ℓ * η := by
      apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hd0 (hη.trans hηξ)) (mul_nonneg hℓ0 hη))
      rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg hp0 hq0) (hη.trans hηξ)) hη)]
      have h1 := mul_le_mul_of_nonneg_right hB2pq_dl (mul_nonneg (hη.trans hηξ) hη)
      have h2 : 0 ≤ (d * ξ - ℓ * η)^2 := sq_nonneg _
      calc 2^2 * B^2 * (p * q * ξ * η) = 4 * (B^2 * (p * q) * (ξ * η)) := by ring
        _ ≤ 4 * (d * ℓ * (ξ * η)) := by linarith [h1]
        _ = (d * ξ + ℓ * η)^2 - (d * ξ - ℓ * η)^2 := by ring
        _ ≤ (d * ξ + ℓ * η)^2 := by linarith [h2]
    linarith [mul_nonneg hd0 hγ]
  have hstrong : Sep (includeTwo Q) := sep_of_old (Zeta2.sep_edge 0 1 (Zeta2.ppt_of_two_three _ ⟨hQpsd,hQppt⟩))
  rw [right_t0_sum ht_eq hv0 h hx]; exact Sep.add hstrong hneg_part

private theorem right_tpos_cover {b p q t u k j : ℝ}
    (h : RightParams b p q t u) {x : PlaneVec} (hx : sqLen x = 1 - u)
    (hk0 : 0 ≤ k)
    (hjd : j ≤ (1 - (1 - b^2)^2 * u * (1 - u) / (1 - 16 * t / 5 - (1 - b^2) * u)) - (1 - b^2) * (1 - u))
    (hk_pay : k / (p * q) ≤ 4 * (2 * b)) :
    let A := 1 - b^2
    let B := 2 * b
    let v := 1 - u
    let H := 1 - 16 * t / 5 - A * u
    let L := A^2 * u * v / H
    let ℓ := 1 - L
    let Q : Two := ℓ • (1 : Two) - A • mark x + B • mark (planeY p q)
    let e2 : LocalVec := Pi.single 2 1
    let YU (U : Axis) : PlaneVec := Zeta2.move U (planeY p q)
    let Kpair (U : Axis) : Two :=
      Zeta2.pairBlocks
        ((k / sqLen (fiber (YU U) 0)) • mark (fiber (YU U) 0) + j • mark e2) 0 0
        ((k / sqLen (fiber (YU U) 1)) • mark (fiber (YU U) 1) + j • mark e2)
    let KU (U : Axis) : Two := Zeta2.rowMap Uᴴ (Kpair U)
    let MU (U : Axis) : Two := rev (Q - KU U)
    ∀ z ∈ unitSet Plane, ∃ U : Axis, IsFrame U ∧ 0 ≤ energy (MU U) z := by
  intro A B v H L ℓ Q e2 YU Kpair KU MU z hz
  let d := ℓ - A * v
  obtain ⟨_,_,hd_lo,hdl,_⟩ := h.scalar_bounds
  have hp0 : 0 ≤ p := h.t_nn.trans (h.tq.trans h.qp)
  have hq0 : 0 ≤ q := h.t_nn.trans h.tq
  have hppos : 0 < p := h.q_pos.trans_le h.qp
  have hB0 : 0 ≤ B := by unfold B; linarith [h.b_lo]
  have hd0 : 0 ≤ d := (mul_nonneg (sq_nonneg b) (by linarith [h.t_le_sixth])).trans hd_lo
  have hℓ0 : 0 ≤ ℓ := hd0.trans (by unfold d; linarith [show 0 ≤ A by unfold A; nlinarith [h.b_lo,h.b_hi], show 0 ≤ v by unfold v; linarith [h.u_hi,h.t_nn]])
  have hB2pq_dl : B^2 * (p * q) ≤ d * ℓ :=
    (by unfold B; linarith only [mul_le_mul_of_nonneg_left h.pq_le_sq (show 0 ≤ 4*b^2 by positivity)] :
      B^2 * (p * q) ≤ b^2 * (1 - t)^2).trans hdl
  have hamgm {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) :
      2 * B * √(p * q * ξ * η) ≤ d * ξ + ℓ * η := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    have := mul_le_mul_of_nonneg_right hB2pq_dl (mul_nonneg hξ hη)
    nlinarith [sq_nonneg (d * ξ - ℓ * η)]
  have hQ_decomp := right_q_decomp h hx
  let G := gMat p q z
  obtain ⟨V,dT,hV,hdT0,hd00,hd11,hTK⟩ := takagi_turn G
  let U : Axis := Vᵀ
  have hU : IsFrame U := transpose_iso hV
  refine ⟨U,hU,?_⟩
  obtain ⟨σ₁,σ₂,ξ,η,γ,_,_,_,hη,hηξ,_,hγ,_,hγ_eq,hg_det,he1,he2⟩ := hQ_decomp z hz
  have he1' : energy (rev (ℓ • (1 : Two) - A • mark x)) z ≥ d * σ₁ + ℓ * σ₂ := he1
  have he2' : d * ξ + ℓ * η + d * γ ≤ d * σ₁ + ℓ * σ₂ := by simpa only [sub_zero] using he2
  obtain ⟨hμsum,hμprod,hμ0,hμ1⟩ := planeY_row_masses hp0 hq0 h.qp hU
  let μ0 := sqLen (fiber (YU U) 0)
  let μ1 := sqLen (fiber (YU U) 1)
  have hμ0p : 0 < μ0 := h.q_pos.trans_le hμ0
  have hμ1p : 0 < μ1 := h.q_pos.trans_le hμ1
  let z' : PlaneVec := Zeta2.move (mirror U) z
  have hrevK_en : energy (rev (KU U)) z =
      (k / μ0) * ‖star (fiber (YU U) 0) ⬝ᵥ fiber z' 0‖^2 +
      (k / μ1) * ‖star (fiber (YU U) 1) ⬝ᵥ fiber z' 1‖^2 +
      j * γ := by
    have hrevK : rev (KU U) = Zeta2.rowMap Uᵀ (Kpair U) := by
      rw [show KU U = Zeta2.rowMap Uᴴ (Kpair U) from rfl,transport_rev,rev_pairBlocks]
      have hm_eq : mirror Uᴴ = Uᵀ := by
        ext a c; simp [mirror,transpose_apply]
      rw [hm_eq]
    have hzz : z = Zeta2.move Uᵀ z' := by
      have hUinv : Uᵀ * mirror U = 1 := by
        change (Vᵀ)ᵀ * ((Vᵀ)ᴴ)ᵀ = 1
        rw [transpose_transpose,show (Vᵀ)ᴴ = (Vᴴ)ᵀ by ext a c; rfl,transpose_transpose,hV.2]
      rw [show z' = Zeta2.move (mirror U) z from rfl,Zeta2.move_comp,hUinv]
      funext ⟨i,j⟩; simp only [Zeta2.move_apply]; fin_cases i <;> simp [one_apply]
    have hgm : ‖z' (0,2)‖^2 + ‖z' (1,2)‖^2 = γ := by
      have hvec : (fun i : Fin 2 => z' (i,2)) = (mirror U) *ᵥ (fun i => z (i,2)) := by
        funext i; simp [z',Zeta2.move_apply,mulVec,dotProduct]
      have he : star (fun i : Fin 2 => z' (i,2)) ⬝ᵥ (fun i : Fin 2 => z' (i,2)) =
          star (fun i : Fin 2 => z (i,2)) ⬝ᵥ (fun i : Fin 2 => z (i,2)) := by
        have := (mirror_iso hU).1
        calc star (fun i : Fin 2 => z' (i,2)) ⬝ᵥ (fun i : Fin 2 => z' (i,2))
            = star ((mirror U) *ᵥ fun i => z (i,2)) ⬝ᵥ ((mirror U) *ᵥ fun i => z (i,2)) := by rw [hvec]
          _ = star (fun i : Fin 2 => z (i,2)) ⬝ᵥ (((mirror U)ᴴ * mirror U) *ᵥ fun i => z (i,2)) := by
                rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec]
          _ = _ := by rw [this,one_mulVec]
      rw [sqLen_dot,sqLen_dot] at he
      have hr : sqLen (fun i : Fin 2 => z' (i,2)) = sqLen (fun i : Fin 2 => z (i,2)) := by
        exact_mod_cast he
      rw [sqLen_sum,sqLen_sum,Fin.sum_univ_two,Fin.sum_univ_two] at hr
      exact hr.trans hγ_eq.symm
    rw [hrevK,hzz,eval_move (transpose_iso hU)]
    have hkp : energy (Kpair U) z' =
        (k / μ0) * ‖star (fiber (YU U) 0) ⬝ᵥ fiber z' 0‖^2 +
        (k / μ1) * ‖star (fiber (YU U) 1) ⬝ᵥ fiber z' 1‖^2 +
        j * (‖z' (0,2)‖^2 + ‖z' (1,2)‖^2) := by
      have he2_dot (w : LocalVec) : ‖star e2 ⬝ᵥ w‖^2 = ‖w 2‖^2 := by
        simp [e2,dotProduct,Fin.sum_univ_three]
      rw [← mark_energy,← mark_energy,
        show ‖z' (0,2)‖^2 = ‖star e2 ⬝ᵥ fiber z' 0‖^2 from (he2_dot (fiber z' 0)).symm,
        show ‖z' (1,2)‖^2 = ‖star e2 ⬝ᵥ fiber z' 1‖^2 from (he2_dot (fiber z' 1)).symm,
        ← mark_energy,← mark_energy]
      rw [show Kpair U = Zeta2.pairBlocks
        ((k / μ0) • mark (fiber (YU U) 0) + j • mark e2) 0 0
        ((k / μ1) • mark (fiber (YU U) 1) + j • mark e2) from rfl,
        show energy (Zeta2.pairBlocks
          ((k / μ0) • mark (fiber (YU U) 0) + j • mark e2) 0 0
          ((k / μ1) • mark (fiber (YU U) 1) + j • mark e2)) z' =
          energy ((k / μ0) • mark (fiber (YU U) 0) + j • mark e2) (fiber z' 0) +
          energy ((k / μ1) • mark (fiber (YU U) 1) + j • mark e2) (fiber z' 1) by
          simp [energy,dotProduct,mulVec,Zeta2.pairBlocks,Zeta2.pairSide,
            Fintype.sum_prod_type,Fin.sum_univ_two,fiber,Zeta2.slice]]
      simp only [energy_add,energy_scale]
      ring
    rw [hkp,hgm]
  have hdot_eq (i : Fin 2) :
      ‖star (fiber (YU U) i) ⬝ᵥ fiber z' i‖^2 = ‖(Vᵀ * G * V) i i‖^2 := by
    have hs : star (fiber z' i) ⬝ᵥ fiber (YU U) i = (Vᵀ * G * V) i i := by
      have hz_c (s : Fin 3) : star (z' (i,s)) = ∑ r : Fin 2, V r i * star (z (r,s)) := by
        simp only [z',Zeta2.move_apply,mirror,U,transpose_apply,conjTranspose_apply,
          star_sum,star_mul,star_star]
        apply Finset.sum_congr rfl; intro r _; ring
      simp only [dotProduct,Fin.sum_univ_three,fiber,Zeta2.slice,Pi.star_apply,hz_c,
        YU,Zeta2.move_apply,planeY,G,gMat,of_apply,Matrix.mul_apply,Fin.sum_univ_two,
        transpose_apply,U]
      simp; ring
    rw [← norm_star (star (fiber (YU U) i) ⬝ᵥ fiber z' i),Matrix.star_dotProduct,star_star,hs]
  have hsum_k : (k / μ0) * dT + (k / μ1) * dT ≤ 4 * B * dT := by
    have hcoef : k / μ0 + k / μ1 ≤ 4 * B := by
      have he : k / μ0 + k / μ1 = k * (μ0 + μ1) / (μ0 * μ1) := by
        field_simp [hμ0p.ne',hμ1p.ne']; ring
      rw [he,hμsum]
      have h1 : k * (1 - t) / (μ0 * μ1) ≤ k / (p * q) := by
        calc k * (1 - t) / (μ0 * μ1)
            ≤ k * 1 / (μ0 * μ1) := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith [h.t_nn]) hk0) (mul_pos hμ0p hμ1p).le
          _ = k / (μ0 * μ1) := by rw [mul_one]
          _ ≤ k / (p * q) := div_le_div_of_nonneg_left hk0 (mul_pos hppos h.q_pos) hμprod
      have hsum_eq : p + q = 1 - t := by linarith [h.sum1]
      rw [hsum_eq]; exact h1.trans hk_pay
    calc (k / μ0) * dT + (k / μ1) * dT = (k / μ0 + k / μ1) * dT := by ring
      _ ≤ 4 * B * dT := mul_le_mul_of_nonneg_right hcoef hdT0
  have hMU_en : energy (MU U) z =
      energy (rev (ℓ • (1 : Two) - A • mark x)) z +
      B * yTrace G - energy (rev (KU U)) z := by
    unfold MU Q
    rw [show ℓ • (1 : Two) - A • mark x + B • mark (planeY p q) - KU U =
      (ℓ • (1 : Two) - A • mark x) + B • mark (planeY p q) - KU U by rfl,
      map_sub,map_add,map_smul,energy_sub,energy_add,energy_scale,rev_mark_planeY hp0 hq0]
  rw [hMU_en,hrevK_en,hdot_eq 0,hdot_eq 1,hd00,hd11]
  have hBtk : B * yTrace G - ((k / μ0) * dT + (k / μ1) * dT) ≥ -2 * B * √(p * q * ξ * η) := by
    rw [← hg_det]
    have h1 := mul_le_mul_of_nonneg_left hTK hB0
    linarith [h1,hsum_k]
  have ham := hamgm (hη.trans hηξ) hη
  have hjγ : j * γ ≤ d * γ := mul_le_mul_of_nonneg_right hjd hγ
  linarith

theorem right_made_sep {b p q t u : ℝ} (h : RightParams b p q t u)
    {x : PlaneVec} {x2 : LocalVec} (hx : sqLen x = 1 - u) (hx2 : sqLen x2 = u) :
    Sep (rightMade b p q t x x2) := by
  rcases h.t_nn.eq_or_lt with ht0|htpos
  · exact right_made_sep_zero h ht0.symm hx hx2
  let A := 1 - b^2
  let B := 2 * b
  let v := 1 - u
  let δ := 16 * t / 5
  let H := 1 - δ - A * u
  let L := A^2 * u * v / H
  let ℓ := 1 - L
  let r := A * v
  let d := ℓ - r
  obtain ⟨hH,hL0,hd_lo,hdl,hdle⟩ := h.scalar_bounds
  have hp0 : 0 ≤ p := h.t_nn.trans (h.tq.trans h.qp)
  have hq0 : 0 ≤ q := h.t_nn.trans h.tq
  have hA0 : 0 ≤ A := by unfold A; nlinarith [h.b_lo,h.b_hi]
  have hB0 : 0 ≤ B := by unfold B; linarith [h.b_lo]
  have hv0 : 0 < v := by unfold v; linarith [h.u_hi,h.t_nn]
  have hd0 : 0 ≤ d := (mul_nonneg (sq_nonneg b) (by linarith [h.t_le_sixth])).trans hd_lo
  have hℓ0 : 0 ≤ ℓ := hd0.trans hdle
  have hB2pq : B^2 * (p * q) ≤ b^2 * (1 - t)^2 := by
    unfold B; linarith only [mul_le_mul_of_nonneg_left h.pq_le_sq (show 0 ≤ 4*b^2 by positivity)]
  have hB2pq_dl : B^2 * (p * q) ≤ d * ℓ := hB2pq.trans hdl
  have hneg_part := neg_weak_sep hA0 hH.le h.u_nn hv0 hx hx2 hH
  let negOp : Op :=
    Zeta2.edge 0 2 (Zeta2.pairBlocks (L • 1) ((-A) • dy (fiber x 0) x2) ((-A) • dy (fiber x 0) x2)ᴴ ((H * sqLen (fiber x 0) / v) • 1)) +
    Zeta2.edge 1 2 (Zeta2.pairBlocks (L • 1) ((-A) • dy (fiber x 1) x2) ((-A) • dy (fiber x 1) x2)ᴴ ((H * sqLen (fiber x 1) / v) • 1)) +
    Zeta2.tailBlock (A • (u • (1 : RowOp) - mark x2))
  let Q : Two := ℓ • (1 : Two) - A • mark x + B • mark (planeY p q)
  have hrev_x_psd : (v • (1 : Two) - rev (mark x)).PosSemidef := right_rev_x_psd hv0 hx
  have hamgm {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) :
      2 * B * √(p * q * ξ * η) ≤ d * ξ + ℓ * η := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    have := mul_le_mul_of_nonneg_right hB2pq_dl (mul_nonneg hξ hη)
    nlinarith [sq_nonneg (d * ξ - ℓ * η)]
  have hQ_decomp := right_q_decomp h hx
  have hδpos : 0 < δ := by unfold δ; linarith
  have h1mt : 0 < 1 - t := by linarith [h.t_le_sixth]
  have hppos : 0 < p := h.q_pos.trans_le h.qp
  let k := 4 * b^2 * (1 - t) / (16/5 + 2*b)
  let j := 4 * b^2 * p / (16/5)
  have hk0 : 0 ≤ k := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg b)) h1mt.le) (by linarith [h.b_lo])
  have hj0 : 0 ≤ j := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg b)) hppos.le) (by norm_num)
  have hkd : k ≤ d := by
    have h1 : k ≤ b^2 * (1 - t) := (div_le_iff₀ (by linarith [h.b_lo])).mpr
      (by calc 4 * b^2 * (1 - t) = b^2 * (1 - t) * 4 := by ring
            _ ≤ b^2 * (1 - t) * (16/5 + 2*b) :=
              mul_le_mul_of_nonneg_left (by linarith [h.b_lo]) (mul_nonneg (sq_nonneg b) h1mt.le))
    exact h1.trans hd_lo
  have hjd : j ≤ d := by
    have h1 : j ≤ b^2 * (1 - t) := by
      unfold j; linarith [mul_le_mul_of_nonneg_left h.p_le_four_fifths (show 0 ≤ 4*b^2/(16/5) by positivity)]
    exact h1.trans hd_lo
  have hkB : k / B ≤ 5/13 := by
    unfold k B
    have hBpos : 0 < 2*b := by linarith [h.b_lo]
    have hden : 0 < 16/5 + 2*b := by linarith [h.b_lo]
    rw [div_le_iff₀ hBpos,
      show 4 * b^2 * (1 - t) / (16/5 + 2*b) = (2*b) * (2*b*(1-t)/(16/5+2*b)) by ring,
      mul_comm (5/13) (2*b)]
    apply mul_le_mul_of_nonneg_left _ hBpos.le
    rw [div_le_iff₀ hden]
    have h1 : 2*b*(1-t) ≤ 2*b := mul_le_of_le_one_right hBpos.le (by linarith [htpos])
    linarith [h.b_hi]
  have hk_pay : k / (p * q) ≤ 4 * B := by
    have hBpos : 0 < B := by unfold B; linarith [h.b_lo]
    have h1 : k ≤ (5/13) * B := (div_le_iff₀ hBpos).mp hkB
    rw [div_le_iff₀ (mul_pos hppos h.q_pos)]
    have h2 := mul_le_mul_of_nonneg_left h.pq_gt.le (show 0 ≤ 4 * B by linarith)
    linarith
  have h_e2_len : sqLen e2 = 1 := by simp [e2,sqLen_sum,Fin.sum_univ_three]
  let e1 : LocalVec := Pi.single 1 1
  let YU (U : Axis) : PlaneVec := Zeta2.move U (planeY p q)
  let Kpair (U : Axis) : Two :=
    Zeta2.pairBlocks
      ((k / sqLen (fiber (YU U) 0)) • mark (fiber (YU U) 0) + j • mark e2) 0 0
      ((k / sqLen (fiber (YU U) 1)) • mark (fiber (YU U) 1) + j • mark e2)
  let KU (U : Axis) : Two := Zeta2.rowMap Uᴴ (Kpair U)
  let MU (U : Axis) : Two := rev (Q - KU U)
  have hKpair_le_d (U : Axis) (hU : IsFrame U) : (d • (1 : Two) - Kpair U).PosSemidef := by
    obtain ⟨_,_,hμ0,hμ1⟩ := planeY_row_masses hp0 hq0 h.qp hU
    have hμpos (i : Fin 2) : 0 < sqLen (fiber (YU U) i) :=
      h.q_pos.trans_le (by fin_cases i; exact hμ0; exact hμ1)
    have hrow_le (i : Fin 2) :
        (d • (1 : RowOp) - ((k / sqLen (fiber (YU U) i)) • mark (fiber (YU U) i) + j • mark e2)).PosSemidef := by
      have hY2 : (fiber (YU U) i) 2 = 0 := by
        simp [YU,fiber,Zeta2.slice,Zeta2.move_apply,planeY,Fin.sum_univ_two]
      have horth : star (fiber (YU U) i) ⬝ᵥ e2 = 0 := by
        simp [e2,dotProduct,Fin.sum_univ_three,hY2]
      have hcap := U171.weighted_two (t := d) horth (div_nonneg hk0 (hμpos i).le) hj0
        (by rw [div_mul_cancel₀ _ (hμpos i).ne']; exact hkd)
        (by rw [h_e2_len,mul_one]; exact hjd)
      have hh : (d • (1 : RowOp) - ((k / sqLen (fiber (YU U) i)) • mark (fiber (YU U) i) + j • mark e2)).IsHermitian :=
        (isHermitian_one.smul (by rfl)).sub
          (((posSemidef_vecMulVec_self_star _).1.smul (by rfl)).add
            ((posSemidef_vecMulVec_self_star _).1.smul (by rfl)))
      apply psd_of_energy hh; intro z
      rw [energy_sub,energy_add,energy_scale,energy_scale,energy_scale,mark_energy,mark_energy,
        energy,one_mulVec,sqLen_dot,Complex.ofReal_re]
      linarith [hcap z]
    have hsplitK : d • (1 : Two) - Kpair U = Zeta2.pairBlocks
        (d • (1 : RowOp) - ((k / sqLen (fiber (YU U) 0)) • mark (fiber (YU U) 0) + j • mark e2)) 0 0
        (d • (1 : RowOp) - ((k / sqLen (fiber (YU U) 1)) • mark (fiber (YU U) 1) + j • mark e2)) := by
      apply Zeta2.sect_ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [Kpair,section_sub,Zeta2.sect_scale,Zeta2.sect_one,Zeta2.sect_pair]
    have hhe : (d • (1 : Two) - Kpair U).IsHermitian := by
      rw [hsplitK,IsHermitian]; apply Zeta2.sect_ext; intro i j; ext r s
      change (Zeta2.pairBlocks _ 0 0 _)ᴴ (i,r) (j,s) = Zeta2.pairBlocks _ 0 0 _ (i,r) (j,s)
      fin_cases i <;> fin_cases j <;>
        simp only [conjTranspose_apply,Zeta2.pairBlocks,Zeta2.pairSide,submatrix_apply,
          fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
          Fin.zero_eta,Fin.mk_one,Fin.isValue,Fin.one_eq_zero_iff,OfNat.ofNat_ne_zero,
          Fin.mk.injEq,Nat.reduceEqDiff,↓reduceIte,Matrix.zero_apply,star_zero]
      · exact congrFun (congrFun (hrow_le 0).1.eq r) s
      · exact congrFun (congrFun (hrow_le 1).1.eq r) s
    have hblock_en (M0 M1 : RowOp) (w : PlaneVec) :
        energy (Zeta2.pairBlocks M0 0 0 M1) w = energy M0 (fiber w 0) + energy M1 (fiber w 1) := by
      simp [energy,dotProduct,mulVec,Zeta2.pairBlocks,Zeta2.pairSide,
        Fintype.sum_prod_type,Fin.sum_univ_two,fiber,Zeta2.slice]
    apply psd_of_energy hhe; intro w
    rw [hsplitK,hblock_en]
    exact add_nonneg (energy_nonneg (hrow_le 0) _) (energy_nonneg (hrow_le 1) _)
  have hrow_psd (V : Axis) {M : Two} (hM : M.PosSemidef) : (Zeta2.rowMap V M).PosSemidef :=
    hM.mul_mul_conjTranspose_same (V ⊗ₖ (1 : RowOp))
  have hKU_le_d (U : Axis) (hU : IsFrame U) : (d • (1 : Two) - KU U).PosSemidef := by
    have he : d • (1 : Two) - KU U = Zeta2.rowMap Uᴴ (d • (1 : Two) - Kpair U) := by
      rw [row_sub,Zeta2.rowMap_scale,Zeta2.rowMap_unit (inverse_iso hU).2]
    rw [he]; exact hrow_psd Uᴴ (hKpair_le_d U hU)
  have hQKU_psd (U : Axis) (hU : IsFrame U) : (Q - KU U).PosSemidef := by
    have he : Q - KU U = (d • (1 : Two) - KU U) + A • (v • (1 : Two) - mark x) + B • mark (planeY p q) := by
      unfold Q d r; module
    rw [he]
    have h1 := mark_cap x; rw [hx] at h1
    exact ((hKU_le_d U hU).add (h1.smul hA0)).add ((posSemidef_vecMulVec_self_star _).smul hB0)
  have hrev_base_psd (U : Axis) (hU : IsFrame U) : (rev (ℓ • (1 : Two) - A • mark x - KU U)).PosSemidef := by
    have hrevK : rev (KU U) = Zeta2.rowMap (mirror Uᴴ) (Kpair U) := by
      rw [show KU U = Zeta2.rowMap Uᴴ (Kpair U) from rfl,transport_rev,rev_pairBlocks]
    have hrevK_le : (d • (1 : Two) - rev (KU U)).PosSemidef := by
      rw [hrevK,show d • (1 : Two) - Zeta2.rowMap (mirror Uᴴ) (Kpair U) =
          Zeta2.rowMap (mirror Uᴴ) (d • (1 : Two) - Kpair U) by
        rw [row_sub,Zeta2.rowMap_scale,Zeta2.rowMap_unit (mirror_iso (inverse_iso hU)).2]]
      exact hrow_psd (mirror Uᴴ) (hKpair_le_d U hU)
    have he : rev (ℓ • (1 : Two) - A • mark x - KU U) =
        (d • (1 : Two) - rev (KU U)) + A • (v • (1 : Two) - rev (mark x)) := by
      rw [map_sub,map_sub,map_smul,map_smul,rev_id]; unfold d r; module
    rw [he]; exact hrevK_le.add (hrev_x_psd.smul hA0)
  -- Every M_U satisfies OneNeg with the SAME φ!
  let φ : PlaneVec := fun i => if i = (0,1) then 1 else if i = (1,0) then -1 else 0
  have hMU_phi (U : Axis) (hU : IsFrame U) (w : PlaneVec) (hw : star φ ⬝ᵥ w = 0) :
      0 ≤ energy (MU U) w := by
    have h01 : w (0,1) = w (1,0) := by
      simp [φ,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three] at hw
      exact eq_of_sub_eq_zero (by linear_combination hw)
    have he : MU U = rev (ℓ • (1 : Two) - A • mark x - KU U) + B • rev (mark (planeY p q)) := by
      unfold MU Q; rw [show ℓ • (1 : Two) - A • mark x + B • mark (planeY p q) - KU U =
        (ℓ • (1 : Two) - A • mark x - KU U) + B • mark (planeY p q) by abel,map_add,map_smul]
    rw [he,energy_add,energy_scale,rev_mark_planeY hp0 hq0,yTrace_expand]
    have hre : (gMat p q w 0 1 * star (gMat p q w 1 0)).re = √p * √q * ‖w (1,0)‖^2 := by
      simp only [gMat,of_apply,Fin.isValue,Fin.castSucc_zero,Fin.castSucc_one,Fin.reduceEq,↓reduceIte,
        h01,star_mul,Complex.star_def,Complex.conj_ofReal,starRingEnd_self_apply]
      have he' : conj (w (1,0)) * (√q : ℂ) * ((√p : ℂ) * w (1,0)) =
          ((√p * √q : ℝ) : ℂ) * (w (1,0) * conj (w (1,0))) := by push_cast; ring
      rw [he',Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re]
    rw [hre]
    exact add_nonneg (energy_nonneg (hrev_base_psd U hU) w) (by positivity)
  -- Continuity of MU on {U | IsFrame U}
  have hMU_cont : ContinuousOn MU { U : Axis | IsFrame U } := by
    have hμ_ne (U : Axis) (hU : IsFrame U) (i : Fin 2) : sqLen (fiber (YU U) i) ≠ 0 := by
      obtain ⟨_,_,hμ0,hμ1⟩ := planeY_row_masses hp0 hq0 h.qp hU
      exact (h.q_pos.trans_le (by fin_cases i; exact hμ0; exact hμ1)).ne'
    have hYU_c : Continuous YU := by
      apply continuous_pi; rintro ⟨i,j⟩
      have he : (fun U : Axis => YU U (i,j)) = fun U => ∑ r : Fin 2, U i r * planeY p q (r,j) := by
        funext U; simp [YU,Zeta2.move_apply]
      rw [he]; fun_prop
    have hsq_c (i : Fin 2) : Continuous (fun U : Axis => sqLen (fiber (YU U) i)) := by
      have he : (fun U : Axis => sqLen (fiber (YU U) i)) =
          fun U => ∑ r : Fin 3, ‖YU U (i,r)‖^2 := by
        funext U; rw [sqLen_sum]; rfl
      rw [he]; fun_prop
    have hK_c : ContinuousOn Kpair { U : Axis | IsFrame U } := by
      apply continuousOn_pi.mpr; intro ⟨i,r⟩
      apply continuousOn_pi.mpr; intro ⟨j,s⟩
      have hmark_c (m : Fin 2) : Continuous (fun U : Axis => mark (fiber (YU U) m) r s) := by
        change Continuous (fun U : Axis => YU U (m,r) * star (YU U (m,s)))
        fun_prop
      fin_cases i <;> fin_cases j <;>
        simp only [Kpair,Zeta2.pairBlocks,Zeta2.pairSide,submatrix_apply,
          fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
          Fin.zero_eta,Fin.mk_one,Fin.isValue,Fin.mk.injEq,Nat.reduceEqDiff,↓reduceIte,
          Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,Matrix.zero_apply]
      · exact ((Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_const.div (hsq_c 0).continuousOn (fun U hU => hμ_ne U hU 0))).mul
          (hmark_c 0).continuousOn).add continuousOn_const
      · exact continuousOn_const
      · exact continuousOn_const
      · exact ((Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_const.div (hsq_c 1).continuousOn (fun U hU => hμ_ne U hU 1))).mul
          (hmark_c 1).continuousOn).add continuousOn_const
    have hKU_c : ContinuousOn KU { U : Axis | IsFrame U } := by
      apply continuousOn_pi.mpr; intro a
      apply continuousOn_pi.mpr; intro b
      have he : (fun U : Axis => KU U a b) =
          fun U => ∑ c : Plane, ∑ e : Plane,
            (Uᴴ ⊗ₖ (1 : RowOp)) a c * Kpair U c e * (Uᴴ ⊗ₖ (1 : RowOp))ᴴ e b := by
        funext U
        simp only [KU,Zeta2.rowMap,Matrix.mul_apply,Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [he]
      refine continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun e _ => ?_
      have h1 : Continuous (fun U : Axis => (Uᴴ ⊗ₖ (1 : RowOp)) a c) := by
        change Continuous (fun U : Axis => star (U c.1 a.1) * (1 : RowOp) a.2 c.2); fun_prop
      have h2 : Continuous (fun U : Axis => (Uᴴ ⊗ₖ (1 : RowOp))ᴴ e b) := by
        change Continuous (fun U : Axis => star (star (U e.1 b.1) * (1 : RowOp) b.2 e.2)); fun_prop
      exact (h1.continuousOn.mul (continuous_apply e |>.comp_continuousOn
        ((continuous_apply c).comp_continuousOn hK_c))).mul h2.continuousOn
    apply continuousOn_pi.mpr; intro ⟨i,r⟩
    apply continuousOn_pi.mpr; intro ⟨j,s⟩
    have he : (fun U : Axis => MU U (i,r) (j,s)) = fun U => Q (j,r) (i,s) - KU U (j,r) (i,s) := rfl
    rw [he]
    exact continuousOn_const.sub ((continuous_apply (i,s)).comp_continuousOn
      ((continuous_apply (j,r)).comp_continuousOn hKU_c))
  -- Apply rank-one-negative selection to K := convexHull ℝ (MU '' {U | IsFrame U})
  let S : Set Two := MU '' { U : Axis | IsFrame U }
  let K : Set Two := convexHull ℝ S
  have hS_comp : IsCompact S := compact_axis_frame.image_of_continuousOn hMU_cont
  have hK_comp : IsCompact K := compact_convexHull_two hS_comp
  have h1_frame : IsFrame (1 : Axis) :=
    ⟨by rw [conjTranspose_one,Matrix.one_mul],by rw [conjTranspose_one,Matrix.mul_one]⟩
  have hK_ne : K.Nonempty := ⟨MU 1,subset_convexHull ℝ S ⟨1,h1_frame,rfl⟩⟩
  have hK_herm : ∀ M ∈ K, M.IsHermitian := by
    have hconv : Convex ℝ { M : Two | M.IsHermitian } := by
      intro M1 h1 M2 h2 a1 a2 _ _ _
      rw [Set.mem_ofPred_eq,IsHermitian,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
        star_trivial,star_trivial,h1.eq,h2.eq]
    refine convexHull_min ?_ hconv
    rintro _ ⟨U,hU,rfl⟩
    exact Zeta2.pt_hermitian (hQKU_psd U hU).1
  have hK_one : ∀ M ∈ K, OneNeg M := by
    have hconv : Convex ℝ { M : Two | ∀ w : PlaneVec, star φ ⬝ᵥ w = 0 → 0 ≤ energy M w } := by
      intro M1 h1 M2 h2 a1 a2 ha1 ha2 _ w hw
      rw [energy_add,energy_scale,energy_scale]
      exact add_nonneg (mul_nonneg ha1 (h1 w hw)) (mul_nonneg ha2 (h2 w hw))
    intro M hM
    refine ⟨φ,convexHull_min ?_ hconv hM⟩
    rintro _ ⟨U,hU,rfl⟩
    exact hMU_phi U hU
  -- Key step: for every unit z, Takagi turn gives U with 0 ≤ energy (MU U) z
  have hcover : ∀ z ∈ unitSet Plane, ∃ M ∈ K, 0 ≤ energy M z := by
    intro z hz
    obtain ⟨U,hU,hpos⟩ := right_tpos_cover h hx hk0 hjd hk_pay z hz
    exact ⟨MU U,subset_convexHull ℝ S ⟨U,hU,rfl⟩,hpos⟩
  -- Obtain a PSD convex combination M* ∈ K
  obtain ⟨Mstar,hMmem,hMpsd⟩ := selection_one_neg hK_comp (convex_convexHull ℝ S) hK_ne hK_herm hK_one hcover
  rw [mem_convexHull_iff_exists_fintype] at hMmem
  obtain ⟨ι,_,w,z,hw_nn,hw_sum,hzS,hM_eq⟩ := hMmem
  classical
  choose U hU hUz using fun i => hzS i
  -- Positive weak separable package for each frame U
  let posWeak (U0 : Axis) : Op := rightPosWeak b p q t U0
  have hpos_sep (U0 : Axis) (hU0 : IsFrame U0) : Sep (posWeak U0) :=
    right_pos_weak_sep h htpos hU0
  have hsplit_U (U0 : Axis) (hU0 : IsFrame U0) :
      includeTwo (Q - KU U0) + posWeak U0 + negOp = rightMade b p q t x x2 := by
    have hP0_sec := right_pos_weak_sec h htpos hU0
    change posWeak U0 = includeTwo (KU U0) +
      (B • (mark (fullY p q t) - includeTwo (mark (planeY p q))) +
       Zeta2.tailBlock (δ • (1 : RowOp))) at hP0_sec
    rw [hP0_sec,← add_assoc (includeTwo (Q - KU U0)),← map_add,sub_add_cancel]
    exact right_tpos_neg_sec h hx
  -- Wait: construct convex average cleanly
  let Kavg : Two := ∑ i : ι, w i • KU (U i)
  let Pavg : Op := ∑ i : ι, w i • posWeak (U i)
  have hPavg_sep : Sep Pavg := sep_sum Finset.univ _ fun i _ => Sep.scale (hw_nn i) (hpos_sep (U i) (hU i))
  have hQavg_psd : (Q - Kavg).PosSemidef := by
    have he : Q - Kavg = ∑ i : ι, w i • (Q - KU (U i)) := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw_sum,one_smul,Kavg]
    rw [he]
    have hsum_psd (s : Finset ι) (f : ι → Two) (hf : ∀ i ∈ s, (f i).PosSemidef) :
        (∑ i ∈ s, f i).PosSemidef := by
      induction s using Finset.induction_on with
      | empty => simpa using PosSemidef.zero
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact hsum_psd Finset.univ _ fun i _ => (hQKU_psd (U i) (hU i)).smul (hw_nn i)
  have hQavg_ppt : (rev (Q - Kavg)).PosSemidef := by
    have he : rev (Q - Kavg) = Mstar := by
      have h1 : Q - Kavg = ∑ i : ι, w i • (Q - KU (U i)) := by
        simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw_sum,one_smul,Kavg]
      rw [h1,map_sum,← hM_eq]
      apply Finset.sum_congr rfl; intro i _
      rw [map_smul,← hUz i]
    rw [he]; exact hMpsd
  have hstrong : Sep (includeTwo (Q - Kavg)) :=
    sep_of_old (Zeta2.sep_edge 0 1 (Zeta2.ppt_of_two_three _ ⟨hQavg_psd,hQavg_ppt⟩))
  have hfinal : rightMade b p q t x x2 = includeTwo (Q - Kavg) + Pavg + negOp := by
    have h1 : includeTwo (Q - Kavg) + Pavg + negOp =
        ∑ i : ι, w i • (includeTwo (Q - KU (U i)) + posWeak (U i) + negOp) := by
      simp only [smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hw_sum,one_smul,
        ← map_smul,← map_sum,smul_sub,Finset.sum_sub_distrib,Kavg,Pavg]
    rw [h1]
    conv_rhs => enter [2, i]; rw [hsplit_U (U i) (hU i)]
    rw [← Finset.sum_smul,hw_sum,one_smul]
  rw [hfinal]
  exact Sep.add (Sep.add hstrong hPavg_sep) hneg_part

#print axioms right_made_sep
end Qutrit.U171
