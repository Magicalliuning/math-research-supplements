import Spanning

/-! Full equivalence with an exposed separable contact. The original
witness, cut witness and APPT state share one frame. The auxiliary
separable operator is full rank and attains exact complementarity. -/
noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder
namespace Qutrit.Joint
open Wick

structure Exposure (V : Frame) (w x : Spec) (s : ℝ) (A : Op) : Prop where
  witness : Witness V w
  pos : 0 < s
  top : s < 1
  contact : ∃ c : ℝ, 0 < c ∧ ContactPair V (c • cut s w) x
  negative : price x w < 0
  zero : price x (cut s w) = 0
  sep : Sep A
  upper : (orbit V x - A).PosSemidef
  lower : (A - (1-s) • orbit V x).PosSemidef
  full : Full A
  exposed : tr (orbit V w * A) = 0
  fixed : orbit V w * A = orbit V (cut s w * x)
  products : ZeroFrame (orbit V w) A

theorem original_neg {s : ℝ} (hs : 0 < s) {w x : Spec}
    (hx : x ∈ sectionOne) (h0 : w 0 < 0) (he : price x (cut s w) = 0) :
    price x w < 0 := by
  have hh : 0 < ∑ i, x i * negPart w i := by
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hx.1.2.1 i) (le_max_left _ _))
    exact ⟨0,Finset.mem_univ _,by rw [hx.2,one_mul]; exact (neg_pos.mpr h0).trans_le (le_max_right _ _)⟩
  have hr : price x (cut s w) = price x w + s * ∑ i, x i * negPart w i := by
    simp only [price,cut_eq hs.le,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    apply congrArg (_ + ·)
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  linarith only [hr,he,mul_pos hs hh]

theorem exposure_of_failure (hn : ¬ Problem) :
    ∃ V w x s A, Exposure V w x s A := by
  obtain ⟨V,w,a,s,hw,ha,hs,ht,hu,hz,hp⟩ := maximal hn
  obtain ⟨u,x,hpair,c,hc,rfl⟩ := reduce_cut hs ht hu hw ha hz hp
  have hx := hpair.2.2.2.2.1
  have hr := hpair.2.2.2.2.2.1
  have hnormal := hpair.2.2.2.2.2.2.2.1
  have h0 := first_negative hw.2.1 hw.2.2.1 ha.1 hp hz
  have he := ((normal_certificate_iff hx.1 hr.2.2.2.2.1 hpair.1.2.2.1).mp hnormal).2
  rw [scale_price] at he
  have he0 := (mul_eq_zero.mp he).resolve_left hc.ne'
  have hneg := original_neg hs hx h0 he0
  obtain ⟨A,hA,h1,h2⟩ := hu.between hs.le ht.le hx.1 hw.1
  have hfull := full_of_floor hw.1 hx.1.1 hr.2.2.2.1 ht h2
  have hzero : pairing (orbit V (cut s w)) (orbit V x) = 0 := by
    rw [spectral_equal hw.1]
    exact he0
  obtain ⟨hfix,hex⟩ :=
    (complement_bounds (lift_of_cut hw.2.2.2 s) hA h1 h2 hs).2.2 hzero
  rw [orbit_prod hw.1] at hfix
  exact ⟨V,w,x,s,A,hw,hs,ht,⟨c,hc,hpair⟩,hneg,he0,hA,h1,h2,hfull,hex,hfix.symm,
    zero_frame (orbit_positive hw.2.2.2) hA hfull hex⟩

theorem exposure_iff :
    (¬ DensityQuestion) ↔ ∃ V w x s A, Exposure V w x s A := by
  rw [density_equivalence,physical_iff]
  refine ⟨exposure_of_failure,?_⟩
  rintro ⟨V,w,x,s,A,h⟩ he
  obtain ⟨c,hc,hp⟩ := h.contact
  exact returns_bad h.witness.1 h.witness.2.2.2 h.negative
    (homogeneous.mp he _ hp.2.2.2.2.1.1 _ h.witness.1)

theorem Exposure.commutes {V : Frame} {w x : Spec} {s : ℝ} {A : Op}
    (h : Exposure V w x s A) : A * orbit V w = orbit V w * A := by
  have he : (orbit V w*A).IsHermitian := h.fixed.symm ▸ orbit_herm ..
  simpa only [conjTranspose_mul,(sep_psd h.sep).1.eq,(orbit_herm V w).eq] using he.eq

theorem Exposure.density {V : Frame} {w x : Spec} {s : ℝ} {A : Op}
    (h : Exposure V w x s A) :
    let B := orbit V ((total x)⁻¹ • x)
    Density B ∧ AbsolutePPT B ∧ ¬ Mixture B := by
  obtain ⟨_,_,hp⟩ := h.contact
  exact hp.density

#check exposure_iff
#print axioms exposure_iff
#print axioms Exposure.commutes
#print axioms Exposure.density
end Qutrit.Joint
