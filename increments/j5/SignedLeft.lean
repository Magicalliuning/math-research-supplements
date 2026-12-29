import SignedWeak
import CompletePair
import FullArc

/-! Full separability on the left half 0 ≤ b ≤ 1/2 of the signed 1,7,1
family I - (1-b²)xx† + 2byy† for arbitrary orthonormal complex x, y. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Real
namespace Qutrit.U171
open U117 U711

theorem mark_energy_le (x z : LocalVec) :
    ‖star x ⬝ᵥ z‖^2 ≤ sqLen x * sqLen z :=
  dot_sq_le x z

theorem signed_diag_lower {a b k : ℝ} (h : Left a b) (x y z : LocalVec) :
    (1 - k - (1-a)*(1-b^2)*sqLen x) * sqLen z ≤
      energy ((1-k) • (1 : RowOp) - (1-a) • mark2 (1-b^2) (-(2*b)) x y) z := by
  have hs : 0 ≤ 1-a := sub_nonneg.mpr h.a1
  have hA : 0 ≤ 1-b^2 := by linarith [h.first_range.1]
  have hB : 0 ≤ 2*b := h.second_range.1
  rw [energy_sub,energy_scale,energy_scale,mark2_energy,energy,one_mulVec,sqLen_dot,Complex.ofReal_re]
  have h1 := mul_le_mul_of_nonneg_left (mark_energy_le x z) hA
  have h2 : 0 ≤ 2*b * ‖star y ⬝ᵥ z‖^2 := mul_nonneg hB (sq_nonneg _)
  have h3 : (1-b^2) * ‖star x ⬝ᵥ z‖^2 + (-(2*b)) * ‖star y ⬝ᵥ z‖^2 ≤
      (1-b^2) * sqLen x * sqLen z := by linarith only [h1,h2]
  linarith only [mul_le_mul_of_nonneg_left h3 hs]

theorem signed_mark_hermitian {I : Type} [Fintype I] (r s : ℝ) (x y : I → ℂ) :
    (mark2 r s x y).IsHermitian :=
  (((posSemidef_vecMulVec_self_star x).1).smul (by rfl)).add
    (((posSemidef_vecMulVec_self_star y).1).smul (by rfl))

theorem strong_psd {a b k l : ℝ} (h : Left a b) {x y : PlaneVec}
    (hx : U711.Pair x y) (hk : k ≤ capRow a b) (hl : l ≤ capRow a b) :
    (strong a b k l x y).PosSemidef := by
  have he : strong a b k l x y =
      (1-a) • ((1-b^2) • (1 : Two) - signedMark b x y) +
        (capRow a b • (1 : Two) - diagCost k l) := by
    unfold strong capRow
    module
  rw [he]
  exact ((signed_cap hx.len.1 h).smul (sub_nonneg.mpr h.a1)).add (diag_upper hk hl)

theorem rev_pairBlocks {A B C D : RowOp} :
    rev (Zeta2.pairBlocks A B C D) = Zeta2.pairBlocks A C B D := by
  apply Zeta2.sect_ext
  intro i j
  ext r s
  change Zeta2.pairBlocks A B C D (j,r) (i,s) = Zeta2.pairBlocks A C B D (i,r) (j,s)
  fin_cases i <;> fin_cases j <;> simp [Zeta2.pairBlocks,Zeta2.pairSide]

theorem strong_eq_blocks (a b k l : ℝ) (x y : PlaneVec) :
    strong a b k l x y =
      Zeta2.pairBlocks
        ((1-k) • (1 : RowOp) - (1-a) • mark2 (1-b^2) (-(2*b)) (fiber x 0) (fiber y 0))
        ((-(1-a)) • U711.cross (fiber x 0) (fiber y 0) (fiber x 1) (fiber y 1) (1-b^2) (-(2*b)))
        ((-(1-a)) • U711.cross (fiber x 1) (fiber y 1) (fiber x 0) (fiber y 0) (1-b^2) (-(2*b)))
        ((1-l) • (1 : RowOp) - (1-a) • mark2 (1-b^2) (-(2*b)) (fiber x 1) (fiber y 1)) := by
  have hf (z : PlaneVec) (i : Fin 2) : Zeta2.strand z i = fiber z i := rfl
  apply Zeta2.sect_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [strong,section_sub,Zeta2.sect_one,Zeta2.sect_scale,signedMark,mark2,
      section_mark,diagCost,Zeta2.sect_pair,U711.cross,Zeta2.sect_add,hf,Fin.ext_iff] <;>
    norm_num [dy,mark] <;> module

theorem strong_sep {a b k l d e : ℝ} (h : Left a b) {x y : PlaneVec}
    (hx : U711.Pair x y) (ho : OrthFibers x y)
    (hp : Plan a b (sqLen (fiber x 0)) (sqLen (fiber y 0)) k l d e) :
    Sep (includeTwo (strong a b k l x y)) := by
  obtain ⟨_,_,hkc,hlc,_,_,_,_,_,hcase⟩ := hp
  have hpsd : (strong a b k l x y).PosSemidef := strong_psd h hx hkc hlc
  have hppt : (rev (strong a b k l x y)).PosSemidef := by
    rcases hcase with ⟨hk_eq,hl_eq⟩|hoff
    · rw [hk_eq,hl_eq]
      have he : strong a b a a x y = (1-a) • (1 - signedMark b x y) := by
        have hd : diagCost a a = a • (1 : Two) := by
          apply Zeta2.sect_ext
          intro i j
          fin_cases i <;> fin_cases j <;> simp [diagCost,Zeta2.sect_pair,Zeta2.sect_scale,Zeta2.sect_one]
        rw [strong,hd]; module
      rw [he,map_smul]
      exact (plane_ppt hx h.b0.le (by linarith [h.b1])).smul (sub_nonneg.mpr h.a1)
    · let A0 : RowOp := (1-k) • (1 : RowOp) - (1-a) • mark2 (1-b^2) (-(2*b)) (fiber x 0) (fiber y 0)
      let A1 : RowOp := (1-l) • (1 : RowOp) - (1-a) • mark2 (1-b^2) (-(2*b)) (fiber x 1) (fiber y 1)
      let X : RowOp := (-(1-a)) • U711.cross (fiber x 1) (fiber y 1) (fiber x 0) (fiber y 0) (1-b^2) (-(2*b))
      let X' : RowOp := (-(1-a)) • U711.cross (fiber x 0) (fiber y 0) (fiber x 1) (fiber y 1) (1-b^2) (-(2*b))
      have hXadj : X' = Xᴴ := by
        simp only [X,X',U711.cross,conjTranspose_smul,conjTranspose_add,star_trivial,dy_adj]
      have hrev : rev (strong a b k l x y) = Zeta2.pairBlocks A0 X Xᴴ A1 := by
        rw [strong_eq_blocks,rev_pairBlocks]
        exact congrArg (fun M => Zeta2.pairBlocks A0 X M A1) hXadj
      have h1 : sqLen (fiber x 1) = 1 - sqLen (fiber x 0) := by linarith [split_mass x,hx.len.1]
      have h2 : sqLen (fiber y 1) = 1 - sqLen (fiber y 0) := by linarith [split_mass y,hx.len.2]
      have hu0 : 0 ≤ sqLen (fiber x 0) := sqLen_nn _
      have hu1 : sqLen (fiber x 0) ≤ 1 := by linarith [sqLen_nn (fiber x 1),h1]
      have hd0 : 0 ≤ diag a b k (sqLen (fiber x 0)) :=
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.a1) (by linarith [h.first_range.1]))
          (sub_nonneg.mpr hu1)).trans (h.diag_lower hkc hu1)
      have hd1 : 0 ≤ diag a b l (1 - sqLen (fiber x 0)) := by
        have ht := h.diag_lower (u := 1 - sqLen (fiber x 0)) hlc (by linarith)
        rw [sub_sub_cancel] at ht
        exact (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.a1) (by linarith [h.first_range.1])) hu0).trans ht
      have hA0 : A0.PosSemidef := by
        apply psd_of_energy ((isHermitian_one.smul (by rfl)).sub
          ((signed_mark_hermitian _ _ _ _).smul (by rfl)))
        intro z
        exact (mul_nonneg hd0 (sqLen_nn z)).trans (signed_diag_lower h _ _ z)
      have hA1 : A1.PosSemidef := by
        apply psd_of_energy ((isHermitian_one.smul (by rfl)).sub
          ((signed_mark_hermitian _ _ _ _).smul (by rfl)))
        intro z
        have he := signed_diag_lower (k := l) h (fiber x 1) (fiber y 1) z
        rw [h1] at he
        exact (mul_nonneg hd1 (sqLen_nn z)).trans he
      rw [hrev]
      refine Zeta2.blocks_pos (U126.edge_pos hA0 hA1 fun z w => ?_)
      have hcx : (1-b^2)^2 * sqLen (fiber x 0) * sqLen (fiber x 1) ≤
          max ((1-b^2)^2 * sqLen (fiber x 0) * (1 - sqLen (fiber x 0)))
              ((2*b)^2 * sqLen (fiber y 0) * (1 - sqLen (fiber y 0))) := by
        rw [h1]; exact le_max_left _ _
      have hcy : (-(2*b))^2 * sqLen (fiber y 0) * sqLen (fiber y 1) ≤
          max ((1-b^2)^2 * sqLen (fiber x 0) * (1 - sqLen (fiber x 0)))
              ((2*b)^2 * sqLen (fiber y 0) * (1 - sqLen (fiber y 0))) := by
        rw [neg_sq,h2]; exact le_max_right _ _
      have hcr := signed_cross (ho 0) (ho 1) hcx hcy z w
      have hnX : ‖U126.evalC X z w‖^2 ≤ off a b (sqLen (fiber x 0)) (sqLen (fiber y 0)) * (sqLen z * sqLen w) := by
        rw [U126.eval_smul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,neg_sq]
        have := mul_le_mul_of_nonneg_left hcr (sq_nonneg (1-a))
        unfold off
        linarith only [this]
      have hdl0 := signed_diag_lower (k := k) h (fiber x 0) (fiber y 0) z
      have hdl1 := signed_diag_lower (k := l) h (fiber x 1) (fiber y 1) w
      rw [h1] at hdl1
      have hprod := mul_le_mul hdl0 hdl1 (mul_nonneg hd1 (sqLen_nn w))
        ((mul_nonneg hd0 (sqLen_nn z)).trans hdl0)
      have hstep := mul_le_mul_of_nonneg_right hoff (mul_nonneg (sqLen_nn z) (sqLen_nn w))
      unfold diag at hstep
      exact (hnX.trans hstep).trans (by
        calc
          _ = (1 - k - (1 - a) * (1 - b ^ 2) * sqLen (fiber x 0)) * sqLen z *
              ((1 - l - (1 - a) * (1 - b ^ 2) * (1 - sqLen (fiber x 0))) * sqLen w) := by ring
          _ ≤ energy A0 z * energy A1 w := hprod)
  exact sep_of_old (Zeta2.sep_edge 0 1 (Zeta2.ppt_of_two_three _ ⟨hpsd,hppt⟩))

theorem signed_made_sep {a b : ℝ} (h : Left a b) {x y : PlaneVec} {u v : LocalVec}
    (hx : U711.Pair x y) (hu : U711.Pair u v) (ho : OrthFibers x y) :
    Sep (signedMade a b x y u v) := by
  have hu0 : 0 ≤ sqLen (fiber x 0) := sqLen_nn _
  have hu1 : sqLen (fiber x 0) ≤ 1 := by linarith [sqLen_nn (fiber x 1),split_mass x,hx.len.1]
  have hv0 : 0 ≤ sqLen (fiber y 0) := sqLen_nn _
  have hv1 : sqLen (fiber y 0) ≤ 1 := by linarith [sqLen_nn (fiber y 1),split_mass y,hx.len.2]
  obtain ⟨k,l,d,e,hp⟩ := plan_all h hu0 hu1 hv0 hv1
  have hw := weak_paid h hx hu ho hp
  have hs := strong_sep h hx ho hp
  simpa using Sep.add hw hs

theorem signed_made_any {a b : ℝ} (h : Left a b) {x y : PlaneVec} {u v : LocalVec}
    (hx : U711.Pair x y) (hu : U711.Pair u v) :
    Sep (signedMade a b x y u v) := by
  obtain ⟨W,hW,ho⟩ := same_basis hx
  have hs := signed_made_sep h (pair_move hW hx) hu ho
  have hb := row_sep (Zeta2.extendPair W)ᴴ hs
  have htr : Zeta2.rowMap (Zeta2.extendPair W)ᴴ
      (signedMade a b (Zeta2.move W x) (Zeta2.move W y) u v) =
      signedMade a b x y u v := by
    rw [signedMade,signedMade,row_sub,Zeta2.rowMap_unit (inverse_iso (extended_iso hW)).2,row_mark,
      ← transform_actual a W x u,← transform_actual a W y v,
      Zeta2.move_back (extended_iso hW).1,Zeta2.move_back (extended_iso hW).1]
  rwa [htr] at hb

theorem signed_left_sep {X Y : Ket} (h : U711.Pair X Y) {b : ℝ}
    (hb : 0 ≤ b) (ht : b ≤ 1/2) :
    Sep (1 - mark2 (1-b^2) (-(2*b)) X Y) := by
  rcases hb.eq_or_lt with rfl|hb0
  · obtain ⟨V,hv,hX,_⟩ := extend_pair h
    have he : 1 - mark2 (1-(0:ℝ)^2) (-(2*(0:ℝ))) X Y = 1 - outer (V.col 8) := by
      simp [mark2,outer,mark,hX]
    rw [he]
    exact column_complement hv 8
  obtain ⟨U,a,x,y,u,v,hu,ha,ha1,hx,hv,hX,hY⟩ := prepared h
  have hs := signed_made_any ⟨ha,ha1,hb0,ht⟩ hx hv
  rw [signedMade,← hX,← hY] at hs
  have hh := row_sep Uᴴ hs
  rw [row_sub,Zeta2.rowMap_unit (inverse_iso hu).2,row_mark,
    Zeta2.move_back hu.1,Zeta2.move_back hu.1] at hh
  exact hh

theorem plus_one_sep {X Y : Ket} (h : U711.Pair X Y) {B : ℝ} (hB : 0 ≤ B) (hB2 : B ≤ 2) :
    Sep (1 + B • mark Y) := by
  obtain ⟨V,hv,_,hY⟩ := extend_pair h
  have hs := full_arc B 0 hB le_rfl (by nlinarith) V hv
  rw [orbit_arc hv] at hs
  simpa [hY,outer,mark] using hs

def signedSpec (A B : ℝ) : Spec :=
  fun i => if i = 0 then 1 + B else if i = 8 then 1 - A else 1

theorem signed_orbit_general {V : Frame} (hv : Unitary V) (A B : ℝ) :
    orbit V (signedSpec A B) = 1 - mark2 A (-B) (V.col 8) (V.col 0) := by
  rw [expansion]
  have he (i : Fin 9) : signedSpec A B i =
      1 - ((if i = 8 then A else 0) + (if i = 0 then -B else 0)) := by
    fin_cases i <;> norm_num [signedSpec,Fin.ext_iff]
  simp_rw [he,sub_smul,one_smul,add_smul,ite_smul,zero_smul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [full_frame hv]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

theorem signed_price (A B : ℝ) (w : Spec) :
    price (signedSpec A B) w = total w - (A * w 8 - B * w 0) := by
  have he (i : Fin 9) : signedSpec A B i * w i =
      w i - ((if i = 8 then A * w 8 else 0) + (if i = 0 then -(B * w 0) else 0)) := by
    by_cases h0 : i = 0
    · subst i; norm_num [signedSpec,Fin.ext_iff]; ring
    by_cases h8 : i = 8
    · subst i; norm_num [signedSpec,Fin.ext_iff]; ring
    simp [signedSpec,h0,h8]
  simp only [price,he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp [total]; ring

theorem signed_necessary {A B : ℝ} (hf : (H (signedSpec A B) 5 6).PosSemidef) :
    A + B^2/4 ≤ 1 := by
  have he := (psd_iff hf.1).mp hf ![1,B/2,0]
  norm_num [H,signedSpec,Fin.ext_iff,mulVec,dotProduct,Fin.sum_univ_succ] at he
  linarith

theorem signed_left_sep_region {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hB1 : B ≤ 1)
    (hc : A + B^2/4 ≤ 1) : ASep (signedSpec A B) := by
  intro V hv
  have hp : U711.Pair (V.col 8) (V.col 0) := by
    constructor
    · change overlap (V.col 8) (V.col 8) = 1
      rw [overlap_matrix,hv.1,one_apply_eq]
    · change overlap (V.col 0) (V.col 0) = 1
      rw [overlap_matrix,hv.1,one_apply_eq]
    · change overlap (V.col 8) (V.col 0) = 0
      rw [overlap_matrix,hv.1,one_apply_ne (by decide)]
  rw [signed_orbit_general hv]
  let s := 1 - (B/2)^2
  have hs : 0 < s := by unfold s; nlinarith
  let t := A / s
  have ht0 : 0 ≤ t := div_nonneg hA hs.le
  have ht1 : t ≤ 1 := (div_le_one hs).mpr (by unfold s; linarith)
  have h1 := signed_left_sep hp (show 0 ≤ B/2 by linarith) (show B/2 ≤ 1/2 by linarith)
  have h2 := plus_one_sep hp hB (by linarith)
  have hcomb : 1 - mark2 A (-B) (V.col 8) (V.col 0) =
      t • (1 - mark2 (1 - (B/2)^2) (-(2*(B/2))) (V.col 8) (V.col 0)) +
        (1 - t) • (1 + B • mark (V.col 0)) := by
    have hts : t * s = A := div_mul_cancel₀ A hs.ne'
    rw [show 2*(B/2) = B by ring,show 1 - (B/2)^2 = s by rfl,mark2,mark2,
      smul_sub,smul_add,smul_add,smul_smul,smul_smul,hts]
    module
  rw [hcomb]
  exact Sep.add (Sep.scale ht0 h1) (Sep.scale (sub_nonneg.mpr ht1) h2)

theorem signed_left_iff {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hB1 : B ≤ 1) :
    ASep (signedSpec A B) ↔ A + B^2/4 ≤ 1 :=
  ⟨fun hs => signed_necessary (necessary_tests (fun V hv => (hs V hv).ppt)).1,
    signed_left_sep_region hA hB hB1⟩

theorem signed_left_appt_iff {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hB1 : B ≤ 1) :
    APPT (signedSpec A B) ↔ ASep (signedSpec A B) :=
  ⟨fun h => signed_left_sep_region hA hB hB1 (signed_necessary (necessary_tests h).1),
    fun h V hv => (h V hv).ppt⟩

theorem signed_left_price {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1/2)
    {V : Frame} (hv : Unitary V) {w : Spec} (hw : total w = 1) (h : Block V w) :
    (1 - b^2) * w 8 - 2 * b * w 0 ≤ 1 := by
  have he := (signed_left_sep_region (A := 1-b^2) (B := 2*b)
    (by nlinarith) (by linarith) (by linarith) (by linarith) V hv).evaluate ((block_iff ..).mp h)
  rw [spectral_equal hv] at he
  change 0 ≤ price _ w at he
  rw [signed_price,hw] at he
  linarith

#print axioms strong_sep
#print axioms signed_made_sep
#print axioms signed_made_any
#print axioms signed_left_sep
#print axioms signed_left_iff
#print axioms signed_left_appt_iff
#print axioms signed_left_price
end Qutrit.U171
