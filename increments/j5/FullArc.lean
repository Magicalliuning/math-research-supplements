import Prepare
import RankTwo
import Arc

/-! General two-column perturbations and the entire unequal positive arc.
Credit: Pei Li and Bang-Hai Wang, U117, and the earlier BaseZ2 development
for the singular pencil, local basis changes and the 2×3 PPT theorem. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real ComplexConjugate
namespace Qutrit.U117

theorem singular_sep {x y : Vector} (hx : (Zeta2.squareRows x).det = 0)
    (hm : measure x y ≤ 4) : Zeta2.Sep (state x y) := by
  obtain ⟨U,hU,hz⟩ := Zeta2.zero_rotated_row (Zeta2.squareRows x) hx
  apply recover_state hU
  apply row_zero_sep _ (by rwa [measure_move hU])
  funext i
  rw [row,Zeta2.strand,Zeta2.move_apply]
  exact hz i

theorem arbitrary_pair (x y : Vector) (hm : measure x y ≤ 4) :
    Zeta2.Sep (state x y) := by
  by_cases hy : (Zeta2.squareRows y).det = 0
  · have hh : measure y x ≤ 4 := by simpa only [measure,add_comm] using hm
    simpa only [state,add_comm (mark y)] using singular_sep hy hh
  obtain ⟨c,hc⟩ := Zeta2.pencil_root (Zeta2.squareRows x) (Zeta2.squareRows y) hy
  let r := 1+‖c‖^2
  let s := (√r)⁻¹
  let u := s • (x - c • y)
  let v := s • (star c • x + y)
  have hp : 0 < r := by unfold r; positivity
  have he : mark u+mark v = mark x + mark y := by
    unfold u v
    rw [mark_scale,mark_scale,← smul_add]
    have h : mark (x - c • y) + mark (star c • x + y) = r • (mark x + mark y) :=
      Zeta2.mix_sum x y c
    rw [h,smul_smul]
    unfold s
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne',one_smul]
  have hu : (Zeta2.squareRows u).det = 0 := by
    have hf : Zeta2.squareRows u = s • (Zeta2.squareRows x - c • Zeta2.squareRows y) := rfl
    rw [hf,det_smul_of_tower,hc,smul_zero]
  have hm' : measure u v ≤ 4 := by rwa [measure,he]
  rw [state,← he]
  exact singular_sep hu hm'

theorem two_column_sep (x y : Ket) (hm : ‖outer x + outer y‖^2 ≤ 4) :
    Sep (1 + (outer x + outer y)) :=
  sep_of_old (arbitrary_pair x y hm)

theorem scaled_measure {x y : Vector} (hx : star x ⬝ᵥ x = 1)
    (hy : star y ⬝ᵥ y = 1) (hxy : star x ⬝ᵥ y = 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    measure (√a • x) (√b • y) = a^2+b^2 := by
  rw [measure_eq]
  have he : rightGram (√a • x) (√b • y) = !![(a : ℂ),0;0,(b : ℂ)] := by
    have hyx : star y ⬝ᵥ x = 0 := by rw [star_dotProduct,hxy,star_zero]
    simp only [rightGram,star_smul,star_trivial,smul_dotProduct,dotProduct_smul,
      hx,hy,hxy,hyx,smul_zero,← Complex.ofReal_mul,Real.mul_self_sqrt ha, Real.mul_self_sqrt hb,
      Complex.real_smul,mul_one]
  rw [he,fsum]
  simp [Fin.sum_univ_two,sq_abs]

theorem orbit_arc {U : Frame} (hu : Unitary U) (a b : ℝ) :
    orbit U (arc a b) = 1 + (a • outer (U.col 0) + b • outer (U.col 1)) := by
  rw [expansion]
  have h (i : Fin 9) : arc a b i = 1 + ((if i = 0 then a else 0) + (if i = 1 then b else 0)) := by
    fin_cases i <;> norm_num [arc]
  simp_rw [h,add_smul,one_smul,ite_smul,zero_smul,Finset.sum_add_distrib]
  simp [full_frame hu]

theorem full_arc : ArcClaim := by
  intro a b hab hb hq U hu
  have h0 : star (U.col 0) ⬝ᵥ U.col 0 = 1 := by
    change overlap (U.col 0) (U.col 0) = 1
    rw [overlap_matrix,hu.1,one_apply_eq]
  have h1 : star (U.col 1) ⬝ᵥ U.col 1 = 1 := by
    change overlap (U.col 1) (U.col 1) = 1
    rw [overlap_matrix,hu.1,one_apply_eq]
  have h2 : star (U.col 0) ⬝ᵥ U.col 1 = 0 := by
    change overlap (U.col 0) (U.col 1) = 0
    rw [overlap_matrix,hu.1,one_apply_ne (by decide)]
  have hm := (scaled_measure h0 h1 h2 (hb.trans hab) hb).trans_le hq
  have hs := sep_of_old (arbitrary_pair _ _ hm)
  rw [state,mark_scale,mark_scale,Real.sq_sqrt hb,Real.sq_sqrt (hb.trans hab)] at hs
  rw [orbit_arc hu]
  exact hs

theorem disk : DiskClaim := disk_of_arc full_arc

theorem no_corner (V : Frame) (hv : Unitary V) : ¬ Block V cornerWeights := by
  intro hb
  exact corner_scalar.2.2.1.not_ge (disk V cornerWeights hv corner_sorted corner_scalar.1.2.1 hb)

#check two_column_sep
#print axioms two_column_sep
#print axioms full_arc
#print axioms disk
#print axioms no_corner
end Qutrit.U117

namespace Qutrit.U117
open Matrix
open scoped Matrix.Norms.Frobenius Real

theorem last_seven {x : Spec} (hx : Feasible x) (he : x 2 = x 8) : ASep x := by
  rcases (hx.2.1 8).eq_or_lt with h|h
  · exact singular hx h.symm
  let a := (x 8)⁻¹*x 0 - 1
  let b := (x 8)⁻¹*x 1 - 1
  have ha : b ≤ a := sub_le_sub (mul_le_mul_of_nonneg_left
    (hx.1 (by decide : (0 : Fin 9) ≤ 1)) (inv_pos.mpr h).le) le_rfl
  have hb : 0 ≤ b := by
    unfold b
    rw [sub_nonneg,← div_eq_inv_mul,le_div_iff₀ h,one_mul]
    exact hx.1 (by decide)
  have hnorm : (x 8)⁻¹ • x = arc a b := by
    funext i
    change (x 8)⁻¹ * x i = _
    by_cases hi : i = 0
    · subst i; simp [arc,a]
    by_cases hj : i = 1
    · subst i; simp [arc,b]
    have h1 : x i = x 8 := le_antisymm ((hx.1 (by omega : (2 : Fin 9) ≤ i)).trans_eq he)
      (hx.1 (Fin.le_last i))
    rw [h1,inv_mul_cancel₀ h.ne',arc, if_neg (show i.val ≠ 0 by omega),
      if_neg (show i.val ≠ 1 by omega)]
  have hp := hx.scale (inv_pos.mpr h).le
  rw [hnorm] at hp
  have hs := full_arc a b ha hb ((arc_feasible _ _ ha hb).mp hp)
  rw [← hnorm] at hs
  simpa only [smul_smul,mul_inv_cancel₀ h.ne',one_smul] using hs.scale h.le

theorem outside_after_arc :
    (¬ Problem) ↔ ∃ V w x, GridContact V w x ∧ Outside x ∧ Residual x ∧
      x 8 < x 2 ∧ 4*((negPart w 0)^2+(negPart w 1)^2) < 1 := by
  constructor
  · intro h
    obtain ⟨V,w,x,hg,ho,hr⟩ := outside_grid.mp h
    obtain ⟨hv,hw,h1,hcert,hx,hs,hn⟩ := hg
    have hz := ((normal_certificate_iff hx.1 hs h1).mp hn).2
    have hb := grid_strict hcert
    have hx2 : x 8 < x 2 := (hx.1.1 (by decide : (2 : Fin 9) ≤ 8)).lt_of_ne
      (fun he => strict_bad hx hv hb hz (last_seven hx.1 he.symm V hv))
    refine ⟨V,w,x,⟨hv,hw,h1,hcert,hx,hs,hn⟩,ho,hr,hx2,?_⟩
    obtain ⟨r,hr0,hrb⟩ := hb
    let m := negPart w 0
    let n := negPart w 1
    have hn0 : 0 ≤ n := le_max_left _ _
    have hmn : n ≤ m := max_le_max le_rfl (neg_le_neg (hw (by decide : (0 : Fin 9) ≤ 1)))
    have hd := disk V w hv hw h1 (by
      intro a b
      apply le_trans (hrb a b)
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sub_le_self _ hr0.le)
        (Complex.normSq_nonneg _))
    change 4*(m^2+n^2) < 1
    apply lt_of_le_of_ne hd
    intro hEq
    have hf := full_arc (4*m) (4*n) (by linarith) (by linarith) (by linarith)
    have hg' := (hf V hv).evaluate ((block_iff V _).mp hrb)
    rw [eval_orbit,exact_prices hv] at hg'
    change 0 ≤ price (arc (4*m) (4*n)) (fun i => w i - r) at hg'
    rw [arc_price] at hg'
    have ht : total (fun i => w i - r) = 1 - 9*r := by
      unfold total at *
      simp only [Finset.sum_sub_distrib,h1,Finset.sum_const, Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      norm_num
    have e0 : m*w 0 = -m^2 := mixed_min _ _
    have e1 : n*w 1 = -n^2 := mixed_min _ _
    rw [ht] at hg'
    linarith only [hEq,hg',e0,e1,hr0,mul_nonneg (hn0.trans hmn) hr0.le,mul_nonneg hn0 hr0.le]
  · rintro ⟨V,w,x,hg,_⟩
    exact grid_contact_iff.mpr ⟨V,w,x,hg⟩

#check last_seven
#print axioms last_seven
#print axioms outside_after_arc
end Qutrit.U117
