import ChannelTest
import RowTransport

/-! Move an allowed budget and the corresponding test together. No
interchange of quantifiers over frames and directions is required. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate Real
namespace Qutrit.U711
open U117

theorem row_action {I : Type} [Fintype I] [DecidableEq I] {U : SqM I}
    (h : IsFrame U) (T : SqM (I × Fin 3)) (a : ℝ) :
    Zeta2.rowMap U (a • (1 : SqM (I × Fin 3)) - T) = a • (1 : SqM (I × Fin 3)) - Zeta2.rowMap U T := by
  rw [row_sub,Zeta2.rowMap_scale,Zeta2.rowMap_unit h.2]

theorem transport_rev (U : Axis) (M : Two) :
    rev (Zeta2.rowMap U M) = Zeta2.rowMap (mirror U) (rev M) := Zeta2.pt_rowMap U M

theorem transform_actual (a : ℝ) (U : Axis) (x : PlaneVec) (u : LocalVec) :
    Zeta2.move (Zeta2.extendPair U) (actual a x u) = actual a (Zeta2.move U x) u := by
  rw [actual,actual,Zeta2.move_join]
  have he : Zeta2.move U (√(1-a) • x) = √(1-a) • Zeta2.move U x := by
    unfold Zeta2.move; rw [mulVec_smul]
  rw [he]

theorem transform_made {U : Axis} (h : IsFrame U) (a b : ℝ) (x y : PlaneVec)
    (u v : LocalVec) :
    Zeta2.rowMap (Zeta2.extendPair U) (made a b x y u v) =
      made a b (Zeta2.move U x) (Zeta2.move U y) u v := by
  rw [made,made,row_sub,Zeta2.rowMap_unit (extended_iso h).2,row_mark,
    transform_actual,transform_actual]

theorem Allow.transform {T : Op} {K Q : Two} {A s : ℝ} (hk : Allow T Q A s K)
    {U : Axis} (h : IsFrame U) :
    Allow (Zeta2.rowMap (Zeta2.extendPair U) T) (Zeta2.rowMap U Q) A s (Zeta2.rowMap U K) := by
  obtain ⟨hp,h1,h2,hs⟩ := hk
  refine ⟨hp.mul_mul_conjTranspose_same _,?_,?_,?_⟩
  · rw [← row_action h]
    exact h1.mul_mul_conjTranspose_same _
  · rw [transport_rev,← row_action (mirror_iso h)]
    exact h2.mul_mul_conjTranspose_same _
  have he := row_sep (Zeta2.extendPair U) hs
  rw [row_sub,map_include,row_sub,row_sub,Zeta2.rowMap_unit h.2,Zeta2.rowMap_scale] at he
  exact he

theorem transport_test {a b : ℝ} {x y : PlaneVec} {u v : LocalVec} {z : PlaneVec}
    {U : Axis} (h : IsFrame U) (hd : Directional (made a b x y u v) x y a b z) :
    Directional (made a b (Zeta2.move U x) (Zeta2.move U y) u v)
      (Zeta2.move U x) (Zeta2.move U y) a b (Zeta2.move (mirror U) z) := by
  obtain ⟨K,hk,he⟩ := hd
  have hp := hk.transform h
  rw [transform_made h,planeMark,row_mark] at hp
  refine ⟨_,hp,?_⟩
  rw [planeMark,← row_mark,transport_rev,transport_rev,
    eval_move (mirror_iso h),eval_move (mirror_iso h)]
  exact he

theorem canonical_test (U : Axis) (p q : ℝ) (m n : LocalVec) :
    Zeta2.move U (twoTest p q m n) =
      Zeta2.tensorCol (U.col 0) (√p • m) + Zeta2.tensorCol (U.col 1) (√q • n) := by
  funext ⟨i,j⟩
  rw [Zeta2.move_apply]
  simp [twoTest,singleRow,Zeta2.tensorCol,Fin.sum_univ_two]

theorem direction_ordered {a b p q : ℝ} {x y : PlaneVec} {u v m n : LocalVec}
    (h : Range a b) (hx : Pair x y) (hw : Pair u v) (hm : Pair m n)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : q ≤ p) (hs : p+q = 1)
    {U : Axis} (hu : IsFrame U) :
    Directional (made a b x y u v) x y a b (Zeta2.move U (twoTest p q m n)) := by
  have hi := inverse_iso (mirror_iso hu)
  have he := transport_test (mirror_iso hu) (adapted h (pair_move hi hx) hw hm hp hq hpq hs)
  rwa [mirror_twice,Zeta2.move_inverse (mirror_iso hu).2,Zeta2.move_inverse (mirror_iso hu).2] at he

theorem direction_all {a b : ℝ} {x y : PlaneVec} {u v : LocalVec}
    (h : Range a b) (hx : Pair x y) (hw : Pair u v) :
    ∀ z ∈ Ray.unitSet Plane, Directional (made a b x y u v) x y a b z := by
  intro z hz
  rcases Zeta2.schmidt_columns z (Ray.unit_dot hz) with he|⟨U,m,n,p,q,hu,hu',hm,hn,hmn,he,hp,hq,hs,_⟩
  · obtain ⟨k,l,_,_,_,_,hK⟩ := allow_diag hw h hx
    exact dir_product hz he ⟨_,hK⟩ hx h.a1 h.b0.le h.lim
  have hU : IsFrame U := ⟨hu,hu'⟩
  have hmn' : Pair m n := ⟨hm,hn,hmn⟩
  have hz' : z = Zeta2.move U (twoTest p q m n) := he.trans (canonical_test ..).symm
  rw [hz']
  rcases le_total q p with hqp|hqp
  · exact direction_ordered h hx hw hmn' hp.le hq.le hqp hs hU
  let S := Zeta2.interchange
  have hi : Sᴴ * S = 1 := Zeta2.interchange_iso
  have heq : Zeta2.move S (twoTest q p n m) = twoTest p q m n := by
    funext ⟨i,j⟩
    rw [Zeta2.move_apply]
    fin_cases i <;> simp [S,Zeta2.interchange,twoTest,singleRow,Fin.sum_univ_two]
  have hsi : (U*S)ᴴ * (U*S) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,one_mul,hi]
  have hUS : IsFrame (U*S) := ⟨hsi,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hsi⟩
  have hd := direction_ordered h hx hw (show Pair n m from ⟨hn,hm,hmn'.reverse⟩)
    hq.le hp.le hqp (by linarith) hUS
  rwa [← Zeta2.move_comp,heq] at hd

theorem made_sep {a b : ℝ} {x y : PlaneVec} {u v : LocalVec}
    (h : Range a b) (hx : Pair x y) (hw : Pair u v) :
    Sep (made a b x y u v) :=
  plane_suffices hx h.a1 h.b0.le h.lim (direction_all h hx hw)

#print axioms transport_test
#print axioms direction_all
#print axioms made_sep
end Qutrit.U711
