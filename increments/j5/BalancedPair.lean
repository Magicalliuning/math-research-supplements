import AdaptRows
import BalancedRow

/-! Find the distinguished row before applying either weight, then
split both columns using the same scalar a. Both endpoint cases are
included by extending the zero pair with coordinate vectors. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate Real
namespace Qutrit.U711
open U117

def reshape (x : Ket) : RowOp := Matrix.of fun i j => x (j,i)

theorem reshape_gram (x y : Ket) :
    ((reshape x)ᴴ * reshape y).trace = star x ⬝ᵥ y := by
  simp [reshape,Matrix.trace,Matrix.mul_apply,dotProduct,Fintype.sum_prod_type]

theorem unit_row (v : LocalVec) (hv : star v ⬝ᵥ v = 1) :
    ∃ U : RowOp, IsFrame U ∧ U.row 2 = v := by
  let z := fun i : Tri => if i = 2 then v else (0 : LocalVec)
  have ho : OrthRows z := by
    intro i j hij
    unfold z ip
    split_ifs <;> simp_all
  obtain ⟨f,hf,he⟩ := Schmidt.normalized_rows z ho
  let U := Matrix.of f
  have h : U * Uᴴ = 1 := by
    ext i j
    have hi := hf j i
    rw [ip,dotProduct_comm] at hi
    simpa only [Matrix.mul_apply,U,of_apply,conjTranspose_apply,one_apply,
      dotProduct,Pi.star_apply,eq_comm (a:=j) (b:=i)] using hi
  have ht : weight v = 1 := by
    have h1 := ip_weight v
    change (star v ⬝ᵥ v) = _ at h1
    rw [hv] at h1
    exact_mod_cast h1.symm
  have h2 : v = f 2 := by simpa [z,ht] using he 2
  exact ⟨U,⟨(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h,h⟩,h2.symm⟩

def sliceLast (x : Ket) : LocalVec := Zeta2.strand x 2

theorem moved_last {U : RowOp} {v : LocalVec} (hu : U.row 2 = v) (x : Ket) :
    sliceLast (Zeta2.move U x) = reshape x *ᵥ v := by
  funext i
  rw [sliceLast,Zeta2.strand,Zeta2.move_apply,← hu]
  simp [reshape,mulVec,dotProduct,mul_comm]

theorem balanced {X Y : Ket} (h : Pair X Y) :
    ∃ (U : RowOp) (a : ℝ), IsFrame U ∧ 0 ≤ a ∧ a ≤ 1 ∧
      star (sliceLast (Zeta2.move U X)) ⬝ᵥ sliceLast (Zeta2.move U X) = a ∧
      star (sliceLast (Zeta2.move U Y)) ⬝ᵥ sliceLast (Zeta2.move U Y) = a ∧
      star (sliceLast (Zeta2.move U X)) ⬝ᵥ sliceLast (Zeta2.move U Y) = 0 := by
  obtain ⟨v,a,hv,ha,ht,hx,hy,hxy⟩ := Neutral.balance (reshape X) (reshape Y)
    ((reshape_gram ..).trans h.first) ((reshape_gram ..).trans h.second)
    ((reshape_gram ..).trans h.orth)
  obtain ⟨U,hu,he⟩ := unit_row v hv
  exact ⟨U,a,hu,ha,ht,by rw [moved_last he]; exact hx,by rw [moved_last he]; exact hy,
    by rw [moved_last he,moved_last he];exact hxy⟩

theorem normalize_pair {I : Type} [Fintype I] [DecidableEq I]
    (i j : I) (hij : i ≠ j) {x y : I → ℂ} {a : ℝ}
    (ha : 0 ≤ a) (hx : star x ⬝ᵥ x = (a : ℂ)) (hy : star y ⬝ᵥ y = (a : ℂ))
    (hxy : star x ⬝ᵥ y = 0) :
    ∃ u v, Pair u v ∧ √a • u = x ∧ √a • v = y := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,Complex.ofReal_zero] at hx hy
    have hx' : x = 0 := dotProduct_star_self_eq_zero.mp hx
    have hy' : y = 0 := dotProduct_star_self_eq_zero.mp hy
    refine ⟨Pi.single i 1,Pi.single j 1,⟨by simp,by simp,?_⟩,by simp [← h,hx'],by simp [← h,hy']⟩
    simp [Ne.symm hij]
  obtain ⟨u,v,hu,hv,huv,he,hf⟩ := Zeta2.orthogonal_normalize h h hx hy hxy
  exact ⟨u,v,⟨hu,hv,huv⟩,he,hf⟩

theorem dot_split (X Y : Ket) :
    star (Zeta2.upperRows X) ⬝ᵥ Zeta2.upperRows Y + star (sliceLast X) ⬝ᵥ sliceLast Y =
      star X ⬝ᵥ Y := by
  rw [← Zeta2.join_dot,sliceLast,sliceLast,Zeta2.join_upper,Zeta2.join_upper]

theorem prepared {X Y : Ket} (h : Pair X Y) :
    ∃ (U : RowOp) (a : ℝ) (x y : PlaneVec) (u v : LocalVec),
      IsFrame U ∧ 0 ≤ a ∧ a ≤ 1 ∧ Pair x y ∧ Pair u v ∧
      Zeta2.move U X = actual a x u ∧ Zeta2.move U Y = actual a y v := by
  obtain ⟨U,a,hu,ha,ht,hx,hy,hxy⟩ := balanced h
  let L := Zeta2.move U X
  let R := Zeta2.move U Y
  have hh : Pair L R := pair_move hu h
  have he : star (Zeta2.upperRows L) ⬝ᵥ Zeta2.upperRows L = ((1-a : ℝ) : ℂ) := by
    rw [eq_sub_iff_add_eq.mpr (dot_split L L),hh.first,hx];push_cast; rfl
  have hf : star (Zeta2.upperRows R) ⬝ᵥ Zeta2.upperRows R = ((1-a : ℝ) : ℂ) := by
    rw [eq_sub_iff_add_eq.mpr (dot_split R R),hh.second,hy];push_cast; rfl
  have hg : star (Zeta2.upperRows L) ⬝ᵥ Zeta2.upperRows R = 0 := by
    rw [eq_sub_iff_add_eq.mpr (dot_split L R),hh.orth,hxy,sub_zero]
  obtain ⟨x,y,h1,h2,h3⟩ := normalize_pair (0,0) (1,0) (by decide) (sub_nonneg.mpr ht) he hf hg
  obtain ⟨u,v,h4,h5,h6⟩ := normalize_pair 0 1 (by decide) ha hx hy hxy
  refine ⟨U,a,x,y,u,v,hu,ha,ht,h1,h4,?_,?_⟩
  · rw [actual,h2,h5]; exact (Zeta2.join_upper L).symm
  · rw [actual,h3,h6]; exact (Zeta2.join_upper R).symm

theorem boundary {X Y : Ket} (h : Pair X Y) {b : ℝ} (hb : 0 < b)
    (ht : 2*b ≤ 1-b^2) : Sep (1-mark2 (1-b^2) (2*b) X Y) := by
  obtain ⟨U,a,x,y,u,v,hu,ha,ht',h1,h2,h3,h4⟩ := prepared h
  have hs := made_sep (Range.mk ha ht' hb ht) h1 h2
  rw [made,← h3,← h4] at hs
  have hh := row_sep Uᴴ hs
  rw [row_sub,Zeta2.rowMap_unit (inverse_iso hu).2,row_mark,Zeta2.move_back hu.1,Zeta2.move_back hu.1] at hh
  exact hh

#check boundary
#print axioms balanced
#print axioms prepared
#print axioms boundary
end Qutrit.U711
