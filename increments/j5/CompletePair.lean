import BalancedPair
import SignedPlan
/-! Complete a supplied ordered pair to a full unitary frame. The same
frame fixes both the strong plane compression and the detection test. -/
noncomputable section
open Matrix WithLp
open scoped MatrixOrder ComplexOrder InnerProductSpace Real
namespace Qutrit.U171
open U711 U117 Wick

theorem extend_pair {x y : Ket} (h : U711.Pair x y) :
    ∃ V : Frame, Unitary V ∧ V.col 8 = x ∧ V.col 0 = y := by
  let f : Fin 9 → Ket := fun i => if i = 8 then x else y
  let S : Set (Fin 9) := {8,0}
  let z : Fin 9 → EuclideanSpace ℂ Ix := fun i => toLp 2 (f i)
  have ho : Orthonormal ℂ (S.domRestrict z) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    change star (f i.val) ⬝ᵥ f j.val = _
    rcases i with ⟨i,hi⟩
    rcases j with ⟨j,hj⟩
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp [f,h.first,h.second,h.orth,h.reverse,Subtype.ext_iff,Fin.ext_iff]
  obtain ⟨B,hB⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Ix] : Module.finrank ℂ (EuclideanSpace ℂ Ix) = Fintype.card (Fin 9))
  let V : Frame := Matrix.of fun i j => B j i
  have hv : Vᴴ*V = 1 := by
    ext i j
    rw [← overlap_matrix,one_apply]
    have he := orthonormal_iff_ite.mp B.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at he
    exact he
  refine ⟨V,⟨hv,(Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by decide))).mp hv⟩,?_,?_⟩
  · change (B 8).ofLp = x
    rw [hB 8 (by simp [S])]
    simp [z,f]
  · change (B 0).ofLp = y
    rw [hB 0 (by simp [S])]
    simp [z,f]

def boundarySpec (b : ℝ) : Spec :=
  fun i => if i = 0 then 1+2*b else if i = 8 then b^2 else 1

theorem signed_feasible {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1) :
    Feasible (boundarySpec b) := by
  have hb2 : b^2 ≤ 1 := by nlinarith
  have h : (H (boundarySpec b) 5 6).PosSemidef := by
    apply (psd_iff (H_symm ..)).mpr
    intro z
    have he : quad (H (boundarySpec b) 5 6) z =
        2*(b*z 0-z 1)^2 + 2*z 2^2 := by
      norm_num [quad,H,boundarySpec,dotProduct,mulVec,Fin.sum_univ_succ,Fin.ext_iff]
      ring!
    change 0 ≤ quad _ _
    rw [he]
    positivity
  have he : H (boundarySpec b) 6 5 = H (boundarySpec b) 5 6 :=
    by norm_num [H,boundarySpec,Fin.ext_iff]
  refine ⟨?_,?_,h,he.symm ▸ h⟩
  · apply sorted <;> norm_num [boundarySpec,Fin.ext_iff] <;> nlinarith [abs_of_nonneg hb]
  · intro i; unfold boundarySpec; split_ifs <;> positivity

def target (b : ℝ) (x y : Ket) := 1 - mark2 (1-b^2) (-(2*b)) x y

theorem signed_orbit {V : Frame} (hv : Unitary V) (b : ℝ) :
    orbit V (boundarySpec b) = target b (V.col 8) (V.col 0) := by
  rw [expansion]
  have he (i : Fin 9) : boundarySpec b i =
      1 - ((if i = 8 then 1-b^2 else 0)+(if i = 0 then -(2*b) else 0)) := by
    fin_cases i <;> norm_num [boundarySpec,Fin.ext_iff]
  simp_rw [he,sub_smul,one_smul,add_smul,ite_smul,zero_smul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [full_frame hv]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

theorem signed_ppt {x y : Ket} (h : U711.Pair x y) {b : ℝ}
    (hb : 0 ≤ b) (ht : b ≤ 1) : (revA (target b x y)).PosSemidef := by
  obtain ⟨V,hv,rfl,rfl⟩ := extend_pair h
  rw [← signed_orbit hv]
  exact sufficient_tests (signed_feasible hb ht) V hv

def embedPlane (z : PlaneVec) : Ket := Zeta2.joinRows z 0

theorem embed_pair {x y : PlaneVec} (h : U711.Pair x y) :
    U711.Pair (embedPlane x) (embedPlane y) := by
  constructor <;> simp [embedPlane,Zeta2.join_dot,h.first,h.second,h.orth]

def slot (i : Plane) : Ix := (i.1.castSucc,i.2)

theorem slot_embed (x : PlaneVec) (i : Plane) : embedPlane x (slot i) = x i := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> rfl

theorem plane_ppt {x y : PlaneVec} (h : U711.Pair x y) {b : ℝ} (hb : 0 ≤ b) (ht : b ≤ 1) :
    (rev (1 - mark2 (1-b^2) (-(2*b)) x y)).PosSemidef := by
  let Z := target b (embedPlane x) (embedPlane y)
  have hh := (signed_ppt (embed_pair h) hb ht).submatrix slot
  have he : (revA Z).submatrix slot slot = rev (1 - mark2 (1-b^2) (-(2*b)) x y) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    change Z (slot (k,j)) (slot (i,l)) = (1 - mark2 (1-b^2) (-(2*b)) x y) (k,j) (i,l)
    simp only [Z,target,mark2,mark,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      vecMulVec_apply,Pi.star_apply,slot_embed,one_apply]
    simp [slot]
  rw [← he]; exact hh

#print axioms extend_pair
#print axioms signed_feasible
#print axioms plane_ppt
end Qutrit.U171
