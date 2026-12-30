import RationalChecker

/-! A directly supplied Gaussian rational orthogonal frame can be checked
without running the polynomial completion procedure. Its columns need
not have unit norm. -/
open Matrix
namespace Qutrit.Exact

def Aligned (f : QCols) : Prop :=
  ∀ i j, i ≠ j → innerQ (f i) (f j) = 0

instance (f : QCols) : Decidable (Aligned f) := by unfold Aligned; infer_instance

theorem aligned_iff (f : QCols) :
    Aligned f ↔ ∀ i j, i ≠ j → overlap (columns f i) (columns f j) = 0 := by
  have he (x : Gauss) : x = 0 ↔ embed x = 0 := by
    constructor
    · rintro rfl
      apply Complex.ext <;> simp
    · intro h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [embed_re,embed_im,Complex.zero_re,Complex.zero_im] at h1 h2
      apply Prod.ext
      · exact_mod_cast h1
      · exact_mod_cast h2
  simp only [Aligned,he,embed_inner,columns]

theorem aligned_project (f : QCols) : Aligned (projectQ f) := by
  rw [aligned_iff,embed_project]
  exact fun _ _ h => projected_orthogonal (columns f) h

theorem aligned_unit {f : QCols} (ha : Aligned f) (hp : ∀ i, 0 < (sizeQ f) i) :
    Unitary (normalize (columns f)) := by
  let g := columns f
  have hpos (i : Fin 9) : 0 < size g i := by
    rw [show size g = cast (sizeQ f) from (embed_size f).symm]
    unfold cast
    exact_mod_cast hp i
  have h : (normalize g)ᴴ * normalize g = 1 := by
    ext i j
    rw [← overlap_matrix,one_apply]
    change overlap ((Real.sqrt (size g i))⁻¹ • g i) ((Real.sqrt (size g j))⁻¹ • g j) = _
    by_cases he : i = j
    · subst j; rw [if_pos rfl]
      exact (Zeta2.unit_normalize (hpos i) (norm_ip g i)).1
    · have hh : overlap (g i) (g j) = 0 := (aligned_iff _).mp ha i j he
      unfold overlap at *
      rw [if_neg he,star_smul,smul_dotProduct,dotProduct_smul,hh,smul_zero,smul_zero]
  exact ⟨h,Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by decide)) |>.mp h⟩

def stateQ (q : Data) := q.2.1 * sizeQ q.1
def witnessQ (q : Data) := q.2.2 * sizeQ q.1
def prepareQ (q : Data) : Data := (projectQ q.1,q.2)

def Basic (q : Data) : Prop :=
  (∀ i, 0 < sizeQ q.1 i) ∧ StrictQ (stateQ q) ∧ priceQ (stateQ q) (witnessQ q) < 0

instance (q : Data) : Decidable (Basic q) := by
  unfold Basic StrictQ passQ minorsQ
  infer_instance

def Ready (q : Data) (n : ℕ) : Prop :=
  2 ≤ n ∧ Aligned q.1 ∧ Basic q ∧ MeshQ q.1 q.2.2 n

theorem ready_of_check {q : Data} {n : ℕ} (h : check q n = true) : Ready (prepareQ q) n := by
  have he : 2 ≤ n ∧ BaseQ q ∧ MeshQ (projectQ q.1) q.2.2 n := by
    rw [check_form] at h
    split_ifs at h; simp_all
  exact ⟨he.1,aligned_project _,he.2⟩

theorem ready_frame {q : Data} {n : ℕ} (h : Ready q n) :
    let U := normalize (columns q.1)
    Unitary U ∧ StrictSpec (cast (stateQ q)) ∧ Block U (cast (witnessQ q)) ∧
      price (cast (stateQ q)) (cast (witnessQ q)) < 0 := by
  obtain ⟨hn,ha,⟨hp,hs,hh⟩,hm⟩ := h
  refine ⟨aligned_unit ha hp,(strict_cast _).mp hs,?_,?_⟩
  · apply (block_iff _ _).mpr
    have hpos (i : Fin 9) : 0 < size (columns q.1) i := by
      rw [← embed_size,cast]
      exact_mod_cast hp i
    rw [witnessQ,cast_mul,embed_size,norm_orbit hpos]
    exact mesh_sound hn ((mesh_cast ..).mp hm)
  · rw [← price_cast]
    exact_mod_cast hh

theorem ready_iff :
    (¬ DensityQuestion) ↔ ∃ q : Data, ∃ n : ℕ, Ready q n := by
  constructor
  · intro h
    obtain ⟨q,n,hq⟩ := failure_iff.mp h
    exact ⟨_,_,ready_of_check hq⟩
  · rintro ⟨q,n,hq⟩
    rw [density_equivalence,physical_iff]
    obtain ⟨hu,hx,hb,hh⟩ := ready_frame hq
    exact fun h => returns_bad hu hb hh (homogeneous.mp h _ (strict_feasible hx) _ hu)

#print axioms aligned_unit
#print axioms ready_frame
#print axioms ready_iff
end Qutrit.Exact
