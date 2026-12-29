import Mixture
/-! Division-free orthogonalization. The input can be arbitrary, including
dependent vectors. Positivity of the final squared lengths will be imposed
separately. All operations before normalization are polynomial in real
and imaginary parts. -/
noncomputable section
open Matrix
open scoped ComplexConjugate Real
namespace Qutrit.Exact

abbrev Columns := Fin 9 → Ket

def pivot (v z : Ket) : Ket := overlap v v • z - overlap v z • v

def stage (k : Fin 9) (f : Columns) : Columns :=
  fun j => if k < j then pivot (f k) (f j) else f j

def chain (f : Columns) : ℕ → Columns
  | 0 => f
  | n+1 => if h : n < 9 then stage ⟨n,h⟩ (chain f n) else chain f n

def project (f : Columns) : Columns := chain f 9

theorem pivot_zero (v z : Ket) : overlap v (pivot v z) = 0 := by
  simp [overlap,pivot,dotProduct_sub,dotProduct_smul,mul_comm]

theorem pivot_preserve {x v z : Ket} (hv : overlap x v = 0) (hz : overlap x z = 0) :
    overlap x (pivot v z) = 0 := by
  unfold overlap at *
  simp [pivot,dotProduct_sub,dotProduct_smul,hv,hz]

theorem chain_orthogonal (f : Columns) (n : ℕ) (i j : Fin 9) (hij : i < j) (hi : i.val < n) :
    overlap (chain f n i) (chain f n j) = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases hn : n < 9
    · let k : Fin 9 := ⟨n,hn⟩
      have hk : ¬ k < i := not_lt.mpr (show i.val ≤ n from Nat.le_of_lt_succ hi)
      rw [chain,dif_pos hn]
      change overlap (stage k _ i) (stage k _ j) = 0
      simp only [stage,if_neg hk]
      by_cases he : i = k
      · subst i
        rw [if_pos hij]
        exact pivot_zero _ _
      have hik : i < k := lt_of_le_of_ne (not_lt.mp hk) he
      by_cases hj : k < j
      · rw [if_pos hj]
        apply pivot_preserve
        · exact ih k hik hik
        · exact ih j hij hik
      rw [if_neg hj]
      exact ih j hij hik
    · rw [chain,dif_neg hn]; exact ih j hij (by omega)

theorem projected_orthogonal (f : Columns) {i j : Fin 9} (h : i ≠ j) :
    overlap (project f i) (project f j) = 0 := by
  rcases h.lt_or_gt with h|h
  · exact chain_orthogonal _ _ _ _ h i.isLt
  · have hs (v z : Ket) : overlap v z = conj (overlap z v) := by
      simp [overlap,dotProduct,map_sum,mul_comm]
    rw [hs,project,chain_orthogonal _ _ _ _ h j.isLt,map_zero]

theorem continuous_chain (n : ℕ) : Continuous (fun f => chain f n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    by_cases hn : n < 9
    · simp only [chain,dif_pos hn]
      apply continuous_pi
      intro j
      unfold stage
      split
      · unfold pivot overlap dotProduct
        fun_prop
      · exact (continuous_apply _).comp ih
    · simpa only [chain,dif_neg hn] using ih

theorem project_fixed {U : Frame} (hu : Unitary U) : project U.col = U.col := by
  have h (n : ℕ) : chain U.col n = U.col := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [chain,ih]
      split
      · funext j
        unfold stage
        split
        next h => simp [pivot,overlap_matrix,hu.1,one_apply_ne h.ne]
        · rfl
      · rfl
  exact h 9

def size (f : Columns) : Spec := fun i => (overlap (f i) (f i)).re

theorem size_fixed {U : Frame} (hu : Unitary U) : size U.col = 1 := by
  funext i
  simp [size,overlap_matrix,hu.1]

def normalize (f : Columns) : Frame :=
  Matrix.of fun i j => ((√(size f j))⁻¹ • f j) i

theorem norm_ip (f : Columns) (i : Fin 9) : overlap (f i) (f i) = (size f i : ℂ) := by
  have h := U117.sqLen_dot (f i)
  unfold size overlap
  rw [h,Complex.ofReal_re]

theorem unit_project {f : Columns} (hp : ∀ i, 0 < size (project f) i) :
    Unitary (normalize (project f)) := by
  let g := project f
  have h : (normalize g)ᴴ * normalize g = 1 := by
    ext i j
    rw [← overlap_matrix,one_apply]
    change overlap ((√(size g i))⁻¹ • g i) ((√(size g j))⁻¹ • g j) = _
    by_cases he : i = j
    · subst j; rw [if_pos rfl]
      exact (Zeta2.unit_normalize (hp i) (norm_ip g i)).1
    · have hh : overlap (g i) (g j) = 0 := projected_orthogonal _ he
      unfold overlap at *
      rw [if_neg he,star_smul,smul_dotProduct,dotProduct_smul,hh,smul_zero,smul_zero]
  exact ⟨h,Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by decide)) |>.mp h⟩

def assemble (f : Columns) (w : Spec) : Op := ∑ i, w i • outer (f i)

theorem norm_orbit {f : Columns} (hp : ∀ i, 0 < size f i) (w : Spec) :
    orbit (normalize f) (w * size f) = assemble f w := by
  rw [expansion,assemble]
  apply Finset.sum_congr rfl
  intro i _
  have hx : √(size f i) • (normalize f).col i = f i :=
    (Zeta2.unit_normalize (hp i) (norm_ip f i)).2
  have he : outer (f i) = size f i • outer ((normalize f).col i) := by
    conv_lhs => rw [← hx]
    exact (U117.mark_scale _ _).trans (by rw [Real.sq_sqrt (hp i).le]; rfl)
  rw [he,smul_smul]; rfl

#print axioms projected_orthogonal
#print axioms continuous_chain
#print axioms unit_project
#print axioms norm_orbit
end Qutrit.Exact
