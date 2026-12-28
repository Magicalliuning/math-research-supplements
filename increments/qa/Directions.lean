import Axial
noncomputable section
namespace Paired.High
open Module Finset Submodule
open scoped RealInnerProductSpace
variable {d m : ℕ}
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
abbrev Index (d m : ℕ) := Fin d ⊕ Fin m
abbrev Floor (d m : ℕ) := Index d m × Bool
def axis (d : ℕ) : Space d := EuclideanSpace.single 0 1
def e (i : Fin d) : Space d := EuclideanSpace.single i.succ 1

theorem axes (i j : Fin d) : ⟪e i,e j⟫ = if i = j then 1 else 0 := by
  simp [e,EuclideanSpace.inner_single_left]

@[simp] theorem e_ne (i : Fin d) : e i ≠ 0 := by
  have h := axes i i; rw [if_pos rfl] at h; intro q; simp [q] at h

theorem free_axes (d : ℕ) : LinearIndependent ℝ (e (d:=d)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro b eq i
  apply extract_coeff e (fun i => innerₗ _ (e i)) _ b i
  · rw [eq,map_zero]
  · change ⟪e i,e i⟫ ≠ 0; rw [axes,if_pos rfl];norm_num
  · intro i j ij; change ⟪e i,e j⟫ = 0; simp [axes,ij]

theorem axis_zero (i : Fin d) : ⟪e i,axis d⟫ = 0 := by
  simp [axis,e,EuclideanSpace.inner_single_left]

def ray (a b : Fin d) : Index d m → Space d :=
  Sum.elim e (fun j => e a + (num j : ℝ) • e b)

theorem ray_zero (a b : Fin d) (i : Index d m) : ⟪ray a b i,axis d⟫ = 0 := by
  cases i <;> simp [ray,axis_zero,inner_add_left,real_inner_smul_left]

theorem ray_ne {a b : Fin d} (ab : a ≠ b) (i : Index d m) : ray a b i ≠ 0 := by
  intro eq
  rcases i with i|j
  · have q := congrArg (fun v => ⟪e i,v⟫) eq
    simp [ray] at q
  · have q := congrArg (fun v => ⟪e a,v⟫) eq
    simp [ray,axes,inner_add_right,inner_smul_right,ab] at q

theorem apart_ray {a b : Fin d} (ab : a ≠ b) {i : Fin d} {j : Fin m} {r s : ℝ}
    (hs : s ≠ 0) (q : r • e i = s • (e a + (num j : ℝ) • e b)) : False := by
  have p := congrArg (fun v => ⟪e a,v⟫) q
  have t := congrArg (fun v => ⟪e b,v⟫) q
  by_cases ai : a = i
  · subst i
    have u : (num j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (num_pos j).ne'
    simp [inner_smul_right,inner_add_right,axes,Ne.symm ab,hs,u] at t
  · simp [inner_smul_right,inner_add_right,axes,ab,ai,hs] at p

theorem distinguish {a b : Fin d} (ab : a ≠ b) {i j : Index d m} {r s : ℝ}
    (hr : r ≠ 0) (hs : s ≠ 0) (q : r • ray a b i = s • ray a b j) : i = j := by
  rcases i with i|i <;> rcases j with j|j
  · by_contra ij
    have p := congrArg (fun v => ⟪e i,v⟫) q
    simp [ray,axes,inner_smul_right,hr,show i ≠ j from fun z => ij (congrArg Sum.inl z)] at p
  · exact (apart_ray (j:=j) (i:=i) ab hs q).elim
  · exact (apart_ray (j:=i) (i:=j) ab hr q.symm).elim
  · have p := congrArg (fun v => ⟪e a,v⟫) q
    have t := congrArg (fun v => ⟪e b,v⟫) q
    simp [ray,axes,inner_add_right,inner_smul_right,ab,Ne.symm ab] at p t
    rw [p] at t
    simp [e] at t
    exact congrArg Sum.inr (num_inj (t.resolve_right hs))

def factor (a b : Fin d) (i : Index d m) :=
  Real.sqrt (rad (Floor d m)) / ‖ray a b i‖
def ground (a b : Fin d) (i : Floor d m) :=
  (if i.2 then -(factor a b i.1) else factor a b i.1) • ray a b i.1

theorem site_count (d m : ℕ) : Fintype.card (Sites (Floor d m)) = (d+m)*2+2 := by
  simp [Sites,Floor,Index,Fintype.card_sum,Fintype.card_prod]

theorem factor_pos {a b : Fin d} (ab : a ≠ b) (d2 : 2 ≤ d) (i : Index d m) :
    0 < factor a b i := by
  have p : 6 ≤ sz (Sites (Floor d m)) := by
    unfold sz
    exact_mod_cast (show 6 ≤ Fintype.card (Sites (Floor d m)) by rw [site_count]; omega)
  have w : 0 < rad (Floor d m) := by
    rw [rad,sub_pos]
    exact (div_lt_iff₀ (by linarith : (0:ℝ)<sz (Sites (Floor d m)))).mpr (by linarith)
  exact div_pos (Real.sqrt_pos_of_pos w) (norm_pos_iff.mpr (ray_ne ab i))

theorem ground_data {a b : Fin d} (ab : a ≠ b) (d2 : 2 ≤ d) :
    BaseData (ground (m:=m) a b) (axis d) := by
  have h (i : Index d m) (s : Bool) :
      (if s then -(factor a b i) else factor a b i) ≠ 0 := by
    cases s <;> simp [(factor_pos ab d2 i).ne']
  constructor
  · rintro ⟨i,s⟩ ⟨j,t⟩ eq
    have ij : i = j := distinguish ab (h i s) (h j t) eq
    subst j
    have u := smul_left_injective ℝ (ray_ne ab i) eq
    have q := factor_pos ab d2 i
    cases s <;> cases t <;> first | rfl | (simp at u; linarith)
  · rw [Fintype.sum_prod_type]
    simp [ground]
  · simp [axis]
  · intro i
    rw [ground,real_inner_smul_left,ray_zero,mul_zero]
  · rintro ⟨i,s⟩
    have p : 0 < Real.sqrt (rad (Floor d m)) :=
      (div_pos_iff_of_pos_right (norm_pos_iff.mpr (ray_ne ab i))).mp (factor_pos ab d2 i)
    have l := Real.sqrt_pos.mp p
    cases s <;> simp [ground,norm_smul,Real.norm_eq_abs,
      factor,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (ray_ne ab i)),Real.sq_sqrt l.le]
end Paired.High
