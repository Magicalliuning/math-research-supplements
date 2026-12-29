import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2

/-! Assignment covers and their sparse alternatives.
The verification interface follows OpenAI, group 380,
OAI/Optimization/LinearProgramming/Specification.lean, revision 0364b3e06d1c.
Here the indices are arbitrary finite types and the field is ℚ. We use the
certificate format only, and construct the witnesses from the assignment
duality lemma for the Delacorte reduction. -/
noncomputable section
namespace DelacorteSparse
open Finset Matrix
open scoped Classical
open OMA.R_oeis_a261177_R1_H1_R1_H4_R2

variable {P R U V : Type} [Fintype P] [Fintype R] [Fintype U] [Fintype V]

def suppSize (y : U → ℚ) := (univ.filter (fun i => y i ≠ 0)).card

def Certificate (A : Matrix U V ℚ) (b y : U → ℚ) : Prop :=
  0 ≤ y ∧ A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y < 0 ∧ suppSize y ≤ A.rank + 1

theorem weak (A : Matrix U V ℚ) (b y : U → ℚ) (x : V → ℚ)
    (feas : A *ᵥ x ≤ b) (nn : 0 ≤ y) :
    (A.transpose *ᵥ y) ⬝ᵥ x ≤ b ⬝ᵥ y := by
  rw [Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec,dotProduct_comm b y]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (feas i) (nn i))

theorem impossible {A : Matrix U V ℚ} {b y : U → ℚ}
    (c : Certificate A b y) (x : V → ℚ) : ¬ A *ᵥ x ≤ b := by
  intro f
  have t := weak A b y x f c.1
  rw [c.2.1,zero_dotProduct] at t
  exact c.2.2.1.not_ge t

abbrev Row (P R : Type) := Option (P × R)
abbrev Col (P R : Type) := P ⊕ R

def entry (z : P × R) : Col P R → ℚ
  | .inl i => if z.1 = i then 1 else 0
  | .inr j => if z.2 = j then 1 else 0

def base (P R : Type) : Matrix (P × R) (Col P R) ℚ := Matrix.of entry

def array (P R : Type) : Matrix (Row P R) (Col P R) ℚ :=
  Matrix.of (fun i v => match i with
    | none => -1
    | some z => entry z v)

def rhs (w : P → R → ℤ) (t : ℚ) : Row P R → ℚ
  | none => t
  | some (i,j) => -(w i j : ℚ)

def hit (f : P ≃ R) (z : P × R) : ℚ := if f z.1 = z.2 then 1 else 0
def witness (f : P ≃ R) : Row P R → ℚ
  | none => 1
  | some z => hit f z

def vec (u : P → ℤ) (v : R → ℤ) : Col P R → ℚ
  | .inl i => -(u i : ℚ)
  | .inr j => -(v j : ℚ)

theorem dot_hit (f : P ≃ R) (g : P × R → ℚ) :
    g ⬝ᵥ hit f = ∑ i, g (i,f i) := by
  simp only [dotProduct,Fintype.sum_prod_type,hit,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]

theorem dot_witness (f : P ≃ R) (g : Row P R → ℚ) :
    g ⬝ᵥ witness f = g none + ∑ i, g (some (i,f i)) := by
  rw [dotProduct,Fintype.sum_option]
  exact congrArg₂ (· + ·) (mul_one _) (dot_hit f (fun z => g (some z)))

theorem matching (f : P ≃ R) (j : Col P R) : (base P R).transpose.mulVec (hit f) j = 1 := by
  rw [mulVec,dot_hit]
  cases j with
  | inl i => simp [base,entry]
  | inr j =>
    change (∑ i, if f i = j then (1:ℚ) else 0) = 1
    rw [Equiv.sum_comp f (fun y => if y = j then (1:ℚ) else 0)]
    simp

theorem annihilate (f : P ≃ R) : (array P R).transpose *ᵥ witness f = 0 := by
  funext j
  rw [mulVec,dot_witness]
  have q := matching f j
  rw [mulVec,dot_hit] at q
  change -1 + (∑ i, (base P R).transpose j (i,f i)) = 0
  rw [q]; norm_num

theorem hit_nz (f : P ≃ R) : suppSize (hit f) = Fintype.card P := by
  rw [suppSize,card_filter,Fintype.sum_prod_type]
  have u (i : P) : (∑ j : R, if hit f (i,j) ≠ 0 then 1 else 0) = (1:ℕ) := by simp [hit]
  simp only [u,sum_const,card_univ,smul_eq_mul,mul_one]

theorem support (f : P ≃ R) : suppSize (witness f) = Fintype.card P + 1 := by
  have q := hit_nz f
  rw [suppSize,card_filter] at q
  rw [suppSize,card_filter,Fintype.sum_option]
  simp only [witness,ne_eq,one_ne_zero,not_false_eq_true,if_true]
  exact (congrArg ((1:ℕ) + ·) q).trans (add_comm _ _)

theorem rank_lower (f : P ≃ R) : Fintype.card P ≤ (array P R).rank := by
  have h := Matrix.rank_submatrix_le (array P R) (fun i => some (i,f i)) (fun i : P => Sum.inl i)
  have e : (array P R).submatrix (fun i => some (i,f i)) (fun i : P => Sum.inl i) =
      (1 : Matrix P P ℚ) := by
    ext i j
    simp only [Matrix.submatrix_apply,array,Matrix.of_apply,entry,Matrix.one_apply]
  rwa [e,rank_one] at h

theorem pointwise (u : P → ℤ) (v : R → ℤ) (i : P) (j : R) :
    (base P R *ᵥ vec u v) (i,j) = -(u i : ℚ) + -(v j : ℚ) := by
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,base,of_apply,entry,vec,
    ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]

theorem sum_vec (u : P → ℤ) (v : R → ℤ) :
    (∑ z, vec u v z) = -((∑ i, u i : ℤ) + (∑ j, v j : ℤ) : ℤ) := by
  rw [Fintype.sum_sum_type]
  simp [vec,sum_neg_distrib,add_comm]

theorem feasible (w : P → R → ℤ) (t : ℚ) (u : P → ℤ) (v : R → ℤ)
    (cov : ∀ i j, w i j ≤ u i + v j)
    (le : (↑((∑ i, u i)+(∑ j, v j)) : ℚ) ≤ t) :
    array P R *ᵥ vec u v ≤ rhs w t := by
  rintro (_|⟨i,j⟩)
  · change (∑ z, (-1:ℚ) * vec u v z) ≤ t
    rw [← mul_sum,sum_vec]; simpa using le
  · change (base P R *ᵥ vec u v) (i,j) ≤ -(w i j : ℚ)
    rw [pointwise]
    have k : (w i j : ℚ) ≤ (u i : ℚ) + v j := by exact_mod_cast cov i j
    linarith

theorem strict (f : P ≃ R) (w : P → R → ℤ) (t : ℚ)
    (gt : t < (↑(∑ i, w i (f i)) : ℚ)) :
    Certificate (array P R) (rhs w t) (witness f) := by
  refine ⟨?_,annihilate f,?_,?_⟩
  · rintro (_|⟨i,j⟩)
    · change (0:ℚ) ≤ 1; norm_num
    · change (0:ℚ) ≤ hit f (i,j); unfold hit; split <;> norm_num
  · rw [dot_witness]
    simp only [rhs,sum_neg_distrib,← Int.cast_sum]
    linarith
  · rw [support];exact Nat.add_le_add_right (rank_lower f) _

theorem sharp {w : P → R → ℤ} {t : ℚ} {y : Row P R → ℚ}
    (c : Certificate (array P R) (rhs w t) y) : Fintype.card P + 1 ≤ suppSize y := by
  have bal (i : P) : (∑ j : R, y (some (i,j))) = y none := by
    have q := congrFun c.2.1 (.inl i)
    simp only [mulVec,dotProduct,Fintype.sum_option,Fintype.sum_prod_type,
      transpose_apply,array,of_apply,entry,ite_mul,one_mul,zero_mul,neg_one_mul,Pi.zero_apply] at q
    rw [sum_comm] at q
    simp only [Fintype.sum_ite_eq'] at q
    linarith
  have nz : y none ≠ 0 := by
    intro z
    have v : y = 0 := by
      funext r
      rcases r with _|⟨i,j⟩
      · exact z
      have u : y (some (i,j)) ≤ ∑ a, y (some (i,a)) :=
        single_le_sum (f := fun a => y (some (i,a))) (fun _ _ => c.1 _) (mem_univ j)
      rw [bal,z] at u
      exact le_antisymm u (c.1 _)
    have de := c.2.2.1
    rw [v,dotProduct_zero] at de
    exact lt_irrefl _ de
  have one (i : P) : 1 ≤ ∑ j : R, if y (some (i,j)) ≠ 0 then 1 else (0:ℕ) := by
    have found : ∃ j, y (some (i,j)) ≠ 0 := by
      by_contra! u
      apply nz
      rw [← bal i]
      simp [u]
    obtain ⟨j,hj⟩ := found
    have e := single_le_sum (f := fun a => if y (some (i,a)) ≠ 0 then 1 else (0:ℕ))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    rwa [if_pos hj] at e
  have many := sum_le_sum (s:=univ) (fun i _ => one i)
  rw [sum_const,card_univ,smul_eq_mul,mul_one] at many
  rw [suppSize,card_filter,Fintype.sum_option,if_pos nz,Fintype.sum_prod_type,add_comm 1]
  exact Nat.add_le_add_right many 1

theorem threshold_iff (e : P ≃ R) (w : P → R → ℤ) (t : ℚ) :
    (∃ (u : P → ℤ) (v : R → ℤ), (∀ i j, w i j ≤ u i + v j) ∧
      (↑((∑ i, u i)+(∑ j, v j)) : ℚ) ≤ t) ↔
    ¬ ∃ y, Certificate (array P R) (rhs w t) y ∧ suppSize y = Fintype.card P + 1 := by
  constructor
  · rintro ⟨u,v,f,c⟩ ⟨_,h,_⟩
    exact impossible h _ (feasible w t u v f c)
  intro none
  obtain ⟨u,v,f,cov,eq⟩ := prices e w
  refine ⟨u,v,cov,?_⟩
  rw [eq]
  exact le_of_not_gt (fun h => none ⟨witness f,strict f w t h,support f⟩)

/-- The primal and dual values agree. These are the successful optimization
    conditions of the rational LP interface, without a RAM representation. -/
theorem equal_value (e : P ≃ R) (w : P → R → ℤ) :
    let A := base P R
    let b := fun z : P × R => -(w z.1 z.2 : ℚ)
    let c := fun _ : Col P R => (1:ℚ)
    ∃ (x : Col P R → ℚ) (f : P ≃ R),
      A *ᵥ x ≤ b ∧ 0 ≤ hit f ∧ A.transpose *ᵥ hit f = c ∧
      c ⬝ᵥ x = b ⬝ᵥ hit f ∧ suppSize (hit f) = Fintype.card P ∧
      ∀ z, A *ᵥ z ≤ b → c ⬝ᵥ z ≤ c ⬝ᵥ x := by
  intro A b c
  obtain ⟨u,v,f,cov,eq⟩ := prices e w
  have dual : A.transpose *ᵥ hit f = c := funext (matching f)
  have nn : 0 ≤ hit f := by
    intro i; change (0:ℚ) ≤ hit f i;unfold hit; split <;> norm_num
  have common : c ⬝ᵥ vec u v = b ⬝ᵥ hit f := by
    rw [dot_hit]
    simp only [dotProduct,c,b,one_mul,sum_vec,eq,Int.cast_sum,sum_neg_distrib]
  refine ⟨vec u v,f,?_,nn,dual,common,hit_nz _,?_⟩
  · rintro ⟨i,j⟩
    change (base P R *ᵥ vec u v) (i,j) ≤ -(w i j : ℚ)
    rw [pointwise]
    have h : (w i j : ℚ) ≤ (u i : ℚ) + v j := by exact_mod_cast cov i j
    linarith
  · intro z h
    exact (dual ▸ weak A b (hit f) z h nn : c ⬝ᵥ z ≤ b ⬝ᵥ hit f).trans_eq common.symm
end DelacorteSparse
#print axioms DelacorteSparse.sharp
#print axioms DelacorteSparse.equal_value
#print axioms DelacorteSparse.threshold_iff
