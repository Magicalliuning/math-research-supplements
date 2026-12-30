import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! An integer-table proof of a diagonal Padé relation for positive integral
powers. Compare Bennett, Filaseta and Trifonov, Acta Arith. 134 (2008),
Lemma 2.1. The entry w p q i j l represents the l-th coefficient of
(1-qz)^(-i)(1-pz)^(-j). No formal series or integration is needed. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
variable {p q i j l : ℕ}

def row (i l : ℕ) := (l+i-1).choose l

@[simp] lemma row_zero (i : ℕ) : row i 0 = 1 := by simp [row]
@[simp] lemma zero_row (l : ℕ) : row 0 (l+1) = 0 := by simp [row]
lemma row_succ (i l : ℕ) : row (i+1) l=(l+i).choose i := by
  unfold row
  rw [show l+(i+1)-1=l+i by omega,← Nat.choose_symm (show l≤l+i by omega),
    show l+i-l=i by omega]

lemma row_add (i l : ℕ) : row (i+1) (l+1)=row i (l+1)+row (i+1) l := by
  unfold row
  rw [show l+1+(i+1)-1=l+i+1 by omega,show l+1+i-1=l+i by omega,
    show l+(i+1)-1=l+i by omega,Nat.choose_succ_succ',add_comm]

def w (p q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, j, l => p^l * row j l
  | _+1, _, 0 => 1
  | i+1, j, l+1 => w p q i j (l+1) + q*w p q (i+1) j l
termination_by i _ l => i+l

@[simp] lemma start (p q i j : ℕ) : w p q i j 0=1 := by cases i <;> simp [w]
@[simp] lemma boundary (p q j l : ℕ) : w p q 0 j l=p^l * row j l := by rw [w]

lemma forward (p q i j l : ℕ) :
    w p q (i+1) j (l+1) = w p q i j (l+1) + q*w p q (i+1) j l := by rw [w]

lemma transposed (p q i j l : ℕ) :
    w p q i (j+1) (l+1) = w p q i j (l+1) + p*w p q i (j+1) l := by
  induction i generalizing l with
  | zero =>
    rw [boundary,boundary,boundary,row_add,pow_succ];ring
  | succ i ih =>
    induction l with
    | zero =>
      rw [forward,forward p q i j 0,ih];simp only [start];ring
    | succ l ih' =>
      rw [forward,forward p q i j (l+1),ih]
      conv_rhs => rw [forward p q i (j+1) l]
      rw [ih']
      ring

lemma other_boundary (p q i l : ℕ) : w p q i 0 l=q^l * row i l := by
  induction i generalizing l with
  | zero =>
    cases l with
    | zero => simp
    | succ l => simp
  | succ i ih =>
    induction l with
    | zero => simp
    | succ l ih' => rw [w,ih,ih',row_add,pow_succ];ring

theorem eliminate (h : p+1=q) (i j l : ℕ) :
    w p q (i+1) (j+1) l + p*w p q i (j+1) l=q*w p q (i+1) j l := by
  cases l with
  | zero => simp [← h,add_comm]
  | succ l =>
    have hx := transposed p q (i+1) j l
    have hy : w p q (i+1) (j+1) (l+1)=
        w p q i (j+1) (l+1)+q*w p q (i+1) (j+1) l := by rw [w]
    subst q
    linarith only [congrArg (fun a : ℕ => (p+1)*a) hx,congrArg (fun a : ℕ => p*a) hy,hy]

theorem positive (hq : 0<q) (p i j l : ℕ) : 0<w p q (i+1) j l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [w]
    exact Nat.add_pos_right _ (Nat.mul_pos hq ih)

theorem bound (h : p≤q) (i j l : ℕ) : w p q i j l ≤ q^l * row (i+j) l := by
  induction i generalizing l with
  | zero =>
    rw [boundary,zero_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
  | succ i ih =>
    induction l with
    | zero => simp
    | succ l ih' =>
      rw [w]
      refine (Nat.add_le_add (ih _) (Nat.mul_le_mul_left q ih')).trans_eq ?_
      rw [show i+1+j=i+j+1 by omega,row_add,pow_succ];ring

#print axioms transposed
#print axioms eliminate
#print axioms bound
end OMA.S_half_connected_spanning_subgraphs.PowerTable
