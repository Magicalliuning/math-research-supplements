import Pieces
import RayGuard

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- The expansion of the signed gap uses the symmetric exchange lemma in R3.
namespace BerryPieces
open Polynomial
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

structure History where
  scale : ℚ
  wins : ℕ
  losses : ℕ

namespace History

def count (A : History) := A.wins+A.losses
def up (A : History) : History := ⟨A.scale,A.wins+1,A.losses⟩
def down (A : History) : History := ⟨A.scale,A.wins,A.losses+1⟩
def rank (A : History) : ℕ := if A.count=0 then 0 else 1
def a (A : History) (p : ℚ) (z : ℝ) : ℝ := (p:ℝ)*((A.scale:ℝ)*z)+A.wins
def b (A : History) (p : ℚ) (z : ℝ) : ℝ := (1-(p:ℝ))*((A.scale:ℝ)*z)+A.losses
def size (A : History) (z : ℝ) := (A.scale:ℝ)*z+(A.count:ℝ)
def initial (A : History) (z : ℝ) : ℝ := if A.count=0 then 1 else A.size z
def offset (A : History) (p : ℚ) := (A.wins:ℚ)-p*A.count
def rate (A : History) (p : ℚ) (z : ℝ) := A.a p z / A.size z
def factor (A : History) (p : ℚ) (z : ℝ) := A.initial z * A.rate p z
def tail (A : History) : ℕ → ℝ → ℝ
 | 0, _ => 1
 | n+1, z => A.tail n z * (A.size z + (n:ℝ)+1)
def weight (A : History) (n : ℕ) (z : ℝ) := A.initial z * A.tail n z

variable (A : History) (p : ℚ) (z : ℝ)

lemma total : A.a p z+A.b p z=A.size z := by
  simp only [a,b,size,count,Nat.cast_add]
  ring
lemma count_up : A.up.count=A.count+1 := by unfold count up;simp only;omega
lemma count_down : A.down.count=A.count+1 := by unfold count down;simp only;omega
lemma rank_up : A.up.rank=1 := by simp [rank,count_up]
lemma rank_down : A.down.rank=1 := by simp [rank,count_down]
lemma size_up : A.up.size z=A.size z+1 := by
  rw [size,count_up,Nat.cast_succ,size]
  change (A.scale:ℝ)*z+_ = _
  ring
lemma size_down : A.down.size z=A.size z+1 := by
  rw [size,count_down,Nat.cast_succ,size]
  change (A.scale:ℝ)*z+_ = _
  ring
lemma positive (hr : 0 < (A.scale:ℝ)) (hz : 0 < z) : 0 < A.size z := by
  unfold size
  positivity
lemma initial_pos (hr : 0 < (A.scale:ℝ)) (hz : 0 < z) : 0 < A.initial z := by
  unfold initial
  split
  · exact one_pos
  exact A.positive z hr hz
lemma tail_pos (n : ℕ) (hr : 0 < (A.scale:ℝ)) (hz : 0 < z) : 0 < A.tail n z := by
  have sz := A.positive z hr hz
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [tail];positivity
lemma weight_pos (n : ℕ) (hr : 0 < (A.scale:ℝ)) (hz : 0 < z) : 0 < A.weight n z :=
  mul_pos (A.initial_pos z hr hz) (A.tail_pos z n hr hz)
lemma weight_succ (n : ℕ) :
    A.weight (n+1) z=A.weight n z*(A.size z+(n:ℝ)+1) := by
  unfold weight
  rw [tail,mul_assoc]
lemma weight_up (n : ℕ) : A.up.weight n z = A.tail (n+1) z := by
  induction n with
  | zero =>
    simp only [weight,tail,initial,count_up,Nat.succ_ne_zero,if_false,size_up,
      Nat.cast_zero,add_zero,mul_one,one_mul]
  | succ n ih =>
    rw [weight_succ,ih,size_up]
    conv_rhs => rw [tail]
    rw [Nat.cast_succ]
    ring
lemma weight_down (n : ℕ) : A.down.weight n z = A.tail (n+1) z := by
  induction n with
  | zero =>
    simp only [weight,tail,initial,count_down,Nat.succ_ne_zero,if_false,size_down,
      Nat.cast_zero,add_zero,mul_one,one_mul]
  | succ n ih =>
    rw [weight_succ,ih,size_down]
    conv_rhs => rw [tail]
    rw [Nat.cast_succ]
    ring
lemma centered (hr : 0 < (A.scale:ℝ)) (hz : 0 < z) :
    A.factor p z = (p:ℝ)*A.initial z + (A.offset p:ℝ) := by
  have sz := A.positive z hr hz
  unfold factor initial rate offset
  push_cast
  split
  · rename_i empty
    have hw : A.wins=0 := by unfold count at empty; omega
    rw [empty,hw,Nat.cast_zero]
    have e : A.a p z = (p:ℝ)*A.size z := by simp [a,hw,size,empty]
    rw [e,mul_div_cancel_right₀ _ sz.ne']
    ring
  rw [mul_div_cancel₀ _ sz.ne']
  unfold a size
  ring

lemma initial_family : Family A.rank A.initial := by
  unfold initial
  by_cases e : A.count=0
  · simpa [rank,e] using rat 1
  simpa [rank,e,size] using linear A.scale (A.count:ℚ)

lemma next_family (n : ℕ) : Family 1 (fun z => A.size z+(n:ℝ)+1) := by
  refine (linear A.scale (A.count+n+1)).congr ?_
  intro z _
  unfold size
  push_cast
  ring

lemma factor_family (hr : 0 < (A.scale:ℝ)) : Family A.rank (A.factor p) := by
  have m := (rat p).mul A.initial_family
  rw [zero_add] at m
  refine (m.add ((rat (A.offset p)).raise (Nat.zero_le _))).congr ?_
  intro x hx
  exact (A.centered p x hr hx).symm

lemma off_family (B : History) :
    Family (A.rank+B.rank-1) (fun z => (A.offset p:ℝ)*B.initial z) := by
  by_cases e : A.count=0
  · have hw : A.wins=0 := by unfold count at e; omega
    refine ((rat 0).raise (Nat.zero_le _)).congr ?_
    intro x _
    simp [offset,e,hw]
  apply ((rat (A.offset p)).mul B.initial_family).raise
  rw [show A.rank=1 by simp [rank,e]]
  omega

end History
end
end BerryPieces
#print axioms BerryPieces.History.centered
#print axioms BerryPieces.History.weight_up
