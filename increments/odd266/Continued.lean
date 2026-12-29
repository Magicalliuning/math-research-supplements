import PrefixCheck
import Join

/-!
# A legal continuation which separates finite truncations from full tests
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
This sequence agrees with A266191 for the first 13 terms only.
It then abandons minimality while keeping positive, unused legal choices.
-/

namespace Odd266.Continued
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2 Odd266.State

def x (n : ℕ) := 32 * 2^n
def y (n : ℕ) := if n < 5 then 44 * 2^n else 11 + 3 * 2^(n+3)
def z (n : ℕ) := 48 * 2^n

noncomputable def history : ℕ → List ℕ
  | 0 => terms 10
  | n+1 => history n ++ [x n,y n,z n]

lemma order (n : ℕ) :
    24 * 2^n < x n ∧ 24 * 2^n < y n ∧ x n ≠ y n ∧ x n < z n ∧ y n < z n := by
  have hp : 0 < 2^n := by positivity
  unfold x y z
  split
  · omega
  · have : 32 ≤ 2^n := Nat.pow_le_pow_right (n := 2) (i := 5) (by decide) (by omega)
    rw [pow_add]
    omega

lemma ceiling (n w : ℕ) (hw : w ∈ history n) : w ≤ 24 * 2^n := by
  induction n with
  | zero =>
    rw [history,stage10] at hw
    simp at hw
    omega
  | succ n ih =>
    rw [history,List.mem_append] at hw
    have h := order n
    unfold z at h
    rw [pow_succ]
    rcases hw with hw|hw
    · have := ih hw; omega
    · simp [z] at hw; omega

lemma fresh (n : ℕ) :
    x n ∉ history n ∧ y n ∉ history n ++ [x n] ∧ z n ∉ history n ++ [x n,y n] := by
  have h := order n
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  have hx : x n ∉ history n := fun hx => h.1.not_ge (ceiling n _ hx)
  have hy : y n ∉ history n := fun hy => h.2.1.not_ge (ceiling n _ hy)
  have hz : z n ∉ history n := fun hz => by have := ceiling n _ hz;omega
  exact ⟨hx,fun h' => by rcases h' with h'|h' <;> first | contradiction | omega,
    fun h' => by rcases h' with h'|h'|h' <;> first | contradiction | omega⟩

lemma missing (n : ℕ) : 5 ∉ history n := by
  induction n with
  | zero => rw [history,stage10];decide
  | succ n ih =>
    have h := order n
    have : 0 < 2^n := by positivity
    rw [history,List.mem_append]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (h'|h'|h'|h') <;> first | contradiction | omega

lemma power_step (n : ℕ) :
    x (n+1) = 2*x n ∧ y (n+1) ≤ 2*y n ∧ z (n+1) = 2*z n := by
  unfold x y z
  have hp : 0 < 2^n := by positivity
  by_cases h : n = 4
  · subst n;decide
  simp only [pow_succ]
  split_ifs <;> omega

lemma previous (n : ℕ) :
    (history n).getLastD 0 = 24*2^n ∧
    (history n).dropLast.getLastD 0 = if n=0 then 22 else y (n-1) := by
  cases n with
  | zero => rw [history,stage10];decide
  | succ n =>
    rw [history,show [x n,y n,z n] = [x n,y n] ++ [z n] by rfl,← List.append_assoc]
    have last (L : List ℕ) (v : ℕ) : (L++[v]).getLastD 0 = v := by
      cases L <;> simp [List.getLastD]
    rw [last,List.dropLast_concat,show [x n,y n] = [x n] ++ [y n] by rfl,
      ← List.append_assoc,last]
    simp [z,pow_succ];ring

lemma valid_core (n : ℕ) : IsFibbinary (3*y n) := by
  unfold y
  split
  · rw [show 3*(44*2^n) = 2^n*132 by ring]
    exact fibbinary_pow_two_mul _ _ (by unfold IsFibbinary;decide)
  · have hl : 256 ≤ 2^(n+3) :=
      Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega)
    have hd : 128 ≤ 2^(n+2) :=
      Nat.pow_le_pow_right (n := 2) (i := 7) (by decide) (by omega)
    rw [show 3*(11+3*2^(n+3)) = 33+2^(n+3)*9 by ring]
    exact (Reflect.blocks (n := n+2) 9 (b := 33) (by omega)).mpr
      ⟨by unfold IsFibbinary;decide,by unfold IsFibbinary;decide,Or.inl (by omega)⟩

theorem all_legal (n : ℕ) :
    IsFibbinary (x n * (history n).getLastD 0 * (history n).dropLast.getLastD 0) ∧
    IsFibbinary (y n * x n * (history n).getLastD 0) ∧
    IsFibbinary (z n * y n * x n) := by
  rw [(previous n).1,(previous n).2]
  refine ⟨?_,?_,?_⟩
  · split
    · subst n;unfold IsFibbinary x;decide
    rw [show x n * (24 * 2^n) * y (n-1) = 2^(8+n+n)*(3*y (n-1)) by
      unfold x;rw [pow_add,pow_add];ring]
    exact fibbinary_pow_two_mul _ _ (valid_core _)
  · rw [show y n * x n * (24*2^n) = 2^(8+n+n)*(3*y n) by
      unfold x;rw [pow_add,pow_add];ring]
    exact fibbinary_pow_two_mul _ _ (valid_core _)
  · rw [show z n * y n * x n = 2^(9+n+n)*(3*y n) by
      unfold x z;rw [pow_add,pow_add];ring]
    exact fibbinary_pow_two_mul _ _ (valid_core _)

theorem deviates : next (history 0) = 5 ∧ x 0 = 32 := by
  rw [history,stage10]
  exact ⟨replay (by decide +kernel),rfl⟩

end Odd266.Continued
