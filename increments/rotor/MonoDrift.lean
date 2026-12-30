import Color
import MonoMain

/-!
# Uniform drift for the integer two-site score
Liuning Peng (Magicalliuning) with OpenAI Codex (GPT-6).
Uses the dipole comparison, the square-root envelope, and the fact that
a block of h walkers has at most h landings in any finite target set.
-/

noncomputable section
namespace RotorBlock
open OMA.S_oeis_a402155 RotorCycles Finset

lemma count_step (a h : ℕ) (i : ℤ) :
    count a (h+1) i = count a h i + if OMA.S_oeis_a402155.a (a+h+1)=i then 1 else 0 := by
  have e : c (a+h+1) i = c (a+h) i +
      if OMA.S_oeis_a402155.a (a+h+1)=i then 1 else 0 := by
    simp only [c,card_filter]
    rw [sum_Icc_succ_top (by omega)]
  unfold count
  rw [← Nat.add_assoc,e]
  split <;> omega

lemma block_mass (A : Finset ℤ) (a h : ℕ) :
    0 ≤ ∑ j ∈ A, count a h j ∧ (∑ j ∈ A, count a h j) ≤ h := by
  induction h with
  | zero => simp [count]
  | succ h ih =>
    simp only [count_step,sum_add_distrib,sum_ite_eq]
    split <;> omega

lemma score_block (a h : ℕ) :
    score (a+h) - score a = 2*(count a h 0+count a h 1)-h := by
  unfold score count
  push_cast
  ring

lemma slow : MonoBlocks.Slow score := by
  intro i
  rw [score_block,count_step i 0,count_step i 0]
  have z (j : ℤ) : count i 0 j=0 := by simp [count]
  rw [z,z]
  split_ifs <;> rw [abs_le] <;> omega

def mismatch (a h : ℕ) := score (a+h)-score a-score h

lemma atom_budget (i : ℤ) : ∃ C : ℕ, ∀ a h,
    |mismatch a h - 4 * (count a h i - (c h i:ℤ))| ≤ C := by
  obtain ⟨b,hb⟩ := RotorBridge.analytic i
  obtain ⟨C,hC⟩ := exists_nat_gt (3*b)
  refine ⟨C,fun a h => ?_⟩
  have x := abs_le.mp (hb a)
  have y := abs_le.mp (hb h)
  have z := abs_le.mp (hb (a+h))
  have r : |((mismatch a h - 4 * (count a h i - (c h i:ℤ)):ℤ):ℝ)| ≤ C := by
    unfold mismatch score count
    rw [abs_le]
    push_cast at *
    constructor <;> linarith
  exact_mod_cast r

lemma total_budget (A : Finset ℤ) : ∃ C : ℕ, ∀ a h,
    |(A.card:ℤ)*mismatch a h - 4 * (∑ i ∈ A, (count a h i - (c h i:ℤ)))| ≤ C := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x A hx ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := atom_budget x
    refine ⟨C+D,fun a h => ?_⟩
    have d := abs_le.mp (hD a h)
    have e := abs_le.mp (hC a h)
    rw [card_insert_of_notMem hx,sum_insert hx,abs_le]
    push_cast
    constructor <;> linarith

lemma uniform_budget (A : Finset ℤ) :
    ∃ C : ℕ, ∀ a h, (A.card:ℤ) * |mismatch a h| ≤ 4*h + C := by
  obtain ⟨C,hC⟩ := total_budget A
  refine ⟨C,fun a h => ?_⟩
  have base (i : ℤ) : (c h i:ℤ) = count 0 h i := by simp [count,c]
  have e := abs_le.mp (hC a h)
  simp only [base,sum_sub_distrib] at e
  have b1 := block_mass A a h
  have b2 := block_mass A 0 h
  rw [← abs_of_nonneg (show 0 ≤ (A.card:ℤ) by positivity),← abs_mul,abs_le]
  constructor <;> linarith

theorem score_sq (h : ℕ) : score h ^ 2 ≤ (77440:ℤ)*h := by
  let x : ℝ := (c h 0:ℝ)-h*q 0
  let y : ℝ := (c h 1:ℝ)-h*q 1
  have a : x^2 ≤ 4840*h := RotorEnergy.envelope h 0
  have b : y^2 ≤ 4840*h := RotorEnergy.envelope h 1
  have e : (score h:ℝ) = 2*(x+y) := by
    unfold score x y
    push_cast
    linear_combination (2*(h:ℝ))*RotorTwoSites.pair_probability
  have z : (score h:ℝ)^2 ≤ 77440*(h:ℝ) := by
    rw [e]
    linarith only [a,b,sq_nonneg (x-y)]
  exact_mod_cast z

theorem drift : MonoBlocks.Drift score := by
  intro h
  let A : Finset ℤ := Icc 0 (16*(h:ℤ))
  have card : (A.card:ℤ) = 16*(h:ℤ)+1 := by
    unfold A; rw [Int.card_Icc]; omega
  obtain ⟨C,hC⟩ := uniform_budget A
  let k : ℕ := 4*77440*h+2*C+1
  have kp : 0 < k := by unfold k;omega
  refine ⟨k,kp,fun a => ?_⟩
  have x := hC a (k*h)
  rw [card,Nat.cast_mul] at x
  have kk : (k:ℤ) ≥ 2*(C:ℤ) := by unfold k;omega
  have e : 2*|mismatch a (k*h)| ≤ k := by
    by_contra! bad
    have b := mul_lt_mul_of_pos_left bad (by positivity : (0:ℤ)<16*h+1)
    linarith [show 0 ≤ (k:ℤ)*h by positivity]
  have z : 2*|score (k*h)| ≤ k := by
    have g := score_sq (k*h)
    rw [Nat.cast_mul] at g
    have r : 4*77440*(h:ℤ) ≤ k := by unfold k;omega
    have t := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (k:ℤ))
    by_contra! bad
    have bigger := pow_lt_pow_left₀ bad (by positivity : 0 ≤ (k:ℤ)) (by decide : (2:ℕ)≠0)
    rw [mul_pow,sq_abs] at bigger
    linarith
  have tri := abs_add_le (mismatch a (k*h)) (score (k*h))
  rw [mismatch,sub_add_cancel] at tri
  unfold mismatch at *
  omega

end RotorBlock
end
#print axioms RotorBlock.slow
#print axioms RotorBlock.drift
