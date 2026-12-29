import BiasLimits
import FiveGaps

/-! With an even separation, the pairing constants have mean one
in each parity separately. We retain the values on one parity and
replace the other parity by the constant one. -/
namespace Tri286.Transport
open Finset Tri286.Offset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

def selectPhase (p : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i%2=p then f i else 0

def retainPhase (p : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i%2=p then f i else 1

def testPhase (p i : ℕ) : ℤ := if i%2=p then 1 else 0

lemma select_le (p : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i≤1) (i : ℕ) :
    selectPhase p f i≤1 := by unfold selectPhase;split;exact hf i;omega

lemma select_tally (p : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    count (selectPhase p f) n=tally f (testPhase p) n := by
  apply sum_congr rfl
  intro i _
  simp [selectPhase,testPhase]

lemma split_phase (p : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    count (retainPhase p (fun i => f i+g i)) n-n=
      count (selectPhase p f) n+count (selectPhase p g) n-tally (fun _ => 1) (testPhase p) n := by
  have h : (n:ℤ)=∑ _i ∈ range n, (1:ℤ) := by simp
  unfold count tally
  rw [h,← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold retainPhase selectPhase testPhase
  split_ifs <;> simp

variable {v : ℕ} {r : ℕ → ℕ}

lemma compare_phase (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C d p : ℕ) (even : d%2=0) :
    ∃ B : ℤ, ∀ n, |count (retainPhase p (pair r J C d)) n-n-bias r (testPhase p) n| ≤ B := by
  obtain ⟨H,h⟩ := align hr J C
  let f (i : ℕ) := src r J C (i+d)
  obtain ⟨_,A,hA⟩ := move_eventual (selectPhase p f) (selectPhase p (src r 0 0))
    (select_le p f (fun i => src_le _ _ _ _)) (select_le _ _ (src_le r 0 0)) 0 d H (by
      intro i hi
      simp only [selectPhase,f,add_zero,(h (i+d) (by omega)).1,show (i+d)%2=i%2 by omega])
  obtain ⟨_,B,hB⟩ := move_eventual _ _ (select_le p _ (far_le r J C))
    (select_le p _ (far_le r 0 0)) (2*C) (2*J) H (by
      intro i hi
      simp only [selectPhase,(h i hi).2.2,show (i+2*C)%2=(i+2*J)%2 by omega])
  refine ⟨A+B,fun n => ?_⟩
  have a := (hA n).1
  have b := (hB n).1
  rw [select_tally p (src r 0 0)] at a
  rw [select_tally p (far r 0 0)] at b
  change |count (retainPhase p (fun i => f i+far r J C i)) n-n-bias r (testPhase p) n| ≤ A+B
  rw [split_phase p f (far r J C)]
  unfold bias
  rw [abs_le] at a b ⊢
  omega

theorem phase_period (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C d : ℕ) (hd : 0<d) (even : d%2=0)
    (miss : ∀ x, r x+C ≠ x+J) (other : ∀ x, r x+(C+d) ≠ x+J) :
    ∃ H, (∀ t ≥ H, ∀ k, pair r J C d (t+k*d)=pair r J C d t) ∧
      (∀ x ≥ H, src r J C x=mid r J C x+far r J C x) ∧
      ∀ p x : ℕ, H≤x → count (retainPhase p (pair r J C d)) (x+d)-
        count (retainPhase p (pair r J C d)) x=d := by
  obtain ⟨H,per,cover,_⟩ := balanced_period hr J C d hd miss other
  refine ⟨H,per,cover,fun p x hx => ?_⟩
  apply period_exact _ x d hd
  · intro t ht k
    have e : (t+k*d)%2=t%2 := by simp [Nat.add_mod,Nat.mul_mod,even]
    simp only [retainPhase,e,per t (by omega) k]
  intro δ hδ
  obtain ⟨K,hK⟩ := upper_missing r hr J C miss
  obtain ⟨D,hD⟩ := bias_sublinear hr (testPhase p)
    (by intro i;unfold testPhase;split <;> simp)
    (fun i j e => by simp only [testPhase,e]) K hK δ hδ
  obtain ⟨B,hB⟩ := compare_phase hr J C d p even
  refine ⟨D+B,fun n => ?_⟩
  have b : |(count (retainPhase p (pair r J C d)) n:ℝ)-n-(bias r (testPhase p) n:ℝ)| ≤ B := by
    exact_mod_cast hB n
  have u := abs_le.mp (hD n)
  rw [abs_le] at b ⊢
  constructor <;> linarith

end Tri286.Transport
