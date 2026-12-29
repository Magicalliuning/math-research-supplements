import Singlet
import MomentCollision
import Mathlib.Algebra.BigOperators.Field

noncomputable section
namespace Clone2.Geometric

theorem flags (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (a : Bool → I → ℝ),
      Fintype.card I = 2^n ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ p i, 0 < a p i ∧ a p i ≤ 1) ∧
      ∀ (p : Bool) (f : ℝ → ℝ) (x : ℝ),
        law n p f x = ∑ i, w i * f (x*a p i) := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun p _ => if p then 1/2 else 1,
      by simp,fun _ => one_pos,by simp,?_,?_⟩
    · intro p _
      cases p <;> norm_num
    · intro p f x
      cases p <;> simp [law,div_eq_mul_inv]
  | succ n ih =>
    obtain ⟨I,fi,w,a,hi,hw,ht,ha,h⟩ := ih
    let qn := q^(n+1)
    have hn : 0 < qn := pow_pos qpos _
    have hp := add_pos one_pos hn
    let weights := fun i : Bool × I =>
      if i.1 then w i.2 / (1+qn) else qn*w i.2/(1+qn)
    let angles := fun (p : Bool) (i : Bool × I) =>
      if i.1 then a p i.2/2 else a (!p) i.2
    refine ⟨Bool × I,inferInstance,weights,angles,?_,?_,?_,?_,?_⟩
    · simp [hi,pow_succ,mul_comm]
    · rintro ⟨b,i⟩
      cases b
      · exact div_pos (mul_pos hn (hw i)) hp
      · exact div_pos (hw i) hp
    · simp only [Fintype.sum_prod_type,Fintype.sum_bool,weights,if_true,Bool.false_eq_true,
        if_false,← Finset.sum_div,← Finset.mul_sum,ht]
      field_simp
    · rintro p ⟨b,i⟩
      cases b
      · exact ha (!p) i
      · change 0 < a p i/2 ∧ a p i/2 ≤ 1
        constructor <;> linarith [ha p i]
    · intro p f x
      rw [law,h,h,Fintype.sum_prod_type,Fintype.sum_bool]
      simp only [weights,angles,if_true,Bool.false_eq_true,if_false]
      rw [add_div,Finset.sum_div, Finset.mul_sum,Finset.sum_div]
      apply congrArg₂ (· + ·)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [show x/2*a p i = x*(a p i/2) by ring]
        unfold qn
        ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        unfold qn
        ring

def a0 (x : ℝ) := 10+6*x
def b1 (x : ℝ) := 16+24*x-18*x^3-6*x^4
def signedMoment (k : ℕ) (x : ℝ) :=
  if k % 2 = 0 then a0 x * sqMass x ^ (k/2) else b1 x * sqMass x ^ (k/2)
def signedSchur (s x : ℝ) := (s*a0 x+b1 x)/(s^2-sqMass x)
def signedWin (x : ℝ) := (35+12*x+3*x^2)/128
def pair (f : ℝ → ℝ) (x : ℝ) := (f x + f (-x))/2

theorem foldEven (k : ℕ) : pair (signedMoment (2*k)) = even k := by
  funext x
  have h : (2*k)%2 = 0 := by omega
  have he : 2*k/2 = k := by omega
  simp only [pair,signedMoment,h,if_true,he,a0,sqMass,even]
  ring

theorem foldOdd (k : ℕ) : pair (signedMoment (2*k+1)) = odd k := by
  funext x
  have h : (2*k+1)%2 ≠ 0 := by omega
  have he : (2*k+1)/2 = k := by omega
  simp only [pair,signedMoment,h,if_false,he,b1,sqMass,odd,pow_succ]
  ring

theorem foldPayoff : pair signedWin = payoff := by
  funext x
  unfold pair signedWin payoff
  ring

theorem foldSchur {s : ℝ} (hs : 2 < s) : pair (signedSchur s) = schur s := by
  funext x
  rw [split_values s x hs]
  simp only [pair,signedSchur,a0,b1,sqMass]
  ring

theorem matched (n k : ℕ) (hk : k ≤ 2*n) :
    law n true (pair (signedMoment k)) 1 = law n false (pair (signedMoment k)) 1 := by
  have h := separation n 1 one_pos
  by_cases he : k%2 = 0
  · obtain ⟨i,hi⟩ : ∃ i, k = 2*i := ⟨k/2,by omega⟩
    rw [hi,foldEven]
    exact h.1 i (by omega)
  · obtain ⟨i,hi⟩ : ∃ i, k = 2*i+1 := ⟨k/2,by omega⟩
    rw [hi,foldOdd]
    exact h.2.1 i (by omega)

theorem all_degrees (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (a : Bool → I → ℝ),
      Fintype.card I = 2^n ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ p i, 0 < a p i ∧ a p i ≤ 1) ∧
      (∀ k ≤ 2*n, (∑ i,w i * pair (signedMoment k) (a true i)) =
        ∑ i,w i * pair (signedMoment k) (a false i)) ∧
      (∑ i,w i * pair signedWin (a true i)) < (∑ i,w i * pair signedWin (a false i)) ∧
      ∀ s : ℝ, 2 < s → (∑ i,w i * pair (signedSchur s) (a false i)) <
        ∑ i,w i * pair (signedSchur s) (a true i) := by
  obtain ⟨I,fi,w,a,hi,hw,ht,ha,h⟩ := flags n
  have eq (p : Bool) (f : ℝ → ℝ) :
      (∑ i,w i * f (a p i)) = law n p f 1 := by simpa only [one_mul] using (h p f 1).symm
  have hs := separation n 1 one_pos
  refine ⟨I,fi,w,a,hi,hw,ht,ha,?_,?_,?_⟩
  · intro k hk
    rw [eq,eq]
    exact matched n k hk
  · rw [eq,eq,foldPayoff]
    exact hs.2.2.1
  · intro s hb
    rw [eq,eq,foldSchur hb]
    exact hs.2.2.2 s hb

end Clone2.Geometric
