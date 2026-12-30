import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace RationalCut

theorem splitGap (n l v j r s : ℝ) :
    (r-s)*(n-l) + ((v-l-r*(n-l))-(j-l-s*(n-l)))=v-j := by ring

theorem splitTerminal (n l j s : ℝ) :
    s*(n-l) + (j-l-s*(n-l))=j-l := by ring

theorem moveCut (n j r l : ℝ) :
    j-l-r*(n-l) = (j-r*n)-(1-r)*l := by ring

theorem ordinary (n f r : ℝ) :
    r*n-0-r*(n-0)=0 ∧ r*n-f-r*(n-f)=-(1-r)*f := by
  constructor <;> ring

theorem tailWeight (sig eta d a M : ℝ) :
    sig*M-d+max 0 (a+d-(eta+sig)*M)=max (sig*M-d) (a-eta*M) := by
  rw [add_max,add_zero]
  congr 1
  ring

theorem retainStep (x y z : ℝ) :
    max (z-x) 0 ≤ max (y-x) 0 + max (z-y) 0 := by
  have a := le_max_left (y-x) (0:ℝ)
  have b := le_max_left (z-y) (0:ℝ)
  have c := le_max_right (y-x) (0:ℝ)
  have d := le_max_right (z-y) (0:ℝ)
  apply max_le <;> linarith

theorem boundStep (x y v s : ℝ) (h : 0 ≤ v) (k : v ≤ s) :
    (y-x)*v ≤ max (y-x) 0*s := by
  exact mul_le_mul (le_max_left _ _) k h (le_max_right _ _)

theorem crossing (a d s e w : ℝ) (hs : 0 < s) (he : 0 < e) :
    (d+w)/s ≤ (a-w)/e ↔ (s+e)*w ≤ s*a-e*d := by
  rw [div_le_div_iff₀ hs he]
  constructor <;> intro h <;> linarith

theorem cap (R d s w : ℝ) (hs : 0 < s) :
    (d+w)/s ≤ R ↔ w ≤ s*R-d := by
  rw [div_le_iff₀ hs]
  constructor <;> intro h <;> linarith

theorem ordered (a d s w : ℝ) (hs : 0 < s) (hw : 0 < w) (ha : a < d) :
    s*a-s*d < (s+s)*w := by
  have h1 := mul_lt_mul_of_pos_left ha hs
  have h2 := mul_pos hs hw
  linarith

theorem endCut (m n f l : ℝ) :
    (1-l)*(n-f)-(n-m)=m-f-l*(n-f) := by ring

theorem purePowerPivot {K : Type*} [Field K] (a b c x y z w : K)
    (h : a+b+c = -1) (hx : x=w*a) (hy : y=w*b) (hz : z=w*c)
    (g : x+y+z=0) : w=0 := by
  rw [hx,hy,hz,← mul_add,← mul_add,h] at g
  simpa using g

theorem truncation {ι : Type*} [Fintype ι] (a : ι → ℕ) (q : ℕ)
    (h : Fintype.card ι * (q-1) + 1 ≤ ∑ i, a i) : ∃ i, q ≤ a i := by
  by_contra! ha
  have h1 : ∑ i, a i ≤ ∑ _i : ι, (q-1) :=
    Finset.sum_le_sum (fun i _ => Nat.le_sub_one_of_lt (ha i))
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h1
  exact Nat.not_succ_le_self _ (h.trans h1)

end RationalCut
#print axioms RationalCut.splitGap
#print axioms RationalCut.splitTerminal
#print axioms RationalCut.moveCut
#print axioms RationalCut.ordinary
#print axioms RationalCut.tailWeight
#print axioms RationalCut.retainStep
#print axioms RationalCut.boundStep
#print axioms RationalCut.crossing
#print axioms RationalCut.cap
#print axioms RationalCut.ordered
#print axioms RationalCut.endCut
#print axioms RationalCut.purePowerPivot
#print axioms RationalCut.truncation
