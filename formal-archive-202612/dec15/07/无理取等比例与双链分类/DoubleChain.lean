import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace DoubleChain

theorem orbit {ι : Type*} [Fintype ι] (p : ι → ι)
    (t : ℝ) (ht : t < 0) (hne : t ≠ -1)
    (v : ι → ℝ) (h : ∀ i, v (p i) = t * v i) : ∀ i, v i = 0 := by
  classical
  have he (i : ι) : |v (p i)| = (-t) * |v i| := by
    rw [h,abs_mul,abs_of_neg ht]
  intro i
  by_contra hi
  let S := Finset.univ.filter (fun j => 0 < |v j|)
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,abs_pos.mpr hi⟩⟩
  have hp (j : ι) (hj : j ∈ S) : 0 < |v j| := (Finset.mem_filter.mp hj).2
  have hn (j : ι) (hj : j ∈ S) : p j ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he]; exact mul_pos (neg_pos.mpr ht) (hp j hj)⟩
  rcases lt_or_gt_of_ne hne with hab | hba
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S (fun x => |v x|) hs
    have hh : |v (p j)| ≤ |v j| := hmax _ (hn _ hj)
    nlinarith [hp j hj,he j]
  · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S (fun x => |v x|) hs
    have hh : |v j| ≤ |v (p j)| := hmin _ (hn _ hj)
    nlinarith [hp j hj,he j]

theorem pairCollapse (a b c d : ℝ)
    (h : b + c - d - a = 0) : b+c-d = a ∧ d+a-b = c := by
  constructor <;> linarith

theorem commonCenter (t l x y : ℝ) (ht : t ≠ 1)
    (h : y = t*x+l) :
    y-l/(1-t) = t*(x-l/(1-t)) := by
  have hn : 1-t ≠ 0 := by exact sub_ne_zero.mpr ht.symm
  rw [h]
  field_simp
  ring

theorem shortPaths (D a b c : ℕ) (hd : 2 ≤ D)
    (hab : a ≤ b) (hbc : b ≤ c) (hs : a+b+c ≤ 2*D+1) :
    a ≤ D ∧ b ≤ D ∧ a < D := by omega

theorem twoChains (D a b : ℕ) (ha : a ≤ D) (hb : b ≤ D)
    (hs : a+b+1 = 2*D+1) : a=D ∧ b=D := by omega

theorem equalPower (x a b c : ℝ) (r s t : ℚ)
    (hw : a+b+c = 1) (ha : (1-x)*a = (r:ℝ))
    (hb : (1-x)*b = (s:ℝ)) (hc : (1-x)*c = (t:ℝ)) :
    x = ((1-r-s-t:ℚ):ℝ) := by
  push_cast
  linarith [congrArg (fun y => x*y) hw]

theorem ratioChain (x y z : ℝ) (r s : ℚ) (hr : r ≠ 0) (hs : s ≠ 0)
    (h : x = (r:ℝ)*y) (g : y = (s:ℝ)*z) :
    ∃ t : ℚ, t ≠ 0 ∧ x = (t:ℝ)*z := by
  refine ⟨r*s,mul_ne_zero hr hs,?_⟩
  rw [h,g,Rat.cast_mul,mul_assoc]

theorem noLarger (r a : ℝ) (h : 1 < r) (ha : 0 < a) :
    (1-r)*a+r*0 < 0 := by nlinarith

theorem negativeSupport (r b : ℝ) (h : r < 0) (hb : 0 < b) :
    (1-r)*0+r*b < 0 := by nlinarith

theorem halfMass (r : ℝ) (a b : ℕ) (ha : 0 < a)
    (hb : 0 < b) (h : a+b = 2) (hm : (a:ℝ) = r*2) : r = 1/2 := by
  have he : a = 1 := by omega
  rw [he] at hm
  norm_num at hm
  linarith

theorem threeD (D r k : ℕ) (hd : 2 ≤ D) (hr : 2 ≤ r)
    (hk : r + 2*D ≤ k) (hs : 2*D-3 ≤ 2*(r-2)) : 3*D+1 ≤ k := by omega

end DoubleChain
#print axioms DoubleChain.orbit
#print axioms DoubleChain.pairCollapse
#print axioms DoubleChain.commonCenter
#print axioms DoubleChain.shortPaths
#print axioms DoubleChain.twoChains
#print axioms DoubleChain.equalPower
#print axioms DoubleChain.ratioChain
#print axioms DoubleChain.noLarger
#print axioms DoubleChain.negativeSupport
#print axioms DoubleChain.halfMass
#print axioms DoubleChain.threeD
