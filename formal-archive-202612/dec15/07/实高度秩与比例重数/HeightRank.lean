import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace HeightRank

theorem rankBudget (m q d r : ℕ)
    (hl : m + q + 1 ≤ r + d) (hu : r ≤ m) :
    q + 1 ≤ d ∧ (q + 1 = d → r = m) := by omega

theorem kernelStep (r t n u : ℕ) (hl : n + 1 ≤ r) (hu : u ≤ t) :
    n + u + 1 ≤ r + t := by omega

theorem determinantOrder (s a r d q l : ℕ) (hs : s + q = l)
    (hr : r + d ≤ l) (hsplit : s ≤ a + r) : d ≤ a + q := by omega

theorem ratioBound (l d q D : ℕ) (hD : 1 ≤ D) (hq : q + 2 ≤ d)
    (h : D*(d-q) + q ≤ l) : 2*D+d ≤ l+2 := by
  have h' := Nat.mul_le_mul_left (D-1) (show 2 ≤ d-q by omega)
  rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul] at h'
  have h'' := Nat.mul_le_mul_left D (show 2 ≤ d-q by omega)
  have h''' := Nat.mul_le_mul_right (d-q) hD
  simp only [Nat.one_mul] at h'''
  omega

theorem extremal (b l d q D : ℕ) (hl : l+1 ≤ b)
    (hd : q+2 ≤ d) (hD : 2*D+d ≤ l+2) (hb : b = 2*D+1) :
    q = 0 ∧ d = 2 ∧ l = 2*D := by omega

theorem recover {K : Type*} [Field K] {a y f : K}
    (hf : f ≠ 0) (h : y*a + f = 0) : a ≠ 0 ∧ y = -f / a := by
  have ha : a ≠ 0 := by
    intro he
    apply hf
    simpa [he] using h
  refine ⟨ha,(eq_div_iff ha).mpr ?_⟩
  exact eq_neg_of_add_eq_zero_left h

theorem noOrbit {ι : Type*} [Fintype ι] (p : ι → ι)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (v : ι → ℝ) (h : ∀ i, a * v (p i) = -(b * v i)) : ∀ i, v i = 0 := by
  classical
  have he (i : ι) : a * |v (p i)| = b * |v i| := by
    simpa only [abs_neg, abs_mul, abs_of_pos ha, abs_of_pos hb] using congrArg abs (h i)
  intro i
  by_contra hi
  let S := Finset.univ.filter (fun j => 0 < |v j|)
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,abs_pos.mpr hi⟩⟩
  have hp (j : ι) (hj : j ∈ S) : 0 < |v j| := (Finset.mem_filter.mp hj).2
  have hn (j : ι) (hj : j ∈ S) : p j ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact pos_of_mul_pos_right ((he j).symm ▸ mul_pos hb (hp j hj) :
      0 < a * |v (p j)|) ha.le
  rcases lt_or_gt_of_ne hne with hab | hba
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S (fun x => |v x|) hs
    have hlt := mul_lt_mul_of_pos_right hab (hp j hj)
    have hle := mul_le_mul_of_nonneg_left (hmax (p j) (hn j hj)) ha.le
    linarith [he j]
  · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S (fun x => |v x|) hs
    have hlt := mul_lt_mul_of_pos_right hba (hp j hj)
    have hle := mul_le_mul_of_nonneg_left (hmin (p j) (hn j hj)) ha.le
    linarith [he j]

theorem rowSystem {ι : Type*} [Fintype ι] (p : ι → ι) (o : ι)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hs : a + b = 1)
    (w : ι → ℝ) (ho : w o = 0)
    (h : ∀ i, b*w i+a*w (p i) = c) : c = 0 ∧ ∀ i, w i = 0 := by
  have hv := noOrbit p a b ha hb hne (fun i => w i - c)
    (by intro i; nlinarith [h i,congrArg (fun t : ℝ => t*c) hs])
  have hc : c = 0 := by linarith [hv o]
  exact ⟨hc,fun i => by linarith [hv i]⟩

theorem midpoint : ∃ w : Bool → ℚ, w false = 0 ∧ w true ≠ 0 ∧
    ∀ i, (1/2)*w i+(1/2)*w (!i) = 1 := by
  refine ⟨fun i => if i then 2 else 0, rfl, by decide, ?_⟩
  intro i
  cases i <;> norm_num

end HeightRank
#print axioms HeightRank.rankBudget
#print axioms HeightRank.kernelStep
#print axioms HeightRank.determinantOrder
#print axioms HeightRank.ratioBound
#print axioms HeightRank.extremal
#print axioms HeightRank.recover
#print axioms HeightRank.noOrbit
#print axioms HeightRank.rowSystem
#print axioms HeightRank.midpoint
