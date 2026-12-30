import Table
import Transitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
namespace Pyramid.Kernel
open Real
noncomputable def delta : ℝ := arccos (14399 / 14401)
theorem delta_pos : 0 < delta := arccos_pos.mpr (by norm_num)
theorem delta_small : delta < π := arccos_lt_pi.mpr (by norm_num)
theorem delta_cos : cos delta = 14399/14401 := cos_arccos (by norm_num) (by norm_num)
theorem delta_sin : sin delta = 240/14401 := by
  have h := sin_sq_add_cos_sq delta
  rw [delta_cos] at h
  have hn := sin_nonneg_of_nonneg_of_le_pi delta_pos.le delta_small.le
  nlinarith

theorem Dpos : (0:ℝ) < D := by norm_num [D]

structure Encloses (r : Ray) (a : ℝ) : Prop where
  lo : (r.lo:ℝ)/D ≤ cos a
  hi : cos a ≤ (r.hi:ℝ)/D
  sn : sin a ≤ (r.sn:ℝ)/D
  ends : -D ≤ r.lo ∧ r.hi ≤ D
  tl : 0 ≤ r.tl
  tu : 0 ≤ r.tu
  loTest : 3*r.hi < D ∨ sq (r.tl*r.hi) ≤ (sq D - sq r.hi)*sq D
  hiTest : (sq D - sq (lower r))*sq D ≤ sq (r.tu*lower r)

theorem ray_sound (r : Ray) (x y z : ℤ) (a : ℝ) (hr : rayOK r x y z = true)
    (hx : (x:ℝ) = z*cos a) (hy : (y:ℝ) = z*sin a) : Encloses r a := by
  simp only [rayOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hr
  rcases hr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hz,hl⟩, _⟩,hu⟩,ha⟩,hb⟩,hs⟩,_⟩,htl⟩,htu⟩,ht⟩,ht'⟩
  have hp : (0:ℝ) < z := by exact_mod_cast hz
  have h1 : (r.lo:ℝ)*z ≤ (x:ℝ)*D := by exact_mod_cast ha
  have h2 : (x:ℝ)*D ≤ (r.hi:ℝ)*z := by exact_mod_cast hb
  have h3 : (y:ℝ)*D ≤ (r.sn:ℝ)*z := by exact_mod_cast hs
  rw [hx] at h1 h2
  rw [hy] at h3
  refine ⟨?_,?_,?_,⟨hl,hu⟩,htl,htu,ht,ht'⟩
  · apply (div_le_iff₀ Dpos).mpr
    apply le_of_mul_le_mul_left _ hp
    linarith only [h1]
  · apply (le_div_iff₀ Dpos).mpr
    apply le_of_mul_le_mul_left _ hp
    linarith only [h2]
  · apply (le_div_iff₀ Dpos).mpr
    apply le_of_mul_le_mul_left _ hp
    linarith only [h3]

/-- The final ray is the first overshoot. The trigonometric argument
uses no external numerical approximation to pi. -/
theorem grid_sound (g : List Ray) (x y z : ℤ) (a : ℝ)
    (h : raysOK g x y z = true)
    (hz : (0:ℝ) < z)
    (hx : (x:ℝ) = z*cos a) (hy : (y:ℝ) = z*sin a)
    (ha : 0 ≤ a) (ha' : a < 2*π) :
    π < a + ((g.length-1:ℕ):ℝ)*delta ∧
    ∀ (i:ℕ) r, g[i]? = some r → Encloses r (min π (a+(i:ℝ)*delta)) := by
  induction g generalizing a x y z with
  | nil => simp [raysOK] at h
  | cons r rs ih =>
    rw [raysOK] at h
    split at h
    next hn =>
      have hy' : (y:ℝ) < 0 := by exact_mod_cast hn
      have hp : π < a := by
        by_contra! hpi
        have := mul_nonneg hz.le (sin_nonneg_of_nonneg_of_le_pi ha hpi)
        linarith
      simp only [Bool.and_eq_true,List.isEmpty_iff] at h
      have he := h.1.1
      subst rs
      simp only [List.length_cons,List.length_nil,Nat.add_sub_cancel,Nat.cast_zero,zero_mul,add_zero]
      refine ⟨hp,?_⟩
      intro i s hi
      cases i with
      | zero =>
        simp at hi
        subst s
        rw [Nat.cast_zero,zero_mul,add_zero,min_eq_left hp.le]
        exact ray_sound _ _ _ _ _ h.2 (by simp) (by simp)
      | succ n => simp at hi
    next hn =>
      have hy' : (0:ℝ) ≤ y := by exact_mod_cast (not_lt.mp hn)
      have hp : a ≤ π := by
        by_contra! hpi
        have hs := sin_pos_of_pos_of_lt_pi (show 0 < a-π by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hs
        have := mul_neg_of_pos_of_neg hz (neg_pos.mp hs)
        linarith
      rw [Bool.and_eq_true] at h
      have hh := ih _ _ _ (a+delta) h.2 (by push_cast; positivity)
        (by push_cast; rw [hx,hy,Real.cos_add,delta_cos,delta_sin]; ring)
        (by push_cast; rw [hx,hy,Real.sin_add,delta_cos,delta_sin]; ring)
        (add_nonneg ha delta_pos.le) (by linarith [delta_small])
      constructor
      · have hr : 1 ≤ rs.length := by
          cases rs with
          | nil => simp [raysOK] at h
          | cons s ss => simp
        have t := hh.1
        rw [Nat.cast_sub hr,Nat.cast_one] at t
        simp only [List.length_cons,Nat.add_sub_cancel]
        linarith
      · intro i s hi
        cases i with
        | zero =>
          simp at hi
          subst s
          rw [Nat.cast_zero,zero_mul,add_zero,min_eq_right hp]
          exact ray_sound _ _ _ _ _ h.1 hx hy
        | succ n =>
          simp only [List.getElem?_cons_succ] at hi
          rw [Nat.cast_succ, show a + ((n:ℝ)+1)*delta = a+delta+n*delta by ring]
          exact hh.2 n s hi

theorem cell_exists (m j : ℕ) (b : ℝ)
    (hj : j < m) (hb : j*delta ≤ b) (hk : b ≤ m*delta) :
    ∃ i, j ≤ i ∧ i < m ∧ i*delta ≤ b ∧ b ≤ ((i:ℝ)+1)*delta := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt (m*delta) b with h|h
    · exact ⟨m,by omega,by omega,h,by simpa using hk⟩
    · have : j < m := by
        by_contra! he
        have h' : (m:ℝ)*delta ≤ j*delta :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast he) delta_pos.le
        linarith
      obtain ⟨i,hi,hj',ha,ha'⟩ := ih this h.le
      exact ⟨i,hi,by omega,ha,ha'⟩
#print axioms delta_pos
#print axioms delta_small
#print axioms delta_cos
#print axioms delta_sin
#print axioms Dpos
#print axioms ray_sound
#print axioms grid_sound
#print axioms cell_exists
end Pyramid.Kernel
