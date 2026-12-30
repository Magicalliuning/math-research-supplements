import RotorIdentity

/-!
A uniform tail estimate in elapsed walkers. The subtraction uses the
actual phases at both ends. No size or shape estimate for either prefix
is needed. Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
The test function is the positive part of a harmonic quadratic in a triangle.
-/
noncomputable section
namespace RotorWindow
open Finset RotorDual Compass RotorMode OMA.S_oeis_a402155

def ground (f : Pt → ℝ) (p : Pt) : ℝ := if p.2=0 then 0 else f p

lemma floor_charge (n : ℕ) (f : Pt → ℝ) (p : Pt) :
    site n (ground f) p = site n f p + if p.2=1 then (c n p.1:ℝ)*f (p.1,0) else 0 := by
  rcases p with ⟨x,y⟩
  by_cases hy : 1 ≤ y
  · by_cases h : y=1
    · subst y
      have cnt : sent n south (x,1) = (c n x:ℝ) := by
        have t : paid (U n (x,1)) south = (c n x:ℤ) :=
          RotorCycles.boundary_count (RotorCycles.actual n) x
        rw [sent,t,Int.cast_natCast]
      norm_num [site,ground,vect,Prod.mk_add_mk,cnt]
      ring
    have a : y ≠ 0 := by omega
    have b : y+1 ≠ 0 := by omega
    have d : y + -1 ≠ 0 := by omega
    simp [site,ground,vect,Prod.mk_add_mk,h,a,b,d]
  · have z : U n (x,y) = 0 := if_neg hy
    norm_num [site,sent,z,paid,show y≠1 by omega]

theorem general_test {B : ℤ} {n : ℕ} (b : Fits B n) (f : Pt → ℝ) :
    ∑ p ∈ faces B, site n f p + ∑ x ∈ Icc (-B) B, (c n x:ℝ)*f (x,0) =
      n * f (0,1) := by
  have a := test b (ground f) (by intro; simp [ground])
  simp only [floor_charge,sum_add_distrib] at a
  have e : (∑ p ∈ faces B, if p.2=1 then (c n p.1:ℝ)*f (p.1,0) else 0) =
      ∑ x ∈ Icc (-B) B, (c n x:ℝ)*f (x,0) := by
    rw [faces,sum_product]
    have h : (1:ℤ) ∈ Icc 0 B := mem_Icc.mpr ⟨by decide,by have := b.1;omega⟩
    simp only [sum_ite_eq',if_pos h]
  rw [e] at a
  simpa only [ground,one_ne_zero,if_false] using a

def cone (R : ℤ) (p : Pt) : ℤ :=
  if p.2 ≤ R then max 0 ((R-p.2)^2-p.1^2) else 0

def roof (R : ℤ) (p : Pt) : ℝ := cone R p

lemma nn (R : ℤ) (p : Pt) : 0 ≤ roof R p := by
  unfold roof
  suffices h : 0 ≤ cone R p by exact_mod_cast h
  unfold cone
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma on {R x y : ℤ} (hx : |x| ≤ R-y) : cone R (x,y) = (R-y)^2-x^2 := by
  have a := (abs_nonneg x).trans hx
  have b := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at b
  exact (if_pos (show y ≤ R by omega)).trans (max_eq_right (sub_nonneg.mpr b))

lemma off {R x y : ℤ} (hx : R-y ≤ |x|) : cone R (x,y) = 0 := by
  by_cases e : y ≤ R
  · have b := pow_le_pow_left₀ (sub_nonneg.mpr e) hx 2
    rw [sq_abs] at b
    exact (if_pos e).trans (max_eq_left (sub_nonpos.mpr b))
  exact if_neg e

def onSite (x t : ℤ) (s : ℕ) : ℤ :=
  paid s south * (-2*t-1) + paid s east * (2*x+1) +
  paid s north * (2*t-1) + paid s west * (-2*x+1)

lemma site_formula (x t : ℤ) (s : ℕ) :
    onSite x t s = 0 ∨ onSite x t s = -2*t-1 ∨
    onSite x t s = 2*x-2*t ∨ onSite x t s = 2*x-1 := by
  let q := (s:ℤ)/4
  have z : paid s west = q := rfl
  have aux : (paid s south=q ∧ paid s east=q ∧ paid s north=q) ∨
      (paid s south=q+1 ∧ paid s east=q ∧ paid s north=q) ∨
      (paid s south=q+1 ∧ paid s east=q+1 ∧ paid s north=q) ∨
      (paid s south=q+1 ∧ paid s east=q+1 ∧ paid s north=q+1) := by
    simp only [paid,q];omega
  rcases aux with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · left; rw [onSite,a,b,c,z];ring
  · right; left; rw [onSite,a,b,c,z];ring
  · right; right; left; rw [onSite,a,b,c,z];ring
  · right; right; right; rw [onSite,a,b,c,z];ring

lemma oscillation {x t : ℤ} (hx : |x| < t) (a b : ℕ) :
    onSite x t b - onSite x t a ≤ 4*t := by
  have h := abs_lt.mp hx
  rcases site_formula x t a with h₁|h₁|h₁|h₁ <;>
    rcases site_formula x t b with h₂|h₂|h₂|h₂ <;> omega

lemma roof_inside {R x y : ℤ} (hx : |x| < R-y) (n : ℕ) :
    site n (roof R) (x,y) = (onSite x (R-y) (U n (x,y)):ℝ) := by
  have t := abs_lt.mp hx
  simp only [site,vect,Prod.mk_add_mk,add_zero,roof,sent,onSite]
  rw [on hx.le,on (show |x| ≤ R-(y+ -1) by omega),
    on (show |x+1| ≤ R-y by rw [abs_le];omega),on (show |x| ≤ R-(y+1) by omega),
    on (show |x+ -1| ≤ R-y by rw [abs_le];omega)]
  push_cast
  ring

lemma paid_mono (a h : ℕ) (p : Pt) (d : Compass) :
    sent a d p ≤ sent (a+h) d p := by
  have lt := RotorCycles.clock_mono (Nat.le_add_right a h)
  have u : U a p ≤ U (a+h) p := by
    simp only [U,RotorCycles.row]
    split
    · exact Nat.count_monotone _ lt
    · exact le_rfl
  unfold sent
  apply Int.cast_le.mpr
  cases d <;> simp only [paid] <;> omega

lemma roof_outside (R : ℤ) (a h : ℕ) (p : Pt) (z : cone R p = 0) :
    site (a+h) (roof R) p - site a (roof R) p ≤ 0 := by
  have g : roof R p = 0 := by simp [roof,z]
  have u (d : Compass) : sent (a+h) d p * (roof R p - roof R (p+vect d)) ≤
      sent a d p * (roof R p - roof R (p+vect d)) :=
    mul_le_mul_of_nonpos_right (paid_mono a h p d) (sub_nonpos.mpr (g.le.trans (nn _ _)))
  rw [sub_nonpos,site,site]
  exact add_le_add (add_le_add (add_le_add (u _) (u _)) (u _)) (u _)

def active (R : ℤ) (p : Pt) : Prop := |p.1| < R-p.2
instance (R : ℤ) : DecidablePred (active R) := fun p => inferInstanceAs (Decidable (|p.1| < R-p.2))

lemma site_upper (R : ℤ) (a h : ℕ) (p : Pt) (hy : 0 ≤ p.2) :
    site (a+h) (roof R) p - site a (roof R) p ≤
      if 1 ≤ p.2 ∧ active R p then ((4*(R-p.2):ℤ):ℝ) else 0 := by
  rcases p with ⟨x,y⟩
  change 0 ≤ y at hy
  by_cases b : 1 ≤ y
  · split
    · rename_i g
      have v : |x| < R-y := g.2
      rw [roof_inside v,roof_inside v]
      exact_mod_cast oscillation v (U a (x,y)) (U (a+h) (x,y))
    · rename_i g
      exact roof_outside R a h _ (off (le_of_not_gt fun t => g ⟨b,t⟩))
  have z (n : ℕ) : U n (x,y) = 0 := if_neg b
  norm_num [site,sent,z,paid,b]

end RotorWindow
end
#print axioms RotorWindow.general_test
#print axioms RotorWindow.oscillation
#print axioms RotorWindow.site_upper
