import LandingGeometry
import RowsBound

/-!
A uniform logarithmic bound with leading coefficient 1 / π. The height
estimate used to terminate the rows is due to @joaotiagojose.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorMode
open Finset RotorDual RotorOdometer RotorDepartures OMA.S_oeis_a402155

def cap (n : ℕ) := Nat.sqrt (121*n)

lemma columns {n : ℕ} (hn : 1 ≤ n) {p : Pt} (h : U n p ≠ 0) :
    1 ≤ p.2 ∧ p.2 ≤ (cap n:ℤ) ∧ |p.1| ≤ (cap n:ℤ) := by
  obtain ⟨T,_,_,e,_,hx,hy,_⟩ := HalfPlane.growth hn
  have t : stopTime n = T := by rw [stopTime,if_neg (by omega)];exact e.symm
  have a : 1 ≤ p.2 := by
    by_contra bad
    exact h (if_neg bad)
  have d : dep T p ≠ 0 := by simpa only [U,t,RotorCycles.row,if_pos a] using h
  unfold dep at d
  rw [Nat.count_eq_card_filter_range] at d
  obtain ⟨k,hk⟩ := card_pos.mp (Nat.pos_of_ne_zero d)
  obtain ⟨lt,eq⟩ := mem_filter.mp hk
  have hkt := (mem_range.mp lt).le
  have x : p.1^2 ≤ 24*(n:ℤ) := eq ▸ hx k hkt
  have y : p.2^2 ≤ 121*(n:ℤ) := eq ▸ hy k hkt
  have b (j : ℤ) (u : j^2 ≤ 121*(n:ℤ)) : |j| ≤ (cap n:ℤ) := by
    have c : j.natAbs * j.natAbs ≤ 121*n := by
      have f : |j| * |j| ≤ 121*(n:ℤ) := by rwa [← sq,sq_abs]
      rw [← Int.natCast_natAbs] at f
      exact_mod_cast f
    have v : j.natAbs ≤ cap n := Nat.le_sqrt.mpr c
    rw [← Int.natCast_natAbs]
    exact_mod_cast v
  exact ⟨a,(le_abs_self _).trans (b _ y),b _ (by linarith)⟩

def rectangleSet (m : ℤ) (N l : ℕ) : Finset Pt :=
  Icc (m-l) (m+l) ×ˢ (Icc 1 N).image (fun t : ℕ => (t:ℤ))

lemma rectangle_cover {n : ℕ} (hn : 1 ≤ n) (m : ℤ) (p : Pt) (h : U n p ≠ 0) :
    p ∈ rectangleSet m (cap n) (cap n + m.natAbs) := by
  obtain ⟨a,b,c⟩ := columns hn h
  have t := abs_le.mp c
  simp only [rectangleSet,mem_product,mem_Icc,mem_image]
  exact ⟨by omega, p.2.toNat,by omega,by omega⟩

lemma height_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cap n :=
  Nat.le_sqrt.mpr (by omega)

lemma log_cap {n : ℕ} (hn : 1 ≤ n) :
    2 * Real.log (cap n) ≤ 120 + Real.log n := by
  have h : 0 < (cap n:ℝ) := by exact_mod_cast (show 0 < cap n from height_pos hn)
  have sqle : (cap n:ℝ)*(cap n:ℝ) ≤ 121*(n:ℝ) := by exact_mod_cast Nat.sqrt_le (121*n)
  have q := Real.log_le_log (mul_pos h h) sqle
  rw [Real.log_mul h.ne' h.ne',Real.log_mul (by norm_num) (by positivity)] at q
  linarith only [q,Real.log_le_sub_one_of_pos (show (0:ℝ) < 121 by norm_num)]

theorem row_comparison {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    |mode n m| ≤ (2/Real.pi)*(1 + Real.log (cap n)) + 5196 := by
  let S := rectangleSet m (cap n) (cap n + m.natAbs)
  have hs : ∀ p ∈ S, 1 ≤ p.2 := by
    intro p hp
    obtain ⟨t,ht,eq⟩ := mem_image.mp (mem_product.mp hp).2
    rw [← eq]
    exact_mod_cast (mem_Icc.mp ht).1
  have a : mode n m = ∑ p ∈ S, angular m (U n p) p := by
    apply finsum_eq_sum_of_support_subset
    intro p hp
    apply rectangle_cover hn m p
    intro z
    apply hp
    change angular m (U n p) p = 0
    rw [z];exact (empty_phase m p).1
  have b : |∑ p ∈ S, rowCell m (U n p) p| ≤ (2/Real.pi)*(1 + Real.log (cap n)) := by
    unfold S rectangleSet
    rw [sum_product_right,sum_image]
    · exact rectangle m (U n) (height_pos hn) (cap n + m.natAbs)
    · intro i _ j _ e
      exact Int.ofNat_injective e
  have t := (abs_sum_le_sum_abs
      (fun p => rowCell m (U n p) p - angular m (U n p) p) S).trans (model_error m (U n) S hs)
  rw [sum_sub_distrib,← a] at t
  rw [abs_le] at t b ⊢
  constructor <;> linarith only [t,b]

theorem explicit_log (n : ℕ) (m : ℤ) :
    |(c n m:ℝ) - n*q m| ≤ Real.log ((n:ℝ)+1)/Real.pi + 12505700 := by
  by_cases z : n=0
  · subst n
    norm_num [c]
  have hn : 1 ≤ n := by omega
  have a := abs_le.mp (row_comparison hn m)
  have b := abs_le.mp (uniform n m)
  have up : (2/Real.pi)*(1 + Real.log (cap n)) ≤ Real.log ((n:ℝ)+1)/Real.pi + 50 := by
    have x := log_cap hn
    have y := Real.log_le_log (by positivity : 0 < (n:ℝ)) (show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
    field_simp
    linarith only [x,y,Real.pi_gt_three]
  rw [abs_le]
  constructor <;> linarith only [a,b,up]

end RotorMode
end
#print axioms RotorMode.columns
#print axioms RotorMode.explicit_log
