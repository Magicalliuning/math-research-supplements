import Mathlib.Tactic

/- Local steps only. The random construction and limiting arguments are in the note. -/
namespace E86Parallel
open Finset
noncomputable section

theorem glued_square {V I : Type*} (c : V → I) (H : I → V → V → Prop)
    (x y z t : V) (safe : ∀ i, ¬(H i x y ∧ H i y z ∧ H i z t ∧ H i t x)) :
    let E := fun u v => c u = c v ∧ H (c u) u v
    ¬(E x y ∧ E y z ∧ E z t ∧ E t x) := by
  dsimp
  rintro ⟨⟨a,h⟩, ⟨b,j⟩, ⟨d,k⟩, _, l⟩
  exact safe (c x) ⟨h, a.symm ▸ j, (a.trans b).symm ▸ k, ((a.trans b).trans d).symm ▸ l⟩

theorem diagonal {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℝ) :
    (∑ i, f i)^2 = (∑ i, f i ^2) +
        ∑ i, ∑ j ∈ univ.erase i, f i * f j := by
  rw [sq, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sq, add_comm]
  exact (sum_erase_add _ _ (mem_univ i)).symm

theorem corner_balance (e o a single otherOpp b : ℝ)
    (h : b + (e-o) = a - single - 2*otherOpp)
    (hs : 0 ≤ single) (ho : 0 ≤ otherOpp) : b+(e-o) ≤ a := by linarith

theorem pair_decomposition (p q w z v : ℝ) (hz : z ≤ 1)
    (h : (2-z)*v = z*w*p+2*(1-z)*q^2) :
    v - q^2 = z/(2-z)*(w*p-q^2) := by
  have hd : 2-z ≠ 0 := by linarith
  field_simp
  linarith

theorem conditional_moment (p q a L U J z v : ℝ) (h : U+(1-z)*J ≠ 0)
    (eqn : (U+(1-z)*J)*v = z*L*p+(1-z)*(U+J)*q*a) :
    v - q*a = z / (U+(1-z)*J) * (L*p-U*q*a) := by
  field_simp
  linarith

theorem step_mixing (a : ℝ) (ha : 0 < a) (h : a < 1) :
    0 < a/(2-a) ∧ a/(2-a) < 1 ∧ (2-a)* (a/(2-a)) = a := by
  have hp : 0 < 2-a := by linarith
  exact ⟨div_pos ha hp, (div_lt_one hp).mpr (by linarith), mul_div_cancel₀ _ hp.ne'⟩

theorem common_mass (x y : ℝ) (head : 0 ≤ x) (rem : x ≤ y) (w : ℝ)
    (pos : 0 ≤ w) (lt : w ≤ 1) :
    0 ≤ w * (y-x) + w*(1-w)*x := by
  exact add_nonneg (mul_nonneg pos (sub_nonneg.mpr rem))
    (mul_nonneg (mul_nonneg pos (sub_nonneg.mpr lt)) head)

theorem corner_gap (a p t : ℝ) (hp : p^2 ≤ t) (h : 0 < a) (k : a < 1) :
    (a/(2-a)*p)^2 ≤ a^2/(3-2*a)*t := by
  have h1 : 0 < 2-a := by linarith
  have h2 : 0 < 3-2*a := by linarith
  calc
    _ = a^2*p^2/(2-a)^2 := by rw [div_mul_eq_mul_div, div_pow, mul_pow]
    _ ≤ a^2*p^2/(3-2*a) := by
      exact div_le_div_of_nonneg_left (by positivity) h2 (by nlinarith [sq_nonneg (a-1)])
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg a)) h2.le

theorem spectral_doubling (f x y b : ℝ) (hf : 0 < f) (hb : 0 ≤ b)
    (big : b * f ≤ x) (cs : x^2 ≤ y*f) : b^2 * f ≤ y := by
  have ha := pow_le_pow_left₀ (mul_nonneg hb hf.le) big 2
  apply le_of_mul_le_mul_right _ hf
  nlinarith [ha.trans cs]

theorem product_witness (w R q T d : ℝ) (t : 0 < T)
    (r : T^2 ≤ R) (x : 2*T ≤ q)
    (mix : |w - R*q| ≤ d) : 2*T^3-d ≤ w := by
  have h := (abs_le.mp mix).1
  nlinarith [mul_le_mul r x (by linarith) (by nlinarith)]

theorem odd_change (D q a : ℝ) (sep : q - D/2 - q^2 ≤ a * (q-q^2)) :
    2*q*(1-q)*(1-a) ≤ D := by linarith

theorem space_budget (rate gamma c : ℝ)
    (h : 6*c < 2*gamma-rate) :
    0 < -4*c-rate-2*(c-gamma) := by linarith

theorem rank_star (c down up r : ℝ) (lo : 19/100 ≤ c) (hi : c ≤ 1/4)
    (hl : 19/100 ≤ down) (hu : 4*c/5 ≤ up) (hr : 0 ≤ r) (hh : r ≤ 1) :
    27/500 ≤ 2*(r*down+(1-r)*up)-c := by
  have a : 19/125 ≤ up := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl hr,
    mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hh)]

theorem thin_moment (x y : ℝ) (emp : 27/64 ≤ x) (opp : y ≤ 3/64) :
    3/8 ≤ x-y := by linarith

theorem guard_budget (good bad L b k : ℝ)
    (p : 0 ≤ k) (g : (L-6)*b ≤ good) (d : bad ≤ 6*b) :
    ((L-6)*(3/8)*k - 6)*b ≤ good*(3/8)*k-bad := by
  linarith [mul_le_mul_of_nonneg_right g p]

theorem weighted_star {ι : Type*} [Fintype ι] (s w : ι → ℝ) (a : ℝ)
    (hs : ∀ i, a ≤ s i) (hw : ∀ i, 0 ≤ w i) (tot : ∑ i, w i = 1) :
    a ≤ ∑ i, w i * s i := by
  calc
    a = (∑ i, w i) * a := by rw [tot, one_mul]
    _ = _ := sum_mul ..
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hw i)

theorem positive_tail (a u v : ℝ) (m : a ≤ u) (upper : u ≤ a/2+v) :
    a/2 ≤ v := by linarith

theorem energy_lower (E W V p : ℝ) (hw : 0 < W) (hv : 0 < V)
    (hp : 0 ≤ p) (tail : p*W^2 ≤ E) (sqsum : V ≤ W) :
    p*W ≤ E/V := by
  apply (le_div_iff₀ hv).mpr
  nlinarith [mul_le_mul_of_nonneg_left sqsum (mul_nonneg hp hw.le)]

theorem density_passage (p s t d : ℝ) (hp : p ≤ 1) (ps : 0 ≤ s)
    (pt : 0 ≤ t) (hs : s ≤ 1)
    (lower : s*((1-t)*p) ≤ d) : p - ((1-s)+t) ≤ d := by
  nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left hp (mul_nonneg ps pt), mul_le_mul_of_nonneg_right hs pt]

end
end E86Parallel

#print axioms E86Parallel.glued_square
#print axioms E86Parallel.diagonal
#print axioms E86Parallel.corner_balance
#print axioms E86Parallel.pair_decomposition
#print axioms E86Parallel.conditional_moment
#print axioms E86Parallel.step_mixing
#print axioms E86Parallel.common_mass
#print axioms E86Parallel.corner_gap
#print axioms E86Parallel.spectral_doubling
#print axioms E86Parallel.product_witness
#print axioms E86Parallel.odd_change
#print axioms E86Parallel.space_budget
#print axioms E86Parallel.rank_star
#print axioms E86Parallel.thin_moment
#print axioms E86Parallel.guard_budget
#print axioms E86Parallel.weighted_star
#print axioms E86Parallel.positive_tail
#print axioms E86Parallel.energy_lower
#print axioms E86Parallel.density_passage
