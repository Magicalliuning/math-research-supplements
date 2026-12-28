import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Distance30

theorem hermitian_cut (s : ℕ) (h : 25^2 * 26 ≤ 4 * 50 * s) :
    82 ≤ s := by omega

theorem ovoid_cap (k l : ℕ) (h : 36 = 26+5*k+5*l) : k ≤ 2 := by omega

theorem tangent_parity (s : ℕ) (h : 6=1+2*s) : False := by omega

theorem support_collision (m : ℕ) (h : 26*m = 13^2) : False := by omega

-- Scale the two axes of the ellipse separately. The origin stays inside.
theorem ray (x y a t : ℝ) (ha : a^2 < 1) (ht : 0 < t)
    (h : (x-a)^2+y^2=1) (h' : (t*x-a)^2+(t*y)^2=1) : t=1 := by
  have hp : 0 < t*(x^2+y^2)+(1-a^2) :=
    add_pos_of_nonneg_of_pos (mul_nonneg ht.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (sub_pos.mpr ha)
  have he : (t-1)*(t*(x^2+y^2)+(1-a^2)) = 0 := by
    calc
      _ = ((t*x-a)^2+(t*y)^2-1) - t*((x-a)^2+y^2-1) := by ring
      _ = 0 := by rw [h,h']; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp.ne')

theorem sparse (n u s j : ℕ) (hn : 14 ≤ n) (he : u=2*j)
    (h : n-1 ≤ u ∨ 20 ≤ u) (hbig : 3*u ≤ s) (hsmall : n ≤ 17 → 4*u ≤ s) :
    54 ≤ s := by omega

theorem full (m s : ℕ) (h : (m≤8 ∧ 2*m + 3*(24-m) ≤ s) ∨
    (m≤4 ∧ 2*m + 3*(20-m) ≤ s)) : 56 ≤ s := by omega

theorem minimum_layer (c s : ℕ) (hc : 625≤25*c) (hs : 2*c≤s)
    (hu : s≤52) (h26 : c≠26) : c=25 ∧ s≤2*c+2 := by omega

theorem sumset26 (size stabilizer k : ℕ) (hl : 26 ≤ size) (hu : 25*size ≤ 26^2)
    (hk : 52 ≤ size+stabilizer) (he : size=stabilizer*k)
    (hs : stabilizer=1 ∨ stabilizer=5 ∨ 25 ∣ stabilizer) : False := by
  rcases hs with h|h|⟨j,h⟩
  · omega
  · omega
  · have hz : size = 25*(j*k) := by rw [he,h,Nat.mul_assoc]
    omega

theorem plane_degree (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 5)
    (h : 4 ≤ a ∨ 15 ≤ b) : False := by omega

theorem endpoint_count (s k : ℕ) (he : s=2*k) (h : ¬s≤52) : 54≤s := by omega

#print axioms hermitian_cut
#print axioms ovoid_cap
#print axioms tangent_parity
#print axioms support_collision
#print axioms ray
#print axioms sparse
#print axioms full
#print axioms minimum_layer
#print axioms sumset26
#print axioms plane_degree
#print axioms endpoint_count
end Distance30
