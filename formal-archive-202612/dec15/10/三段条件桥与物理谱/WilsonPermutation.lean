import Mathlib
namespace WilsonPermutation

theorem small_cyclic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗ[ℝ] E) (N : ℕ) (hn : 0 < N) (hp : T ^ N = 1)
    (hc : ∀ (x : E) (k : ℕ), ‖(T^k) x - x‖ ≤ ‖x‖ / 2) :
    T = 1 := by
  ext x
  let y := T x - x
  have telescope : ∑ k ∈ Finset.range N, (T^k) y = 0 := by
    calc
      _ = ∑ k ∈ Finset.range N, ((T^(k+1)) x - (T^k) x) := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [y, map_sub, pow_succ]
        rfl
      _ = (T^N) x - (T^0) x := Finset.sum_range_sub (fun k => (T^k) x) N
      _ = 0 := by rw [hp, pow_zero, sub_self]
  have est : (N : ℝ)*‖y‖ ≤ (N : ℝ)*(‖y‖ / 2) := by
    calc
      (N : ℝ)*‖y‖ = ‖∑ k ∈ Finset.range N, ((T^k) y - y)‖ := by
        simp [Finset.sum_sub_distrib, telescope]
        rw [← Nat.cast_smul_eq_nsmul ℝ N y, norm_smul, Real.norm_natCast]
      _ ≤ ∑ k ∈ Finset.range N, ‖(T^k) y - y‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, ‖y‖ / 2 := Finset.sum_le_sum fun k _ => hc y k
      _ = (N : ℝ)*(‖y‖ / 2) := by simp
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have he := le_of_mul_le_mul_left est hn'
  have hz : ‖y‖ = 0 := by linarith [norm_nonneg y]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem remove_cross {R : Type*} [Ring R] (P V W Y : R)
    (hp : P*V = P) (hw : W*P = P) : P*(Y-V*Y*W)*P = 0 := by
  rw [mul_sub, sub_mul, ← mul_assoc P, ← mul_assoc P, hp, mul_assoc (P*Y), hw, sub_self]

theorem shifted_gap {m d x y : ℝ} (hx : m ≤ x) (hy : y ≤ d) :
    m - d ≤ x - y := by linarith

#print axioms small_cyclic
#print axioms remove_cross
#print axioms shifted_gap
end WilsonPermutation
