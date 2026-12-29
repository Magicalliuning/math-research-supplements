import Size
/-!
# Near-maximal growth windows for actual decimal values
Liuning Peng (Magicalliuning), with OpenAI Codex.
The window inequality matches the generic leading-block lemma of the
A301743 project (Window.lean). Here it is proved from the A303462 orbit.
-/
open Filter
open scoped Classical
namespace Suffix303

theorem growth (k : ℕ) (hk : 0 < k) (N : ℕ) :
    ∃ n ≥ N, 2*(10^k*(levels n).card) < 2*(levels (n+k)).card + (levels n).card := by
  by_contra! bad
  let D : ℝ := 10^k
  have d1 : 1 ≤ D := one_le_pow₀ (by norm_num)
  have dp : 0 < D := by linarith
  let z := (2*D-1)/(2*D)
  have zp : 0 < z := div_pos (by linarith) (by positivity)
  have zm : z < 1 := (div_lt_one (by positivity : (0:ℝ) < 2*D)).mpr (by linarith)
  let s := 4*N+2
  have bound (j : ℕ) :
      ((levels (s+k*j)).card : ℝ) ≤ (10:ℝ)^(s+k*j) * z^j := by
    induction j with
    | zero =>
      have h : (levels s).card ≤ 10^s := by
        simpa [levels] using (Finset.card_filter_le (Finset.range (10^s)) values)
      simp only [Nat.mul_zero,Nat.add_zero,pow_zero,mul_one]
      exact_mod_cast h
    | succ j ih =>
      let n := s+k*j
      have nn : n ≥ N := by unfold n s;omega
      have b : 2*((levels (n+k)).card : ℝ) + (levels n).card ≤ 2*(D*(levels n).card) := by
        unfold D
        exact_mod_cast bad n nn
      have bz : 2*D*z=2*D-1 := mul_div_cancel₀ _ (by positivity)
      rw [Nat.mul_succ,←Nat.add_assoc]
      calc
        ((levels (n+k)).card : ℝ) ≤ (D*z)*(levels n).card := by
          nlinarith only [b,congrArg (fun r : ℝ => r*(levels n).card) bz]
        _ ≤ (D*z)*(10^n*z^j) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 10^(n+k) * z^(j+1) := by rw [pow_add,pow_succ];unfold D;ring
  let C : ℝ := 300*((2*(N:ℝ)+1+2*k)^2)
  have lim : Tendsto (fun j : ℕ => C*((j:ℝ)^2*(z^4)^j)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2
      (show 0 ≤ z^4 by positivity) (pow_lt_one₀ zp.le zm (by decide : 4 ≠ 0))).const_mul C
  obtain ⟨j,jp,small⟩ := ((eventually_ge_atTop 1).and
    (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  let q := 2*(N+k*j)+1
  have odd : Odd q := ⟨N+k*j,rfl⟩
  have qp : 2 ≤ q := by
    have h := Nat.mul_pos hk (show 0 < j from jp)
    unfold q;omega
  have lower : (10:ℝ)^(2*q) ≤ 300*(q:ℝ)^2*(levels (2*q)).card := by
    exact_mod_cast size_bound qp odd
  have upper := bound (4*j)
  rw [show s+k*(4*j)=2*q by unfold s q;ring,pow_mul z 4 j] at upper
  have qU : (q : ℝ) ≤ (2*N+1+2*k : ℝ)*j := by
    have h : q ≤ (2*N+1+2*k)*j := by
      unfold q
      nlinarith [Nat.le_mul_of_pos_right N (show 0 < j from jp)]
    exact_mod_cast h
  have result : (10:ℝ)^(2*q) < 10^(2*q) := by
    calc
      _ ≤ 300*(q:ℝ)^2*(levels (2*q)).card := lower
      _ ≤ 300*((2*N+1+2*k : ℝ)*j)^2*(10^(2*q)*(z^4)^j) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) qU 2)
          (by norm_num)) upper (by positivity) (by positivity)
      _ = 10^(2*q) * (C*((j:ℝ)^2*(z^4)^j)) := by unfold C;ring
      _ < 10^(2*q) := by simpa only [mul_one] using
          (mul_lt_mul_of_pos_left small (show 0 < (10:ℝ)^(2*q) by positivity))
  exact (lt_irrefl _ result)
end Suffix303
#print axioms Suffix303.growth
