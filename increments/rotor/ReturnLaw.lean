import Locality
/-!
# Return times of rotor patterns
Liuning Peng (Magicalliuning), with OpenAI Codex (GPT-6).
-/
noncomputable section
namespace RotorTrace
open OMA.S_oeis_a402155 RotorHarmonic RotorCycles RotorSpectrum Finset Real

theorem read_modulus (r : ℕ) (hr : Odd r) :
    ∃ F : Finset Site, ∀ (n m : ℕ) (z w : ZTable), Balanced n z → Balanced m w →
      Match F z w → (r:ℤ) ∣ clock m - clock n := by
  obtain ⟨k,rfl⟩ := hr
  by_cases hk : k=0
  · subst k; exact ⟨∅,fun _ _ _ _ _ _ _ => by simp⟩
  obtain ⟨F,hF⟩ := exact_stencil k (by omega)
  refine ⟨F,fun n m z w hz hw h => ?_⟩
  have g := hF n m z w hz hw h
  let t := 2*k+1
  have ht : Odd t := ⟨k,rfl⟩
  have dvd : (t:ℤ) ∣ (2:ℤ)^t * (-1)^k * (clock m-clock n) := by
    refine ⟨((m:ℤ)*wave D t 0-2*wave (profile m) t 0) -
      ((n:ℤ)*wave D t 0-2*wave (profile n) t 0),?_⟩
    change (2:ℤ)^t*(-1)^k * (clock m-clock n) = ↑(2*k+1:ℕ) * _
    push_cast
    dsimp [t] at *
    unfold stencil at g
    linear_combination g
  have d := Int.natAbs_dvd_natAbs.mpr dvd
  apply Int.natAbs_dvd_natAbs.mp
  simp only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_one, one_pow, mul_one] at d ⊢
  exact (ht.coprime_two_right.pow_right t).dvd_of_dvd_mul_left d

lemma increase (i : ℤ) (n m : ℕ) (hm : n ≤ m) :
    profile n i ≤ profile m i ∧ profile m i - profile n i ≤ (m:ℤ) - n := by
  induction m, hm using Nat.le_induction with
  | base => omega
  | succ m _ ih =>
    have eq : c (m+1) i = c m i + if a (m+1)=i then 1 else 0 := by
      simp only [c,card_filter]
      rw [sum_Icc_succ_top (by omega)]
    unfold profile at *
    rw [eq]
    split <;> omega

theorem clock_slope (n m : ℕ) (hm : n ≤ m) :
    (m:ℤ)-n ≤ clock m-clock n ∧ clock m-clock n ≤ 5*((m:ℤ)-n) := by
  have a := increase 0 n m hm
  have b := increase 1 n m hm
  unfold clock
  omega

lemma time_difference (n m : ℕ) :
    (clock m:ℝ)-(clock n:ℝ) - 8/π*((m:ℝ)-n) = 2*(diff m 1 - diff n 1) := by
  have hf : 8/π = 3-2*(q 0-q 1) :=
    (div_eq_iff pi_ne_zero).mpr (by linarith [first])
  rw [hf]
  unfold clock profile diff
  push_cast
  ring

theorem returns (r : ℕ) (hr : Odd r) (ε : ℝ) (he : 0 < ε) :
    ∃ F : Finset Site, ∀ (n m : ℕ) (z w : ZTable), n < m → Balanced n z → Balanced m w →
      Match F z w → 2 ∣ (m-n) ∧ 2*r ≤ 5*(m-n) ∧
        ∃ j : ℤ, 0 < j ∧ clock m - clock n = 2*r*j ∧
          |(m:ℝ)-n - (π/4)*r*j| < ε := by
  obtain ⟨X,hX⟩ := read_modulus r hr
  obtain ⟨Y,hY⟩ := exact_parity
  obtain ⟨Z,hZ⟩ := read_diff 1 (4*ε/π) (by positivity)
  refine ⟨X ∪ Y ∪ Z,fun n m z w lt hz hw ha => ?_⟩
  have dv := hX n m z w hz hw (fun v h => ha v (by simp [h]))
  have eq := hY n m z w hz hw (fun v h => ha v (by simp [h]))
  unfold parityScore at eq
  have e : 2 ∣ m-n := by omega
  have e' : 2 ∣ clock m - clock n := by unfold clock;omega
  obtain ⟨j,hj⟩ := dv
  have jp : 2 ∣ j := by
    obtain ⟨k,hk⟩ := hr
    rw [hk] at hj
    push_cast at hj
    have y : ((2*(k:ℤ)+1)*j) = 2*(k*j)+j := by ring
    omega
  obtain ⟨i,hi⟩ := jp
  have diffclock : clock m - clock n = 2*r*i := by rw [hj,hi];ring
  have rate := clock_slope n m lt.le
  have pos : 0 < i := by
    by_contra! hn
    have g := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*(r:ℤ)) hn
    omega
  have sep : 2*r ≤ 5*(m-n) := by
    have h := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ i by omega) (by positivity : 0 ≤ 2*(r:ℤ))
    omega
  refine ⟨e,sep,i,pos,diffclock,?_⟩
  have near : |diff n 1 - diff m 1| < 4*ε/π := hZ n m z w hz hw
    (fun v h => ha v (by simp [h]))
  have val : (clock m:ℝ)-(clock n:ℝ)=2*r*i := by exact_mod_cast diffclock
  have id : (m:ℝ)-n - π/4*r*i = (π/4)*(diff n 1 - diff m 1) := by
    have eqn := time_difference n m
    rw [val] at eqn
    field_simp at eqn
    linarith
  rw [id,abs_mul,abs_of_pos (by positivity : 0 < π/4)]
  have := mul_lt_mul_of_pos_left near (by positivity : 0 < π/4)
  field_simp at this ⊢
  linarith

end RotorTrace
end
#print axioms RotorTrace.read_modulus
#print axioms RotorTrace.returns
