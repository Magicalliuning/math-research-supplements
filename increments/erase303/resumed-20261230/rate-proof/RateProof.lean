import LocalParent
import ConeProof

/-!
# The actual greedy orbit satisfies the growth and guard step

Liuning Peng (@Magicalliuning), with OpenAI Codex.
The polynomial-to-window argument follows the author's reduction R1.H2.R2.H2.R1
and is applied here to each terminal class. The growth input is the
polynomial-denominator bound of ModularDensity. The guard comes from R8.H1.
-/
open OMA.S_oeis_a303462 Filter Suffix303
open scoped Classical

namespace Terminal22
theorem growth (A : ℕ → ℕ) (upper : ∀ i, A i ≤ 10^i)
    (C E L : ℕ) (lo : ∀ i ≥ L, 10^i ≤ C*i^E*A i)
    (k N : ℕ) (hk : 0 < k) :
    ∃ n ≥ N, (10^k-1)*A n < A (n+k) := by
  by_contra! flat
  let D : ℝ := 10^k
  have dp : (1:ℝ) < D := one_lt_pow₀ (by norm_num) hk.ne'
  let z := (D-1)/D
  have dpos : 0 < D := by linarith
  have zp : 0 < z := div_pos (by linarith) dpos
  have zm : z < 1 := (div_lt_one dpos).mpr (by linarith)
  let s := N+L+1
  have bound (j : ℕ) : (A (s+k*j) : ℝ) ≤ 10^(s+k*j)*z^j := by
    induction j with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,pow_zero,mul_one]
      exact_mod_cast upper s
    | succ j ih =>
      let n := s+k*j
      have b : (A (n+k) : ℝ) ≤ (D-1)*A n := by
        have h := flat n (by unfold n s;omega)
        have u : 1 ≤ (10:ℕ)^k := Nat.one_le_pow _ _ (by decide)
        have hh : (A (n+k):ℝ) ≤ (((10:ℕ)^k-1:ℕ):ℝ)*A n := by exact_mod_cast h
        rw [Nat.cast_sub u,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hh
        exact hh
      have dz : D*z = D-1 := mul_div_cancel₀ _ dpos.ne'
      rw [Nat.mul_succ,←Nat.add_assoc]
      calc
        (A (n+k) : ℝ) ≤ (D*z)*A n := by rwa [dz]
        _ ≤ (D*z)*(10^n*z^j) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 10^(n+k)*z^(j+1) := by rw [pow_add,pow_succ];unfold D;ring
  let K := (C:ℝ)*(s+k:ℝ)^E
  have lim : Tendsto (fun j : ℕ => K*((j:ℝ)^E*z^j)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one E zp.le zm).const_mul K
  obtain ⟨j,hj,small⟩ := ((eventually_ge_atTop 1).and
    (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))).exists
  let m := s+k*j
  have scale : (m:ℝ) ≤ (s+k:ℝ)*j := by
    have u : m ≤ (s+k)*j := by
      unfold m
      nlinarith [Nat.le_mul_of_pos_right s (show 0 < j from hj)]
    exact_mod_cast u
  have lower : (10:ℝ)^m ≤ C*(m:ℝ)^E*A m := by
    exact_mod_cast lo m (by unfold m s;omega)
  have absurdity : (10:ℝ)^m < 10^m := by
    calc
      _ ≤ (C:ℝ)*(m:ℝ)^E*A m := lower
      _ ≤ (C:ℝ)*((s+k:ℝ)*j)^E*(10^m*z^j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) scale E)
          (by positivity)) (bound j) (by positivity) (by positivity)
      _ = 10^m*(K*((j:ℝ)^E*z^j)) := by unfold K;rw [mul_pow];ring
      _ < 10^m := by simpa only [mul_one] using
        (mul_lt_mul_of_pos_left small (show 0 < (10:ℝ)^m by positivity))
  exact lt_irrefl _ absurdity

theorem earlier_quotient {x n : ℕ} (seen : x = 0 ∨ ∃ i, 1 ≤ i ∧ a i = x)
    (nz : (x/10^n)%10 ≠ 0) :
    x/10^(n+1) = 0 ∨ ∃ i, 1 ≤ i ∧ a i = x/10^(n+1) := by
  by_cases he : x/10^(n+1) = 0
  · exact .inl he
  right
  rcases seen with hx|⟨_|k,hi,hx⟩
  · simp [hx] at nz
  · omega
  by_contra! miss
  have pos : 0 < 10^(n+1) := by positivity
  have lo : (x/10^(n+1))*10^(n+1) ≤ a (k+1) := by rw [hx];exact Nat.div_mul_le_self _ _
  have up : a (k+1) < (x/10^(n+1)+1)*10^(n+1) := by
    rw [hx,←Nat.div_lt_iff_lt_mul pos];omega
  have q := (Cone22.verified _ k _ (Nat.pos_of_ne_zero he) miss lo up).2.2
  rw [hx,Nat.add_sub_cancel] at q
  exact nz q

theorem first_step : OMA.R_oeis_a303462_R1_H2_R2_H2_R1_H3_R2.H1 := by
  intro d r k N _hd hr hk A
  obtain ⟨C,E,L,_,lower⟩ := mod_any_dense_poly (Nat.one_le_pow d 10 (by decide)) hr
  have cap (n) : (A n).card ≤ 10^n := by
    unfold A
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have dens (n) (hn : n ≥ L) : 10^n ≤ C*n^E*(A n).card := by
    refine (lower n hn).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro x hx
    obtain ⟨xlt,_,rem,hit⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨xlt,.inr hit,rem⟩
  obtain ⟨n,b,hit⟩ := growth (fun i => (A i).card) cap C E L dens k (N+d) hk
  refine ⟨n,by omega,by omega,hit,?_⟩
  intro x hx
  exact earlier_quotient (Finset.mem_filter.mp hx).2.1

theorem only_remaining :
    OMA.R_oeis_a303462_R1.H2 ↔ OMA.R_oeis_a303462_R1_H2_R2_H2_R1_H3_R2.H2 := by
  refine ⟨?_,fun h => OMA.R_oeis_a303462_R1_H2_R2_H2_R1_H3_R2.coverage first_step h⟩
  intro full C _
  refine ⟨1,0,0,by decide,by decide,?_⟩
  intro n _ A F
  have empty : F = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨_,e,low,_,pos,bad⟩ := Finset.mem_filter.mp hx
    have rem := Nat.mod_lt x (show 0 < 10^e by positivity)
    exact bad _ (rem.trans_le low) (Nat.mod_eq_of_lt rem) (.inr (full _ pos))
  simp [empty]
end Terminal22
#print axioms Terminal22.first_step
#print axioms Terminal22.only_remaining
