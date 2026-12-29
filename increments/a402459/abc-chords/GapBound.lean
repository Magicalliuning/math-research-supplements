import Compression

namespace ChordABC
open OAI.NumberTheory.ABC

theorem save {R c T J S m : ℕ} (hJ : 0<J) (hT : 0<T) (hc : c≤3*T)
    (hr : R*S^3≤3*J*c) (hh : T*J^(m+1)≤(2*S^3)^(m+1)) :
    R^(m+1) ≤ (3*6^(m+1))*c^m := by
  have h1 := Nat.mul_le_mul_left (R^(m+1)) hh
  rw [mul_pow,show R^(m+1)*(2^(m+1)*(S^3)^(m+1)) =
      2^(m+1)*(R*S^3)^(m+1) by rw [mul_pow];ring] at h1
  have h2 := h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))
  have h3 : R^(m+1)*T ≤ 6^(m+1)*c^(m+1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<J^(m+1) by positivity)
    rw [←mul_assoc] at h2
    refine h2.trans_eq ?_
    rw [←mul_pow,show 2*(3*J*c)=(6*c)*J by ring,mul_pow,mul_pow]
  apply Nat.le_of_mul_le_mul_right _ hT
  rw [pow_succ c] at h3
  linarith only [h3,Nat.mul_le_mul_left (6^(m+1)*c^m) hc]

theorem limit_abc (m : ℕ) (hm : 1≤m) :
    ∃ L₀ : ℕ, ∀ L k A B J : ℕ, 0<L → 1<A → B+1=A+3^L →
      B<2*3^L → A*B=J^2 → 3^k∣J →
      3^L*J^(m+1)≤(2*(3^k)^3)^(m+1) → L≤L₀ := by
  obtain ⟨C,hC⟩ := abc_power_bound (K:=3*6^(m+1)) hm
    (show 0<3*6^(m+1) by positivity)
  refine ⟨(2*C^2)^(m+1),?_⟩
  intro L k A B J hL hA he hB hj hd hs
  obtain ⟨a,c,ha,hac,hl,hc,hr⟩ := compress hL hA he hB hj hd
  have hJ : 0<J := by
    have hT : 0<3^L := by positivity
    have hp : 0<A*B := Nat.mul_pos (by omega) (by omega)
    by_contra! hn
    rw [hj,show J=0 by omega] at hp
    omega
  have hr' := save hJ (by positivity) hc hr hs
  have hbc := hC a 1 c ha (by decide) hac (by simp) hr'
  have hs' : 3^k ≤ C := by
    have h := Nat.pow_le_pow_right (show 0<3^k by positivity) (show 1≤2 by decide)
    rw [pow_one] at h
    omega
  have hpow : (3^k)^3≤C^2 := by
    have h' := Nat.mul_le_mul (hl.trans hbc) hs'
    rw [←pow_succ,←sq] at h'
    exact h'
  have hv := Nat.le_mul_of_pos_right (3^L) (pow_pos hJ (m+1))
  exact (Nat.lt_pow_self (by decide : 1< (3:ℕ))).le.trans
    (hv.trans (hs.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hpow) _)))

/-- A uniform height-sensitive constraint for every pair of signed windows. -/
theorem determinant (m : ℕ) (hm : 1≤m) :
    ∃ L₀ : ℕ, ∀ L k : ℕ, ∀ x y z w : ℤ, L₀<L → Window L x y → Window L z w →
      x*w-z*y≠0 → (3:ℤ)^k∣x*w-z*y →
      (2*(3^k)^3)^(m+1) < 3^L*(x*w-z*y).natAbs^(m+1) := by
  obtain ⟨C,hC⟩ := limit_abc m hm
  refine ⟨C,?_⟩
  intro L k x y z w hl hx hz hn hd
  obtain ⟨A,B,hA,he,hB,hj,hd'⟩ := chord (by omega) hx hz hn hd
  by_contra! h
  exact hl.not_ge (hC L k A B _ (by omega) hA he hB hj hd' h)

end ChordABC
