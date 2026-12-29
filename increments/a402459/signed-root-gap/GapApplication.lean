import ExactGap

namespace TernaryGap

/-- All even multipliers not divisible by 3, including those unrelated
to powers of 3. Only 3t+2 positions of the input need testing. -/
theorem exclusion {L x y t : ℕ} {D E p q : ℤ} (ht : 0<t) (hl : 3*t+2≤L)
    (hs : 2*y^2+1=2*x^2+3^L) (hc : Clean (3*t+2) (x^2)) (hn : Near y t D p)
    (he : 2 ∣ E) (he3 : ¬3 ∣ E) (hsz : |E| ≤ ((3:ℤ)^t)^2+1)
    (hq : 9*((3:ℤ)^t)^3 ∣ E*y-q) : ((3:ℤ)^t)^2 ≤ |q| := by
  by_contra! hh
  have hdet := determinant ht hl hs hc hn he he3 hq
  have hbound := abs_sub (D*q) (E*p)
  rw [abs_mul,abs_mul] at hbound
  have ht3 := three_le ht
  have hD : |D| ≤ (3:ℤ)^t+1 := by rw [abs_le]; rcases hn.1 with h|h <;> omega
  have hp : |p| ≤ (3:ℤ)^t-1 := by have := hn.2.1; omega
  linarith only [hdet,hbound,
    mul_le_mul hD (show |q|≤((3:ℤ)^t)^2-1 by omega) (abs_nonneg _) (by omega),
    mul_le_mul hsz hp (abs_nonneg _) (by positivity)]

theorem hits_grow {L x y : ℕ} (hs : 2*y^2+1=2*x^2+3^L) (hc : Clean L (x^2))
    {f : ℕ → ℕ} (h0 : 0<f 0) (n : ℕ) (hl : 3*f n ≤ L)
    (hinc : ∀ i<n, f i < f (i+1))
    (hh : ∀ i≤n, ∃ D p, Near y (f i) D p) :
    2^n*(f 0+1) ≤ f n+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := hinc n (by omega)
    have hm := ih (by omega) (fun i h => hinc i (by omega)) (fun i h => hh i (by omega))
    have hpos : 0 < f n := by
      have hp : 0 < (2:ℕ)^n := by positivity
      have := Nat.mul_le_mul_right (f 0 + 1) (show 1 ≤ 2^n by omega)
      omega
    obtain ⟨D,p,hp⟩ := hh n (by omega)
    obtain ⟨E,q,hq⟩ := hh (n+1) le_rfl
    have := separated hpos hi (by omega : 3*f n + 2 ≤ L) hs
      (fun i h => hc i (by omega)) hp hq
    rw [pow_succ',mul_assoc]
    omega

end TernaryGap
