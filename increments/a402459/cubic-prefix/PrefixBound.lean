import PairedSum

namespace PrefixSquare

def Dense (n z : ℕ) : Prop := ∀ i<n, 1 ≤ z/3^i%3

theorem Dense.head {n z : ℕ} (h : Dense (n+1) z) : 1 ≤ z%3 := by
  simpa using h 0 (by omega)

theorem Dense.tail {n z : ℕ} (h : Dense (n+1) z) : Dense n (z/3) := by
  intro i hi
  rw [Nat.div_div_eq_div_mul,← pow_succ']
  exact h _ (by omega)

theorem Dense.sum {n z : ℕ} (h : Dense n z) : n ≤ ds n z := by
  induction n generalizing z with
  | zero => omega
  | succ n ih =>
    rw [ds]
    have := h.head
    have := ih h.tail
    omega

/-- Parities of the successive high quotients. -/
def oddSum : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,v => (v/3)%2+oddSum k (v/3)

theorem double_sum (k u : ℕ) :
    2*ds k u ≤ ds k (2*u) + 2*oddSum k (2*u)+1 := by
  suffices aux : ∀ z c : ℕ, c≤1 →
      2*ds k z+c ≤ ds k (2*z+c) + 2*oddSum k (2*z+c)+1 by
    simpa using aux u 0 (by decide)
  induction k with
  | zero => simp [ds,oddSum]
  | succ k ih =>
    intro z c hc
    obtain ⟨d,hd,h1,h2⟩ := twice z c hc
    have h3 := ih (z/3) d hd
    unfold charge at h2
    rw [ds,ds,oddSum,h1]
    rw [h1,add_zero] at h2
    linarith only [h2,h3]

theorem nz_step {z : ℕ} (hz : 1≤z%3) (a v : ℕ) (ha : a≤1) :
    ∃ b : ℕ, b≤1 ∧ (4*z+2+a)/3=4*(z/3)+2+b ∧
       2*(v%2)+a ≤ charge (4*z+2+a) v + b := by
  rcases (by omega : z%3=1 ∨ z%3=2) with h|h
  · refine ⟨0,by decide,by omega,?_⟩
    unfold charge
    rw [show (4*z+2+a)/3=4*(z/3)+2 by omega]
    omega
  · refine ⟨1,by decide,by omega,?_⟩
    unfold charge
    rw [show (4*z+2+a)/3=4*(z/3)+2+1 by omega]
    omega

theorem odd_bound (k z v : ℕ) (hz : Dense (2*k) z) :
    4*oddSum k v ≤ paired k (4*z+2) v+1 := by
  suffices aux : ∀ a : ℕ, a≤1 → 4*oddSum k v+a ≤ paired k (4*z+2+a) v+1 by
    simpa using aux 0 (by decide)
  induction k generalizing z v with
  | zero => simp [paired,oddSum]
  | succ k ih =>
    intro a ha
    rw [show 2*(k+1)=2*k+1+1 by omega] at hz
    obtain ⟨b,hb,h1,h2⟩ := nz_step hz.head a (v/3) ha
    obtain ⟨c,hc,h3,h4⟩ := nz_step hz.tail.head b (v/3) hb
    have h5 := ih (z/3/3) (v/3) hz.tail.tail c hc
    rw [oddSum,paired,show (4*z+2+a)/9=(4*z+2+a)/3/3 by rw [Nat.div_div_eq_div_mul],h1,h3]
    linarith only [h2,h4,h5]

theorem prefix_mass {k u : ℕ} (hz : Dense (2*k) (u^2)) :
    4*ds k u ≤ ds (2*k) (2*u)^2 + 2*ds k (2*u) + 5 := by
  have h1 := odd_bound k (u^2) (2*u) hz
  rw [show 4*u^2=(2*u)^2 by ring] at h1
  have h2 := pair_add k ((2*u)^2) 2 (2*u)
  have h3 := pair_sq k (2*u)
  have h4 : paired k 2 0 ≤ 2 := by
    simpa using (pair_even k 1).trans (Nat.mul_le_mul_left 2 (small (2*k) 1))
  linarith only [double_sum k u,h1,h2,h3,h4]

theorem cubic {k u : ℕ} (hz : Dense (2*k) (u^2)) :
    4*k ≤ (ds k (2*u)+2)*(ds (2*k) (2*u)^2 + 2*ds k (2*u) + 5) := by
  have h1 : Dense k (u^2) := fun i hi => hz i (by omega)
  linarith only [Nat.mul_le_mul_left (ds k (2*u)+2) (prefix_mass hz),
    h1.sum.trans (square_low k u)]

end PrefixSquare
