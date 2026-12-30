import PrefixBound

namespace PrefixSquare

/-- A two-scale estimate that keeps the two digit sums distinct. -/
def Bound (k a b : ℕ) : Prop := 4*k ≤ (a+2)*(b^2+2*a+5)

theorem Bound.mono {k a b c d : ℕ} (h : Bound k a b) (ha : a≤c) (hb : b≤d) :
    Bound k c d := by
  exact Nat.le_trans h (Nat.mul_le_mul (Nat.add_le_add_right ha 2)
    (by have := Nat.pow_le_pow_left hb 2;omega))

theorem Bound.uniform {k a b d : ℕ} (h : Bound k a b) (ha : a≤d) (hb : b≤d) :
    4*k ≤ (d+2)*(d^2+2*d+5) := h.mono ha hb

theorem dense_of_mod {n u v : ℕ} (h : Dense n u) (he : u ≡ v [MOD 3^n]) : Dense n v := by
  intro i hi
  have h1 := h _ hi
  have hm := he.of_dvd (pow_dvd_pow 3 (show i+1≤n by omega))
  unfold Nat.ModEq at hm
  rw [pow_succ] at hm
  rw [← Nat.mod_mul_right_div_self,← hm,Nat.mod_mul_right_div_self]
  exact h1

theorem local_square {n k z y : ℕ} (hn : 2*k≤n) (hy : Dense n (y^2))
    (he : y^2 ≡ z^2 [MOD 3^n]) :
    Bound k (ds k (2*z)) (ds (2*k) (2*z)) :=
  cubic (fun i hi => dense_of_mod hy he i (by omega))

/-- The low half in R3.H2 and R3.H3 is the digitwise complement of u².
No upper bound on the carry or the displacement is needed. -/
theorem low_half {n u b c : ℕ} (he : u^2+b+1=3^n*(c+1))
    (hb : ∀ i<n, b/3^i%3≤1) : Dense n (u^2) := by
  suffices aux : ∀ z a : ℕ, z+a+1=3^n*(c+1) →
      (∀ i<n, a/3^i%3≤1) → Dense n z from aux _ _ he hb
  clear he hb
  induction n with
  | zero => simp [Dense]
  | succ n ih =>
    intro z a he hb
    rw [pow_succ',mul_assoc] at he
    have ha := hb 0 (by omega)
    rw [pow_zero, Nat.div_one] at ha
    have hh := ih (z/3) (a/3) (by omega) (by
      intro i hi
      rw [Nat.div_div_eq_div_mul,← pow_succ']
      exact hb _ (by omega))
    intro i hi
    cases i with
    | zero => rw [pow_zero, Nat.div_one];omega
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul]
      exact hh i (by omega)

/-- Positive and zero carries, with no primality or order assumptions. -/
theorem all_carries {n k u a b c : ℕ} (hn : 2*k≤n)
    (ha : a+c+1=2*u) (he : u^2+b+1=3^n*(c+1))
    (hb : ∀ i<n, b/3^i%3≤1) :
    Bound k (ds k a + ds k (c+1)) (ds (2*k) a + ds (2*k) (c+1)) := by
  have h := local_square (z:=u) hn (low_half he hb) (Nat.ModEq.refl _)
  rw [←ha, add_assoc] at h
  exact h.mono (add _ _ _) (add _ _ _)

theorem all_carries_uniform {n u a b c : ℕ}
    (ha : a+c+1=2*u) (he : u^2+b+1=3^n*(c+1))
    (hb : ∀ i<n, b/3^i%3≤1) :
    let d := ds n a + ds n (c+1)
    4*(n/2) ≤ (d+2)*(d^2+2*d+5) := by
  apply (all_carries (k:=n/2) (by omega) ha he hb).uniform
  · exact Nat.add_le_add (mono (by omega) _) (mono (by omega) _)
  · exact Nat.add_le_add (mono (by omega) _) (mono (by omega) _)

theorem shifted {w : List ℕ} (h : ∀ d ∈ w, d≤1) :
    Dense w.length (Nat.ofDigits 3 (w.map (· + 1))) := by
  induction w with
  | nil => simp [Dense]
  | cons d w ih =>
    have hd := h d (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    rw [List.length_cons,List.map_cons,Nat.ofDigits_cons]
    intro i hi
    cases i with
    | zero =>
      rw [pow_zero,Nat.div_one]
      omega
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<3),
        Nat.div_eq_of_lt (by omega : d+1<3),zero_add]
      exact ht i (by omega)

theorem word {w : List ℕ} {k y z : ℕ} (h : ∀ d ∈ w, d≤1)
    (hy : Nat.ofDigits 3 (w.map (· + 1))=y^2)
    (hk : 2*k≤w.length) (he : y^2 ≡ z^2 [MOD 3^(2*k)]) :
    Bound k (ds k (2*z)) (ds (2*k) (2*z)) := by
  have hd := shifted h
  rw [hy] at hd
  exact local_square le_rfl (fun i hi => hd i (by omega)) he

end PrefixSquare
