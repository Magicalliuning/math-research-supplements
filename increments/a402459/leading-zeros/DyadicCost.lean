import DyadicRun

namespace PrefixSquare

theorem odd_split (k n z : ℕ) :
    oddSum (k+n) z = oddSum k z + oddSum n (z/3^k) := by
  induction k generalizing z with
  | zero => simp [oddSum]
  | succ k ih =>
    rw [Nat.succ_add,oddSum,oddSum,ih,Nat.div_div_eq_div_mul,←pow_succ',add_assoc]

theorem odd_lim (k z : ℕ) : oddSum k z ≤ k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [oddSum]
    have := ih (z/3)
    omega

theorem no_digits {k z : ℕ} (h : ds k z=0) : 3^k ∣ z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [ds] at h
    obtain ⟨a,ha⟩ := ih (by omega : ds k (z/3)=0)
    refine ⟨a,?_⟩
    rw [pow_succ',mul_assoc,←ha]
    omega

theorem odd_zero {k z : ℕ} (h : ds k z=0) (h0 : z%2=0) : oddSum k z=0 := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [ds] at h
    rw [oddSum,ih (by omega : ds k (z/3)=0) (by omega)]
    omega

/-- Each whole group of zeros in the scaled square has even carry into
the group and no odd quotients inside. -/
theorem odd_groups {k M a : ℕ} (hk : 2*M<3^k) (hf : 3^k=1+M*(2*a+1))
    (hp : 0<k) (n z c : ℕ) (hc : c<2*M) (hd : Dense n z) :
    oddSum n (2*M*z+c) ≤ (k+k)*(ds n (2*M*z+c)+1) := by
  induction n using Nat.strong_induction_on generalizing z c with
  | h n ih =>
    rcases lt_or_ge n (k+k) with h|h
    · exact (odd_lim _ _).trans (h.le.trans (by rw [Nat.mul_add,Nat.mul_one];omega))
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨hq,hc'⟩ := window_quotient (k:=k+k) (z:=z) hc
    have ht := ih b (by omega) (z/3^(k+k)) _ hc' hd.drop
    rw [odd_split,split,hq]
    by_cases hzero : ds (k+k) (2*M*z+c)=0
    · have he := no_odd_run hc hk hf (fun i hi => hd i (by omega)) (no_digits hzero)
      simpa only [odd_zero hzero he,hzero,zero_add] using ht
    · have hh := Nat.mul_le_mul_left (k+k) (show 1≤ds (k+k) (2*M*z+c) by omega)
      linarith only [ht,hh,odd_lim (k+k) (2*M*z+c)]

theorem pair_lower (k z v : ℕ) :
    4*oddSum k v ≤ paired k z v + 2*oddSum (2*k) z ∧ ds (2*k) z ≤ paired k z v := by
  have step (a b : ℕ) : 2*(b%2) ≤ charge a b + 2*((a/3)%2) ∧ a%3≤charge a b := by
    unfold charge
    omega
  induction k generalizing z v with
  | zero => simp [oddSum,paired,ds]
  | succ k ih =>
    have hl := step z (v/3)
    have hr := step (z/3) (v/3)
    have h := ih (z/9) (v/3)
    rw [oddSum,paired,show 2*(k+1)=2*k+1+1 by omega,oddSum,oddSum,ds,ds,
      show z/3/3=z/9 by rw [Nat.div_div_eq_div_mul]]
    omega

end PrefixSquare
