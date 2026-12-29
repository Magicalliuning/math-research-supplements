import DyadicCost

namespace PrefixSquare

/-- Index r in the length bound denotes a multiplier 2^(r+1). -/
def inflate (r d : ℕ) : ℕ := (6*4^r+2)*(d+1)^2

def cap : ℕ → ℕ → ℕ
  | 0,d => (d+2)*(d^2+2*d+5)+1
  | r+1,d => 2*cap r (inflate r d)+1

theorem shrink {n u r d : ℕ} (hd : Dense (2*n) (u^2))
    (hs : ds (2*n) (2^(r+2)*u) ≤ d) :
    ds n (2^(r+1)*u) ≤ inflate r d := by
  let v := 2^(r+1)*u
  let k := 6*4^r
  have hv : 2^(r+2)*u=2*v := by unfold v; rw [pow_succ' 2 (r+1),mul_assoc]
  rw [hv] at hs
  have hv2 : (2*v)^2=2*(8*4^r)*u^2 := by
    rw [←hv,mul_pow,← pow_mul,mul_comm (r+2),pow_mul,pow_add (2^2) r]
    change (4^r * 16)*u^2 = _
    ring
  obtain ⟨a,ha⟩ := pow_gap r
  have ho := odd_groups (phase r) ha (by positivity) (2*n) (u^2) 0 (by positivity) hd
  rw [add_zero,←hv2] at ho
  have hp := pair_sq n (2*v)
  obtain ⟨h1,h2⟩ := pair_lower n ((2*v)^2) (2*v)
  have ht := hp.trans (Nat.pow_le_pow_left hs 2)
  have hm := (mono (show n≤2*n by omega) (2*v)).trans hs
  have h3 : 4*ds n v ≤ 2*d+2 + d^2 + 4*k*(d^2+1) := by
    have hu := Nat.mul_le_mul_left (k+k) (Nat.add_le_add_right (h2.trans ht) 1)
    unfold k at hu ⊢
    linarith only [double_sum n v,hm,ht,h1,ho,hu]
  change ds n v ≤ (k+2)*(d+1)^2
  linarith only [h3,Nat.zero_le (d^2),Nat.zero_le (k*d),Nat.zero_le d]

theorem scaled {n u : ℕ} (hd : Dense n (u^2)) (r d : ℕ)
    (h : ds n (2^(r+1)*u) ≤ d) : n ≤ cap r d := by
  induction r generalizing n d with
  | zero =>
    rw [cap]
    have hm := (mono (show n/2≤n by omega) (2*u)).trans h
    have hp := (mono (show 2*(n/2)≤n by omega) (2*u)).trans h
    have ht : Bound (n/2) (ds (n/2) (2*u)) (ds (2*(n/2)) (2*u)) :=
      cubic (fun i hi => hd i (by omega))
    have := ht.uniform hm hp
    omega
  | succ r ih =>
    have hm := (mono (show 2*(n/2)≤n by omega) _).trans h
    have hh : Dense (2*(n/2)) (u^2) := fun i hi => hd i (by omega)
    have ht := shrink (r:=r) hh hm
    have := ih (fun i hi => hd i (show i<n by omega) : Dense (n/2) (u^2)) _ ht
    rw [cap]
    omega

theorem mult (n a b : ℕ) : ds n (a*b) ≤ ds n a * ds n b := by
  induction n generalizing a b with
  | zero => simp [ds]
  | succ n ih =>
    have he : a*b = (a%3)*b + 3*((a/3)*b) := by
      symm
      linear_combination b*(Nat.mod_add_div a 3)
    have h3 := shift 1 n (a/3*b)
    rw [add_comm 1 n,pow_one] at h3
    have h4 := add (n+1) (a%3*b) (3*(a/3*b))
    rw [he,show ds (n+1) a=a%3+ds n (a/3) by rfl]
    linarith only [h3,h4,scale (a%3) (n+1) b,ih (a/3) b,
      Nat.mul_le_mul_left (ds n (a/3)) (mono (show n≤n+1 by omega) b)]

end PrefixSquare
