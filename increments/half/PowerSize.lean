import PowerGap

/-! Elementary size estimates with powers of two as the diagonal parameter. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
variable {q m k r : ℕ}

lemma dyadic_factorial (s : ℕ) :
    (2^s)^(2^s) ≤ 4^(2^s) * (2^s).factorial := by
  induction s with
  | zero => decide
  | succ s ih =>
    let u := 2^s
    have he : 2^(s+1)=2*u := pow_succ' _ _
    rw [he]
    have hf : u.factorial * u^u ≤ (2*u).factorial := by
      rw [two_mul]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ u) u)).trans
        Nat.factorial_mul_pow_le_factorial
    calc
      _ = 4^u * u^u * u^u := by rw [mul_pow,pow_mul,pow_mul];ring
      _ ≤ 4^u * (4^u * u.factorial) * u^u :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = 4^(2*u) * (u.factorial*u^u) := by rw [two_mul,pow_add];ring
      _ ≤ _ := Nat.mul_le_mul_left _ hf

lemma scaled_factorial (h : 32*q≤m^2) (hd : ∃ s : ℕ, m=2^s) :
    (8*q)^m ≤ (2*m).factorial := by
  obtain ⟨s,hs⟩ := hd
  have hf := dyadic_factorial (s+1)
  rw [pow_succ' 2 s,← hs] at hf
  apply Nat.le_of_mul_le_mul_left _ (show 0<4^(2*m) by positivity)
  refine le_trans ?_ hf
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem choose_ratio (hq : 0<q) (hk : k≤q) (hm : m≤q) {b : ℕ} (h4 : 4*b<2^m)
    (h : 32*q≤m^2) (hd : ∃ s : ℕ, m=2^s) :
    2*b*(k+m).choose (2*m+1)<q^(m+1) := by
  have hf : (8*q)^m ≤ (2*m+1).factorial :=
    (scaled_factorial h hd).trans (Nat.factorial_le (Nat.le_succ _))
  have hb : (8*q)^m * (k+m).choose (2*m+1) ≤ (2*q)^(2*m+1) := by
    refine le_trans (Nat.mul_le_mul_right _ hf) ?_
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact ((k+m).descFactorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  suffices hx : (8*q)^m*(2*b*(k+m).choose (2*m+1)) < (8*q)^m*q^(m+1) from
    Nat.lt_of_mul_lt_mul_left hx
  calc
    _ = 2*b*((8*q)^m * (k+m).choose (2*m+1)) := by ring
    _ ≤ 2*b*(2*q)^(2*m+1) := Nat.mul_le_mul_left _ hb
    _ = 4*b*((4*q^2)^m*q) := by rw [pow_succ,pow_mul,show (2*q)^2=4*q^2 by ring];ring
    _ < 2^m*((4*q^2)^m*q) := Nat.mul_lt_mul_of_pos_right h4 (by positivity)
    _ = (8*q)^m*q^(m+1) := by
      rw [pow_succ q m,← mul_assoc (2^m),← mul_pow,← mul_assoc ((8*q)^m),← mul_pow]
      ring

def depth (r : ℕ) := 2^(r/2+3)
def expense (r : ℕ) := 2+r+depth r+(r+1)*(2*depth r+2)

lemma double_depth (r : ℕ) : depth (r+2)=2*depth r := by
  unfold depth
  rw [show (r+2)/2+3=r/2+3+1 by omega,pow_succ']

lemma depth_sq (r : ℕ) : 32*2^r ≤ depth r ^ 2 := by
  unfold depth
  rw [show 32=2^5 by decide,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma depth_even (r : ℕ) : Even (depth r) := by
  unfold depth
  rw [pow_succ' 2 (r/2+2)]
  exact even_two_mul _

lemma depth_ge (r : ℕ) : 4 ≤ depth r :=
  Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤r/2+3 by omega)

lemma expense_double (hr : 1≤r) : expense (r+2) ≤ 4 * expense r := by
  unfold expense
  rw [double_depth]
  nlinarith [Nat.mul_le_mul_right (depth r) hr]

theorem affordable (hr : 26≤r) : 12*expense r ≤ 2^r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h : r<28
    · have e : r=26 ∨ r=27 := by omega
      rcases e with rfl|rfl <;> decide +kernel
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r by omega)
    have he : r=s+2 := by omega
    have hl := ih s (by omega) (by omega)
    rw [he,pow_add]
    have ht := expense_double (r:=s) (by omega)
    omega

lemma depth_lt (hr : 26≤r) (hk : 2^r ≤ 4*k) : depth r < k := by
  have he := affordable hr
  unfold expense at he
  have hh := Nat.le_mul_of_pos_left (2*depth r+2) (show 0<r+1 by omega)
  omega

#print axioms dyadic_factorial
#print axioms choose_ratio
#print axioms affordable
#print axioms depth_lt
end OMA.S_half_connected_spanning_subgraphs.PowerTable
