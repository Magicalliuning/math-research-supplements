import PowerBarrier
import Mathlib.Data.Nat.Log

/-! A second choice of the diagonal order. For r at least 80 the
denominator obstruction costs linearly many bits in 2^r. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
variable {q m k r b W : ℕ}

lemma scaled_lower (h : 16*q*W≤m^2) (hd : ∃ s : ℕ, m=2^s) :
    (4*q*W)^m ≤ (2*m).factorial := by
  obtain ⟨s,hs⟩ := hd
  have hf := dyadic_factorial (s+1)
  rw [pow_succ' 2 s,← hs] at hf
  apply Nat.le_of_mul_le_mul_left _ (show 0<4^(2*m) by positivity)
  refine le_trans ?_ hf
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) _

lemma choose_scale (hq : 0<q) (hk : k≤q) (hm : m≤q) (h4 : 4*b<W^m)
    (h : 16*q*W≤m^2) (hd : ∃ s : ℕ, m=2^s) :
    2*b*(k+m).choose (2*m+1)<q^(m+1) := by
  have hf : (4*q*W)^m ≤ (2*m+1).factorial :=
    (scaled_lower h hd).trans (Nat.factorial_le (Nat.le_succ _))
  have hb : (4*q*W)^m * (k+m).choose (2*m+1) ≤ (2*q)^(2*m+1) := by
    refine le_trans (Nat.mul_le_mul_right _ hf) ?_
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact ((k+m).descFactorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  suffices hx : (4*q*W)^m*(2*b*(k+m).choose (2*m+1)) < (4*q*W)^m*q^(m+1) from
    Nat.lt_of_mul_lt_mul_left hx
  calc
    _ = 2*b*((4*q*W)^m * (k+m).choose (2*m+1)) := by ring
    _ ≤ 2*b*(2*q)^(2*m+1) := Nat.mul_le_mul_left _ hb
    _ = 4*b*((4*q^2)^m*q) := by rw [pow_succ,pow_mul,show (2*q)^2=4*q^2 by ring];ring
    _ < W^m*((4*q^2)^m*q) := Nat.mul_lt_mul_of_pos_right h4 (by positivity)
    _ = (4*q*W)^m*q^(m+1) := by
      rw [pow_succ q m,← mul_assoc (W^m),← mul_pow,← mul_assoc ((4*q*W)^m),← mul_pow]
      ring

def order (r : ℕ) := 2^(r-(Nat.log 2 r+7))
def price (r : ℕ) := (r/2+1)*order r

lemma quarter (hr : 80≤r) : 1024*r ≤ 2^(r/4) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h : r<84
    · have e : r=80 ∨ r=81 ∨ r=82 ∨ r=83 := by omega
      rcases e with rfl|rfl|rfl|rfl <;> decide +kernel
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 4≤r by omega)
    have ht := ih s (by omega) (by omega)
    rw [show r/4=s/4+1 by omega,pow_succ]
    omega

lemma small_log (hr : 80≤r) : Nat.log 2 r+10≤r/4 := by
  have hh := Nat.pow_log_le_self 2 (show r≠0 by omega)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add]
  exact le_trans (Nat.mul_le_mul_right _ hh) (by rw [mul_comm];exact quarter hr)

lemma price_bounds (hr : 80≤r) :
    64*r*order r ≤ 2^r ∧ 2^r ≤ 256*price r ∧ 8≤order r := by
  have h0 := small_log hr
  have h1 := Nat.pow_log_le_self 2 (show r≠0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1<2) r
  rw [pow_succ] at h2
  have he : 2^r = 128*2^(Nat.log 2 r)*order r := by
    unfold order
    rw [show 128=2^7 by decide,← pow_add,← pow_add,
      show 7+Nat.log 2 r+(r-(Nat.log 2 r+7))=r by omega]
  refine ⟨?_,?_,?_⟩
  · rw [he]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [he,price,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.pow_le_pow_right (by decide : 0<2) (show 3≤r-(Nat.log 2 r+7) by omega)

lemma order_sq (hr : 80≤r) : 16*2^r*2^(r/2+1)≤order r^2 := by
  have h := small_log hr
  unfold order
  rw [show 16=2^4 by decide,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma cost_affordable (hr : 80≤r) :
    12*(2+r+price r+(r+1)*(2*order r+2)) ≤ 2^r := by
  obtain ⟨hu,_,hl⟩ := price_bounds hr
  unfold price
  have ht := Nat.mul_le_mul_right (order r) (show 2*(r/2+1)≤r+2 by omega)
  nlinarith only [hu,ht,hr,hl,Nat.mul_le_mul_right (order r) hr,
    Nat.mul_le_mul_left r hl]

#print axioms choose_scale
#print axioms price_bounds
#print axioms cost_affordable
end OMA.S_half_connected_spanning_subgraphs.PowerTable
