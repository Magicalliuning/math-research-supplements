import PowerSize
import DyadicTune

/-! In the natural scale k ≍ 2^r an exponentially small excess over a
rational number forces a large denominator. All constants are explicit. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open Tune
variable {a b k r : ℕ}

lemma over_half (h : 1/2 ≤ keep r ^ k) : k≤2^r := by
  have hu := upper_pow _ (step_pos r).le (step_le r) k
  have ht := mul_le_mul_of_nonneg_right h
    (show 0≤1+(k:ℝ)*step r by have := step_pos r;positivity)
  unfold keep at ht
  have hs : (k:ℝ)*step r≤1 := by linarith
  rw [step,one_div_pow,← div_eq_mul_one_div,div_le_one (by positivity)] at hs
  exact_mod_cast hs

lemma pay_error (hr : 26≤r) (hk : 2^r≤4*k) (hb : b≤2^depth r) :
    2*(b:ℝ)*(2*r*(3/4:ℝ)^k)*(2*2^r:ℝ)^(2*depth r+2) ≤ 1 := by
  have he : 3*expense r ≤ k := by have := affordable hr;omega
  have ht : (3/4:ℝ)^k ≤ 1/2^expense r := by
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) he).trans ?_
    rw [pow_mul,← one_div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hb' : (b:ℝ)≤2^depth r := by exact_mod_cast hb
  have hr' : (r:ℝ)≤2^r := by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
  calc
    _ ≤ 2*(2:ℝ)^depth r*(2*2^r*(1/2^expense r))*(2*2^r)^(2*depth r+2) := by
      gcongr
    _ = 1 := by
      rw [show (2:ℝ)*2^r=2^(r+1) by ring,← pow_mul]
      unfold expense
      rw [pow_add,pow_add,pow_add]
      field_simp
      ring

lemma as_ratio {p : ℕ} (hp : p+1=2^r) :
    keep r = (p:ℝ)/2^r := by
  have hh : (p:ℝ)+1=2^r := by exact_mod_cast hp
  unfold keep step
  rw [one_div_pow]
  field_simp
  linarith

theorem denominator (hr : 26≤r) (hk : 2^r≤4*k) (hu : k≤2^r)
    (hb : 0<b) (ha : (a:ℝ)/b ≤ keep r ^ k)
    (he : keep r ^ k - a/b ≤ (2:ℝ)*r*(3/4)^k) :
    2^depth r ≤ 4*b := by
  by_contra! h
  obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^r ≠ 0 by positivity)
  have hp' : p+1=2^r := hp.symm
  have hm := depth_lt hr hk
  have hc := choose_ratio (by positivity : 0<(2:ℕ)^r) hu (hm.le.trans hu) h
    (depth_sq r) ⟨r/2+3,rfl⟩
  have hh := gap (a:=a) hp' hm (L:=2*2^r)
    (by have := Nat.two_pow_pos r;omega) (by omega) (depth_even r) hb hc
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,← as_ratio hp'] at hh
  apply (hh ha).not_ge
  refine le_trans ?_ (pay_error (b:=b) hr hk (by omega))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)

theorem no_half_window (hr : 26≤r) (hk : 2^r≤4*k)
    (ha : 1/2 ≤ keep r ^ k) (he : keep r ^ k - 1/2 ≤ (r:ℝ)*(3/4)^k) : False := by
  have hh := denominator (a:=1) (b:=2) hr hk (over_half ha) (by decide) (by simpa using ha)
    (by norm_num;linarith [show 0≤(r:ℝ)*(3/4)^k by positivity])
  have ht := Nat.pow_le_pow_right (by decide : 0<2) (depth_ge r)
  omega

#print axioms over_half
#print axioms pay_error
#print axioms denominator
#print axioms no_half_window
end OMA.S_half_connected_spanning_subgraphs.PowerTable
