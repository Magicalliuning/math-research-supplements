import LinearPrice
import TwinCost

namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph Join Cuts FairStates Tune
open scoped Classical
variable {a b r k n : ℕ} {G : SimpleGraph (Fin n)}
variable {u : Fin r ↪ Fin n} {v : Fin k ↪ Fin n}

lemma linear_error (hr : 80≤r) (hk : 2^r≤4*k) (hb : b≤2^price r) :
    2*(b:ℝ)*(2*r*(3/4:ℝ)^k)*(2*2^r:ℝ)^(2*order r+2) ≤ 1 := by
  let C := 2+r+price r+(r+1)*(2*order r+2)
  have he : 3*C ≤ k := by have := cost_affordable hr; unfold C;omega
  have ht : (3/4:ℝ)^k ≤ 1/2^C := by
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) he).trans ?_
    rw [pow_mul,← one_div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hb' : (b:ℝ)≤2^price r := by exact_mod_cast hb
  have hr' : (r:ℝ)≤2^r := by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
  calc
    _ ≤ 2*(2:ℝ)^price r*(2*2^r*(1/2^C))*(2*2^r)^(2*order r+2) := by gcongr
    _ = 1 := by
      rw [show (2:ℝ)*2^r=2^(r+1) by ring,← pow_mul]
      unfold C
      rw [pow_add,pow_add,pow_add]
      field_simp
      ring

theorem linear_denominator (hr : 80≤r) (hk : 2^r≤4*k) (hu : k≤2^r)
    (hb : 0<b) (ha : (a:ℝ)/b ≤ keep r ^ k)
    (he : keep r ^ k - a/b ≤ (2:ℝ)*r*(3/4)^k) :
    2^price r ≤ 4*b := by
  by_contra! h
  obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^r ≠ 0 by positivity)
  have hp' : p+1=2^r := hp.symm
  have hm : order r < k := by
    have hx := cost_affordable hr
    have hy := Nat.le_mul_of_pos_left (2*order r+2) (show 0<r+1 by omega)
    omega
  unfold price at h
  rw [pow_mul] at h
  have hc := choose_scale (by positivity : 0<(2:ℕ)^r) hu (hm.le.trans hu) h
    (order_sq hr) ⟨_,rfl⟩
  have hoe : Even (order r) := by
    have hlog := small_log hr
    unfold order
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero
      (show r-(Nat.log 2 r+7) ≠ 0 by omega)
    rw [ht,pow_succ']
    exact even_two_mul _
  have hh := gap (a:=a) hp' hm (L:=2*2^r)
    (by have := Nat.two_pow_pos r;omega) (by omega) hoe hb hc
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,← as_ratio hp'] at hh
  apply (hh ha).not_ge
  have hb' : b≤2^price r := by unfold price;rw [pow_mul];omega
  refine le_trans ?_ (linear_error hr hk hb')
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)

theorem linear_numerator (hr : 80≤r) (hk : 2^r≤4*k) (h : twins G u v)
    (hg : IsHalfConnected G) (ha : 0<a)
    (hR : pr G (repaired (label u v))=(b:ℝ)/a) :
    2^price r ≤ 8*b := by
  obtain ⟨hl,hu⟩ := twin_window h ⟨0,by omega⟩
  rw [(half _).mp hg] at hl hu
  let R := pr G (repaired (label u v))
  have h0 : (1/2:ℝ) ≤ R := hu.trans (mul_le_of_le_one_right (nonneg _ _)
    (pow_le_one₀ (keep_ge r) (keep_le r)))
  have h1 := hu.trans (mul_le_of_le_one_left (pow_nonneg (keep_ge r) _) (upper _ _))
  have hp : 0<b := by
    by_contra! hz
    unfold R at h0
    rw [hR,show b=0 by omega,Nat.cast_zero,zero_div] at h0
    norm_num at h0
  have e : (a:ℝ)/((2*b:ℕ):ℝ) = (1/2)/R := by
    unfold R
    rw [hR]
    push_cast
    field_simp
  have hr0 : 0<R := by linarith
  have h2 : (1/2)/R ≤ keep r^k := (div_le_iff₀ hr0).mpr (by unfold R;linarith)
  have h3 : keep r^k-(1/2)/R ≤ (2:ℝ)*r*(3/4)^k := by
    apply le_of_mul_le_mul_left _ hr0
    rw [mul_sub,mul_div_cancel₀ _ hr0.ne']
    change R * keep r^k - _ ≤ _ at hl
    linarith only [hl,mul_le_mul_of_nonneg_right h0
      (by positivity : 0 ≤ (r:ℝ)*(3/4)^k)]
  have ht := linear_denominator (a:=a) (b:=2*b) hr hk (over_half h1)
    (by omega) (by rwa [e]) (by rwa [e])
  omega

theorem linear_cost (hr : 80≤r) (hk : 2^r≤4*k) (h : twins G u v)
    (hg : IsHalfConnected G) :
    2^r ≤ 256*((outer G (label u v)).edgeSet.ncard + 3) := by
  let D := outer G (label u v)
  let P := repaired (label u v)
  have he : pr G P=(ways D P:ℝ)/((2^D.edgeSet.ncard:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact outer_probability _ _
  have ht := linear_numerator hr hk h hg (Nat.two_pow_pos _) he
  have hw : ways D P ≤ 2^D.edgeSet.ncard := by
    rw [← all_count]
    exact Set.ncard_le_ncard (fun _ h => h.1)
  have hh : 2^price r ≤ 2^(D.edgeSet.ncard+3) := by rw [pow_add];omega
  exact (price_bounds hr).2.1.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hh))

#print axioms linear_denominator
#print axioms linear_numerator
#print axioms linear_cost
end OMA.S_half_connected_spanning_subgraphs.PowerTable
