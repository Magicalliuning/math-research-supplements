import TwinBlocks

/-! An effective obstruction on an arbitrary host. The number of random
bits remaining after wiring must be large, even after fraction reduction. -/
namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph Finset Join Bundle Cuts FairStates Tune
open scoped Classical
variable {r k n a b : ℕ} {u : Fin r ↪ Fin n} {v : Fin k ↪ Fin n}
variable {G : SimpleGraph (Fin n)}

lemma scaled_gap {R : ℝ} (hr : 26≤r) (hk : 2^r ≤ 4*k)
    (hR : R ≤ 1) (hl : R*keep r^k - r*(3/4:ℝ)^k ≤ 1/2)
    (hu : 1/2 ≤ R*keep r^k) (h : R=(b:ℝ)/a) (ha : 0<a) :
    2^depth r ≤ 8*b := by
  have hnr : 0≤R := by rw [h];positivity
  have h0 := hu.trans (mul_le_of_le_one_right hnr (pow_le_one₀ (keep_ge r) (keep_le r)))
  have h1 := hu.trans (mul_le_of_le_one_left (pow_nonneg (keep_ge r) _) hR)
  have hp : 0<b := by
    by_contra! hz
    rw [h,show b=0 by omega,Nat.cast_zero,zero_div] at h0
    norm_num at h0
  have e : (a:ℝ)/((2*b:ℕ):ℝ) = (1/2)/R := by
    rw [h]
    push_cast
    field_simp
  have hr0 : 0<R := by linarith
  have h2 : (1/2)/R ≤ keep r^k := (div_le_iff₀ hr0).mpr (by linarith)
  have h3 : keep r^k-(1/2)/R ≤ (2:ℝ)*r*(3/4)^k := by
    apply le_of_mul_le_mul_left _ hr0
    rw [mul_sub,mul_div_cancel₀ _ hr0.ne']
    linarith only [hl,mul_le_mul_of_nonneg_right h0
      (by positivity : 0 ≤ (r:ℝ)*(3/4)^k)]
  have ht := denominator (a:=a) (b:=2*b) hr hk (over_half h1) (by omega)
    (by rwa [e]) (by rwa [e])
  omega

theorem twin_numerator (hr : 26≤r) (hk : 2^r≤4*k) (h : twins G u v) (hg : IsHalfConnected G)
    (ha : 0<a) (he : pr G (repaired (label u v))=(b:ℝ)/a) :
    2^depth r ≤ 8*b := by
  obtain ⟨hl,hu⟩ := twin_window h ⟨0,by omega⟩
  rw [(half _).mp hg] at hl hu
  exact scaled_gap hr hk (upper _ _) hl hu he ha

theorem twin_cost (hr : 26≤r) (hk : 2^r≤4*k) (h : twins G u v) (hg : IsHalfConnected G) :
    depth r ≤ (outer G (label u v)).edgeSet.ncard + 3 := by
  let D := outer G (label u v)
  let P := repaired (label u v)
  have he : pr G P=(ways D P:ℝ)/((2^D.edgeSet.ncard:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact outer_probability _ _
  have ht := twin_numerator hr hk h hg (Nat.two_pow_pos _) he
  have hw : ways D P ≤ 2^D.edgeSet.ncard := by
    rw [← all_count]
    exact Set.ncard_le_ncard (fun _ h => h.1)
  have hh : 2^depth r ≤ 2^(D.edgeSet.ncard+3) := by rw [pow_add];omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hh

#print axioms scaled_gap
#print axioms twin_numerator
#print axioms twin_cost
end OMA.S_half_connected_spanning_subgraphs.PowerTable
