import PairRows
import FinitePowerTest

/-! Uniform intervals for an arbitrary core with any number of singleton
and two-vertex blocks. The true exponent of the main term is the number
of blocks. The error exponent counts available common neighbors. -/
namespace OMA.S_half_connected_spanning_subgraphs.Clone
open SimpleGraph Finset PowerTable FairStates Tune
open scoped Classical
variable {n r k t D lo hi : ℕ} {G : SimpleGraph (Fin n)}
variable {a : Fin r ↪ Fin n} {x y : Fin k → Fin n}

def possible (r k t : ℕ) :=
  keep r^k - r*(3/4:ℝ)^t ≤ 1/2 ∧ 1/2 ≤ keep r^k

lemma reduce_paths (h : possible r k t) (hle : k≤t) : possible r k k := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤3/4)
    (by norm_num) hle) (Nat.cast_nonneg r)
  exact ⟨(sub_le_sub_left hh _).trans h.1,h.2⟩

lemma very_large (hr : 26≤r) (hk : r≤k) : ¬possible r k k := by
  rintro ⟨hl,hu⟩
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (by norm_num : (0:ℝ)≤3/4) (by norm_num) hk) (Nat.cast_nonneg r)).trans
    (small_error (by omega))
  have hq := force_scale (r:=r) (k:=k) (by linarith)
  exact no_half_window hr hq hu (by linarith)

lemma reject_band (hD : 0<D) (he : okBand D r lo hi) (hl : lo≤t) (hh : k≤hi) :
    ¬possible r k t := by
  unfold okBand at he
  have ht := (Nat.cast_lt (α:=ℝ)).mpr he
  push_cast at ht
  have h1 := (keep_box hD r hi).1.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (keep_ge r) (keep_le r) hh)
      (Nat.cast_nonneg D))
  have h2 := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (by norm_num : (0:ℝ)≤3/4) (by norm_num) hl) (Nat.cast_nonneg D)).trans (small_box hD lo)
  rintro ⟨hc,_⟩
  linarith only [ht,h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg D)]

lemma two_bands {b : ℕ} (hD : 0<D) (x y : ℕ)
    (hx : okBand D r (b*r) x) (hy : okBand D r (b*(x+1)) y)
    (hz : overBand D r (y+1)) (hk : r≤k) : ¬possible r k (b*k) := by
  intro h
  by_cases h1 : k≤x
  · exact reject_band hD hx (Nat.mul_le_mul_left _ hk) h1 h
  by_cases h2 : k≤y
  · exact reject_band hD hy (Nat.mul_le_mul_left _ (by omega)) h2 h
  exact h.2.not_gt (above_band hD hz (by omega))

set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

theorem no_mixed_window (hr : 11≤r) (hk : r≤k) : ¬possible r k k := by
  by_cases ht : 26≤r
  · exact very_large ht hk
  suffices h : ¬possible r k (1*k) by simpa only [one_mul] using h
  have e : r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_bands (by decide : 0<2^80) 55 1419 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 60 2838 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 65 5677 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 70 11356 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 75 22712 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 80 45425 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 85 90851 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 90 181704 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 95 363408 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 100 726817 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 105 1453634 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 110 2907269 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 115 5814539 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 120 11629079 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 125 23258159 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk

theorem no_paired_window (hr : 5≤r) (hk : r≤k) : ¬possible r k (2*k) := by
  by_cases ht : 11≤r
  · exact fun h => no_mixed_window ht hk (reduce_paths h (by omega))
  by_cases h5 : r=5
  · subst r
    intro h
    by_cases h1 : k≤7
    · exact reject_band (by decide : 0<2^80) (r:=5) (lo:=10) (by decide +kernel) (by omega) h1 h
    by_cases h2 : k≤12
    · exact reject_band (by decide : 0<2^80) (r:=5) (lo:=16) (by decide +kernel) (by omega) h2 h
    by_cases h3 : k≤21
    · exact reject_band (by decide : 0<2^80) (r:=5) (lo:=26) (by decide +kernel) (by omega) h3 h
    exact h.2.not_gt (above_band (by decide : 0<2^80) (r:=5) (lo:=22) (by decide +kernel) (by omega))
  have e : r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact two_bands (by decide : 0<2^80) 20 44 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 35 88 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 40 177 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 45 354 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk
  · exact two_bands (by decide : 0<2^80) 50 709 (by decide +kernel) (by decide +kernel) (by decide +kernel) hk

theorem mixed_exclusion (hr : 11≤r) (hk : r≤k) (h : Rows G a x y) : ¬IsHalfConnected G := by
  intro he
  have hh := mixed_window h ⟨0,by omega⟩
  rw [(half _).mp he] at hh
  exact no_mixed_window hr hk hh

theorem paired_exclusion (hr : 5≤r) (hk : r≤k) (h : Rows G a x y)
    (w : Fin (2*k) ↪ Fin n) (hw : ∀ i j, G.Adj (a i) (w j)) : ¬IsHalfConnected G := by
  intro he
  have hh := mixed_estimate h ⟨0,by omega⟩ w hw
  rw [(half _).mp he] at hh
  exact no_paired_window hr hk hh

#print axioms no_mixed_window
#print axioms no_paired_window
#print axioms mixed_exclusion
#print axioms paired_exclusion
end OMA.S_half_connected_spanning_subgraphs.Clone
