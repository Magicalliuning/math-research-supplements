import OMAReductions.R_oeis_a266191_R2

/-!
# A266191. Propagation of small odd parts across three successive greedy choices
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
We use the explicit subset-sum estimate of R2 in
https://github.com/lefttosolve2/open-math-agents/pull/344571 .
-/

namespace Odd266

open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2 Filter

def Ray (i u : ℕ) : Prop := ∃ e : ℕ, a i = 2^e * u

def Small (i t : ℕ) : Prop := ∃ u, Odd u ∧ Ray i u ∧ u ≤ 4^t

lemma small_of_le {i t : ℕ} (hi : 1 ≤ i) (ha : a i ≤ 4^t) : Small i t := by
  obtain ⟨e,u,hu,h⟩ := Nat.exists_eq_two_pow_mul_odd (a_pos hi).ne'
  exact ⟨u,hu,⟨e,h⟩, (Nat.le_of_dvd (a_pos hi) ⟨2^e, by rwa [mul_comm]⟩).trans ha⟩

lemma small_mono {i t s : ℕ} (h : Small i t) (ht : t ≤ s) : Small i s := by
  obtain ⟨u,hu,hv,hle⟩ := h
  exact ⟨u,hu,hv,hle.trans (Nat.pow_le_pow_right (by decide) ht)⟩

def bump (t : ℕ) := 4000 * t^2

lemma bump_ge {t : ℕ} (ht : 1 ≤ t) : t ≤ bump t := by
  unfold bump
  nlinarith

/-- A quadratic bound for the number of base-four digits after one step. -/
lemma small_step {n t : ℕ} (hn : 4 ≤ n) (ht : 1 ≤ t) (hn' : n ≤ 4^t)
    (hx : Small (n-2) t) (hy : Small (n-1) t) : a n ≤ 4^(bump t) := by
  obtain ⟨u,hu,⟨e,he⟩,hu'⟩ := hx
  obtain ⟨v,hv,⟨f,hf⟩,hv'⟩ := hy
  have h := step_upper_of_subset_sum hn
  rw [he,hf,oddPart_pow_two_mul,oddPart_pow_two_mul,oddPart_of_odd hu,oddPart_of_odd hv] at h
  let L := Nat.log 4 (u*v) + 2
  change a n ≤ 16 * n^2 * 4^(L * (70 * (Nat.log 2 L + 1) + 420)) at h
  have hL : L ≤ 4*t := by
    have hl := Nat.log_mono_right (b := 4) (Nat.mul_le_mul hu' hv')
    rw [← pow_add,Nat.log_pow (by decide)] at hl
    unfold L
    omega
  have hlog := Nat.log_le_self 2 L
  have hq : L * (70 * (Nat.log 2 L + 1) + 420) ≤ (4*t) * (770*t) :=
    Nat.mul_le_mul hL (by omega)
  calc
    a n ≤ _ := h
    _ ≤ 4^2 * (4^t)^2 * 4^(L * (70 * (Nat.log 2 L + 1) + 420)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hn' 2))
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold bump
      nlinarith

/-- One pair of small odd parts controls the next three actual values. -/
lemma propagate {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) (hn' : n+4 ≤ 4^t)
    (hx : Small n t) (hy : Small (n+1) t) :
    ∀ i : ℕ, n+2 ≤ i → i ≤ n+4 → a i ≤ 4^(4000^7 * t^8) := by
  have h₁ := bump_ge ht
  have h₂ := bump_ge (ht.trans h₁)
  have h₃ := bump_ge ((ht.trans h₁).trans h₂)
  have ha : a (n+2) ≤ 4^(bump t) :=
    small_step (by omega) ht (by omega) hx hy
  have hb : a (n+3) ≤ 4^(bump (bump t)) :=
    small_step (by omega) (ht.trans h₁)
      ((show n+3 ≤ 4^t by omega).trans (Nat.pow_le_pow_right (by decide) h₁))
      (small_mono hy h₁) (small_of_le (by omega) ha)
  have hc : a (n+4) ≤ 4^(bump (bump (bump t))) :=
    small_step (by omega) ((ht.trans h₁).trans h₂)
      (hn'.trans (Nat.pow_le_pow_right (by decide) (h₁.trans h₂)))
      (small_mono (small_of_le (by omega) ha) h₂) (small_of_le (by omega) hb)
  intro i hi hi'
  rw [show 4000^7 * t^8 = bump (bump (bump t)) by unfold bump; ring]
  rcases (show i = n+2 ∨ i = n+3 ∨ i = n+4 by omega) with rfl | rfl | rfl
  · exact ha.trans (Nat.pow_le_pow_right (by decide) (h₂.trans h₃))
  · exact hb.trans (Nat.pow_le_pow_right (by decide) h₃)
  · exact hc

lemma exp_wins (A B : ℕ) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → A*m^8 + B < 4^m := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 8 (show (1 : ℝ) < 4 by norm_num)
  have h' := h.const_mul ((A : ℝ) + B)
  rw [mul_zero] at h'
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨M+1, fun m hm => ?_⟩
  have hh : ((A : ℝ) + B) * ((m : ℝ)^8 / 4^m) < 1 := hM m (by omega)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hh
  have hh' : (A+B)*m^8 < 4^m := by exact_mod_cast hh
  have : 1 ≤ m^8 := Nat.one_le_pow 8 m (by omega)
  nlinarith

/-- A polynomially bounded pair precludes exponential growth in all three
residue classes immediately afterwards. -/
lemma escape_scale (B : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ u v : ℕ, Odd u → Odd v → Ray n u → Ray (n+1) v →
    u ≤ (n+4)^3 → v ≤ (n+4)^3 →
    ∀ i : ℕ, n+2 ≤ i → i ≤ n+4 → (a i)^3 * 2^B < 2^i := by
  obtain ⟨M,hM⟩ := exp_wins (6 * 4000^7 * 6^8) (B+4)
  refine ⟨4^(M+1)+2, fun n hn u v hu hv hx hy hu' hv' i hi hi' => ?_⟩
  let m := Nat.log 4 (n+4)
  have hm : M+1 ≤ m := by
    have h := Nat.log_mono_right (b := 4) (show 4^(M+1) ≤ n+4 by omega)
    rwa [Nat.log_pow (by decide)] at h
  have hp : n+4 ≤ 4^(m+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hq : (n+4)^3 ≤ 4^(6*m) := by
    refine (Nat.pow_le_pow_left hp 3).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hbound := propagate (n := n) (t := 6*m) ((Nat.le_add_left 2 _).trans hn) (by omega)
    (hp.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    ⟨u,hu,hx,hu'.trans hq⟩ ⟨v,hv,hy,hv'.trans hq⟩ i hi hi'
  have hsmall := (hM m (by omega)).trans_le (Nat.pow_log_le_self 4 (show n+4 ≠ 0 by omega))
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbound 3)).trans_lt ?_
  rw [show 4 = (2:ℕ)^2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  rw [mul_pow]
  omega

end Odd266
