import Count

/-!
# A266191. Bounding repeated large cores by the odd values alone

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191 and the subset-sum bound of
https://github.com/lefttosolve2/open-math-agents/pull/344571 .

If an unusually high exponent occurs on a large core, one of the two
previous positions has a strictly larger core with at least twice the
cost. Follow those positions backwards. The number of possible offsets
grows linearly in the number of steps even though each step can have
two choices.
-/

namespace Odd266.Trace
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2 Odd266.Count

noncomputable def c (i : ℕ) := core (a i)
noncomputable def e (i : ℕ) := padicValNat 2 (a i)

def span (x : ℕ) : ℕ :=
  let L := Nat.log 4 x + 2
  L * (70 * (Nat.log 2 L + 1) + 420)

def cost (u : ℕ) : ℕ := 4 + 2 * Nat.log 2 u + 2 * span (u*u)
def depth (u : ℕ) : ℕ := Nat.log 2 (cost u)
def weight (M u : ℕ) := (2 * cost u + 2) * (2 * (depth u - depth M) + 1)

lemma cost_mono : Monotone cost := by
  intro x y h
  have hspan : span (x*x) ≤ span (y*y) := tBound_mono (Nat.mul_self_le_mul_self h)
  have hlog := Nat.log_mono_right (b := 2) h
  unfold cost
  omega

lemma depth_mono : Monotone depth :=
  fun _ _ h => Nat.log_mono_right (cost_mono h)

/-- The bound uses the maximum of the index and the preceding cores.
There is no dependence on the two preceding exponents. -/
lemma step {i T : ℕ} (hi : 4 ≤ i) (hit : i ≤ T) (hx : c (i-2) ≤ T) (hy : c (i-1) ≤ T) :
    e i < cost T + 2 := by
  have h := step_upper_of_subset_sum hi
  conv_rhs at h =>
    rhs; rhs; arg 1; lhs; rw [core_spec (a (i-2))]
  conv_rhs at h =>
    rhs; rhs; arg 1; rhs; rw [core_spec (a (i-1))]
  rw [oddPart_pow_two_mul,oddPart_pow_two_mul,
    oddPart_of_odd (core_odd (a_pos (by omega))),oddPart_of_odd (core_odd (a_pos (by omega)))] at h
  have hd : span (c (i-2) * c (i-1)) ≤ span (T*T) := tBound_mono (Nat.mul_le_mul hx hy)
  have hl : 2^e i ≤ a i := Nat.le_of_dvd (a_pos (by omega)) ⟨c i,core_spec _⟩
  have ht : T < 2^(Nat.log 2 T + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hlt : 2^e i < 2^(cost T + 2) := by
    calc
      _ ≤ 16 * i^2 * 4^(span (c (i-2) * c (i-1))) := hl.trans h
      _ < 16 * (2^(Nat.log 2 T + 1))^2 * 4^(span (T*T)) := by
        exact Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (hit.trans_lt ht) (by decide)) (by decide))
          (Nat.pow_le_pow_right (by decide) hd) (by positivity)
      _ = _ := by
        rw [show (16:ℕ) = 2^4 by decide, show (4:ℕ) = 2^2 by decide,
            ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        unfold cost
        congr 1
        omega
  by_contra! hh
  exact hlt.not_ge (Nat.pow_le_pow_right (by decide) hh)

lemma pred_large {i M : ℕ} (hi : 4 ≤ i) (hit : i ≤ M) (hm : M ≤ c i)
    (h : 2 * cost (c i) + 1 < e i) :
    ∃ j, 2 ≤ j ∧ j < i ∧ i ≤ j + 2 ∧ c i ≤ c j ∧ depth (c i) < depth (c j) := by
  let j := if c (i-2) ≤ c (i-1) then i-1 else i-2
  have hj : 2 ≤ j ∧ j < i ∧ i ≤ j+2 ∧ c (i-2) ≤ c j ∧ c (i-1) ≤ c j := by
    unfold j
    split <;> omega
  have hc : c i ≤ c j := by
    by_contra! hlt
    have := step hi (hit.trans hm) (hj.2.2.2.1.trans hlt.le) (hj.2.2.2.2.trans hlt.le)
    omega
  have hs := step hi (hit.trans (hm.trans hc)) hj.2.2.2.1 hj.2.2.2.2
  have he : cost (c i) * 2 ≤ cost (c j) := by omega
  have hlog := Nat.log_mono_right (b := 2) he
  rw [Nat.log_mul_base (by decide) (by unfold cost; omega)] at hlog
  exact ⟨j,hj.1,hj.2.1,hj.2.2.1,hc,hlog⟩

lemma initial {i M : ℕ} (hi : 1 ≤ i) (hm : 4 ≤ M) (hc : M ≤ c i) : 4 ≤ i := by
  have hl : c i ≤ a i := Nat.le_of_dvd (a_pos hi) ⟨2^e i, by rw [mul_comm]; exact core_spec _⟩
  by_contra! h
  rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl
  · rw [a_one] at hl; omega
  · rw [a_two] at hl; omega
  · rw [a_three] at hl; omega

theorem trace {M : ℕ} (hm : 4 ≤ M) (i : ℕ) (hi : 1 ≤ i) (ht : i ≤ M) (hc : M ≤ c i) :
    ∃ j, 1 ≤ j ∧ j ≤ i ∧ c i ≤ c j ∧ e j ≤ 2 * cost (c j) + 1 ∧
      i + 2 * depth (c i) ≤ j + 2 * depth (c j) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : e i ≤ 2 * cost (c i) + 1
    · exact ⟨i,hi,le_rfl,le_rfl,h,le_rfl⟩
    obtain ⟨l,hl,hli,hl2,hcl,hd⟩ := pred_large (initial hi hm hc) ht hc (by omega)
    obtain ⟨j,hj,hjl,hcj,he,hdepth⟩ := ih l hli (by omega) (hli.le.trans ht) (hc.trans hcl)
    exact ⟨j,hj,hjl.trans hli.le,hcl.trans hcj,he,by omega⟩

end Odd266.Trace
