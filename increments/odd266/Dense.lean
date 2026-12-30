import SparseCounts

/-!
# Why ordinary density cannot settle the static transfer in A266191
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
These examples are sets of odd integers, not proposed greedy orbits.
Both can contain any prescribed finite list of positive odd values.
-/

namespace Odd266.Fiber
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R1_H2_R1
open Classical

def Copies (C : ℕ → Prop) := ∀ x : ℕ, Odd x → C x →
  ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧ C ((2^k+1)*x)

def Saturated (C : ℕ → Prop) := ∀ t : ℕ, 0 < t →
  (∀ B : ℕ, ∃ x : ℕ, B < x ∧ Odd x ∧ C x ∧ IsFibbinary (x*t)) →
  ∀ y : ℕ, Odd y → IsFibbinary (y*t) → C y

noncomputable def holes (C : ℕ → Prop) (N : ℕ) :=
  (Finset.range N).filter (fun x => Odd x ∧ ¬ C x)

def FullDensity (C : ℕ → Prop) :=
  ∀ K : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N → K * (holes C N).card < N

def avoid (B x : ℕ) : Prop :=
  Odd x ∧ (x ≤ B ∨ ∀ t : ℕ, 0 < t → 65536^t ≤ x → ¬ IsFibbinary (x*t))

lemma cutoff (B t : ℕ) (ht : 0 < t) {x : ℕ} (hx : avoid B x)
    (hf : IsFibbinary (x*t)) : x ≤ max B (65536^t) := by
  rcases hx.2 with h|h
  · exact h.trans (le_max_left _ _)
  · have : x < 65536^t := lt_of_not_ge (fun he => h t ht he hf)
    exact this.le.trans (le_max_right _ _)

lemma avoid_saturated (B : ℕ) : Saturated (avoid B) := by
  intro t ht h
  obtain ⟨x,hx,_,hc,hf⟩ := h (max B (65536^t))
  exact (hx.not_ge (cutoff B t ht hc hf)).elim

lemma far_copy (B : ℕ) : Odd (2^(B+2)+1) ∧ IsFibbinary ((2^(B+2)+1)*1) ∧
    B < 2^(B+2)+1 := by
  have hh := Nat.lt_two_pow_self (n := B+2)
  have he : Even (2^(B+2)) := even_two.pow_of_ne_zero (by omega)
  exact ⟨he.add_odd (by decide),separated_copy 1 _ (by unfold IsFibbinary;decide) (by omega),by omega⟩

lemma no_copies (B : ℕ) (hB : 1 ≤ B) : ¬ Copies (avoid B) := by
  intro h
  obtain ⟨k,hk,he⟩ := h 1 (by decide) ⟨by decide,.inl hB⟩ (max B (65536^1)+2)
  have hlt := Nat.lt_two_pow_self (n := k)
  have hf : IsFibbinary ((2^k+1)*1) :=
    separated_copy _ _ (by unfold IsFibbinary;decide) (by omega)
  rw [mul_one] at he
  have := cutoff B 1 (by decide) he hf
  omega

lemma word_mono {A B : ℕ} (h : A ≤ B) : words A ⊆ words B :=
  Finset.filter_subset_filter _ (Finset.range_mono h)

/-- There are at most 39366^d exceptional odd integers below 65536^d.
This deliberately loose estimate needs only the three allowed two-bit blocks. -/
theorem diagonal_bound (B d : ℕ) :
    (holes (avoid B) (65536^d)).card ≤ 39366^d := by
  let f := fun i : ℕ => fiber (i+1) (65536^d)
  have sub : holes (avoid B) (65536^d) ⊆ (Finset.range d).biUnion f := by
    intro x hx
    obtain ⟨hh,ho,ha⟩ := Finset.mem_filter.mp hx
    have he : ¬ ∀ t : ℕ, 0 < t → 65536^t ≤ x → ¬ IsFibbinary (x*t) :=
      fun h => ha ⟨ho,.inr h⟩
    push Not at he
    obtain ⟨t,ht,hsize,hf⟩ := he
    have htd : t < d := by
      by_contra! hl
      exact (Finset.mem_range.mp hh).not_ge
        ((Nat.pow_le_pow_right (by decide) hl).trans hsize)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hh,ho,hf⟩⟩
  have bound (i : ℕ) (hi : i ∈ Finset.range d) : (f i).card ≤ 3^(9*d) := by
    have hil := Finset.mem_range.mp hi
    have hsmall : i+1 ≤ 4^d := by
      have := Nat.lt_two_pow_self (n := d)
      exact (show i+1 ≤ 2^d by omega).trans (Nat.pow_le_pow_left (by decide) d)
    have hs : 65536^d * (i+1) ≤ 4^(9*d) := by
      rw [pow_mul]
      exact (Nat.mul_le_mul_left (65536^d) hsmall).trans_eq (mul_pow 65536 4 d).symm
    exact (fiber_upper (t := i+1) (by omega) _).trans
      ((Finset.card_le_card (word_mono hs)).trans (count_words _))
  calc
    _ ≤ ∑ i ∈ Finset.range d, (f i).card :=
      (Finset.card_le_card sub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range d, 3^(9*d) := Finset.sum_le_sum bound
    _ = d * 3^(9*d) := by simp
    _ ≤ 2^d * 3^(9*d) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 39366^d := by rw [pow_mul,← mul_pow];rfl

lemma gap (d : ℕ) : (d+2)*39366^d ≤ 2*65536^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = ((d+1+2)*39366)*39366^d := by ring
      _ ≤ (65536*(d+2))*39366^d := Nat.mul_le_mul_right _ (by omega)
      _ = 65536*((d+2)*39366^d) := by ring
      _ ≤ 65536*(2*65536^d) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem dense_avoid (B : ℕ) : FullDensity (avoid B) := by
  intro K
  let T := 2*K*39366
  refine ⟨65536^T,fun N hn => ?_⟩
  let d := Nat.log 65536 N
  have htd : T ≤ d := Nat.le_log_of_pow_le (by decide) hn
  have hn' : N ≠ 0 := (lt_of_lt_of_le (by positivity) hn).ne'
  have hl : 65536^d ≤ N := Nat.pow_log_le_self 65536 hn'
  have hh : N < 65536^(d+1) := Nat.lt_pow_succ_log_self (by decide) N
  have hb : (holes (avoid B) N).card ≤ 39366^(d+1) :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hh.le))).trans
      (diagonal_bound B (d+1))
  refine (Nat.mul_le_mul_left K hb).trans_lt (lt_of_lt_of_le ?_ hl)
  have e : T * 39366^d < (d+2) * 39366^d :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have h := e.trans_le (gap d)
  rw [pow_succ]
  unfold T at h
  nlinarith

def puncture (B x : ℕ) := Odd x ∧ x ≠ 2^(B+2)+1

theorem puncture_copies (B : ℕ) : Copies (puncture B) := by
  intro x hx _ M
  let k := M + B + 3
  have he : Even (2^k) := even_two.pow_of_ne_zero (by unfold k;omega)
  have hlt : 2^(B+2) < 2^k := Nat.pow_lt_pow_right (by decide) (by unfold k;omega)
  have hle := Nat.le_mul_of_pos_right (2^k+1) hx.pos
  exact ⟨k,by unfold k;omega,(he.add_odd (by decide : Odd 1)).mul hx,by omega⟩

theorem puncture_unsaturated (B : ℕ) : ¬ Saturated (puncture B) := by
  intro h
  have hun : ∀ M : ℕ, ∃ x : ℕ, M < x ∧ Odd x ∧ puncture B x ∧ IsFibbinary (x*1) := by
    intro M
    obtain ⟨ho,hf,hl⟩ := far_copy (M + (2^(B+2)+1))
    exact ⟨_,(Nat.le_add_right _ _).trans_lt hl,ho,⟨ho,((Nat.le_add_left _ _).trans_lt hl).ne'⟩,hf⟩
  obtain ⟨ho,hf,_⟩ := far_copy B
  exact (h 1 (by decide) hun _ ho hf).2 rfl

theorem dense_puncture (B : ℕ) : FullDensity (puncture B) := by
  intro K
  refine ⟨K+1,fun N hn => ?_⟩
  have hs : holes (puncture B) N ⊆ {2^(B+2)+1} := by
    intro x hx
    obtain ⟨_,ho,h⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_singleton.mpr (by by_contra he;exact h ⟨ho,he⟩)
  have he := Finset.card_le_card hs
  rw [Finset.card_singleton] at he
  exact (Nat.mul_le_mul_left K he).trans_lt (by omega)

end Odd266.Fiber
