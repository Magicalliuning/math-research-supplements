import GuardedCounts
import Actual

/-!
# From the growth step of PR 385781 to the exact suffix step

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The queue law and its two hypotheses are from @bjquinn, PR 385781.
The guarded cut used here was already specialized in Actual.lean.
-/

namespace Sum301.QueueSpectrum
open Sum301.Dyadic Sum301.Annulus Sum301.GuardedCounts
open OMA.S_oeis_a301743
open scoped Classical

variable {a : ℕ → ℕ}

/-- The factor C in Large may be arbitrary. Pick a longer decimal block
before applying the growth step at its base. -/
theorem large_of_full (h : FullGrowth (Set.range a)) : Large (hits a) := by
  intro k hk C
  let b := 10^k
  have hb : 1 < b := Nat.one_lt_pow hk.ne' (by decide)
  obtain ⟨M,hM,bl⟩ := choose_block b C hb
  obtain ⟨j,g⟩ := h (b^M) (Nat.one_lt_pow hM.ne' hb)
  have jp : 0<j := by
    by_contra! no
    rw [show j=0 by omega] at g
    have h0 := g {0} (by intro x hx _;simp at hx; simp [show x=0 by omega])
    simp at h0
  have big : (b^M-1)^j < hits a ((b^M)^j) :=
    g _ (fun x hx hq => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx,hq⟩)
  have Csmall : C ≤ (1+2*C*b*M)^j := by
    refine le_trans ?_ (Nat.le_self_pow jp.ne' _)
    have head : C ≤ 2*C := by omega
    exact le_trans head ((Nat.le_mul_of_pos_right (2*C) (by omega : 0<b)).trans
      ((Nat.le_mul_of_pos_right _ hM).trans (Nat.le_add_left _ _)))
  refine ⟨M*j,?_⟩
  rw [pow_mul 10 k,pow_mul (10^k) M,pow_mul (10^k-1) M]
  exact lt_of_le_of_lt ((Nat.mul_le_mul_right _ Csmall).trans (by
    rw [←mul_pow];exact Nat.pow_le_pow_left bl j)) big

theorem suffix_of_recurs (r : Recurs a) (i : ℕ) (w : List ℕ) (e : ℕ) (u : List ℕ)
    (he : (Nat.digits 10 (a i)).reverse = w ++ e::u) (hn : e ≠ 0) (N : ℕ) :
    ∃ j ≥ N, e::u <+: (Nat.digits 10 (a j)).reverse := by
  have digit (v : ℕ) (hv : v ∈ e::u) : v < 10 := by
    have hx : v ∈ (Nat.digits 10 (a i)).reverse := by rw [he]; exact List.mem_append_right w hv
    exact Nat.digits_lt_base (by decide : 1<10) (List.mem_reverse.mp hx)
  let p := Nat.ofDigits 10 (e::u).reverse
  have eq : (Nat.digits 10 p).reverse = e::u := by
    unfold p
    rw [Nat.digits_ofDigits 10 (by decide) _ (fun v hv => digit v (List.mem_reverse.mp hv)) ?_,
      List.reverse_reverse]
    intro h
    rw [List.getLast_eq_head_reverse h]
    simpa using hn
  have hp : 0 < p := by
    by_contra! h
    simp [show p=0 by omega] at eq
  rw [←eq]
  exact r N p hp

/-- This is the original queue quantification, with the actual finite
seed and no assumption that a is lexicographically earliest. -/
theorem queue_recurs
    (large : OMA.R_oeis_a301743_R1_H2_R2.H1)
    (upper : ∀ a, Queue a → Above (hits a))
    (law : Queue a) : Recurs a := by
  have f := (prefix_growth_iff (queue_guards law)).mp
    (queue_growth_iff.mp large a law)
  exact large_recurs (weaken (queue_guards law)) (large_of_full f) (upper _ law)

/-- The exact second-nonzero suffix, with an arbitrary lower bound on
the index of the term exposing it. Zeroes inside the suffix are retained. -/
theorem queue_late
    (large : OMA.R_oeis_a301743_R1_H2_R2.H1)
    (upper : ∀ a, Queue a → Above (hits a)) (law : Queue a)
    (i d : ℕ) (z : List ℕ) (e : ℕ) (u : List ℕ)
    (he : (Nat.digits 10 (a i)).reverse = d::(z++e::u))
    (hn : e ≠ 0) (N : ℕ) :
    ∃ j ≥ N, e::u <+: (Nat.digits 10 (a j)).reverse :=
  suffix_of_recurs (queue_recurs large upper law) i (d::z) e u he hn N

theorem exact_suffix
    (large : OMA.R_oeis_a301743_R1_H2_R2.H1)
    (upper : ∀ a, Queue a → Above (hits a)) :
    OMA.R_oeis_a301743_R1_H2_R2.H2 := by
  intro a seed law i d z e u he _ nz
  exact queue_late (a:=a) large upper ⟨seed,law⟩ i d z e u he nz 12

/-- Insertion and recurrence now use exactly the same two inputs. -/
theorem insertion
    (large : OMA.R_oeis_a301743_R1_H2_R2.H1)
    (upper : ∀ a, Queue a → Above (hits a)) : OMA.R_oeis_a301743_R1.H2 :=
  OMA.R_oeis_a301743_R1_H2_R2.main large (exact_suffix large upper)

/-- The interval-ratio criterion is a second route, independent of the
growth estimate. It applies directly to any sequence satisfying the law. -/
theorem suffix_of_regular
    (reg : ∀ a, Queue a → ∃ q, Regular (amount a) q) :
    OMA.R_oeis_a301743_R1_H2_R2.H2 := by
  intro a seed law i d z e u he _ nz
  obtain ⟨_,h⟩ := reg a ⟨seed,law⟩
  exact frequent_suffix h i (d::z) e u he nz 12

end Sum301.QueueSpectrum
