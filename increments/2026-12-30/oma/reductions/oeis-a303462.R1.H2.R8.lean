import OMAReductions.R_oeis_a303462_R1
import Mathlib

-- Reduction oeis-a303462.R1.H2.R8 of step oeis-a303462.R1.H2
-- Credit: @Magicalliuning (Liuning Peng), with Gemini 4 Neon
-- Source: https://oeis.org/A303462

/-!
Unified Benford prefix-cone parity and nonzero-extension surjectivity reduction for OEIS A303462
(`R1.H2`).

For every positive integer `m ≥ 1`, its Benford prefix cone consists of all positive integers `x`
with `m * 10^t ≤ x < (m + 1) * 10^t` for some `t ≥ 0` (equivalently, decimal expansion starting
with `m`).

* `H1` (unconditionally provable from greedy minimality and self-similarity): if `m ≥ 1` is
  missing from `a`, then EVERY attained term `a (k + 1)` in the Benford cone of `m` must be a
  strict zero-extension (`1 ≤ t` and `(a (k + 1) / 10^(t - 1)) % 10 = 0`) AND is strictly locked
  to the unique cut parity `((digitStr (fun i => a (i + 1)) k).length + (Nat.digits 10 m).length) % 2 = 0`.
* `H2` (unified two-parity or nonzero-extension arrival): for every `m ≥ 1`, its Benford prefix
  cone either contains at least one attained term whose digit immediately after `m` is nonzero
  (at any cut parity), OR contains two attained terms appearing at opposite cut parities.
-/

namespace OMA.R_oeis_a303462_R1_H2_R8

open OMA.S_oeis_a303462
open scoped Classical

/-- Missing-prefix parity and zero-extension lock: if `m ≥ 1` never appears in `a`, then every
attained term `a (k + 1)` in the Benford prefix cone `[m * 10^t, (m + 1) * 10^t)` satisfies
`1 ≤ t`, has digit `0` immediately following prefix `m`, and arrives at a cut whose parity matches
the decimal length of `m`. -/
def H1 : Prop :=
  ∀ m k t : ℕ, 1 ≤ m → (∀ i ≥ 1, a i ≠ m) →
    m * 10 ^ t ≤ a (k + 1) → a (k + 1) < (m + 1) * 10 ^ t →
    1 ≤ t ∧
    ((digitStr (fun i => a (i + 1)) k).length + (Nat.digits 10 m).length) % 2 = 0 ∧
    (a (k + 1) / 10 ^ (t - 1)) % 10 = 0

/-- Unified Benford-cone arrival criterion: for every `m ≥ 1`, either some attained term in the
Benford cone of `m` has a nonzero digit immediately after `m`, or two attained terms in the cone
appear at opposite cut parities. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (∃ k t : ℕ, 1 ≤ t ∧ m * 10 ^ t ≤ a (k + 1) ∧ a (k + 1) < (m + 1) * 10 ^ t ∧
      (a (k + 1) / 10 ^ (t - 1)) % 10 ≠ 0) ∨
    (∃ k₁ k₂ t₁ t₂ : ℕ,
      m * 10 ^ t₁ ≤ a (k₁ + 1) ∧ a (k₁ + 1) < (m + 1) * 10 ^ t₁ ∧
      m * 10 ^ t₂ ≤ a (k₂ + 1) ∧ a (k₂ + 1) < (m + 1) * 10 ^ t₂ ∧
      (digitStr (fun i => a (i + 1)) k₁).length % 2 ≠
      (digitStr (fun i => a (i + 1)) k₂).length % 2)

theorem main : H1 → H2 → OMA.R_oeis_a303462_R1.H2 := by
  intro h1 h2 m hm
  by_contra hmiss
  push Not at hmiss
  rcases h2 m hm with ⟨k, t, _, hlo, hhi, hnz⟩ | ⟨k₁, k₂, t₁, t₂, hlo₁, hhi₁, hlo₂, hhi₂, hpar⟩
  · exact hnz (h1 m k t hm hmiss hlo hhi).2.2
  · have hp₁ := (h1 m k₁ t₁ hm hmiss hlo₁ hhi₁).2.1
    have hp₂ := (h1 m k₂ t₂ hm hmiss hlo₂ hhi₂).2.1
    omega

end OMA.R_oeis_a303462_R1_H2_R8
