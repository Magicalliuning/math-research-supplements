import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic

/-!
# Finite inventories along an injective trajectory
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Inventory

/-- The members of a fixed blocking set not yet used before a cut. -/
def left (a : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  S \ (Finset.range n).image a

theorem mem_left {a : ℕ → ℕ} {S : Finset ℕ} {n x : ℕ} :
    x ∈ left a S n ↔ x ∈ S ∧ ∀ i < n, a i ≠ x := by
  simp [left]

theorem sub {a : ℕ → ℕ} {S : Finset ℕ} {n N : ℕ} (h : N ≤ n) :
    left a S n ⊆ left a S N := by
  intro x hx
  rw [mem_left] at hx ⊢
  exact ⟨hx.1,fun i hi => hx.2 i (hi.trans_le h)⟩

theorem spends {a : ℕ → ℕ} (inj : Function.Injective a) {S : Finset ℕ}
    {n : ℕ} (h : a n ∈ S) :
    (left a S (n+1)).card < (left a S n).card := by
  apply Finset.card_lt_card
  refine ⟨sub (Nat.le_succ _),?_⟩
  intro hsub
  have hn : a n ∈ left a S n := mem_left.mpr ⟨h,fun i hi he => hi.ne (inj he)⟩
  exact (mem_left.mp (hsub hn)).2 n (by omega) rfl

/-- A finite, phase-aware collection of windows can be counted together.
Even overlapping blocking sets are charged against the same inventory. -/
theorem bound {a : ℕ → ℕ} (inj : Function.Injective a)
    {N m : ℕ} (I : Finset ℕ) (S : Finset ℕ) (late : ∀ n ∈ I, N ≤ n)
    (offer : ∀ n ∈ I, (∀ i < n, a i ≠ m) → a n = m ∨ a n ∈ S)
    (absent : ∀ n ∈ I, ∀ i ≤ n, a i ≠ m) :
    I.card ≤ (left a S N).card := by
  have hsub : I.image a ⊆ left a S N := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    have hit := offer n hn (fun i hi => absent n hn i hi.le)
    refine mem_left.mpr ⟨hit.resolve_left (absent n hn n le_rfl),?_⟩
    intro i hi e
    exact (hi.trans_le (late n hn)).ne (inj e)
  exact (Finset.card_image_of_injective I inj).symm.le.trans (Finset.card_le_card hsub)

theorem force {a : ℕ → ℕ} (inj : Function.Injective a)
    {N m : ℕ} (I : Finset ℕ) (S : Finset ℕ) (late : ∀ n ∈ I, N ≤ n)
    (offer : ∀ n ∈ I, (∀ i < n, a i ≠ m) → a n = m ∨ a n ∈ S)
    (enough : (left a S N).card < I.card) :
    ∃ n ∈ I, ∃ i ≤ n, a i = m := by
  by_contra! h
  exact enough.not_ge (bound inj I S late offer h)

/-- For least-choice rules, the only possible blockers are available
smaller values. This version can be instantiated with any state-dependent
legality test, including one with free positions or a carry. -/
theorem least_bound {a : ℕ → ℕ} (inj : Function.Injective a)
    (pos : ∀ n, 0 < a n) (allowed : ℕ → ℕ → Prop)
    (least : ∀ n x, 0 < x → allowed n x → (∀ i < n, a i ≠ x) → a n ≤ x)
    {N m : ℕ} (hm : 0 < m) (I : Finset ℕ)
    (late : ∀ n ∈ I, N ≤ n) (legal : ∀ n ∈ I, allowed n m)
    (absent : ∀ n ∈ I, ∀ i ≤ n, a i ≠ m) :
    I.card ≤ (left a (Finset.Ico 1 m) N).card := by
  refine bound inj I _ late ?_ absent
  intro n hn fresh
  rcases (least n m hm (legal n hn) fresh).eq_or_lt with h|h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_Ico.mpr ⟨pos n,h⟩)

end Inventory
