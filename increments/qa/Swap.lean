import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/- Adapted from Liuning Peng's Delacorte R1Defs and R1Swap (8b02b56).
Real coefficients and arbitrary finite sets of equal cardinality. -/
namespace Paired
section Tables


variable {α β : Type}

def rect (A : α → α → ℝ) (a b c d : α) : ℝ :=
  A a c - A a d - A b c + A b d

def pull (A : β → β → ℝ) (p : α → β) (i j : α) : ℝ :=
  A (p i) (p j)

def Apart (a b c d : α) : Prop :=
  a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

def Sym (A : α → α → ℝ) : Prop := ∀ i j, A i j = A j i

def form [Fintype α] (A : α → α → ℝ) (B : β → β → ℝ) (p q : α → β) : ℝ :=
  ∑ i, ∑ j, A i j * B (p i) (q j)

def value [Fintype α] (A : α → α → ℝ) (B : β → β → ℝ) (p : α → β) : ℝ :=
  form A B p p

end Tables


section Swaps

variable {α β : Type} [Fintype α] [DecidableEq α]

private theorem swapSum (F : α → α → ℝ) (a b : α) (ab : a ≠ b) :
    (∑ i, F i i) - (∑ i, F i (Equiv.swap a b i)) =
      F a a - F a b + (F b b - F b a) := by
  have term (i : α) :
      F i i - F i (Equiv.swap a b i) =
        (if i = a then F a a - F a b else 0) +
        (if i = b then F b b - F b a else 0) := by
    by_cases ia : i = a
    · subst i
      simp [ab]
    by_cases ib : i = b
    · subst i
      simp [ab.symm]
    simp [Equiv.swap_apply_def, ia, ib]
  rw [← Finset.sum_sub_distrib]
  simp [term, Finset.sum_add_distrib]

omit [DecidableEq α] in
private theorem form_symm (A : α → α → ℝ) (B : β → β → ℝ)
    (ha : Sym A) (hb : Sym B) (p q : α → β) : form A B p q = form A B q p := by
  unfold form
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ha j i, hb (p j) (q i)]

def slope (A : α → α → ℝ) (a b j : α) : ℝ := A a j - A b j

private theorem form_swap (A : α → α → ℝ) (B : β → β → ℝ)
    (p q : α → β) (a b : α) (ab : a ≠ b) :
    form A B p q - form A B (p ∘ Equiv.swap a b) q =
      ∑ j, slope A a b j * slope B (p a) (p b) (q j) := by
  unfold form
  simp only [Function.comp_apply]
  rw [swapSum (fun i k => ∑ j, A i j * B (p k) (q j)) a b ab]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold slope
  ring

theorem single_swap (A : α → α → ℝ) (B : β → β → ℝ)
    (ha : Sym A) (hb : Sym B) (p : α → β) (a b : α) (ab : a ≠ b) :
    value A B p - value A B (p ∘ Equiv.swap a b) =
      ∑ j, slope A a b j * (slope B (p a) (p b) (p j) +
        slope B (p a) (p b) (p (Equiv.swap a b j))) := by
  let q := p ∘ Equiv.swap a b
  have first := form_swap A B p p a b ab
  have second := form_swap A B p q a b ab
  have flip := form_symm A B ha hb q p
  simp only [mul_add, Finset.sum_add_distrib]
  change form A B p p - form A B q q =
    (∑ j, slope A a b j * slope B (p a) (p b) (p j)) +
    ∑ j, slope A a b j * slope B (p a) (p b) (q j)
  rw [← first, ← second]
  change form A B p p - form A B q q =
    form A B p p - form A B q p + (form A B p q - form A B q q)
  rw [flip]
  ring

omit [Fintype α] in
private theorem disjoint_swap (a b c d : α) (sep : Apart a b c d) (j : α) :
    Equiv.swap c d (Equiv.swap a b j) = Equiv.swap a b (Equiv.swap c d j) := by
  obtain ⟨ac, ad, bc, bd⟩ := sep
  by_cases ja : j = a
  · subst j
    simp [Equiv.swap_apply_def, ac, ad, bc, bd]
  by_cases jb : j = b
  · subst j
    simp [Equiv.swap_apply_def, ac, ad, bc, bd]
  by_cases jc : j = c
  · subst j
    simp [Equiv.swap_apply_def, ja, jb, ad.symm, bd.symm]
  by_cases jd : j = d
  · subst j
    simp [Equiv.swap_apply_def, ja, jb, ac.symm, bc.symm]
  simp [Equiv.swap_apply_def, ja, jb, jc, jd]

theorem mixed_swap (A : α → α → ℝ) (B : β → β → ℝ)
    (ha : Sym A) (hb : Sym B) (p : α → β) (a b c d : α)
    (ab : a ≠ b) (cd : c ≠ d) (sep : Apart a b c d) :
    let s := Equiv.swap a b
    let t := Equiv.swap c d
    (value A B p - value A B (p ∘ s)) -
        (value A B (p ∘ t) - value A B ((p ∘ t) ∘ s)) =
      2 * rect A a b c d * rect B (p a) (p b) (p c) (p d) := by
  obtain ⟨ac, ad, bc, bd⟩ := sep
  have ta : Equiv.swap c d a = a := Equiv.swap_apply_of_ne_of_ne ac ad
  have tb : Equiv.swap c d b = b := Equiv.swap_apply_of_ne_of_ne bc bd
  have sc : Equiv.swap a b c = c := Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm
  have sd : Equiv.swap a b d = d := Equiv.swap_apply_of_ne_of_ne ad.symm bd.symm
  let F (i j : α) := slope A a b i * (slope B (p a) (p b) (p j) +
      slope B (p a) (p b) (p (Equiv.swap a b j)))
  dsimp only
  rw [single_swap A B ha hb p a b ab, single_swap A B ha hb (p ∘ Equiv.swap c d) a b ab]
  simp only [Function.comp_apply, ta, tb, disjoint_swap a b c d ⟨ac, ad, bc, bd⟩]
  change (∑ i, F i i) - (∑ i, F i (Equiv.swap c d i)) = _
  rw [swapSum F c d cd]
  simp only [F, sc, sd, slope, rect]
  ring

end Swaps

private theorem inject_four {α : Type} (a b c d : α) (ab : a ≠ b) (cd : c ≠ d)
    (sep : Apart a b c d) : Function.Injective (![a, b, c, d] : Fin 4 → α) := by
  obtain ⟨ac, ad, bc, bd⟩ := sep
  intro i j eqn
  fin_cases i <;> fin_cases j <;> simp_all

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (e : α ≃ β)


omit [Fintype α] [Fintype β] [DecidableEq α] in
include e in
theorem arrange_four (a b c d : α) (x y z w : β)
    (ab : a ≠ b) (cd : c ≠ d) (sep : Apart a b c d)
    (xy : x ≠ y) (zw : z ≠ w) (dis : Apart x y z w) :
    ∃ p : (α ≃ β), p a = x ∧ p b = y ∧ p c = z ∧ p d = w := by

  let f : Fin 4 → β := e ∘ ![a, b, c, d]
  let t : Fin 4 → β := ![x, y, z, w]
  have hf : Function.Injective f := e.injective.comp (inject_four a b c d ab cd sep)
  have ht : Function.Injective t := inject_four x y z w xy zw dis
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair f t hf ht
  exact ⟨e.trans q, hq 0, hq 1, hq 2, hq 3⟩


omit [Fintype β] in
include e in
theorem compare_rect (A A' : α → α → ℝ) (B B' : β → β → ℝ)
    (ha : Sym A) (ha' : Sym A') (hb : Sym B) (hb' : Sym B')
    (same : ∀ p : (α ≃ β), value A B p = value A' B' p)
    (a b c d : α) (x y z w : β)
    (ab : a ≠ b) (cd : c ≠ d) (sep : Apart a b c d)
    (xy : x ≠ y) (zw : z ≠ w) (dis : Apart x y z w) :
    rect A a b c d * rect B x y z w = rect A' a b c d * rect B' x y z w := by
  obtain ⟨p, ex, ey, ez, ew⟩ := arrange_four e a b c d x y z w ab cd sep xy zw dis
  let s := Equiv.swap a b
  let t := Equiv.swap c d
  have l := mixed_swap A B ha hb p a b c d ab cd sep
  have r := mixed_swap A' B' ha' hb' p a b c d ab cd sep
  change (value A B p - value A B (s.trans p)) -
    (value A B (t.trans p) - value A B (s.trans (t.trans p))) =
    2 * rect A a b c d * rect B (p a) (p b) (p c) (p d) at l
  rw [same p, same (s.trans p), same (t.trans p), same (s.trans (t.trans p))] at l
  have eqn := l.symm.trans r
  rw [ex, ey, ez, ew, mul_assoc, mul_assoc] at eqn
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) eqn

end Paired
