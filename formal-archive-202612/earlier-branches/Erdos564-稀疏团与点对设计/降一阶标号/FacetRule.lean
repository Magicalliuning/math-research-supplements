import Mathlib.Tactic

/- Local checks for ordered triples. No probabilistic claim is imported. -/
namespace FacetRule

def layer (a b d h : Bool) : Bool :=
  if a = b ∧ b = d then a ^^ h else a

theorem flip (a b d h : Bool) :
    layer (!a) (!b) (!d) h = !(layer a b d h) := by
  cases a <;> cases b <;> cases d <;> cases h <;> decide

theorem forced_label (c b d h : Bool) :
    layer (!c) b d h = c → b = (!c) ∧ d = (!c) ∧ h = true := by
  cases c <;> cases b <;> cases d <;> cases h <;> decide

theorem tied (c h : Bool) : layer c c c h = c → h = false := by
  cases c <;> cases h <;> decide

section Split
variable {V : Type*} [LinearOrder V]
variable (g : V → V → Bool) (H : V → V → V → Bool) (c : Bool)
variable (hc : ∀ i j k : V, i < j → j < k →
  layer (g i j) (g i k) (g j k) (H i j k) = c)
include hc

theorem extend {i j k : V} (hij : i < j) (hjk : j < k)
    (bad : g i j = (!c)) :
    g i k = (!c) ∧ g j k = (!c) ∧ H i j k = true := by
  have h := hc i j k hij hjk
  rw [bad] at h
  exact forced_label _ _ _ _ h

/-- x < v is the exceptional pair. The suffix includes x. -/
theorem suffix {x v : V} (hx : x < v) (bad : g x v = (!c))
    {i j : V} (mi : i = x ∨ v ≤ i) (mj : j = x ∨ v ≤ j) (hij : i < j) :
    g i j = (!c) := by
  have vj : v ≤ j := by rcases mi with rfl|m <;> rcases mj with rfl|n <;> grind
  rcases mi with eq|m
  · subst i
    rcases vj.eq_or_lt with e|e
    · exact e ▸ bad
    · exact (extend g H c hc hx e bad).1
  · rcases m.eq_or_lt with e|e
    · subst i
      exact (extend g H c hc hx hij bad).2.1
    · have hvi := (extend g H c hc hx e bad).2.1
      exact (extend g H c hc e hij hvi).2.1

theorem suffix_input {x v : V} (hx : x < v) (bad : g x v = (!c))
    {i j k : V} (mi : i = x ∨ v ≤ i) (mj : j = x ∨ v ≤ j)
    (hij : i < j) (hjk : j < k) : H i j k = true :=
  (extend g H c hc hij hjk (suffix g H c hc hx bad mi mj hij)).2.2

theorem prefix_input {v : V} (early : ∀ i j, i < j → j < v → g i j = c)
    {i j k : V} (hij : i < j) (hjk : j < k) (hkv : k < v) : H i j k = false := by
  have h := hc i j k hij hjk
  rw [early i j hij (hjk.trans hkv), early i k (hij.trans hjk) hkv,
      early j k hjk hkv] at h
  exact tied _ _ h
end Split

/-- The first layer settles AAB, while the two second orders settle ABB. -/
theorem mixed (c u : Bool) :
    layer c (!c) (!c) u = c ∧
    layer (!c) (!c) (!c) (layer true true false u) = c ∧
    layer (!c) (!c) (!c) (layer true false false u) = c := by
  cases c <;> cases u <;> decide

theorem constant_children (c : Bool) :
    layer c c c (layer false false false false) = c ∧
    layer (!c) (!c) (!c) (layer false false false true) = c ∧
    layer (!c) (!c) (!c) (layer true true true false) = c := by
  cases c <;> decide

theorem quarter (a b d e n : ℕ) (row₀ : a+b = n/2) (row₁ : d+e = n/2)
    (col₀ : a+d = n/2) :
    (n/4 ≤ a ∧ n/4 ≤ e) ∨ (n/4 ≤ b ∧ n/4 ≤ d) := by omega

def incident : ℕ → ℕ
  | 0 => 0
  | h+1 => 2*(2^(h+1)-1) + incident h

theorem word_length (h : ℕ) : incident h + 2*h + 4 = 4 * 2^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [incident, pow_succ]
    have hpos : 0 < (2:ℕ)^h := by positivity
    omega

theorem depth (a b d : ℕ) (ha : a ≤ 2^d+1) (hb : b ≤ 2^d+1) :
    a+b-1 ≤ 2^(d+1)+1 := by rw [pow_succ]; omega

#print axioms flip
#print axioms forced_label
#print axioms tied
#print axioms extend
#print axioms suffix
#print axioms suffix_input
#print axioms prefix_input
#print axioms mixed
#print axioms constant_children
#print axioms quarter
#print axioms word_length
#print axioms depth
end FacetRule
