import Mathlib.Tactic

namespace Erdos564CommonForks

open Finset

/-- A pair of disjoint probability masses has a fork with substantial
opposite child masses. We keep unnormalised masses and allow empty leaves. -/
inductive Tree : ℕ → Type
  | leaf (a b : ℕ) : Tree 0
  | fork {d} (l r : Tree d) : Tree (d+1)

def massA : {d : ℕ} → Tree d → ℕ
  | _, .leaf a _ => a
  | _, .fork l r => massA l + massA r

def massB : {d : ℕ} → Tree d → ℕ
  | _, .leaf _ b => b
  | _, .fork l r => massB l + massB r

def disjointMass : {d : ℕ} → Tree d → Prop
  | _, .leaf a b => a = 0 ∨ b = 0
  | _, .fork l r => disjointMass l ∧ disjointMass r

def hasFork (p q : ℕ) : {d : ℕ} → Tree d → Prop
  | _, .leaf _ _ => False
  | _, .fork l r =>
    (p ≤ massA l ∧ q ≤ massB r) ∨ (p ≤ massA r ∧ q ≤ massB l) ∨
    hasFork p q l ∨ hasFork p q r

theorem find_fork {d p q : ℕ} (t : Tree d) (sep : disjointMass t)
    (ha : (d+1)*p < massA t) (hb : (d+1)*q < massB t) :
    hasFork (p+1) (q+1) t := by
  induction t with
  | leaf a b =>
    rcases sep with h | h <;> simp_all [massA, massB]
  | @fork d l r il ir =>
    rcases sep with ⟨sl, sr⟩
    simp only [massA, massB, Nat.succ_mul] at ha hb
    simp only [hasFork]
    by_cases first : p < massA l ∧ q < massB r
    · exact Or.inl first
    by_cases second : p < massA r ∧ q < massB l
    · exact Or.inr (Or.inl second)
    by_cases left : p < massA l
    · exact Or.inr (Or.inr (Or.inl (il sl (by rw [Nat.succ_mul]; omega)
        (by rw [Nat.succ_mul]; omega))))
    · exact Or.inr (Or.inr (Or.inr (ir sr (by rw [Nat.succ_mul]; omega)
        (by rw [Nat.succ_mul]; omega))))

/-- Some child costs at most the parent budget when the potential is the
product of the two clique capacities. -/
theorem smaller_charge {r₀ r₁ b₀ b₁ a b : ℕ}
    (hr : r₀+r₁ ≤ a) (hb : b₀+b₁ ≤ b) :
    r₀*b + b₀*a ≤ a*b ∨ r₁*b + b₁*a ≤ a*b := by
  have first := Nat.mul_le_mul_right b hr
  have second := Nat.mul_le_mul_right a hb
  by_contra! bad
  nlinarith

/-- A join in one colour increases equal child ranks by one. -/
def rankJoin (x y : ℕ) : ℕ := if x = y then x+1 else max x y

theorem rank_split {x₀ x₁ y₀ y₁ h : ℕ}
    (left : h ≤ x₀+y₀) (right : h ≤ x₁+y₁) :
    h+1 ≤ rankJoin x₀ x₁ + max y₀ y₁ := by
  unfold rankJoin
  split <;> omega

/-- Capacities are written as a+1, b+1, and each child capacity also
includes its mandatory first vertex. The parent restores one rank. -/
theorem rank_charge {a b r₀ r₁ b₀ b₁ : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hr : r₀+r₁+1 ≤ a) (hs : b₀+b₁+1 ≤ b) :
    r₀*b+a*b₀+1 ≤ a*b ∨ r₁*b+a*b₁+1 ≤ a*b := by
  have first := Nat.mul_le_mul_right b hr
  have second := Nat.mul_le_mul_right a hs
  by_contra! bad
  nlinarith

#print axioms find_fork
#print axioms smaller_charge
#print axioms rank_split
#print axioms rank_charge
end Erdos564CommonForks
