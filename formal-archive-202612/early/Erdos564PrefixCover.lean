import Mathlib.Tactic

/-! Terminal heavy prefixes in a binary trie give many disjoint blocks in
which the type of every pair of blocks is fixed. The weight is the number of
selected leaves. A terminal heavy node has weight in [m,2m). -/
namespace Erdos564PrefixCover
inductive Tree : Nat → Type
  | leaf (occupied : Bool) : Tree 0
  | branch {d : Nat} (left right : Tree d) : Tree (d+1)

def weight : {d : Nat} → Tree d → Nat
  | _, .leaf b => if b then 1 else 0
  | _, .branch l r => weight l + weight r

def terminals (m : Nat) : {d : Nat} → Tree d → Nat
  | _, .leaf b => if m ≤ weight (.leaf b) then 1 else 0
  | _, .branch l r => if m ≤ weight l ∨ m ≤ weight r then terminals m l + terminals m r
      else if m ≤ weight (.branch l r) then 1 else 0

private theorem small {m d : Nat} (t : Tree d) (ht : weight t < m) : terminals m t = 0 := by
  cases t with
  | leaf b => simp [terminals, Nat.not_le.mpr ht]
  | branch l r =>
    have hh := ht
    change weight l + weight r < m at hh
    simp [terminals, show ¬ m ≤ weight l by omega, show ¬ m ≤ weight r by omega, Nat.not_le.mpr ht]

/-- A tree with M selected leaves of depth d has at least M/((d+2)m)
terminal heavy prefixes whenever its root is heavy. -/
theorem weight_le {m d : Nat} (hm : 0 < m) (t : Tree d) (ht : m ≤ weight t) :
    weight t ≤ (d+2)*m*terminals m t := by
  induction t with
  | leaf b =>
    cases b <;> simp_all [weight,terminals]
    omega
  | @branch d l r il ir =>
    change m ≤ weight l + weight r at ht
    by_cases hl : m ≤ weight l <;> by_cases hr : m ≤ weight r
    · have ll := il hl; have rr := ir hr
      simp only [terminals, hl, true_or, if_true, weight]
      nlinarith only [ll,rr, Nat.zero_le (m*terminals m l),Nat.zero_le (m*terminals m r)]
    · have ll := il hl
      have pos : 0 < terminals m l := by
        by_contra! hz
        have hzero : terminals m l = 0 := by omega
        simp [hzero] at ll
        omega
      have le : m ≤ m * terminals m l := by simpa using (Nat.mul_le_mul_left m pos)
      simp only [terminals, hl, true_or, if_true, weight, small r (by omega : weight r < m), Nat.add_zero]
      nlinarith only [ll,le, Nat.lt_of_not_ge hr]
    · have rr := ir hr
      have pos : 0 < terminals m r := by
        by_contra! hz
        have hzero : terminals m r = 0 := by omega
        simp [hzero] at rr
        omega
      have le : m ≤ m * terminals m r := by simpa using (Nat.mul_le_mul_left m pos)
      simp only [terminals, hr, or_true, if_true, weight, small l (by omega : weight l < m), Nat.zero_add]
      nlinarith only [rr,le, Nat.lt_of_not_ge hl]
    · have hnode : m ≤ weight (.branch l r) := ht
      have one : terminals m (.branch l r) = 1 := by simp [terminals, hl, hr, hnode]
      rw [one, Nat.mul_one]
      change weight l + weight r ≤ (d + 1 + 2)*m
      nlinarith only [Nat.lt_of_not_ge hl, Nat.lt_of_not_ge hr, Nat.zero_le (d*m), hm]

#print axioms weight_le

end Erdos564PrefixCover
