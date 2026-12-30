import Public
open Paired
variable {I J : Type} [Fintype I] [LinearOrder I] [Fintype J]
  {A : Tab I} {B : Tab J} {u v : I}

example (n : 4 ≤ Fintype.card I) (e : I ≃ J) (a : Good A) (b : Good B)
    (g : Equiv.Perm I) (h : Equiv.Perm J) :
    (∀ p : I ≃ J, Q A B ((g.symm.trans p).trans h) = Q A B p) ↔
      Signs (eff A) (eff B) g h ∧ Signs (flat (res A)) (flat (res B)) (both g) (both h) :=
  theorem1 n e a b g h

example (n : 4 ≤ Fintype.card I) (e : I ≃ J) (a : Anchored A u v)
    (b : Good B) (nb : ¬AddTable B) (c : Largest A) (g : Equiv.Perm I) (h : Equiv.Perm J) :
    (∀ p : I ≃ J, Q A B ((g.symm.trans p).trans h) = Q A B p) ↔
    (∀ i j, A (g i) (g j) = A i j) ∧ (∀ i j, B (h i) (h j) = B i j) :=
  theorem2 n e a b nb c g h

example {N : ℕ} {f : ℕ → ℝ} (n : N = 5 ∨ 7 ≤ N) (e : Fin N ≃ J)
    (d : Set.InjOn f (Set.Icc 1 (N/2))) (ex : Extreme N f) (b : Good B)
    (nb : ¬∃ z : J → ℝ, ∀ i j, i ≠ j → B i j = z i + z j)
    (g : Equiv.Perm (Fin N)) (h : Equiv.Perm J) :
    (∀ p : Fin N ≃ J, Q (gcdTable N f) B ((g.symm.trans p).trans h) = Q (gcdTable N f) B p) ↔
    (∀ i j, i ≠ j → Nat.gcd ((g i).val+1) ((g j).val+1) = Nat.gcd (i.val+1) (j.val+1)) ∧
    (∀ i j, B (h i) (h j) = B i j) := theorem3 n e d ex b nb g h

#check @theorem1
#check @theorem2
#check @theorem3
#print axioms Paired.theorem1
#print axioms Paired.theorem2
#print axioms Paired.theorem3
#print axioms Paired.ordinary
