import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
namespace Counts29

theorem no_weight26 (n : ℕ) (hn : n=3 ∨ n=4) :
    ((5^n-1)/4)*55 ≠ 325*((5^(n-1)-1)/4) := by
  rcases hn with h|h <;> rw [h] <;> decide

theorem strictly_positive_pairs (T m : ℕ) (hm : 0<m)
    (h1 : m=1 → 1+12*4 ≤ T)
    (h2 : m=2 → 2+12*3 ≤ T)
    (h3 : 3≤m → 13*3 ≤ T) : 38≤T := by omega

theorem positive_strong (T m : ℕ) (hm : 0<m)
    (h1 : m=1 → 1+12*4 ≤ T)
    (h2 : m=2 → 2+7*4+5*3 ≤ T)
    (h3 : 3≤m → 13*3 ≤ T) : 39≤T ∧ (m<3 → 45≤T) := by omega

theorem round_column (n a b c k : ℕ)
    (hn : 2*n=a+b+c) (hl : 9≤a+b+c+2*k) : 5≤n+k := by omega

theorem dense (N bad : ℕ)
    (hbad : bad≤3) (hs : 13*5 ≤ N+bad) : 62≤N := by omega

theorem one_empty (A B C N : ℕ) (h : 2*N=A+B+C)
    (hb : 39≤B) (hc : 35≤C)
    (cases :
      (42≤A ∧ 42≤B) ∨
      (42≤A ∧ 38≤C) ∨
      (42≤A ∧ 5+42+35≤A+C) ∨
      (45≤A) ∨
      (13*3+7*3≤N)) : 60≤N := by omega

theorem sparse_extra (N m A B C X Y : ℕ) (h : 2*N=A+B+C)
    (ha : 39≤A) (hb : 39≤B) (hc : 25≤C)
    (hx : 5≤X) (hy : 5≤Y) (hm : N+X+Y≤m) : 62≤m := by omega

theorem large_extra (A B C N X Y : ℕ) (h : 2*N=A+B+C)
    (ha : 39≤A) (hb : 39≤B) (hx : 11≤X) (hy : 11≤Y) :
    61≤N+X+Y := by omega

theorem last_label (x y z : ℕ) (hx : 60≤x) (hy : 60≤y)
    (hc : 5*x+5*y+z=624) (hz : z≠0 → 25≤z) : False := by omega

end Counts29
#print axioms Counts29.no_weight26
#print axioms Counts29.strictly_positive_pairs
#print axioms Counts29.positive_strong
#print axioms Counts29.round_column
#print axioms Counts29.dense
#print axioms Counts29.one_empty
#print axioms Counts29.sparse_extra
#print axioms Counts29.large_extra
#print axioms Counts29.last_label
