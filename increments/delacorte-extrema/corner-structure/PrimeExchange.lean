import OMAStatements.S_oeis_a261177

/- The prime-family exchange was described by EugeneDraitsev, Left to
Solve A261177 note 3166224. Here the common quotient condition by itself
is sufficient for all orders. Printed labels are positive. -/
namespace PrimeExchange
open Finset
variable {N p q : ℕ}

structure Peers (N p q : ℕ) : Prop where
  left : Nat.Prime p
  right : Nat.Prime q
  lt : p < q
  count : N / p = N / q

theorem Peers.small (h : Peers N p q) : N / p < p := by
  by_contra! ge
  have u := (Nat.div_lt_iff_lt_mul h.left.pos).mp (Nat.lt_succ_self (N / p))
  have v := Nat.mul_div_le N q
  rw [← h.count] at v
  have w := Nat.mul_le_mul_right (N / p) h.lt
  nlinarith

def interchange (p q a : ℕ) : ℕ :=
  if p ∣ a then q * (a / p) else if q ∣ a then p * (a / q) else a

def portion (p x y : ℕ) : ℤ :=
  if p ∣ x ∧ p ∣ y then ↑(Nat.gcd (x/p) (y/p)) else 0

theorem Peers.disjoint (h : Peers N p q) (i : ℕ) (hi : 0 < i) (le : i ≤ N/p) :
    ¬ p ∣ q*i ∧ ¬ q ∣ p*i := by
  have np : ¬ p ∣ q := fun d =>
    h.lt.ne ((h.right.eq_one_or_self_of_dvd p d).resolve_left h.left.ne_one)
  have nq : ¬ q ∣ p := fun d => h.lt.not_ge (Nat.le_of_dvd h.left.pos d)
  exact ⟨fun d => (le.trans_lt h.small).not_ge (Nat.le_of_dvd hi
    ((h.left.dvd_mul.mp d).resolve_left np)),fun d =>
    ((le.trans_lt h.small).trans h.lt).not_ge (Nat.le_of_dvd hi
      ((h.right.dvd_mul.mp d).resolve_left nq))⟩

theorem Peers.pair (h : Peers N p q) {i : ℕ} (hi : 0 < i) (le : i ≤ N/p) :
    interchange p q (p*i) = q*i ∧ interchange p q (q*i) = p*i := by
  simp only [interchange,if_pos (dvd_mul_right p i),if_neg (h.disjoint i hi le).1,
    if_pos (dvd_mul_right q i),Nat.mul_div_cancel_left _ h.left.pos,
    Nat.mul_div_cancel_left _ h.right.pos,true_and]

theorem Peers.cases (h : Peers N p q) {a : ℕ} (ha : 0 < a) (b : a ≤ N) :
    (∃ i, 0 < i ∧ i ≤ N/p ∧ a = p*i) ∨ (∃ i, 0 < i ∧ i ≤ N/p ∧ a = q*i) ∨
    (¬p ∣ a ∧ ¬q ∣ a) := by
  by_cases d : p ∣ a
  · obtain ⟨i,rfl⟩ := d
    exact .inl ⟨i,Nat.pos_of_mul_pos_left ha,(Nat.le_div_iff_mul_le h.left.pos).mpr
      ((mul_comm _ _).le.trans b),rfl⟩
  by_cases f : q ∣ a
  · obtain ⟨i,rfl⟩ := f
    exact .inr (.inl ⟨i,Nat.pos_of_mul_pos_left ha,by
      rw [h.count]; exact (Nat.le_div_iff_mul_le h.right.pos).mpr
        ((mul_comm _ _).le.trans b),rfl⟩)
  exact .inr (.inr ⟨d,f⟩)

theorem Peers.inv (h : Peers N p q) {a : ℕ} (ha : 0 < a) (b : a ≤ N) :
    (0 < interchange p q a ∧ interchange p q a ≤ N) ∧ interchange p q (interchange p q a) = a := by
  rcases h.cases ha b with ⟨i,u,v,rfl⟩|⟨i,u,v,rfl⟩|⟨d,e⟩
  · rw [(h.pair u v).1,(h.pair u v).2]
    exact ⟨⟨Nat.mul_pos h.right.pos u,by
      rw [h.count] at v
      exact (Nat.mul_le_mul_left q v).trans (Nat.mul_div_le N q)⟩,rfl⟩
  · rw [(h.pair u v).2,(h.pair u v).1]
    exact ⟨⟨Nat.mul_pos h.left.pos u,(Nat.mul_le_mul_left p v).trans
      (Nat.mul_div_le N p)⟩,rfl⟩
  · simp only [interchange,if_neg d,if_neg e,ha,b,and_self]

def Peers.act (h : Peers N p q) (i : Fin N) : Fin N :=
  ⟨interchange p q (i.val+1)-1,by
    have v : 0 < interchange p q (i.val+1) ∧ interchange p q (i.val+1) ≤ N := (h.inv (Nat.succ_pos i.val) i.isLt).1
    omega⟩

theorem Peers.num (h : Peers N p q) (i : Fin N) :
    (h.act i).val+1 = interchange p q (i.val+1) :=
  Nat.sub_add_cancel (h.inv (Nat.succ_pos i.val) i.isLt).1.1

theorem Peers.invol (h : Peers N p q) : Function.Involutive h.act := by
  intro i
  apply Fin.ext
  apply Nat.succ.inj
  change (h.act (h.act i)).val + 1 = i.val+1
  rw [h.num,h.num]
  exact (h.inv (Nat.succ_pos i.val) i.isLt).2

def Peers.exchange (h : Peers N p q) : Equiv.Perm (Fin N) :=
  ⟨h.act,h.act,h.invol,h.invol⟩

theorem Peers.fixed (h : Peers N p q) (i : Fin N)
    (d : ¬ p ∣ i.val+1) (e : ¬ q ∣ i.val+1) : h.exchange i = i := by
  change h.act i = i
  apply Fin.ext
  exact Nat.succ.inj ((h.num i).trans (by simp [interchange,d,e]))

theorem cross {a b i j : ℕ} (l : Nat.Prime a) (r : Nat.Prime b)
    (d : ¬a ∣ b*j) (e : ¬b ∣ i) : Nat.gcd (a*i) (b*j) = Nat.gcd i j := by
  rw [(l.coprime_iff_not_dvd.mpr d).gcd_mul_left_cancel,
    Nat.gcd_comm i,(r.coprime_iff_not_dvd.mpr e).gcd_mul_left_cancel,Nat.gcd_comm]

theorem Peers.weight (h : Peers N p q) {x y : ℕ} (u : 0 < x) (v : x ≤ N)
    (a : 0 < y) (b : y ≤ N) :
    (Nat.gcd (interchange p q x) (interchange p q y) : ℤ) =
      Nat.gcd x y + ((q:ℤ)-p) * (portion p x y - portion q x y) := by
  have small {i : ℕ} (hi : 0 < i) (li : i ≤ N/p) : ¬ p ∣ i ∧ ¬ q ∣ i :=
    ⟨fun d => (li.trans_lt h.small).not_ge (Nat.le_of_dvd hi d),
     fun d => ((li.trans_lt h.small).trans h.lt).not_ge (Nat.le_of_dvd hi d)⟩
  rcases h.cases u v with ⟨i,r,s,rfl⟩|⟨i,r,s,rfl⟩|⟨d,e⟩
  · have n := (h.disjoint i r s).2
    rw [(h.pair r s).1]
    rcases h.cases a b with ⟨j,t,w,rfl⟩|⟨j,t,w,rfl⟩|⟨g,k⟩
    · rw [(h.pair t w).1,Nat.gcd_mul_left,Nat.gcd_mul_left]
      simp only [portion,if_pos (And.intro (dvd_mul_right p i) (dvd_mul_right p j)),
        if_neg (show ¬ (q ∣ p*i ∧ q ∣ p*j) from fun z => n z.1),Nat.mul_div_cancel_left _ h.left.pos,Nat.cast_mul]
      ring
    · have z := h.disjoint j t w
      rw [(h.pair t w).2,cross h.right h.left z.2 (small r s).1,
        cross h.left h.right z.1 (small r s).2]
      simp [portion,n,z.1]
    · simp only [interchange,if_neg g,if_neg k,(h.right.coprime_iff_not_dvd.mpr k).gcd_mul_left_cancel,
        (h.left.coprime_iff_not_dvd.mpr g).gcd_mul_left_cancel]
      simp [portion,g,k]
  · have n := (h.disjoint i r s).1
    rw [(h.pair r s).2]
    rcases h.cases a b with ⟨j,t,w,rfl⟩|⟨j,t,w,rfl⟩|⟨g,k⟩
    · have z := h.disjoint j t w
      rw [(h.pair t w).1,cross h.left h.right z.1 (small r s).2,
        cross h.right h.left z.2 (small r s).1]
      simp [portion,n,z.2]
    · rw [(h.pair t w).2,Nat.gcd_mul_left,Nat.gcd_mul_left]
      simp only [portion,if_pos (And.intro (dvd_mul_right q i) (dvd_mul_right q j)),
        if_neg (show ¬ (p ∣ q*i ∧ p ∣ q*j) from fun z => n z.1),Nat.mul_div_cancel_left _ h.right.pos,Nat.cast_mul]
      ring
    · simp only [interchange,if_neg g,if_neg k,(h.right.coprime_iff_not_dvd.mpr k).gcd_mul_left_cancel,
        (h.left.coprime_iff_not_dvd.mpr g).gcd_mul_left_cancel]
      simp [portion,g,k]
  · have outside : interchange p q x = x := by simp [interchange,d,e]
    rw [outside]
    have l := h.left.coprime_iff_not_dvd.mpr d
    have m := h.right.coprime_iff_not_dvd.mpr e
    rcases h.cases a b with ⟨j,t,w,rfl⟩|⟨j,t,w,rfl⟩|⟨g,k⟩
    · rw [(h.pair t w).1,Nat.gcd_comm x,Nat.gcd_comm x,l.gcd_mul_left_cancel,m.gcd_mul_left_cancel]
      simp [portion,d,e]
    · rw [(h.pair t w).2,Nat.gcd_comm x,Nat.gcd_comm x,l.gcd_mul_left_cancel,m.gcd_mul_left_cancel]
      simp [portion,d,e]
    · simp [interchange,g,k,portion,d,e]

end PrimeExchange
#print axioms PrimeExchange.Peers.weight
#print axioms PrimeExchange.Peers.invol
