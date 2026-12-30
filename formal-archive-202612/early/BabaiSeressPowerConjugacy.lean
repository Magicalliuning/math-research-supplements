import BabaiSeressBlockDiameter
import BabaiSeressElementOrder

/-!
# 用不同幂之间的共轭关系缩短大指数

若 `h*g^r*h⁻¹=g^s` 且 `r<s`，把指数 `e` 换成 `r*(e/s)`，
再补上 `e%s` 个字母。每 `s` 步至少减半。即使元素阶超过任何固定的
多项式，所得词长仍只依赖指数的二进制位数和两个小指数。
-/

namespace BabaiSeressPowerConjugacy

open Equiv Equiv.Perm Function Finset BabaiSeressDiameterTransfer BabaiSeressElementOrder
  BabaiSeressBlockDiameter

private theorem halves {r s : ℕ} (less : r<s) (e : ℕ) :
    2*((fun j : ℕ => r*(j/s))^[s] e)≤e := by
  let f (j : ℕ) := r*(j/s)
  have factor : (s+1)*r ≤ s*s := by
    nlinarith only [Nat.mul_le_mul_left (s+1) (Nat.succ_le_of_lt less)]
  have dec (j : ℕ) : f j≤j := (Nat.mul_le_mul_right _ less.le).trans (Nat.mul_div_le ..)
  have step (j : ℕ) : (s+1)*f j ≤ s*j := calc
    _ = ((s+1)*r)*(j/s) := (Nat.mul_assoc ..).symm
    _ ≤ (s*s)*(j/s) := Nat.mul_le_mul_right _ factor
    _ ≤ s*j := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  have iter (i : ℕ) : (s+i)*(f^[i] e) ≤ s*e := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have a := step (f^[i] e)
      have b := Nat.mul_le_mul_left i (dec (f^[i] e))
      nlinarith only [ih,a,b]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<s)
  calc
    s*(2*(f^[s] e)) = (s+s)*(f^[s] e) := by ring
    _ ≤ _ := iter s

variable {G : Type*} [Group G] {S : Set G}

private theorem repeat_short {g : G} {L : ℕ} (gc : Short S L g) (e : ℕ) :
    Short S (e*L) (g^e) := by
  induction e with
  | zero => intro x; simp
  | succ j ih => simpa [Nat.succ_mul,pow_succ] using short_mul ih gc

theorem short_all_powers {g h : G} {L H r s : ℕ} (gc : Short S L g) (hc : Short S H h)
    (less : r<s) (rel : h*g^r*h⁻¹=g^s) (d e : ℕ) (digits : e<2^d) :
    Short S (d*s*(2*H+s*L)) (g^e) := by
  let f (j : ℕ) := r*(j/s)
  let A := 2*H+s*L
  have takeStep (j K : ℕ) (old : Short S K (g^(f j))) : Short S (K+A) (g^j) := by
    let q := j/s
    have shift : h*g^(f j)*h⁻¹=g^(s*q) := by
      have eq := map_pow (MulAut.conj h).toMonoidHom (g^r) q
      change h*(g^r)^q*h⁻¹=(h*g^r*h⁻¹)^q at eq
      simpa only [rel,← pow_mul] using eq
    have full : h*g^(f j)*h⁻¹*g^(j%s)=g^j := by
      rw [shift,← pow_add,show s*q+j%s=j from by simpa [q,Nat.add_comm] using Nat.mod_add_div j s]
    rw [← full]
    apply short_mono _ (short_mul (short_mul (short_mul hc old) (short_inv hc)) (repeat_short gc _))
    have cap := Nat.mul_le_mul_right L (Nat.mod_lt j (by omega : 0<s)).le
    dsimp only [A]; omega
  have steps (i j K : ℕ) (old : Short S K (g^(f^[i] j))) : Short S (K+i*A) (g^j) := by
    induction i generalizing j with
    | zero => simpa using old
    | succ i ih =>
      have c := takeStep j _ (ih (f j) old)
      simpa only [Nat.succ_mul,Nat.add_assoc] using c
  induction d generalizing e with
  | zero =>
    have ze : e=0 := by simpa using digits
    subst e; intro x; simp
  | succ d ih =>
    have small := halves less e
    change 2*(f^[s] e)≤e at small
    rw [pow_succ] at digits
    have cost := steps s e _ (ih _ (by omega : f^[s] e<2^d))
    simpa only [Nat.succ_mul,Nat.add_mul,A] using cost

/-- A quarter-support word follows either from the discrepancy of the proposed
conjugacy or from a shortened power of the high-order element. -/
theorem quarter_of_power_conjugacy {X : Type*} [Fintype X] [DecidableEq X]
    {S : Set (alternatingGroup X)} {g h : alternatingGroup X} {L H r s : ℕ}
    (pos : 0<Fintype.card X) (gc : Short S L g) (hc : Short S H h) (less : r<s)
    (large : Fintype.card X^4<orderOf g.val)
    (error : 4*(((g^s)⁻¹*(h*g^r*h⁻¹)).val : Perm X).support.card≤Fintype.card X) :
    ∃ w : alternatingGroup X, w≠1 ∧
      Short S (((Fintype.card X)^2+2)*s*(2*H+2*s*L)) w ∧
      4*(w.val : Perm X).support.card≤Fintype.card X := by
  let n := Fintype.card X
  let A := 2*H+2*s*L
  have sp : 0<s := by omega
  have spend : A≤(n^2+2)*s*A := Nat.le_mul_of_pos_left _ (by positivity)
  by_cases rel : h*g^r*h⁻¹=g^s
  · obtain ⟨e,cap,ne,supp⟩ := sparse_power g.val pos large
    have maxOrder : orderOf g.val≤n^n := (Nat.le_of_dvd (Fintype.card_pos)
      (orderOf_dvd_card (x := g.val))).trans (by rw [Fintype.card_perm]; exact n.factorial_le_pow)
    have bits : e<2^(n^2+2) := calc
      _ ≤ n^n := cap.trans maxOrder
      _ ≤ (2^n)^n := Nat.pow_le_pow_left n.lt_two_pow_self.le _
      _ = 2^(n^2) := by rw [← pow_mul,sq]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
    have wc := short_all_powers gc hc less rel (n^2+2) e bits
    refine ⟨g^e,fun eq => ne (congrArg Subtype.val eq),short_mono ?_ wc,supp⟩
    exact Nat.mul_le_mul_left _ (by nlinarith only [Nat.zero_le (s*L)])
  · let w := (g^s)⁻¹*(h*g^r*h⁻¹)
    have word := short_mul (short_inv (repeat_short gc s))
      (short_mul (short_mul hc (repeat_short gc r)) (short_inv hc))
    refine ⟨w,fun eq => rel (inv_mul_eq_one.mp eq).symm,short_mono (le_trans ?_ spend) word,error⟩
    · change s*L+(H+r*L+H)≤A
      dsimp only [A]
      nlinarith only [Nat.mul_le_mul_right L less.le]

private theorem type_of_coprime_power {X : Type*} [Fintype X] [DecidableEq X]
    (p : Perm X) (k : ℕ) : k.Coprime (orderOf p) → (p^k).cycleType=p.cycleType := by
  induction p using cycle_induction_on with
  | base_one => simp
  | base_cycles p cycle =>
    intro cop
    obtain ⟨m,eq⟩ := exists_pow_eq_self_of_coprime (x := p) cop
    have rev := support_pow_le (p^k) m
    rw [eq] at rev
    rw [(cycle.pow_iff.mpr cop).cycleType,cycle.cycleType,
      Finset.Subset.antisymm (support_pow_le p k) rev]
  | induction_disjoint a b dis _ ihA ihB =>
    intro cop
    rw [dis.orderOf] at cop
    rw [dis.commute.mul_pow,(dis.pow_disjoint_pow k k).cycleType_mul,dis.cycleType_mul,
      ihA (cop.of_dvd_right (Nat.dvd_lcm_left ..)),ihB (cop.of_dvd_right (Nat.dvd_lcm_right ..))]

/-- Squaring an ambient conjugator removes the sign obstruction in `A_n`.
This existence statement puts no word-length constraint on the conjugator. -/
theorem even_power_conjugator {X : Type*} [Fintype X] [DecidableEq X]
    (g : alternatingGroup X) (k : ℕ) (cop : k.Coprime (orderOf g.val)) :
    ∃ h : alternatingGroup X, h*g*h⁻¹=g^(k*k) := by
  obtain ⟨p,hp⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr (type_of_coprime_power g.val k cop).symm)
  let h : alternatingGroup X := ⟨p*p,mem_alternatingGroup.mpr (by rw [map_mul,Int.units_mul_self])⟩
  refine ⟨h,Subtype.ext ?_⟩
  change (p*p)*g.val*(p*p)⁻¹=g.val^(k*k)
  have eq := map_pow (MulAut.conj p).toMonoidHom g.val k
  change p*g.val^k*p⁻¹=(p*g.val*p⁻¹)^k at eq
  calc
    _ = p*(p*g.val*p⁻¹)*p⁻¹ := by group
    _ = p*g.val^k*p⁻¹ := by rw [hp]
    _ = _ := by simpa only [hp,← pow_mul] using eq

theorem common_power_conjugacy {X : Type*} [Fintype X] [DecidableEq X]
    (pos : 0<Fintype.card X) :
    ∃ p : ℕ, Nat.Prime p ∧ Fintype.card X<p ∧ p≤2*Fintype.card X ∧
      ∀ g : alternatingGroup X, ∃ h : alternatingGroup X, h*g*h⁻¹=g^(p*p) := by
  obtain ⟨p,prime,above,cap⟩ := Nat.exists_prime_lt_and_le_two_mul (Fintype.card X) pos.ne'
  refine ⟨p,prime,above,cap,fun g => even_power_conjugator g p ?_⟩
  have divides : orderOf g.val ∣ (Fintype.card X).factorial := by
    simpa only [Fintype.card_perm] using (orderOf_dvd_card (x := g.val))
  exact prime.coprime_iff_not_dvd.mpr (fun h => above.not_ge (prime.dvd_factorial.mp (h.trans divides)))

open BabaiSeressOrderWindow in
/-- The exponent and degree threshold are uniform. There is no upper bound
on the order of `g` in the condition on the right. -/
theorem conjecture_iff_approximate_fourth_power :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔
    ∃ D : ℕ, ∀ n : ℕ, 100^5<n → ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S=⊤ → ∃ g h : alternatingGroup (Fin n),
        Short S (n^D) g ∧ Short S (n^D) h ∧ n^4<orderOf g.val ∧
        4*(((g^4)⁻¹*(h*g*h⁻¹)).val : Perm (Fin n)).support.card≤n := by
  constructor
  · rintro ⟨D,all⟩
    refine ⟨D,fun n big S gen => ?_⟩
    obtain ⟨g,lo,_,odd⟩ := exists_odd_order_in_window n big
    obtain ⟨h,rel⟩ := even_power_conjugator g 2 odd.coprime_two_left
    have wc (z : alternatingGroup (Fin n)) := short_of_global_diameter gen
      (by exact_mod_cast all n : BabaiSeressConjectures.groupDiam (alternatingGroup (Fin n))≤n^D) z
    exact ⟨g,h,wc g,wc h,lo,by rw [show h*g*h⁻¹=g^4 from rel]; simp⟩
  · rintro ⟨D,get⟩
    apply conjecture_iff_short_order_window.mpr
    obtain ⟨C,valid⟩ := uniform_density_diameter.{0} 1 (D+3) (by decide)
    refine ⟨C,fun n big S gen => ?_⟩
    obtain ⟨g,h,gc,hc,lo,err⟩ := get n big S gen
    obtain ⟨w,ne,wc,supp⟩ := quarter_of_power_conjugacy (g := g) (h := h)
      (by simp only [Fintype.card_fin]; omega) gc hc (by decide : 1<4)
      (by simpa only [Fintype.card_fin] using lo) (by simpa only [pow_one,Fintype.card_fin] using err)
    have large : 80≤n := by omega
    rw [Fintype.card_fin] at wc supp
    have len : (n^2+2)*4*(2*n^D+2*4*n^D)≤n^(D+3) := calc
      _ ≤ (2*n^2)*4*(2*n^D+2*4*n^D) := by
        gcongr; nlinarith
      _ = 80*n^(D+2) := by rw [pow_add]; ring
      _ ≤ n*n^(D+2) := Nat.mul_le_mul_right _ large
      _ = _ := (pow_succ' ..).symm
    have localBound := valid (Fin n) S gen (by simp; omega) w ne
      (by simpa only [Fintype.card_fin] using short_mono len wc)
      (Or.inl (by simpa only [Fintype.card_fin] using supp))
    obtain ⟨a,al,ar⟩ := exists_order_in_window n big
    exact ⟨a,short_of_cayley_diameter gen (by simpa only [Fintype.card_fin] using localBound) a,al,ar⟩

private abbrev diff {X : Type*} [Fintype X] [DecidableEq X] (a b : Perm X) :=
  (a⁻¹*b).support.card

private theorem diff_product {X : Type*} [Fintype X] [DecidableEq X] (a b c d : Perm X) :
    diff (a*c) (b*d) ≤ diff a b+diff c d := by
  let p := c⁻¹*(a⁻¹*b)*c
  let q := c⁻¹*d
  have factor : (a*c)⁻¹*(b*d)=p*q := by dsimp [p,q]; group
  have cp : p.support.card=(a⁻¹*b).support.card := by
    simpa [p] using (card_support_conj (σ := c⁻¹) (τ := a⁻¹*b))
  calc
    _ = (p*q).support.card := congrArg (fun t : Perm X => t.support.card) factor
    _ ≤ (p.support ∪ q.support).card := card_le_card (support_mul_le ..)
    _ ≤ p.support.card+q.support.card := card_union_le .. 
    _ = _ := by rw [cp]

private theorem diff_pow {X : Type*} [Fintype X] [DecidableEq X] (a b : Perm X) (k : ℕ) :
    diff (a^k) (b^k) ≤ k*diff a b := by
  induction k with
  | zero => simp [diff]
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.succ_mul]
    exact (diff_product ..).trans (Nat.add_le_add_right ih _)

/-- A model can supply the power conjugator. Its distance from the short word
is charged per point, and the size of the model group has no role. -/
theorem quarter_of_near_model {X : Type*} [Fintype X] [DecidableEq X]
    {S : Set (alternatingGroup X)} {g h : alternatingGroup X} {L H r s : ℕ}
    (pos : 0<Fintype.card X) (gc : Short S L g) (hc : Short S H h) (less : r<s)
    (large : Fintype.card X^4<orderOf g.val) (a b : Perm X) (model : b*a^r*b⁻¹=a^s)
    (budget : 4*((r+s)*(a⁻¹*g.val).support.card+2*(b⁻¹*h.val).support.card)≤Fintype.card X) :
    ∃ w : alternatingGroup X, w≠1 ∧
      Short S (((Fintype.card X)^2+2)*s*(2*H+2*s*L)) w ∧
      4*(w.val : Perm X).support.card≤Fintype.card X := by
  apply quarter_of_power_conjugacy pos gc hc less large
  let p := g.val
  let k := h.val
  have invdist : diff b⁻¹ k⁻¹=diff b k := by
    change (b⁻¹⁻¹*k⁻¹).support.card=(b⁻¹*k).support.card
    rw [inv_inv,show b*k⁻¹=b*((b⁻¹*k)⁻¹)*b⁻¹ by group,card_support_conj,Perm.support_inv]
  have triangle (u v w : Perm X) : diff u w≤diff u v+diff v w := by
    have factor : u⁻¹*w=(u⁻¹*v)*(v⁻¹*w) := by group
    change (u⁻¹*w).support.card≤_
    rw [factor]
    exact (card_le_card (support_mul_le ..)).trans (card_union_le ..)
  have sym (u v : Perm X) : diff u v=diff v u := by
    dsimp only [diff]
    rw [show u⁻¹*v=(v⁻¹*u)⁻¹ by group,Perm.support_inv]
  have conjChange := diff_product (b*a^r) (k*p^r) b⁻¹ k⁻¹
  have leftChange := diff_product b k (a^r) (p^r)
  rw [invdist,model] at conjChange
  have both := (triangle (p^s) (a^s) (k*p^r*k⁻¹))
  rw [sym (p^s) (a^s)] at both
  have target : diff (p^s) (k*p^r*k⁻¹) ≤ (r+s)*diff a p+2*diff b k := by
    rw [Nat.add_mul]
    have powerR := diff_pow a p r
    have powerS := diff_pow a p s
    omega
  exact (Nat.mul_le_mul_left 4 target).trans budget

end BabaiSeressPowerConjugacy

#print axioms BabaiSeressPowerConjugacy.short_all_powers
#print axioms BabaiSeressPowerConjugacy.quarter_of_power_conjugacy
#print axioms BabaiSeressPowerConjugacy.even_power_conjugator
#print axioms BabaiSeressPowerConjugacy.common_power_conjugacy
#print axioms BabaiSeressPowerConjugacy.conjecture_iff_approximate_fourth_power
#print axioms BabaiSeressPowerConjugacy.quarter_of_near_model
