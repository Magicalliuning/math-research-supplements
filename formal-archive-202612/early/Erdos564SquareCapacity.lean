import Mathlib.Tactic

namespace Erdos564SquareCapacity

/-- With two colours represented in the orientations of the inside copies,
both totals are at least the larger old capacity. A same-colour double
block contributes twice the smaller capacity in its colour. -/
theorem mixed_double {m M X Y : Nat} (twice : 2*m ≤ X) (other : M ≤ Y) :
    2*(m*M) ≤ X*Y := by
  calc 2*(m*M) = (2*m)*M := by ring
       _ ≤ X*Y := Nat.mul_le_mul twice other

/-- In a tournament the sum of outdegrees on a homogeneous top set of size
`t` is choose(t,2). This averaging inequality also applies to indegrees. -/
theorem max_degree {t k : Nat} (ht : 0 < t)
    (hs : t*(t-1) ≤ 2*(t*k)) : t-1 ≤ 2*k := by
  have h : t*(t-1) ≤ t*(2*k) := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hs
  exact Nat.le_of_mul_le_mul_left h ht

/-- If the two orientations of the inside copies occur, a homogeneous top
set can be augmented from any of its blocks using at least m inner points.
The other colour already has room for M. -/
theorem mixed_tournament {m M X Y t k : Nat}
    (hdegree : t-1 ≤ 2*k) (extend : m+k ≤ X) (other : M ≤ Y) :
    2*(m+M)+(t-1) ≤ 2*(X+Y) := by omega

/-- A monotone product and sum track successive doublings independently of
which colour had the larger capacity at the previous step. -/
theorem accumulated {P S : Nat → Nat} {doubling : Nat → Bool} {inc : Nat → Nat}
    (hp : ∀ i, P i * (if doubling i then 2 else 1) ≤ P (i+1))
    (hs : ∀ i, S i + (if doubling i then 0 else inc i) ≤ S (i+1)) (j : Nat) :
    P 0 * 2^((Finset.range j).filter (fun i => doubling i)).card ≤ P j ∧
    S 0 + ∑ i ∈ Finset.range j, (if doubling i then 0 else inc i) ≤ S j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have p := hp j
    have s := hs j
    cases e : doubling j <;>
      simp [Finset.range_add_one, Finset.filter_insert, Finset.sum_insert,
        Finset.card_insert_of_notMem, e, pow_succ] at p s ⊢
    · exact ⟨ih.1.trans p, by omega⟩
    · constructor
      · calc P 0 * (2 ^ _ * 2) = (P 0 * 2 ^ _) * 2 := by ring
             _ ≤ P j * 2 := Nat.mul_le_mul_right _ ih.1
             _ ≤ P (j+1) := p
      · omega

/-- If the state vectors for two blocks have the same product (in
particular if each is a permutation of the same vector), gluing just one
state doubles the product of the whole vector. -/
theorem permuted_product_double {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v w : ι → Nat) (k : ι) (hu : ∀ x, u x ≤ w x) (hv : ∀ x, v x ≤ w x)
    (hk : u k + v k ≤ w k) (heq : (∏ x, u x) = ∏ x, v x) :
    2 * (∏ x, u x) ≤ ∏ x, w x := by
  classical
  let s := Finset.univ.erase k
  have uw : (∏ x ∈ s, u x) ≤ ∏ x ∈ s, w x := Finset.prod_le_prod' (fun x _ => hu x)
  have vw : (∏ x ∈ s, v x) ≤ ∏ x ∈ s, w x := Finset.prod_le_prod' (fun x _ => hv x)
  have expand (f : ι → Nat) : f k * (∏ x ∈ s, f x) = ∏ x, f x :=
    Finset.mul_prod_erase _ _ (Finset.mem_univ k)
  calc 2 * (∏ x, u x) = (∏ x, u x) + ∏ x, v x := by omega
       _ = u k * (∏ x ∈ s, u x) + v k * (∏ x ∈ s, v x) := by rw [expand, expand]
       _ ≤ (u k + v k) * (∏ x ∈ s, w x) := by
         rw [Nat.add_mul]
         exact Nat.add_le_add (Nat.mul_le_mul_left _ uw) (Nat.mul_le_mul_left _ vw)
       _ ≤ w k * (∏ x ∈ s, w x) := Nat.mul_le_mul_right _ hk
       _ = ∏ x, w x := expand w

#print axioms permuted_product_double
#print axioms mixed_double
#print axioms max_degree
#print axioms mixed_tournament
#print axioms accumulated
end Erdos564SquareCapacity
