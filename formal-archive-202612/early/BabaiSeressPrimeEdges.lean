import BabaiSeressJointAverage
import BabaiSeressMatchingAverage
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# 阿贝尔置换群的素数阶有向边

对每个素数只需观察一个有向点对。互素阶对应的目标点对互不相交。
-/

namespace BabaiSeressPrimeEdges

open Equiv Equiv.Perm Finset Function BabaiSeressDiameterTransfer
  BabaiSeressMatchingAverage BabaiSeressJointAverage
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- In an abelian permutation subgroup, nontrivial edges of coprime orders
cannot have both endpoints in common. -/
theorem coprime_edges {a b : Perm X} {p q : ℕ} (comm : Commute a b)
    (cop : Nat.Coprime p q) (ap : a^p=1) (bq : b^q=1) {x : X}
    (same : a x=b x) : b x=x := by
  have powers (k : ℕ) : (a^k) x=(b^k) x := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ = (a^k) (a x) := by rw [pow_succ]; rfl
        _ = (a^k) (b x) := congrArg (a^k) same
        _ = b ((a^k) x) := congrArg (fun f : Perm X => f x) (comm.pow_left k).eq
        _ = b ((b^k) x) := congrArg b ih
        _ = _ := by rw [pow_succ' b]; rfl
  let t := Function.minimalPeriod (b : X → X) x
  have divides (j : ℕ) : t ∣ j ↔ (b^j) x=x := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Equiv.Perm.coe_pow]
    rfl
  have dp : t ∣ p := (divides p).mpr ((powers p).symm.trans (by simp [ap]))
  have dq : t ∣ q := (divides q).mpr (by simp [bq])
  have d1 : t ∣ 1 := (show Nat.gcd p q=1 from cop) ▸ Nat.dvd_gcd dp dq
  simpa using (divides 1).mp d1

private def pairOf {X : Type*} (x y : X) (ne : x≠y) : Fin 2 ↪ X where
  toFun := ![x,y]
  inj' := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne e).elim | exact (ne e.symm).elim

/-- A single original-generator word separates the prescribed nonidentity
permutations from the matching prime-order elements of an intransitive
abelian subgroup. At each point it suffices to have one missing target
for the specified prime orders. -/
theorem avoid_prime_edges {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card X) (K : Subgroup (Perm X))
    (abel : ∀ a ∈ K, ∀ b ∈ K, Commute a b)
    (P : Finset ℕ) (prime : ∀ p ∈ P, Nat.Prime p) (few : P.card<Fintype.card X)
    (miss : ∀ x : X, ∃ y : X, x≠y ∧ ∀ p : P, ∀ a ∈ K, a^p.val=1 → a x≠y)
    (b : P → Perm X) (nontriv : ∀ p, b p≠1) :
    ∃ h : alternatingGroup X, Short S (Fintype.card X^6) h ∧
      ∀ p : P, ∀ a ∈ K, a^p.val=1 → a*(h : Perm X)≠(h : Perm X)*b p := by
  classical
  let Y := Fin 2 ↪ X
  let n := Fintype.card X
  let m := Fintype.card Y
  let B (p : P) := univ.filter (fun v : Y => ∃ a ∈ K, a^p.val=1 ∧ a (v 0)=v 1)
  have moved (p : P) : ∃ x : X, b p x≠x := by
    by_contra! eq
    exact nontriv p (Equiv.ext eq)
  choose x mx using moved
  let v (p : P) := pairOf (x p) (b p (x p)) (mx p).symm
  have disjoint : ∀ i ∈ (univ : Finset P), ∀ j ∈ univ, i≠j → Disjoint (B i) (B j) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro z zi zj
    obtain ⟨a,ak,ap,az⟩ := (mem_filter.mp zi).2
    obtain ⟨c,ck,cq,cz⟩ := (mem_filter.mp zj).2
    have cop := (Nat.coprime_primes (prime _ i.2) (prime _ j.2)).mpr
      (fun e => ne (Subtype.ext e))
    have fix := coprime_edges (abel _ ak _ ck) cop ap cq (az.trans cz.symm)
    exact z.injective.ne (by decide : (0 : Fin 2)≠1) (fix.symm.trans cz)
  choose y xy outside using miss
  let escape : X ↪ Y := ⟨fun z => pairOf z (y z) (xy z),fun _ _ e =>
    congrArg (fun f : Y => f 0) e⟩
  let U := univ.biUnion B
  have spare : univ.map escape ⊆ Uᶜ := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := mem_map.mp hz
    apply mem_compl.mpr
    intro bad
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp bad
    obtain ⟨a,ak,ap,edge⟩ := (mem_filter.mp hi).2
    exact outside j i a ak ap edge
  have cap : (∑ i, (B i).card)+Fintype.card X ≤ m := by
    have h := card_le_card spare
    rw [card_map,card_univ] at h
    have total := card_compl_add_card U
    have uc : U.card=∑ i, (B i).card := card_biUnion (by
      intro i hi j hj e
      exact disjoint i hi j hj e)
    dsimp only [m]
    omega
  have : Nonempty Y := Embedding.nonempty_of_card_le (by simp; omega)
  have move (s t : Y) : ∃ g : alternatingGroup X, Short S m g ∧ g • s=t := by
    obtain ⟨k,hk⟩ := tuple_transporter (by simpa using room) s t
    obtain ⟨g,cost,hit⟩ := short_transporter gen s k
    exact ⟨g,cost,hit.trans hk⟩
  obtain ⟨h,hc,hits⟩ := short_simultaneous_hits (show Short S 0 1 from fun t => by simp)
    (fun ha hb => short_mul ha hb) move v B
  have sep := zero_hits (f := fun i => h • v i) B
    (show (∑ i, (B i).card)+Fintype.card P < m by
      rw [Fintype.card_coe]
      exact (Nat.add_lt_add_left few _).trans_le cap) hits
  have size : m ≤ n^2 := by
    dsimp only [m,n,Y]
    rw [Fintype.card_embedding_eq,Fintype.card_fin]
    exact Nat.descFactorial_le_pow ..
  refine ⟨h,short_mono ?_ hc,?_⟩
  · change m*m^2 ≤ n^6
    calc
      _ ≤ n^2*(n^2)^2 := by gcongr
      _ = _ := by ring
  · intro i a ak ap eq
    have edge := congrArg (fun f : Perm X => f (x i)) eq
    exact sep i (mem_filter.mpr ⟨mem_univ _,a,ak,ap,edge⟩)

end BabaiSeressPrimeEdges

#print axioms BabaiSeressPrimeEdges.coprime_edges
#print axioms BabaiSeressPrimeEdges.avoid_prime_edges
