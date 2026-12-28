import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
import Mathlib.Tactic.Tauto

/-!
Ordered representations from translated finite patterns. The two intended
orientations of a pair of translates are counted separately from all other terms.
-/

open Finset AdditiveCombinatorics
open scoped Classical

namespace Erdos66Shared

private noncomputable def repPairs (A B : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.antidiagonal n).filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ B

/-- Ordered pairs with their first and second endpoints in specified sets. -/
noncomputable def mixed (A B : Set ℕ) (n : ℕ) : ℕ := (repPairs A B n).card

private theorem mem_repPairs {A B : Set ℕ} {u v n : ℕ} :
    (u,v) ∈ repPairs A B n ↔ u+v=n ∧ u∈A ∧ v∈B := by
  simp [repPairs, Finset.mem_antidiagonal]

private theorem self (A : Set ℕ) (n : ℕ) : mixed A A n = sumRep A n := by
  exact (sumRep_def A n).symm

private theorem commute (A B : Set ℕ) (n : ℕ) : mixed A B n = mixed B A n := by
  have eq : (repPairs A B n).image Prod.swap = repPairs B A n := by
    ext ⟨u,v⟩
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp he
      obtain ⟨hs,ha,hb⟩ := mem_repPairs.mp hab
      exact mem_repPairs.mpr ⟨by change b + a = n; omega,hb,ha⟩
    · intro h
      obtain ⟨hs,hu,hv⟩ := mem_repPairs.mp h
      exact Finset.mem_image.mpr ⟨(v,u), mem_repPairs.mpr ⟨by omega,hv,hu⟩, rfl⟩
  unfold mixed
  rw [← eq, Finset.card_image_of_injective _ Prod.swap_injective]

private theorem add_left {A B : Set ℕ} (C : Set ℕ) (n : ℕ) (h : Disjoint A B) :
    mixed (A∪B) C n = mixed A C n + mixed B C n := by
  have eq : repPairs (A∪B) C n = repPairs A C n ∪ repPairs B C n := by
    ext ⟨u,v⟩
    simp only [Finset.mem_union, mem_repPairs, Set.mem_union]
    tauto
  have hd : Disjoint (repPairs A C n) (repPairs B C n) := by
    rw [Finset.disjoint_left]
    rintro ⟨u,v⟩ hA hB
    exact Set.disjoint_left.mp h (mem_repPairs.mp hA).2.1 (mem_repPairs.mp hB).2.1
  unfold mixed
  rw [eq, Finset.card_union_of_disjoint hd]

private theorem add_right {A B : Set ℕ} (C : Set ℕ) (n : ℕ) (h : Disjoint A B) :
    mixed C (A∪B) n = mixed C A n + mixed C B n := by
  rw [commute C (A∪B), add_left C n h, commute A C, commute B C]

/-- Additive translation of a set. -/
def shift (a : ℕ) (E : Set ℕ) : Set ℕ := (fun u : ℕ ↦ u+a) '' E

/-- Translation of the two parts changes only the target at which their pairs are counted. -/
theorem translated_mixed (E F : Set ℕ) (x y n : ℕ) :
    mixed (shift x E) (shift y F) (x+y+n) = mixed E F n := by
  let move : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1+x,p.2+y)
  have inj : Function.Injective move := by
    rintro ⟨u,v⟩ ⟨a,b⟩ he
    simpa [move] using he
  have eq : (repPairs E F n).image move = repPairs (shift x E) (shift y F) (x+y+n) := by
    ext ⟨u,v⟩
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp he
      obtain ⟨hs,ha,hb⟩ := mem_repPairs.mp hab
      exact mem_repPairs.mpr ⟨by dsimp [move]; omega,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
    · intro h
      obtain ⟨hs,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩ := mem_repPairs.mp h
      exact Finset.mem_image.mpr ⟨(a,b),mem_repPairs.mpr ⟨by dsimp at hs; omega,ha,hb⟩,rfl⟩
  unfold mixed
  rw [← eq, Finset.card_image_of_injective _ inj]

/-- Subsets inherit any uniform upper bound on ordered representations. -/
theorem mixed_bound_of_cap {E F S : Set ℕ} {g : ℕ} (hE : E ⊆ S) (hF : F ⊆ S)
    (hS : ∀ n, sumRep S n ≤ g) (n : ℕ) : mixed E F n ≤ g := by
  have sub : repPairs E F n ⊆ repPairs S S n := by
    rintro ⟨u,v⟩ hp
    obtain ⟨hs,hu,hv⟩ := mem_repPairs.mp hp
    exact mem_repPairs.mpr ⟨hs,hE hu,hF hv⟩
  exact (Finset.card_le_card sub).trans ((self S n).le.trans (hS n))

/-- Two portions of a common Sidon set inherit its bound on ordered representations. -/
theorem mixed_bound {E F S : Set ℕ} (hE : E ⊆ S) (hF : F ⊆ S)
    (hS : ∀ n, sumRep S n ≤ 2) (n : ℕ) : mixed E F n ≤ 2 :=
  mixed_bound_of_cap hE hF hS n

/-- All four types of unintended counts appear explicitly after adjoining two parts. -/
theorem packet_update {B L R : Set ℕ} (hBL : Disjoint B L) (hBR : Disjoint B R)
    (hLR : Disjoint L R) (t : ℕ) :
    sumRep ((B∪L)∪R) t = sumRep B t + 2*mixed L R t + sumRep L t + sumRep R t +
      2*mixed B L t + 2*mixed B R t := by
  have h : Disjoint (B∪L) R := Set.disjoint_union_left.mpr ⟨hBR,hLR⟩
  simp only [← self, add_left _ _ h, add_right _ _ h, add_left _ _ hBL, add_right _ _ hBL]
  rw [commute R B, commute R L, commute L B]
  omega

/-- Independent high digits preserve exact coverage of the residues mod `k*k`.
The unique pair is read from the two base-`k` digits of the target residue. -/
theorem residue_pair {k : ℕ} (hk : 0 < k) (liftsLeft liftsRight : Fin k → ℕ) (t : ℕ) :
    ∃! ij : Fin k × Fin k,
      ((ij.1.val + k*k*liftsLeft ij.1) + (k*ij.2.val + k*k*liftsRight ij.2)) % (k*k) = t % (k*k) := by
  let r := t % (k*k)
  have hr : r < k*k := Nat.mod_lt _ (Nat.mul_pos hk hk)
  have hval (i j : Fin k) : i.val + k*j.val < k*k := by
    calc
      _ < k + k*j.val := by omega
      _ = k*(j.val+1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left k j.isLt
  have reduce (i j : Fin k) :
      ((i.val + k*k*liftsLeft i) + (k*j.val + k*k*liftsRight j)) % (k*k) = i.val + k*j.val := by
    have heq : (i.val + k*k*liftsLeft i) + (k*j.val + k*k*liftsRight j) =
        (i.val + k*j.val) + (k*k)*(liftsLeft i + liftsRight j) := by rw [Nat.mul_add (k*k)]; omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hval i j)]
  let i : Fin k := ⟨r % k, Nat.mod_lt _ hk⟩
  let j : Fin k := ⟨r / k, (Nat.div_lt_iff_lt_mul hk).2 hr⟩
  refine ⟨(i,j), ?_, ?_⟩
  · change ((i.val + k*k*liftsLeft i) + (k*j.val + k*k*liftsRight j)) % (k*k) = r
    rw [reduce]
    exact Nat.mod_add_div r k
  · rintro ⟨u,v⟩ he
    rw [reduce] at he
    change u.val + k*v.val = r at he
    have hmod := congrArg (fun n ↦ n % k) he
    have hdiv := congrArg (fun n ↦ n / k) he
    apply Prod.ext
    · apply Fin.ext
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt] using hmod
    · apply Fin.ext
      simpa only [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt u.isLt, Nat.zero_add] using hdiv

/-- Distinct offset residues make the lattice center and offset jointly identifiable. -/
theorem lattice_injective {ι : Type*} {M : ℕ} (hM : 0 < M) (offset : ι → ℕ)
    (hinj : Function.Injective (fun i ↦ offset i % M)) :
    Function.Injective (fun p : ι × ℕ ↦ offset p.1 + M * p.2) := by
  rintro ⟨i,q⟩ ⟨j,r⟩ heq
  change offset i + M*q = offset j + M*r at heq
  have hmod := congrArg (fun x ↦ x % M) heq
  simp only [Nat.add_mul_mod_self_left] at hmod
  have hij := hinj hmod
  subst j
  have hqr : M*q = M*r := by omega
  have h := Nat.eq_of_mul_eq_mul_left hM hqr
  subst r
  rfl

/-- Keeping only centers whose entire pattern fits still covers the interior exactly once. -/
theorem lattice_interior {ι : Type*} {M H a b t : ℕ} (hM : 0 < M) (offset : ι → ℕ)
    (hbound : ∀ i, offset i ≤ H)
    (cover : ∀ n, ∃! i, offset i % M = n % M)
    (hlo : a + H ≤ t) (hhi : t + H ≤ b) :
    ∃! p : ι × ℕ, a ≤ M*p.2 ∧ M*p.2 + H ≤ b ∧ offset p.1 + M*p.2 = t := by
  obtain ⟨i, hi, _⟩ := cover t
  have hsmall : offset i ≤ t := by have := hbound i; omega
  let q := t / M - offset i / M
  have hq : offset i + M*q = t := by
    have ho := Nat.mod_add_div (offset i) M
    have ht := Nat.mod_add_div t M
    dsimp [q]
    rw [Nat.mul_sub]
    omega
  refine ⟨(i,q), ⟨?_, ?_, hq⟩, ?_⟩
  · dsimp
    have := hbound i
    omega
  · dsimp
    omega
  · intro p hp
    apply lattice_injective hM offset
    · intro j k he
      obtain ⟨w, _, hw⟩ := cover (offset k)
      exact (hw j he).trans (hw k rfl).symm
    · exact hp.2.2.trans hq.symm

/-- Points at or below the largest tested target. -/
noncomputable def pointsUpTo (A : Set ℕ) (M : ℕ) : Finset ℕ :=
  (Finset.range (M+1)).filter (· ∈ A)

/-- A fixed ordered pair pays for at most one tested target. -/
theorem mixed_mass_le (A B : Set ℕ) (T : Finset ℕ) {M : ℕ} (ht : ∀ n ∈ T, n ≤ M) :
    ∑ n ∈ T, mixed A B n ≤ (pointsUpTo A M).card * (pointsUpTo B M).card := by
  classical
  have hd : (↑T : Set ℕ).PairwiseDisjoint (repPairs A B) := by
    intro n _ m _ hnm
    change Disjoint (repPairs A B n) (repPairs A B m)
    rw [Finset.disjoint_left]
    rintro ⟨u,v⟩ hn hm
    exact hnm ((mem_repPairs.mp hn).1.symm.trans (mem_repPairs.mp hm).1)
  have hs : T.biUnion (repPairs A B) ⊆ (pointsUpTo A M) ×ˢ (pointsUpTo B M) := by
    rintro ⟨u,v⟩ hp
    obtain ⟨n, hn, huv⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨he,hu,hv⟩ := mem_repPairs.mp huv
    have := ht n hn
    simp only [Finset.mem_product, pointsUpTo, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨by omega,hu⟩,⟨by omega,hv⟩⟩
  simpa only [Finset.card_biUnion hd, Finset.card_product, mixed] using Finset.card_le_card hs

/-- Even unrestricted sharing of new endpoints obeys this total increment bound. -/
theorem repair_mass_le {B P : Set ℕ} (h : Disjoint B P) (T : Finset ℕ) {M : ℕ}
    (ht : ∀ n ∈ T, n ≤ M) :
    ∑ n ∈ T, (sumRep (B ∪ P) n - sumRep B n) ≤
      2 * (pointsUpTo B M).card * (pointsUpTo P M).card + (pointsUpTo P M).card ^ 2 := by
  have he (n : ℕ) : sumRep (B ∪ P) n - sumRep B n = 2 * mixed B P n + mixed P P n := by
    simp only [← self, add_left _ _ h, add_right _ _ h]
    rw [commute P B]
    omega
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Nat.mul_assoc, pow_two]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (mixed_mass_le B P T ht)) (mixed_mass_le P P T ht)

end Erdos66Shared
