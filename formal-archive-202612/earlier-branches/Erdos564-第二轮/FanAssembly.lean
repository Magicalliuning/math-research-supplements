import Mathlib.Tactic
import Mathlib.Combinatorics.Pigeonhole

/-! Assembly after a sequence of forks. The colour of a mixed triple
is tested with the *later* fork's bit, the promise on the comparison
uses the *earlier* bit. We keep a single common two-bit type. -/

namespace FanAssembly
open Finset
variable {V : Type*}

theorem rounds (s : ℕ → ℕ) (d : ℕ) (terminal : s d = 0)
    (step : ∀ i < d, s i / 2 ≤ s (i+1)) : s 0 < 2^d := by
  induction d generalizing s with
  | zero => simpa using terminal
  | succ d ih =>
    have small := ih (fun i => s (i+1)) terminal (fun i hi => step (i+1) (by omega))
    have first : s 0 / 2 ≤ s 1 := step 0 (by omega)
    rw [pow_succ]
    change s 1 < 2^d at small
    omega

def Mono (h : V → V → V → Bool) (A : Finset V) (c : Bool) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z → h x y z = c

theorem sorted (h : V → V → V → Bool) (s : V → ℕ) (A : Finset V) (c : Bool)
    (swap : ∀ x y z, h x y z = h y x z)
    (rot : ∀ x y z, h x y z = h y z x)
    (ok : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z →
       s x ≤ s y → s y ≤ s z → h x y z = c) : Mono h A c := by
  intro x hx y hy z hz xy xz yz
  rcases le_total (s x) (s y) with a | a
  · rcases le_total (s y) (s z) with b | b
    · exact ok x hx y hy z hz xy xz yz a b
    rcases le_total (s x) (s z) with d | d
    · rw [swap,rot]
      exact ok x hx z hz y hy xz xy (Ne.symm yz) d b
    · rw [rot,rot]
      exact ok z hz x hx y hy (Ne.symm xz) (Ne.symm yz) xy d a
  · rcases le_total (s x) (s z) with b | b
    · rw [swap]
      exact ok y hy x hx z hz (Ne.symm xy) yz xz a b
    rcases le_total (s y) (s z) with d | d
    · rw [rot]
      exact ok y hy z hz x hx yz (Ne.symm xy) (Ne.symm xz) d b
    · rw [rot,swap]
      exact ok z hz y hy x hx (Ne.symm yz) (Ne.symm xz) (Ne.symm xy) d a

theorem assemble [DecidableEq V] (h : V → V → V → Bool)
    (swap : ∀ x y z, h x y z = h y x z)
    (rot : ∀ x y z, h x y z = h y z x)
    (I : Finset ℕ) (pos : 0 < I.card) (key : ℕ → Bool × Bool)
    (s : V → ℕ) (side : ℕ → Finset V) (hub : V) (m : ℕ)
    (size : ∀ i ∈ I, (side i).card = m-1)
    (stamp : ∀ i ∈ I, ∀ x ∈ side i, s x = i)
    (last : ∀ i ∈ I, i < s hub)
    (cmp : ℕ → Bool → V → Bool)
    (keep : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ x ∈ side i, cmp j (key i).2 x = (key i).1)
    (inside : ∀ x ∈ insert hub (I.biUnion side), ∀ y ∈ insert hub (I.biUnion side),
      ∀ z ∈ insert hub (I.biUnion side), x ≠ y → x ≠ z → y ≠ z →
      s x = s y → s y ≤ s z → h x y z = (key (s x)).1)
    (mixed : ∀ x ∈ insert hub (I.biUnion side), ∀ y ∈ insert hub (I.biUnion side),
      ∀ z ∈ insert hub (I.biUnion side), x ≠ y → x ≠ z → y ≠ z →
      s x < s y → s y ≤ s z → h x y z = cmp (s y) (key (s y)).2 x) :
    ∃ A : Finset V, ∃ c, Mono h A c ∧ 1 + (m-1) * ((I.card+3)/4) ≤ A.card := by
  classical
  obtain ⟨k,_,lots⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := I) (t := univ) (f := key) (n := (I.card-1)/4) (fun _ _ => mem_univ _)
    (by simp [Fintype.card_prod]; omega)
  let G := I.filter (fun i => key i = k)
  let A := insert hub (G.biUnion side)
  have all (x) (hx : x ∈ A) :
      x = hub ∨ (s x ∈ I ∧ key (s x) = k ∧ x ∈ side (s x) ∧ s x < s hub) := by
    rcases mem_insert.mp hx with e | h'
    · exact Or.inl e
    · obtain ⟨i,ig,xi⟩ := mem_biUnion.mp h'
      obtain ⟨hi,ki⟩ := mem_filter.mp ig
      rw [stamp i hi x xi]
      exact Or.inr ⟨hi,ki,xi,last i hi⟩
  have sub : A ⊆ insert hub (I.biUnion side) := by
    intro x hx
    rcases all x hx with e | ⟨i,_,xs,_⟩
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨_,i,xs⟩))
  refine ⟨A,k.1,sorted h s A k.1 swap rot ?_,?_⟩
  · intro x hx y hy z hz xy xz yz le1 le2
    have ny : y ≠ hub := by
      intro e
      rcases all z hz with t | ⟨_,_,_,lt⟩
      · exact yz (e.trans t.symm)
      · rw [e] at le2
        omega
    obtain ⟨iy,ky,_,ly⟩ := (all y hy).resolve_left ny
    have nx : x ≠ hub := by intro e; rw [e] at le1; omega
    obtain ⟨ix,kx,sx,_⟩ := (all x hx).resolve_left nx
    rcases lt_or_eq_of_le le1 with lt | eq
    · rw [mixed x (sub hx) y (sub hy) z (sub hz) xy xz yz lt le2,ky,← kx,
        keep _ ix _ iy lt x sx]
    · rw [inside x (sub hx) y (sub hy) z (sub hz) xy xz yz eq le2,kx]
  · have dis : (G : Set ℕ).PairwiseDisjoint side := by
      intro i hi j hj ne
      apply disjoint_left.mpr
      intro x xi xj
      exact ne ((stamp i (mem_filter.mp hi).1 x xi).symm.trans
        (stamp j (mem_filter.mp hj).1 x xj))
    have nh : hub ∉ G.biUnion side := by
      intro h'
      obtain ⟨i,ig,hi⟩ := mem_biUnion.mp h'
      have iI := (mem_filter.mp ig).1
      exact (last i iI).ne (stamp i iI hub hi).symm
    have num : (I.card+3)/4 ≤ G.card := by unfold G; omega
    unfold A
    rw [card_insert_of_notMem nh,card_biUnion dis,
      sum_const_nat (m := m-1) (fun i hi => size i (mem_filter.mp hi).1),
      Nat.add_comm 1, Nat.mul_comm G.card]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ num) 1

#print axioms rounds
#print axioms sorted
#print axioms assemble
end FanAssembly
