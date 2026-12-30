import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Adding two fresh summands to a set of natural numbers. These finite identities
track ordered representations, including diagonal pairs, in Erdős problem 66.
-/

open Finset AdditiveCombinatorics Filter
open scoped Topology

namespace Erdos66Repair

open scoped Classical in
private noncomputable def pairs (A : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.antidiagonal n).filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ A

private theorem mem_pairs {A : Set ℕ} {u v n : ℕ} :
    (u, v) ∈ pairs A n ↔ u + v = n ∧ u ∈ A ∧ v ∈ A := by
  classical
  simp [pairs, Finset.mem_antidiagonal]

private theorem card_pairs (A : Set ℕ) (n : ℕ) : (pairs A n).card = sumRep A n := by
  classical
  exact (sumRep_def A n).symm

/-- An unintended representation uses a new point twice, or it meets the old set. -/
def collision (A : Set ℕ) (x y n : ℕ) : Prop :=
  x + x = n ∨ y + y = n ∨ ∃ b ∈ A, x + b = n ∨ y + b = n

private theorem pairs_subset {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) : pairs A n ⊆ pairs B n := by
  rintro ⟨u,v⟩ hp
  obtain ⟨hs,hu,hv⟩ := mem_pairs.mp hp
  exact mem_pairs.mpr ⟨hs, h hu, h hv⟩

/-- At the prescribed sum the increment is exactly two. -/
theorem at_prescribed_sum {A : Set ℕ} {x y : ℕ} (hx : x ∉ A) (hy : y ∉ A) (hne : x ≠ y) :
    sumRep (insert x (insert y A)) (x+y) = sumRep A (x+y) + 2 := by
  classical
  let P : Finset (ℕ × ℕ) := {(x,y),(y,x)}
  have memP (u v : ℕ) : (u,v) ∈ P ↔ (u=x ∧ v=y) ∨ (u=y ∧ v=x) := by simp [P]
  have dis : Disjoint (pairs A (x+y)) P := by
    rw [Finset.disjoint_left]
    rintro ⟨u,v⟩ hp hP
    obtain ⟨_,ha,_⟩ := mem_pairs.mp hp
    rcases (memP u v).mp hP with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hx ha
    · exact hy ha
  have eq : pairs (insert x (insert y A)) (x+y) = pairs A (x+y) ∪ P := by
    ext ⟨u,v⟩
    simp only [Finset.mem_union, mem_pairs, memP, Set.mem_insert_iff]
    constructor
    · rintro ⟨hs, hu, hv⟩
      rcases hu with h | h | ha
      · right; left; exact ⟨h, by omega⟩
      · right; right; exact ⟨h, by omega⟩
      · rcases hv with h | h | hb
        · right; right; exact ⟨by omega, h⟩
        · right; left; exact ⟨by omega, h⟩
        · exact Or.inl ⟨hs,ha,hb⟩
    · rintro (⟨hs,ha,hb⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨hs, Or.inr (Or.inr ha), Or.inr (Or.inr hb)⟩
      · simp
      · simp [Nat.add_comm]
  have hxy : (x,y) ≠ (y,x) := fun h ↦ hne (congrArg Prod.fst h)
  have hc : P.card = 2 := by simp [P, hxy]
  rw [← card_pairs, eq, Finset.card_union_of_disjoint dis, hc, card_pairs]

/-- At every other sum all the new ordered pairs belong to four explicit candidates. -/
private theorem increment_le_four (A : Set ℕ) (x y n : ℕ) :
    sumRep (insert x (insert y A)) n ≤ sumRep A n + 4 := by
  classical
  let P : Finset (ℕ × ℕ) := {(x,n-x), (n-x,x), (y,n-y), (n-y,y)}
  have hP : P.card ≤ 4 := by
    dsimp [P]
    calc
      _ ≤ _ := Finset.card_insert_le _ _
      _ ≤ _ := by have h1 := Finset.card_insert_le (n-x,x) ({(y,n-y),(n-y,y)} : Finset _)
                  have h2 := Finset.card_insert_le (y,n-y) ({(n-y,y)} : Finset _)
                  simp only [Finset.card_singleton] at h2
                  omega
  have hsub : pairs (insert x (insert y A)) n ⊆ pairs A n ∪ P := by
    rintro ⟨u,v⟩ h
    obtain ⟨hs,hu,hv⟩ := mem_pairs.mp h
    simp only [Set.mem_insert_iff] at hu hv
    rw [Finset.mem_union]
    have cand : (u,v) ∈ P ↔ (u=x ∧ v=n-x) ∨ (u=n-x ∧ v=x) ∨
        (u=y ∧ v=n-y) ∨ (u=n-y ∧ v=y) := by simp [P]
    rcases hu with h | h | ha
    · exact Or.inr (cand.mpr (Or.inl ⟨h, by omega⟩))
    · exact Or.inr (cand.mpr (Or.inr (Or.inr (Or.inl ⟨h, by omega⟩))))
    · rcases hv with h | h | hb
      · exact Or.inr (cand.mpr (Or.inr (Or.inl ⟨by omega, h⟩)))
      · exact Or.inr (cand.mpr (Or.inr (Or.inr (Or.inr ⟨by omega, h⟩))))
      · exact Or.inl (mem_pairs.mpr ⟨hs,ha,hb⟩)
  rw [← card_pairs, ← card_pairs]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hP _))

/-- Separate the intended pair from all changes at an arbitrary target. -/
theorem pair_update {A : Set ℕ} {x y : ℕ} (hx : x ∉ A) (hy : y ∉ A) (hne : x ≠ y) (n : ℕ) :
    ∃ e : ℕ, e ≤ 4 ∧ (0 < e → collision A x y n) ∧
      sumRep (insert x (insert y A)) n = sumRep A n + (if x+y=n then 2 else 0) + e := by
  classical
  by_cases ht : x+y=n
  · subst n
    exact ⟨0, by omega, by omega, by simpa using at_prescribed_sum hx hy hne⟩
  have hs : A ⊆ insert x (insert y A) := by intro a ha; simp [ha]
  have hm := Finset.card_le_card (pairs_subset hs n)
  simp only [card_pairs] at hm
  have hu := increment_le_four A x y n
  let e := sumRep (insert x (insert y A)) n - sumRep A n
  refine ⟨e, by dsimp [e]; omega, ?_, by simp only [if_neg ht, Nat.add_zero]; dsimp [e]; omega⟩
  intro hpos
  by_contra hcoll
  have hp : pairs (insert x (insert y A)) n ⊆ pairs A n := by
    rintro ⟨u,v⟩ h
    obtain ⟨hsum, hu', hv'⟩ := mem_pairs.mp h
    simp only [Set.mem_insert_iff] at hu' hv'
    apply mem_pairs.mpr
    rcases hu' with hu | hu | ha <;> rcases hv' with hv | hv | hb
    · exact False.elim (hcoll (Or.inl (by omega)))
    · exact False.elim (ht (by omega))
    · exact False.elim (hcoll (Or.inr (Or.inr ⟨v,hb,Or.inl (by omega)⟩)))
    · exact False.elim (ht (by omega))
    · exact False.elim (hcoll (Or.inr (Or.inl (by omega))))
    · exact False.elim (hcoll (Or.inr (Or.inr ⟨v,hb,Or.inr (by omega)⟩)))
    · exact False.elim (hcoll (Or.inr (Or.inr ⟨u,ha,Or.inl (by omega)⟩)))
    · exact False.elim (hcoll (Or.inr (Or.inr ⟨u,ha,Or.inr (by omega)⟩)))
    · exact ⟨hsum,ha,hb⟩
  have he := Finset.card_le_card hp
  simp only [card_pairs] at he
  dsimp [e] at hpos
  omega

/-- It suffices to produce a calibrated floor for the ordered count, with
an asymptotically negligible unintended increment. -/
theorem calibrated_repair {A B : Set ℕ} {d e : ℕ → ℕ} {c : ℝ} (hc : c ≠ 0)
    (hupdate : ∀ᶠ n : ℕ in atTop, sumRep A n = sumRep B n + 2 * d n + e n)
    (hbase : Tendsto (fun n : ℕ ↦ ((sumRep B n + 2 * d n : ℕ) : ℝ) / Real.log n) atTop (𝓝 c))
    (herr : Tendsto (fun n : ℕ ↦ (e n : ℝ) / Real.log n) atTop (𝓝 0)) :
    ∃ (S : Set ℕ) (l : ℝ), l ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (sumRep S n : ℝ) / Real.log n) atTop (𝓝 l) := by
  refine ⟨A, c, hc, ?_⟩
  have htotal := hbase.add herr
  rw [add_zero] at htotal
  apply htotal.congr'
  filter_upwards [hupdate] with n hn
  simp only [hn, Nat.cast_add, add_div]

end Erdos66Repair
