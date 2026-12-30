import Mathlib

/-! Counts for three exponent classes supplied by a single earlier Thabit divisor. -/
namespace ThabitClassCount

open Finset

/-- The three possible residues produced by offset `m` and period `d`. -/
abbrev Hit (m d n : ℕ) : Prop :=
  n ≡ m [MOD d] ∨ n ≡ m+1 [MOD d] ∨ 2*n ≡ 2*m+1 [MOD d]

private theorem card_of_one_class (X d : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ a b, P a → P b → a ≡ b [MOD d]) :
    ((range X).filter P).card ≤ X/d+1 := by
  rw [← Finset.card_range (X/d+1)]
  apply Finset.card_le_card_of_injOn (fun n : ℕ => n/d)
  · intro a ha
    obtain ⟨haX, _⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp haX).le))
  · intro a ha b hb he
    obtain ⟨_, haP⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hbP⟩ := Finset.mem_filter.mp hb
    have hh := h a b haP hbP
    change a % d = b % d at hh
    change a/d=b/d at he
    calc a = d*(a/d)+a%d := (Nat.div_add_mod a d).symm
         _ = d*(b/d)+b%d := by rw [he,hh]
         _ = b := Nat.div_add_mod b d

/-- Each complete period contributes `R.card` acceptable residues, and the last
partial period contributes at most that many. -/
theorem card_residue_set (X d : ℕ) (R : Finset ℕ) :
    ((range X).filter fun n => n % d ∈ R).card ≤ (X/d+1)*R.card := by
  rw [← Finset.card_range (X/d+1), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun n : ℕ => (n/d,n%d))
  · intro a ha
    obtain ⟨haX, haR⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Finset.mem_range.mp haX).le)), haR⟩
  · intro a _ b _ he
    change (a/d,a%d)=(b/d,b%d) at he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    calc a = d*(a/d)+a%d := (Nat.div_add_mod a d).symm
         _ = d*(b/d)+b%d := by rw [h₁,h₂]
         _ = b := Nat.div_add_mod b d

/-- Even periods permit no solution to the doubled-exponent congruence.  Odd periods
have one residue class because doubling is invertible modulo the period. -/
private theorem double_class {d m a b : ℕ}
    (ha : 2*a ≡ 2*m+1 [MOD d]) (hb : 2*b ≡ 2*m+1 [MOD d]) : a ≡ b [MOD d] := by
  have hodd : Odd d := by
    rcases Nat.even_or_odd d with he | ho
    · have hh := ha.of_dvd he.two_dvd
      change (2*a)%2 = (2*m+1)%2 at hh
      omega
    · exact ho
  have cop : d.gcd 2 = 1 := hodd.coprime_two_right
  exact (ha.trans hb.symm).cancel_left_of_coprime cop

/-- Uniform upper bound, including the contribution from a partial period. -/
theorem card_three_classes (X d m : ℕ) :
    ((range X).filter fun n => n ≡ m [MOD d] ∨ n ≡ m+1 [MOD d] ∨ 2*n ≡ 2*m+1 [MOD d]).card
      ≤ 3*(X/d+1) := by
  let A := (range X).filter fun n => n ≡ m [MOD d]
  let B := (range X).filter fun n => n ≡ m+1 [MOD d]
  let C := (range X).filter fun n => 2*n ≡ 2*m+1 [MOD d]
  have a : A.card ≤ X/d+1 := card_of_one_class _ _ _ (fun _ _ hx hy => hx.trans hy.symm)
  have b : B.card ≤ X/d+1 := card_of_one_class _ _ _ (fun _ _ hx hy => hx.trans hy.symm)
  have c : C.card ≤ X/d+1 := card_of_one_class _ _ _ (fun _ _ hx hy => double_class hx hy)
  have incl : ((range X).filter fun n => n ≡ m [MOD d] ∨ n ≡ m+1 [MOD d] ∨ 2*n ≡ 2*m+1 [MOD d])
      ⊆ (A ∪ B) ∪ C := by
    intro i hi
    simpa [A,B,C, and_or_left, or_assoc] using hi
  calc _ ≤ ((A ∪ B) ∪ C).card := Finset.card_le_card incl
       _ ≤ (A ∪ B).card + C.card := Finset.card_union_le _ _
       _ ≤ (A.card + B.card) + C.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
       _ ≤ _ := by omega

def headHit (n : ℕ) : Prop :=
  Hit 1 4 n ∨ Hit 2 10 n ∨ Hit 3 11 n ∨ Hit 4 23 n

instance (n : ℕ) : Decidable (headHit n) := by unfold headHit; infer_instance

private theorem hit_reduces {m d n L : ℕ} (hd : d ∣ L) : Hit m d n ↔ Hit m d (n%L) := by
  have e : n%L ≡ n [MOD d] := (Nat.mod_modEq n L).of_dvd hd
  have f := e.mul_left 2
  exact or_congr ⟨fun h => e.trans h, fun h => e.symm.trans h⟩
    (or_congr ⟨fun h => e.trans h, fun h => e.symm.trans h⟩
      ⟨fun h => f.trans h, fun h => f.symm.trans h⟩)

set_option maxRecDepth 16384 in
/-- The union of the four initial sieves occupies 3780 places per block of 5060. -/
theorem card_initial_classes (X : ℕ) :
    ((range X).filter headHit).card ≤ (X/5060+1)*3780 := by
  let R := (range 5060).filter headHit
  have size : R.card = 3780 := by decide +kernel
  have per (n : ℕ) : headHit n ↔ n % 5060 ∈ R := by
    unfold headHit R
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mod_lt _ (by decide : 0<5060), true_and]
    exact or_congr (hit_reduces (by decide)) (or_congr (hit_reduces (by decide))
      (or_congr (hit_reduces (by decide)) (hit_reduces (by decide))))
  have eq : ((range X).filter headHit) = ((range X).filter fun n => n%5060 ∈ R) := by
    ext n; simp only [Finset.mem_filter, per n]
  rw [eq, ←size]; exact card_residue_set _ _ _

#print axioms card_initial_classes
#print axioms card_residue_set
#print axioms card_three_classes

end ThabitClassCount
