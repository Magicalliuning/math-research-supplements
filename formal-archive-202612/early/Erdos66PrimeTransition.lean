import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution

/-! Exact counts for changing periodic masks in the ordered representation problem. -/

namespace Erdos66PrimeTransition
open Finset

variable {G H : Type*} [AddCommGroup G] [Fintype G]

def row {R : Type*} [Semiring R] (a b : G → R) (t : G) : R :=
  ∑ x, a x * b (t-x)

/-- A nontrivial character detects which of two factors of a constant mixed
row has zero Fourier coefficient. -/
theorem exact_mixed_zero (a b χ : G → ℂ) (K : ℂ)
    (flat : ∀ t, row a b t = K) (hχ : ∀ x y, χ (x+y) = χ x * χ y)
    (zero : ∑ t, χ t = 0) :
    (∑ x, a x * χ x) = 0 ∨ (∑ y, b y * χ y) = 0 := by
  apply mul_eq_zero.mp
  calc
    _ = ∑ x, ∑ y, a x * b y * χ (x+y) := by
      simp only [sum_mul, mul_sum, hχ]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring
    _ = ∑ x, ∑ t, a x * b (t-x) * χ t := by
      apply sum_congr rfl
      intro x _
      simpa only [Equiv.coe_addLeft, add_sub_cancel_left] using
        Equiv.sum_comp (Equiv.addLeft x) (fun t ↦ a x * b (t-x) * χ t)
    _ = ∑ t, row a b t * χ t := by rw [sum_comm]; simp [row, sum_mul]
    _ = 0 := by simp only [flat, ← mul_sum, zero, mul_zero]

/-- A nonnegative integer mask with vanishing rectangle differences and a
nonzero entry contains a complete row or a complete column. -/
theorem rectangle_line {I J : Type*} (a : I → J → ℕ)
    (rect : ∀ i j k l, a i j + a k l = a i l + a k j)
    (pos : ∃ i j, 0 < a i j) :
    (∃ i, ∀ j, 1 ≤ a i j) ∨ (∃ j, ∀ i, 1 ≤ a i j) := by
  classical
  obtain ⟨i,j,h⟩ := pos
  by_cases all : ∀ l, 1 ≤ a i l
  · exact Or.inl ⟨i,all⟩
  push Not at all
  obtain ⟨l,hl⟩ := all
  exact Or.inr ⟨j, fun k ↦ by have := rect i j k l; omega⟩

/-- Every point of a represented coset contributes at its doubled center. -/
theorem coset_peak (a : G → ℕ) (s : AddSubgroup G) [DecidablePred (· ∈ s)] (c : G)
    (line : ∀ x ∈ s, 1 ≤ a (c+x)) :
    Fintype.card s ≤ row a a (c+c) := by
  classical
  let D := (univ : Finset G).filter fun x ↦ x ∈ s
  have hd : D.card = Fintype.card s := by
    exact (Fintype.card_subtype _).symm
  rw [← hd]
  calc
    D.card = ∑ x ∈ D, 1 := by simp
    _ ≤ ∑ x ∈ D, a (c+x) * a ((c+c)-(c+x)) := by
      apply sum_le_sum
      intro x hx
      have hs : x ∈ s := by simpa [D] using hx
      have hs' := line (-x) (s.neg_mem hs)
      rw [show (c+c)-(c+x) = c + -x by abel]
      exact Nat.mul_pos (line x hs) hs'
    _ ≤ ∑ x : G, a (c+x) * a ((c+c)-(c+x)) := sum_le_sum_of_subset (subset_univ _)
    _ = _ := Equiv.sum_comp (Equiv.addLeft c) (fun t ↦ a t * a ((c+c)-t))

variable [AddCommGroup H] [Fintype H] [DecidableEq H]

def project (π : G →+ H) (a : G → ℕ) (z : H) := ∑ x, if π x = z then a x else 0

/-- Counting a pair after projection agrees with summing its original rows in
the fiber, also for nonconstant fiber counts and unequal masks. -/
theorem project_row (π : G →+ H) (a b : G → ℕ) (z : H) :
    project π (row a b) z = row (project π a) (project π b) z := by
  classical
  calc
    _ = ∑ t, ∑ x, if π t = z then a x * b (t-x) else 0 := by
      unfold project row
      apply sum_congr rfl
      intro t _
      by_cases e : π t = z <;> simp [e]
    _ = ∑ x, ∑ y, if π (x+y) = z then a x * b y else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      symm
      simpa only [Equiv.coe_addLeft, add_sub_cancel_left] using
        Equiv.sum_comp (Equiv.addLeft x) (fun t ↦ if π t = z then a x * b (t-x) else 0)
    _ = ∑ x, a x * project π b (z-π x) := by
      apply sum_congr rfl
      intro x _
      simp only [project, mul_sum]
      apply sum_congr rfl
      intro y _
      rw [map_add]
      by_cases he : π y = z-π x
      · have he' : π x + π y = z := by rw [he]; abel
        simp [he]
      · have he' : π x + π y ≠ z := by
          intro h
          apply he
          rw [← h]; abel
        simp [he, he']
    _ = _ := by
      unfold row
      simp only [project, sum_mul]
      rw [sum_comm (f := fun u x ↦ (if π x = u then a x else 0) *
        ∑ y, if π y = z-u then b y else 0)]
      apply sum_congr rfl
      intro x _
      simp only [ite_mul, zero_mul]
      rw [sum_eq_single (π x)]
      · simp
      · intro u _ hu
        simp [Ne.symm hu]
      · simp

/-- A peak in the quotient costs at most the number of lifts times the peak
of the original rows. -/
theorem project_peak (π : G →+ H) (a : G → ℕ) (z : H) {M : ℕ}
    (peak : ∀ t, row a a t ≤ M) :
    row (project π a) (project π a) z ≤
      ((univ : Finset G).filter (fun x ↦ π x = z)).card * M := by
  rw [← project_row]
  unfold project
  rw [← sum_filter]
  exact (sum_le_sum (fun t _ ↦ peak t)).trans_eq (by simp)

private theorem row_mass (a b : G → ℕ) :
    ∑ t, row a b t = (∑ x, a x) * ∑ y, b y := by
  unfold row
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  congr 1
  simpa only [Equiv.coe_addRight, sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-x)) b

/-- With exact mixed rows a prime divisor of the group order divides one mask
mass. The squared mass then forces a self peak for that same mask. -/
theorem prime_mass_peak (a b : G → ℕ) (r M k : ℕ) (hr : r.Prime)
    (rd : r ∣ Fintype.card G) (ha : 0 < ∑ x, a x) (hb : 0 < ∑ x, b x)
    (flat : ∀ t, row a b t = k) (aa : ∀ t, row a a t ≤ M) (bb : ∀ t, row b b t ≤ M) :
    r^2 ≤ Fintype.card G * M := by
  have total : (∑ x, a x) * (∑ x, b x) = Fintype.card G * k := by
    rw [← row_mass]
    simp [flat]
  have d : r ∣ (∑ x, a x) * (∑ x, b x) := total ▸ dvd_mul_of_dvd_left rd k
  have estimate (u : G → ℕ) (mass : r ≤ ∑ x, u x) (peak : ∀ t, row u u t ≤ M) :
      r^2 ≤ Fintype.card G * M := by
    calc
      r^2 ≤ (∑ x, u x) * (∑ x, u x) := by simpa [sq] using Nat.mul_le_mul mass mass
      _ = ∑ t, row u u t := (row_mass u u).symm
      _ ≤ ∑ _ : G, M := sum_le_sum (fun t _ ↦ peak t)
      _ = _ := by simp
  rcases hr.dvd_mul.mp d with h | h
  · exact estimate a (Nat.le_of_dvd ha h) aa
  · exact estimate b (Nat.le_of_dvd hb h) bb

def pairs (A B : Finset ℕ) (n : ℕ) :=
  (A ×ˢ B).filter fun z ↦ z.1 + z.2 = n

private theorem mem_pairs {A B : Finset ℕ} {n x y : ℕ} :
    (x,y) ∈ pairs A B n ↔ x∈A ∧ y∈B ∧ x+y=n := by
  simp [pairs, and_assoc]

theorem self_pairs (A : Finset ℕ) (n : ℕ) :
    (pairs A A n).card = AdditiveCombinatorics.sumRep (A : Set ℕ) n := by
  classical
  rw [AdditiveCombinatorics.sumRep_def]
  congr 1
  ext ⟨x,y⟩
  simp [mem_pairs, HasAntidiagonal.mem_antidiagonal, and_comm, and_left_comm]

/-- All ordered natural-number rows of a finite calendar are stable under
adjoining a packet whose mixed rows and self rows are small. -/
theorem adjoin_packet (A Y : Finset ℕ) (n : ℕ) :
    AdditiveCombinatorics.sumRep (↑(A∪Y) : Set ℕ) n ≤
      AdditiveCombinatorics.sumRep (A : Set ℕ) n +
      2 * (pairs A Y n).card + (pairs Y Y n).card := by
  rw [← self_pairs, ← self_pairs]
  have e : pairs (A∪Y) (A∪Y) n =
      ((pairs A A n ∪ pairs A Y n) ∪ pairs Y A n) ∪ pairs Y Y n := by
    ext ⟨x,y⟩
    simp only [mem_pairs, mem_union]
    tauto
  have f : (pairs Y A n).card = (pairs A Y n).card := by
    apply card_bij' (fun z _ ↦ z.swap) (fun z _ ↦ z.swap)
    · intros; rfl
    · intros; rfl
    · rintro ⟨x,y⟩ hx
      change (y,x) ∈ pairs A Y n
      simpa [mem_pairs, and_left_comm, add_comm] using hx
    · rintro ⟨x,y⟩ hx
      change (y,x) ∈ pairs Y A n
      simpa [mem_pairs, and_left_comm, add_comm] using hx
  rw [e]
  have h₁ := card_union_le (pairs A A n) (pairs A Y n)
  have h₂ := card_union_le (pairs A A n ∪ pairs A Y n) (pairs Y A n)
  have h₃ := card_union_le ((pairs A A n ∪ pairs A Y n) ∪ pairs Y A n) (pairs Y Y n)
  omega

/-- Each planted address gives a pair at exactly one of two ordinary targets
after rotating the next block by any phase. -/
theorem rotated_hits (D T : Finset ℕ) {H b : ℕ} (hb : b < H)
    (hT : ∀ d ∈ T, d ∈ D ∧ d < H) :
    let A := T.image (fun d ↦ H-1-d)
    let E := D.image (fun d ↦ H + (d+b)%H)
    T.card ≤ (pairs A E (2*H-1+b)).card + (pairs A E (H-1+b)).card := by
  classical
  let A := T.image (fun d ↦ H-1-d)
  let E := D.image (fun d ↦ H+(d+b)%H)
  let L := pairs A E (2*H-1+b)
  let R := pairs A E (H-1+b)
  change T.card ≤ L.card + R.card
  let code (d : ℕ) := (H-1-d, H+(d+b)%H)
  refine le_trans ?_ (card_union_le L R)
  apply card_le_card_of_injOn code
  · intro d hd
    obtain ⟨hD, hlt⟩ := hT _ hd
    have ha := mem_image_of_mem (fun i ↦ H-1-i) hd
    have he := mem_image_of_mem (fun i ↦ H+(i+b)%H) hD
    change code d ∈ L ∪ R
    simp only [code, L, R, mem_union, mem_pairs]
    by_cases h : d+b < H
    · exact Or.inl ⟨ha,he,by rw [Nat.mod_eq_of_lt h]; omega⟩
    · exact Or.inr ⟨ha,he,by rw [Nat.mod_eq_sub_mod (by omega : H ≤ d+b),
          Nat.mod_eq_of_lt (by omega : d+b-H < H)]; omega⟩
  · intro x hx y hy eq
    have e : H-1-x = H-1-y := congrArg Prod.fst eq
    have hx' := (hT _ hx).2
    have hy' := (hT _ hy).2
    omega

/-- Deleting a point from the next block removes at most one of its old
partners at any fixed integer sum. Additions in the new block are unrestricted. -/
theorem deletion_cost (A D E : Finset ℕ) (n : ℕ) :
    (pairs A D n).card ≤ (pairs A E n).card + (D \ E).card := by
  have sub : pairs A D n ⊆ pairs A E n ∪ pairs A (D \ E) n := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hs⟩ := mem_pairs.mp h
    by_cases mem : y ∈ E
    · exact mem_union_left _ (mem_pairs.mpr ⟨hx,mem,hs⟩)
    · exact mem_union_right _ (mem_pairs.mpr ⟨hx,mem_sdiff.mpr ⟨hy,mem⟩,hs⟩)
  have lost : (pairs A (D \ E) n).card ≤ (D \ E).card := by
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨x,y⟩ h
      exact (mem_pairs.mp h).2.1
    · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' eq
      obtain ⟨_,_,hs⟩ := mem_pairs.mp h
      obtain ⟨_,_,hs'⟩ := mem_pairs.mp h'
      change y=y' at eq
      exact Prod.ext (by omega) eq
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left lost _))

/-- A total incidence bound for every choice of one intercept per slope
controls all intercepts in a single direction. -/
theorem choose_slope {I J : Type*} [Fintype I] [Nonempty I] (v : I → J → ℕ)
    (M : ℕ) (bound : ∀ b : I → J, ∑ i, v i (b i) ≤ Fintype.card I * M) :
    ∃ i, ∀ b, v i b ≤ M := by
  classical
  by_contra! fail
  choose b hb using fail
  have lt : (∑ _ : I, M) < ∑ i, v i (b i) :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ hb i)
  exact lt.not_ge (by simpa using bound b)

end Erdos66PrimeTransition

#print axioms Erdos66PrimeTransition.exact_mixed_zero
#print axioms Erdos66PrimeTransition.rectangle_line
#print axioms Erdos66PrimeTransition.coset_peak
#print axioms Erdos66PrimeTransition.project_row
#print axioms Erdos66PrimeTransition.project_peak
#print axioms Erdos66PrimeTransition.prime_mass_peak
#print axioms Erdos66PrimeTransition.self_pairs
#print axioms Erdos66PrimeTransition.adjoin_packet
#print axioms Erdos66PrimeTransition.rotated_hits
#print axioms Erdos66PrimeTransition.deletion_cost
#print axioms Erdos66PrimeTransition.choose_slope
