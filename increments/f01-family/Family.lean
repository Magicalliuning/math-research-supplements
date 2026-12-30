import Axis
import OMAReductions.R_oeis_a284026_R1
import OMAReductions.R_oeis_a284025_R2
import OMAReductions.R_oeis_a284027_R1
import Firing1
import Firing2

/-! Joint transport between the four OEIS statements and the single sampled
bit. Imports are identified and credited in README.md. No proof uses an OMA
statement theorem as a premise except explicitly as a proposition. -/

namespace F01
open Finset
open OMA.S_oeis_a284024 (cell)
open OMA.R_oeis_a284024_R1.Rule782
open OMA.R_oeis_a284025_R2 (signal deficit)
open OMA.R_oeis_a284024_R2 (H3)

theorem left10 : (type_of% @OMA.S_oeis_a284024.main) ↔ Clock :=
  OMA.R_oeis_a284024_R1.iff_clock.trans clock_iff.symm

theorem left2 : (type_of% @OMA.S_oeis_a284026.main) ↔ Clock := by
  refine OMA.R_oeis_a284026_R1.iff_clock.trans
    (OMA.R_oeis_a284026_R1.Rule782.clock_iff.symm.trans ?_)
  change (∀ n, 22 ≤ n → OMA.S_oeis_a284026.cell 782 n 1 0 = phase n) ↔ Clock
  simp only [same6, Clock]

theorem sampled : Clock ↔ H3 := by
  constructor
  · intro h k
    rw [h _ (by omega)]
    simp [phase, show (2045+8*k)%4 = 1 by omega]
  exact fun h => left10.mp (OMA.R_oeis_a284024_R2.main OMA.f01_H1 OMA.f01_H2 h)

lemma nonconsecutive (i : ℕ) (h : cell 782 (23+2*i) 1 0 = true) :
    cell 782 (23+2*(i+1)) 1 0 = false := by
  have s := signal i
  simp only [same5, h, Bool.toNat_true] at s
  have bound (a b : Bool) : a.toNat = 1 + b.toNat → b = false := by
    cases a <;> cases b <;> decide
  exact bound _ _ s

lemma seedOdd (t : ℕ) (ht : 23 ≤ t) (hi : t ≤ 2045) (ho : t%2=1) :
    cell 782 t 1 0 = phase t := by
  by_cases on : t%4=1
  · rw [Axis76.Rule782.Grid.axial_prefix t (by omega) hi on]
    simp [phase,on]
  rw [show phase t = false by simp [phase]; omega]
  by_cases base : t = 23
  · rw [base]; exact site23
  let i := (t-25)/2
  have a := nonconsecutive i (Axis76.Rule782.Grid.axial_prefix _ (by omega)
    (by unfold i; omega) (by unfold i; omega))
  rwa [show 23+2*(i+1)=t by unfold i; omega] at a

theorem seeded (n : ℕ) (hn : 22 ≤ n) (hi : n ≤ 2046) :
    cell 782 n 1 0 = phase n := by
  by_cases odd : n%2=1
  · exact seedOdd n (by omega) (by omega) odd
  by_cases base : n = 22
  · subst n
    exact site22
  have hh := Rule782Core.paired (n-1) 1 0 (by omega)
  rw [show n-1+1=n by omega, seedOdd (n-1) (by omega) (by omega) (by omega)] at hh
  exact hh.trans (by apply Bool.eq_iff_iff.mpr; simp [phase]; omega)

theorem law_iff (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) :
    weightedLaw u v (value u v) ↔ Clock := by
  have h := annihilate u v (border u v)
  constructor
  · intro ha n hn
    apply (visible u v hu hv n hn).mp
    exact unique ha h (fun i lo hi => (visible u v hu hv i lo).mpr
      (seeded i lo (by omega))) n hn
  intro clock n hn
  have a (i : ℕ) (lo : 22 ≤ i) := (visible u v hu hv i lo).mpr (clock i lo)
  rw [a n (by omega), a (n-1) (by omega), a (n-2) (by omega), a (n-3) (by omega),
    a (n-8) (by omega), a (n-9) (by omega), a (n-10) (by omega), a (n-11) (by omega)]
  exact h n hn

lemma supportOdd (h : Clock) (i : ℕ) : OMA.S_oeis_a284025.cell 782 (23+2*i) 2 1 = true := by
  have s := signal i
  rw [same5 _ _ 1 0, same5 _ _ 1 0, h _ (by omega), h _ (by omega)] at s
  have bit : (phase (23+2*i)).toNat + (phase (23+2*(i+1))).toNat = 1 := by
    by_cases p : i%2 = 0
    · simp [phase, show (23+2*i)%4=3 by omega, show (23+2*(i+1))%4=1 by omega]
    simp [phase, show (23+2*i)%4=1 by omega, show (23+2*(i+1))%4=3 by omega]
  simpa using s.trans bit

theorem fromClock25 (h : Clock) : type_of% @OMA.S_oeis_a284025.main := by
  apply OMA.R_oeis_a284025_R2.main
  · intro k N
    refine ⟨2*N, by omega, ?_⟩
    have count := deficit (2*N)
    have off : OMA.S_oeis_a284025.cell 782 (23+2*(2*N)) 1 0 = false := by
      rw [same5, h _ (by omega)]
      simp [phase, show (23+2*(2*N))%4=3 by omega]
    simp [supportOdd h, off] at count
    rw [mul_assoc, count, mul_left_comm]
    exact Nat.le_add_right _ _
  · rintro b ⟨i, hi⟩
    rw [← hi, supportOdd h]
    exact ⟨1, 0, fun n _ => by simp [supportOdd h]⟩

theorem fromClock27 (h : Clock) : type_of% @OMA.S_oeis_a284027.main := by
  apply OMA.R_oeis_a284027_R1.main
  · intro n hn
    simp only [same7]
    exact safeAxis n hn
  intro n hn
  rw [same7]
  exact h n hn

theorem right10 : (type_of% @OMA.S_oeis_a284025.main) ↔ Clock := by
  refine ⟨fun h => (law_iff 10 1 (by decide) (by decide)).mp ?_, fromClock25⟩
  have r := h.1
  rw [read25] at r
  norm_num [weightedLaw, Law]
  exact r

theorem right2 : (type_of% @OMA.S_oeis_a284027.main) ↔ Clock := by
  refine ⟨fun h => (law_iff 2 1 (by decide) (by decide)).mp ?_, fromClock27⟩
  have r := h.1
  rw [read27] at r
  norm_num [weightedLaw, Law]
  exact r

theorem family :
    ((type_of% @OMA.S_oeis_a284024.main) ↔ Shape) ∧
    ((type_of% @OMA.S_oeis_a284025.main) ↔ Shape) ∧
    ((type_of% @OMA.S_oeis_a284026.main) ↔ Shape) ∧
    ((type_of% @OMA.S_oeis_a284027.main) ↔ Shape) ∧ (Shape ↔ H3) :=
  ⟨left10.trans shape_iff.symm, right10.trans shape_iff.symm,
   left2.trans shape_iff.symm, right2.trans shape_iff.symm, shape_iff.trans sampled⟩

end F01
#print axioms F01.seeded
#print axioms F01.law_iff
#print axioms F01.family
