import Mathlib
namespace Cut04
open Finset
set_option maxHeartbeats 650000
abbrev Z := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A two- or three-point subset has a uniquely represented directed
    nonzero difference. No enumeration of subsets. -/
theorem unique_difference (S : Finset Z) (h : S.card = 2 ∨ S.card = 3) :
    ∃ d : Z, d ≠ 0 ∧ ∃ x : Z, ∀ i : Z, (i ∈ S ∧ i-d ∈ S) ↔ i = x := by
  rcases h with h|h
  · obtain ⟨a,b,hne,hab⟩ := card_eq_two.mp h
    subst S
    refine ⟨a-b,sub_ne_zero.mpr hne,a,?_⟩
    intro i
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro ⟨hi,hj⟩
      rcases hi with ha|hb
      · exact ha
      subst i
      rcases hj with h1|h1
      · exfalso
        have ht : (2:Z)*(a-b) = 0 := by linear_combination -h1
        exact (mul_ne_zero (by decide : (2:Z) ≠ 0) (sub_ne_zero.mpr hne)) ht
      · linear_combination h1
    · rintro rfl
      exact ⟨Or.inl rfl,Or.inr (by abel)⟩
  · have hc : Sᶜ.card = 2 := by rw [card_compl,ZMod.card,h]
    obtain ⟨a,b,_,hab⟩ := card_eq_two.mp hc
    have hl : ({0,a-b,b-a} : Finset Z).card < (univ : Finset Z).card := by
      rw [card_univ,ZMod.card]
      have h1 := card_insert_le (0:Z) {a-b,b-a}
      have h2 := card_insert_le (a-b) {b-a}
      rw [card_singleton] at h2
      omega
    obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card hl
    simp only [mem_insert,mem_singleton,not_or] at hd
    let T := Sᶜ.map (Equiv.addRight d).toEmbedding
    have ht (i : Z) : i ∈ T ↔ i-d ∈ Sᶜ := by
      rw [show T = _ from rfl, mem_map_equiv]
      simp [sub_eq_add_neg]
    have hdis : Disjoint Sᶜ T := by
      rw [disjoint_left]
      intro i hi hi'
      rw [ht] at hi'
      rw [hab] at hi hi'
      simp only [mem_insert,mem_singleton] at hi hi'
      rcases hi with rfl|rfl <;> rcases hi' with h1|h1
      · exact hd.1 (by linear_combination -h1)
      · exact hd.2.1 (by linear_combination -h1)
      · exact hd.2.2 (by linear_combination -h1)
      · exact hd.1 (by linear_combination -h1)
    have h1 : (Sᶜ ∪ T)ᶜ.card = 1 := by
      rw [card_compl, ZMod.card, card_union_of_disjoint hdis, hc,
        show T.card = 2 by unfold T; rw [card_map,hc]]
    obtain ⟨x,hx⟩ := card_eq_one.mp h1
    refine ⟨d,hd.1,x,?_⟩
    intro i
    have hi := Finset.ext_iff.mp hx i
    simpa only [mem_compl,mem_union,not_or,not_not,ht,mem_singleton] using hi

theorem no_sparse (f : Z → ℂ) (S : Finset Z)
    (hs : ∀ i, i ∈ S ↔ f i ≠ 0)
    (hc : ∀ d : Z, d ≠ 0 → ∑ i : Z, f i * star (f (i-d)) = 0) :
    ¬ (S.card = 2 ∨ S.card = 3) := by
  intro h
  obtain ⟨d,hd,x,hx⟩ := unique_difference S h
  have hh := hc d hd
  rw [sum_eq_single x] at hh
  · obtain ⟨ha,hb⟩ := (hx x).mpr rfl
    exact (mul_ne_zero ((hs x).mp ha) (by simpa using (hs (x-d)).mp hb)) hh
  · intro i _ hi
    have g := mt (hx i).mp hi
    simp only [hs, ne_eq,not_and,not_not] at g
    by_cases hh' : f i = 0
    · simp [hh']
    · simp [g hh']
  · simp

/-- E is the scaled squared mass on n non-stabilizer rows.
    The Cauchy upper bounds come from the two groups of rows. -/
theorem energy (x y E : ℝ) (h : (x+y)^2 = 26)
    (hc : (5 ≤ E ∧ x^2 ≤ 2*E ∧ y^2 ≤ 3*(6-E)) ∨
          (4 ≤ E ∧ x^2 ≤ E ∧ y^2 ≤ 4*(6-E))) : False := by
  rcases hc with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · nlinarith [sq_nonneg (x-2*y)]
  · nlinarith [sq_nonneg (x-y)]

/-- n residual non-stabilizers. m unchosen lines. l singleton lines.
    Separate physical inputs are stated in the proof note. -/
theorem count_rows (n m l : ℕ) (hp : 1 ≤ n) (hn : n ≤ 3)
    (hm : n+1 ≤ m) (hm' : m ≤ 5)
    (hl : 2*(6-m) ≤ (5-n)+l)
    (h3 : n = 3 → 3*m ≤ 2*m)
    (h2 : n = 2 → 1 ≤ l → 2*(2*(m+l)-4) ≤ 2*m)
    (h1 : n = 1 → l ≤ 2 ∧ 6-m ≤ l + (4-l)/3 ∧ l ≤ 6-m)
    (he : (n = 1 → m < 4) ∧ (n = 2 → m < 5)) : False := by
  omega

#print axioms unique_difference
#print axioms no_sparse
#print axioms energy
#print axioms count_rows
end Cut04
