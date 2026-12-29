import PetalPatterns
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# An eight-set fractional cover dual certificate

We use the expectation-threshold conventions of openai/math, group 175.
The cost includes the empty set. The proof is independent of the global
threshold comparison and uses no numerical optimization oracle.
-/
namespace VCShadow.Probe
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}

def upward (F : Finset (Finset α)) :=
  univ.filter fun B => ∃ A ∈ F, A ⊆ B

def FC (F : Finset (Finset α)) (g : Finset α → ℝ) : Prop :=
  (∀ S, 0 ≤ g S ∧ g S ≤ 1) ∧ ∀ B ∈ F, 1 ≤ ∑ S ∈ B.powerset, g S

def fracSet (F : Finset (Finset α)) : Set ℝ :=
  {p | 0 ≤ p ∧ p ≤ 1 ∧ ∃ g, FC F g ∧ ∑ S : Finset α, g S * p ^ S.card ≤ 1/2}

def intSet (F : Finset (Finset α)) : Set ℝ :=
  {p | 0 ≤ p ∧ p ≤ 1 ∧ ∃ G : Finset (Finset α), (∀ B ∈ F, ∃ S ∈ G, S ⊆ B) ∧
    (∑ S ∈ G, p ^ S.card) ≤ 1/2}

lemma int_subset (F : Finset (Finset α)) : intSet F ⊆ fracSet F := by
  rintro p ⟨hp,hp1,G,hcov,hcost⟩
  let g := fun S => if S ∈ G then (1 : ℝ) else 0
  have hg (S : Finset α) : 0 ≤ g S ∧ g S ≤ 1 := by
    by_cases h : S ∈ G <;> simp [g,h]
  refine ⟨hp,hp1,g,⟨hg,?_⟩,?_⟩
  · intro B hb
    obtain ⟨S,hs,hsb⟩ := hcov B hb
    have h := single_le_sum (f := g) (fun i _ => (hg i).1) (mem_powerset.mpr hsb)
    simpa only [g,if_pos hs] using h
  · have he : (univ.filter fun S : Finset α => S ∈ G) = G := by ext; simp
    simp only [g,ite_mul,one_mul,zero_mul,← sum_filter,he]
    exact hcost

omit [Fintype α] in
def multiplicity (F : Finset (Finset α)) (S : Finset α) := (F.filter (S ⊆ ·)).card

lemma total_load (F : Finset (Finset α)) (g : Finset α → ℝ) :
    ∑ A ∈ F, ∑ S ∈ A.powerset, g S = ∑ S : Finset α, (multiplicity F S : ℝ) * g S := by
  unfold multiplicity
  simp_rw [← nsmul_eq_mul,← sum_const, sum_filter]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl ?_
  intro A _
  rw [← sum_filter]
  have he : (univ.filter fun S : Finset α => S ⊆ A) = A.powerset := by ext; simp
  rw [he]

omit [Fintype α] in
lemma pointwise_load (hN : F.card = 8) (hr : ∀ A ∈ F, A.card = 4)
    (hl : ∀ i, (F.filter (fun A => i ∈ A)).card ≤ 2)
    {p : ℝ} (hp : 1/2 < p) (S : Finset α) :
    (multiplicity F S : ℝ) < 16 * p ^ S.card := by
  have hpos : 0 < p := by linarith
  by_cases h0 : S.card = 0
  · have hm : multiplicity F S ≤ 8 := (card_filter_le _ _).trans hN.le
    have hm' : (multiplicity F S : ℝ) ≤ 8 := by exact_mod_cast hm
    rw [h0,pow_zero]
    linarith
  by_cases h4 : S.card > 4
  · have hz : F.filter (S ⊆ ·) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro A ha
      obtain ⟨hf,hs⟩ := mem_filter.mp ha
      have hh := card_le_card hs
      rw [hr A hf] at hh
      omega
    rw [multiplicity,hz,card_empty,Nat.cast_zero]
    positivity
  have hg := pow_lt_pow_left₀ hp (by norm_num : (0:ℝ) ≤ 1/2) h0
  by_cases he : S.card = 4
  · have hm : multiplicity F S ≤ 1 := by
      refine card_le_one.mpr ?_
      intro A ha B hb
      obtain ⟨ha',hsa⟩ := mem_filter.mp ha
      obtain ⟨hb',hsb⟩ := mem_filter.mp hb
      exact (eq_of_subset_of_card_le hsa (by rw [hr A ha',he])).symm.trans
        (eq_of_subset_of_card_le hsb (by rw [hr B hb',he]))
    have hm' : (multiplicity F S : ℝ) ≤ 1 := by exact_mod_cast hm
    rw [he] at hg ⊢
    norm_num at hg
    linarith
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have hm : multiplicity F S ≤ 2 := by
    refine (card_le_card ?_).trans (hl i)
    exact fun A ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2 hi⟩
  have hm' : (multiplicity F S : ℝ) ≤ 2 := by exact_mod_cast hm
  rcases (show S.card = 1 ∨ S.card = 2 ∨ S.card = 3 by omega) with hc | hc | hc <;>
    rw [hc] at hg ⊢ <;> norm_num at hg <;> linarith

end
end VCShadow.Probe
