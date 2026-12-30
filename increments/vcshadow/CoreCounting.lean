import CoreRows

/-!
# Pair incidences inside a smallest projection obstruction

All but the one guaranteed larger intersection are counted only at
the threshold m. In particular the bounds keep the actual pair degrees.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q R : Finset α} {m b k : ℕ}

theorem count_pairs (Q : Finset α) (F : Finset (Finset α)) :
    ∑ A ∈ F, (Q ∩ A).card.choose 2 =
      ∑ R ∈ Q.powersetCard 2, (F.filter (fun A => R ⊆ A)).card := by
  have he (A : Finset α) :
      (Q ∩ A).card.choose 2 = ((Q.powersetCard 2).filter (fun R => R ⊆ A)).card := by
    rw [← card_powersetCard]
    apply congrArg card
    ext S
    simp only [mem_powersetCard,mem_filter,subset_inter_iff]
    tauto
  simp_rw [he]
  exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun A R : Finset α => R ⊆ A)

theorem TallCore.pair_lower (h : TallCore m F Q) (hac : IsAC F) :
    (Q.card+1)*m.choose 2 + m ≤ ∑ A ∈ upper m F, (Q ∩ A).card.choose 2 := by
  obtain ⟨A,ha,hc⟩ := h.high
  have hA : A ∈ window m F Q := mem_filter.mpr
    ⟨upper_iff.mpr ⟨ha,hc.trans_le (card_le_card inter_subset_right)⟩,hc.le⟩
  have hcount := h.window_count hac
  have hs := card_erase_add_one hA
  have ha' := Nat.choose_le_choose 2 (show m+1 ≤ (Q ∩ A).card from hc)
  rw [Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl] at ha'
  have h1 := Nat.mul_le_mul_right (m.choose 2)
    (show Q.card ≤ ((window m F Q).erase A).card by omega)
  have h2 : ((window m F Q).erase A).card * m.choose 2 ≤
      ∑ B ∈ (window m F Q).erase A, (Q ∩ B).card.choose 2 := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun B hb =>
      Nat.choose_le_choose 2 (mem_filter.mp (mem_erase.mp hb).2).2
  have h3 : (∑ B ∈ window m F Q, (Q ∩ B).card.choose 2) ≤
      ∑ B ∈ upper m F, (Q ∩ B).card.choose 2 :=
    sum_le_sum_of_subset (filter_subset _ _)
  rw [← add_sum_erase _ _ hA] at h3
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem TallCore.pair_counting (h : TallCore m F Q) (hac : IsAC F)
    (hdeg : ∀ R ∈ Q.powersetCard 2, (through m F R).card ≤ b) :
    (Q.card+1)*m.choose 2 + m ≤ Q.card.choose 2 * b := by
  have h1 := h.pair_lower hac
  rw [count_pairs] at h1
  have hh : (∑ R ∈ Q.powersetCard 2, (through m F R).card) ≤
      ∑ _R ∈ Q.powersetCard 2, b := sum_le_sum hdeg
  rw [sum_const,smul_eq_mul,card_powersetCard] at hh
  exact h1.trans hh

theorem twice_pairs (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    cases k with
    | zero => decide
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have : 2 * (m+1).choose 2 = (m+1)*m := ih
      linarith

theorem pair_numeric {q : ℕ} (hm : 2 ≤ m) (hq : m < q)
    (hc : b+q+1 ≤ 2*m+2) (h : (q+1)*m.choose 2 + m ≤ q.choose 2*b) :
    q = m+1 ∧ b = m := by
  have h1 := Nat.mul_le_mul_left 2 h
  rw [Nat.mul_add,mul_left_comm 2 (q+1),twice_pairs,← mul_assoc 2 (q.choose 2),twice_pairs] at h1
  by_cases he : q = m+1
  · subst q
    refine ⟨rfl,?_⟩
    rw [Nat.add_sub_cancel] at h1
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 2+a-1 = a+1 by omega] at h1
    by_contra hn
    have hmul := Nat.mul_le_mul_left ((2+a+1)*(2+a)) (show b+1 ≤ 2+a by omega)
    nlinarith
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show m+2 ≤ q by omega)
  rw [ht,show m+2+t-1 = m+1+t by omega] at h1
  have hpos : 0 < (t+1) * (m*t + (t+2)*(t+1)) := by positivity
  have hmul := Nat.mul_le_mul_left ((m+2+t)*(m+1+t)) (show b+t ≤ m-1 by omega)
  have hm1 : m-1+1 = m := by omega
  have hh := congrArg (fun z => (m+2+t)*(m+1+t)*z) hm1
  have hh' := congrArg (fun z => (m+2+t+1)*m*z) hm1
  nlinarith only [hpos,h1,hmul,hh,hh']

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.TallCore.pair_counting
#print axioms VCShadow.FieldProof.pair_numeric
