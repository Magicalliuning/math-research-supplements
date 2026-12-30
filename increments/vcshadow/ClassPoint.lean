import ClassQuotient
import WidthMatch

/-!
# Equitable classes for singleton-difference cuts with actual shadow budgets

The two sides consist of positive tails and negative members. An
initial classification may include any shadow information, provided
the neighbor counts are constant on both sides after refinement.
-/
namespace VCShadow.Descent
open Finset Sections Hall
variable {α ι κ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
    {F S : Finset (Finset α)} {x : α} {d : ℕ}

def budget (d : ℕ) (F : Finset (Finset α)) (x : α) :=
  ((shadow d F).memberSubfamily x).card

noncomputable def costAt (F : Finset (Finset α)) (x : α) (S : Finset (Finset α)) :=
  capacity (F.memberSubfamily x) (extensions F x) S

def RegularAt (F : Finset (Finset α)) (x : α)
    (c : Finset α → ι) (e : Finset α → κ) :=
  Equitable (F.memberSubfamily x) (F.nonMemberSubfamily x) (extensions F x) c e

noncomputable def classCost (F : Finset (Finset α)) (x : α)
    (c : Finset α → ι) (e : Finset α → κ) (J : Finset ι) :=
  quotientCost (F.memberSubfamily x) (F.nonMemberSubfamily x) (extensions F x) c e J

variable {c : Finset α → ι} {e : Finset α → κ}

theorem RegularAt.price (h : RegularAt F x c e) (J : Finset ι) :
    costAt F x (takeClasses (F.memberSubfamily x) c J) = classCost F x c e J :=
  Equitable.value h J

theorem RegularAt.iff_budget (h : RegularAt F x c e) (d : ℕ) :
    (∃ S ⊆ F.memberSubfamily x, costAt F x S ≤ budget d F x) ↔
    ∃ J ⊆ (F.memberSubfamily x).image c, classCost F x c e J ≤ budget d F x := by
  constructor
  · rintro ⟨U,hu,hcost⟩
    obtain ⟨J,hj,hm⟩ := Equitable.quotient_min h
    exact ⟨J,hj,(hm U hu).1.trans hcost⟩
  rintro ⟨J,_,hh⟩
  exact ⟨_,(take_whole _ _ J).1,(h.price J).le.trans hh⟩

theorem Least.local_cost [Fintype α] (h : Least d F) (hx : x ∈ usedPoints F)
    (hs : S ⊆ F.memberSubfamily x) : budget d F x + 1 ≤ costAt F x S := by
  have := h.demand hx S hs
  have := card_sdiff_add_card_eq_card hs
  unfold budget costAt capacity
  omega

theorem Least.class_cost [Fintype α] (h : Least d F) (hx : x ∈ usedPoints F)
    (he : RegularAt F x c e) (J : Finset ι) :
    budget d F x + 1 ≤ classCost F x c e J :=
  (h.local_cost hx (take_whole _ _ J).1).trans_eq (he.price J)

theorem budget_sum (d : ℕ) (F : Finset (Finset α)) :
    (∑ x ∈ usedPoints F, budget d F x) = (shadow d F).card*d := by
  unfold budget
  rw [link_sum _ (by
    intro T ht
    obtain ⟨_,A,ha,hta⟩ := mem_shadow.mp ht
    exact hta.trans (in_used ha))]
  exact (sum_congr rfl (fun T ht => (mem_shadow.mp ht).1)).trans (by simp)

theorem Least.all_cost [Fintype α] (h : Least d F)
    (s : α → Finset (Finset α)) (hs : ∀ x ∈ usedPoints F, s x ⊆ F.memberSubfamily x) :
    (shadow d F).card*d + (usedPoints F).card ≤
      ∑ x ∈ usedPoints F, costAt F x (s x) := by
  have hh := sum_le_sum (fun x hx => h.local_cost hx (hs x hx))
  rwa [sum_add_distrib,budget_sum,sum_const,nsmul_eq_mul,mul_one] at hh

theorem Least.all_classes [Fintype α] (h : Least d F)
    (C : α → Finset α → ι) (E : α → Finset α → κ) (J : α → Finset ι)
    (he : ∀ x ∈ usedPoints F, RegularAt F x (C x) (E x)) :
    (shadow d F).card*d + (usedPoints F).card ≤
      ∑ x ∈ usedPoints F, classCost F x (C x) (E x) (J x) := by
  have hh := sum_le_sum (fun x hx => h.class_cost hx (he x hx) (J x))
  rwa [sum_add_distrib,budget_sum,sum_const,nsmul_eq_mul,mul_one] at hh

end VCShadow.Descent
#print axioms VCShadow.Descent.RegularAt.iff_budget
#print axioms VCShadow.Descent.Least.all_cost
#print axioms VCShadow.Descent.Least.all_classes
