import ClassGlobal

/-!
# A canonical specialization by the budget and the actual neighbors

It is safe to merge identical neighborhoods on each side. Just knowing
the size of the neighborhood does not give two-sided regularity.
-/
namespace VCShadow.Descent
open Finset Sections Hall
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d : ℕ} {x : α}

noncomputable def leftProfile (d : ℕ) (F : Finset (Finset α)) (x : α) (A : Finset α) :=
  (budget d F x, extensions F x A)

noncomputable def rightProfile (d : ℕ) (F : Finset (Finset α)) (x : α) (B : Finset α) :=
  (budget d F x, (F.memberSubfamily x).filter fun A => B ∈ extensions F x A)

theorem profile_regular (d : ℕ) (F : Finset (Finset α)) (x : α) :
    RegularAt F x (leftProfile d F x) (rightProfile d F x) := by
  constructor
  · intro U _ V hv
    exact (mem_filter.mp hv).1
  · intro U _ V _ he j
    have hh : extensions F x U = extensions F x V := congrArg Prod.snd he
    unfold leftDeg
    rw [hh]
  intro B _ C _ he i
  have hh : ((F.memberSubfamily x).filter fun A => B ∈ extensions F x A) =
      ((F.memberSubfamily x).filter fun A => C ∈ extensions F x A) := congrArg Prod.snd he
  unfold rightDeg
  apply congrArg card
  ext A
  have h1 := Finset.ext_iff.mp hh A
  simp only [mem_filter] at h1
  simp only [mem_filter,mem_part]
  tauto

theorem profile_iff (d : ℕ) (F : Finset (Finset α)) (x : α) :
    (∃ S ⊆ F.memberSubfamily x, costAt F x S ≤ budget d F x) ↔
    ∃ J ⊆ (F.memberSubfamily x).image (leftProfile d F x),
      classCost F x (leftProfile d F x) (rightProfile d F x) J ≤ budget d F x :=
  (profile_regular d F x).iff_budget d

theorem Least.profile_sum [Fintype α] (h : Least d F)
    (J : α → Finset (ℕ × Finset (Finset α))) :
    (shadow d F).card*d + (usedPoints F).card ≤
      ∑ x ∈ usedPoints F, classCost F x (leftProfile d F x) (rightProfile d F x) (J x) :=
  h.all_classes _ _ J (fun x _ => profile_regular d F x)

end VCShadow.Descent
#print axioms VCShadow.Descent.profile_iff
#print axioms VCShadow.Descent.Least.profile_sum
