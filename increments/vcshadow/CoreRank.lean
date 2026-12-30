import ExchangeCore

/-!
# Independent coordinate differences from a projection obstruction

Constants and the coordinate columns indexed by Q are independent on
the members of size strictly larger than m. A difference along one
witness pair reads just one coefficient.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {m d : ℕ} {Q : Finset α}

def upper (m : ℕ) (F : Finset (Finset α)) := F.filter (fun A => m < A.card)

omit [DecidableEq α] in
theorem upper_iff {A : Finset α} : A ∈ upper m F ↔ A ∈ F ∧ m < A.card := mem_filter

def col (m : ℕ) (F : Finset (Finset α)) (Q : Finset α) :
    Option Q → upper m F → ℚ
  | none => fun _ => 1
  | some x => fun A => if x.val ∈ A.val then 1 else 0

theorem independent_changes (h : ∀ z ∈ Q, Changes m F Q z) (hne : Q.Nonempty) :
    LinearIndependent ℚ (col m F Q) := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c he
  have eval (A : upper m F) :
      c none + ∑ z : Q, c (some z) * (if z.val ∈ A.val then (1:ℚ) else 0) = 0 := by
    have hh := congrFun he A
    rw [sum_apply,Fintype.sum_option] at hh
    simpa only [col,Pi.smul_apply,smul_eq_mul,mul_one,Pi.zero_apply] using hh
  have hz (z : Q) : c (some z) = 0 := by
    obtain ⟨A,ha,B,hb,hac,hbc,_,hza,hzb,hs⟩ := h _ z.property
    have h1 := eval ⟨A,upper_iff.mpr ⟨ha,hac⟩⟩
    have h2 := eval ⟨B,upper_iff.mpr ⟨hb,hbc⟩⟩
    have hdiff := (add_left_cancel (h1.trans h2.symm))
    have h0 := sub_eq_zero.mpr hdiff
    rw [← sum_sub_distrib,sum_eq_single z] at h0
    · simpa [hza,hzb] using h0
    · intro w _ hn
      have hne' : w.val ≠ z.val := fun hh => hn (Subtype.ext hh)
      simp only [hs w.val w.property hne',sub_self]
    intro hn
    exact (hn (mem_univ _)).elim
  rintro (_ | z)
  · obtain ⟨i,hi⟩ := hne
    obtain ⟨A,ha,_,_,hac,_⟩ := h _ hi
    simpa [hz] using eval ⟨A,upper_iff.mpr ⟨ha,hac⟩⟩
  exact hz z

theorem TallCore.independent (h : TallCore m F Q) (hac : IsAC F) :
    LinearIndependent ℚ (col m F Q) :=
  independent_changes (fun _ hz => h.changes hac Subset.rfl hz) h.1

theorem TallCore.count (h : TallCore m F Q) (hac : IsAC F) :
    Q.card + 1 ≤ (upper m F).card := by
  have hc := (h.independent hac).fintype_card_le_finrank
  simpa only [Fintype.card_option,Module.finrank_pi,Fintype.card_coe] using hc

theorem no_core_few (hac : IsAC F) (hk : (upper m F).card ≤ m+1) : NoCore m F := by
  intro Q hQ
  have := hQ.count hac
  have := hQ.large
  omega

theorem few_above_shadow [Fintype α] (hd : 1 ≤ d) (hdm : d < m)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hm : ∀ A ∈ F, m ≤ A.card) (hk : (upper m F).card ≤ m+1) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) :=
  no_core_shadow hd hdm hne hac hv hm (no_core_few hac hk)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.TallCore.independent
#print axioms VCShadow.FieldProof.TallCore.count
#print axioms VCShadow.FieldProof.few_above_shadow
