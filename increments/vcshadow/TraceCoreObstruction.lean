import DoubleStep

/-!
# A necessary configuration for a strict projection excess

Every coordinate in an inclusion-minimal overfull projection must
have two traces differing there with a common part of size at least
the minimum rank. This uses the actual shadow and no uniformity.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d m : ℕ} {Q R : Finset α} {x : α}

def TallCore (m : ℕ) (F : Finset (Finset α)) (Q : Finset α) : Prop :=
  Q.Nonempty ∧ ∀ x ∈ Q, ∃ T ∈ double x (traces Q F), m ≤ T.card

def NoCore (m : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ Q : Finset α, ¬ TallCore m F Q

theorem TallCore.witness (h : TallCore m F Q) (hx : x ∈ Q) :
    ∃ A ∈ F, ∃ B ∈ F, ∃ T : Finset α, m ≤ T.card ∧ x ∉ T ∧
      Q ∩ A = insert x T ∧ Q ∩ B = T := by
  obtain ⟨T,ht,hc⟩ := h.2 x hx
  obtain ⟨hn,hb,ha⟩ := mem_double.mp ht
  obtain ⟨A,hA,heA⟩ := mem_image.mp ha
  obtain ⟨B,hB,heB⟩ := mem_image.mp hb
  exact ⟨A,hA,B,hB,T,hc,hn,heA,heB⟩

theorem TallCore.used (h : TallCore m F Q) : Q ⊆ usedPoints F := by
  intro x hx
  obtain ⟨A,ha,_,_,T,_,_,he,_⟩ := h.witness hx
  exact in_used ha (mem_inter.mp (he.symm.subset (mem_insert_self _ _))).2

theorem TallCore.high (h : TallCore m F Q) :
    ∃ A ∈ F, m < (Q ∩ A).card := by
  obtain ⟨x,hx⟩ := h.1
  obtain ⟨A,ha,_,_,T,hc,hn,he,_⟩ := h.witness hx
  exact ⟨A,ha,by rw [he,card_insert_of_notMem hn];omega⟩

theorem TallCore.large (h : TallCore m F Q) : m < Q.card := by
  obtain ⟨A,_,hh⟩ := h.high
  exact hh.trans_le (card_le_card inter_subset_left)

variable [Fintype α]

theorem excess_core (hdm : d+1 ≤ m) (hv : F.vcDim ≤ d+1)
    (hl : ∀ A ∈ F, m ≤ A.card)
    (h : (traces R (shadow (d+1) F)).card < (traces R F).card) :
    ∃ Q ⊆ R, TallCore m F Q ∧
      (traces Q (shadow (d+1) F)).card < (traces Q F).card ∧
      ∀ x ∈ Q, (double x (traces Q (shadow (d+1) F))).card <
        (double x (traces Q F)).card := by
  let C := R.powerset.filter fun U => (traces U (shadow (d+1) F)).card < (traces U F).card
  obtain ⟨Q,hq,hmin⟩ := C.exists_min_image card
    ⟨R,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨hqr,hbad⟩ := mem_filter.mp hq
  have hs := mem_powerset.mp hqr
  have hne : Q.Nonempty := by
    by_contra! he
    exact hbad.not_ge (fitted_projection hdm hv (fun A _ => by rw [he];simp) hl)
  have hg (x : α) (hx : x ∈ Q) :
      (double x (traces Q (shadow (d+1) F))).card < (double x (traces Q F)).card := by
    have hgood : (traces (Q.erase x) F).card ≤ (traces (Q.erase x) (shadow (d+1) F)).card := by
      by_contra! hh
      exact (card_erase_lt_of_mem hx).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x Q).trans hs),hh⟩))
    have h1 := section_count x (traces Q F)
    have h2 := section_count x (traces Q (shadow (d+1) F))
    rw [project_traces] at h1 h2
    omega
  refine ⟨Q,hs,⟨hne,?_⟩,hbad,hg⟩
  intro x hx
  by_contra! hh
  exact (hg x hx).not_ge (fitted_double_only hdm hv hh hl hx)

theorem traces_of_no_core (hdm : d+1 ≤ m) (hv : F.vcDim ≤ d+1)
    (hl : ∀ A ∈ F, m ≤ A.card) (h : ∀ Q ⊆ R, ¬ TallCore m F Q) :
    (traces R F).card ≤ (traces R (shadow (d+1) F)).card := by
  by_contra! hbad
  obtain ⟨Q,hq,hc,_⟩ := excess_core hdm hv hl hbad
  exact h Q hq hc

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.excess_core
#print axioms VCShadow.FieldProof.traces_of_no_core
