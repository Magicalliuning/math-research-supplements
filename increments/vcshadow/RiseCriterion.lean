import Reservoir

/-!
# A rise of rank at every remaining point

Whenever the projected member count strictly exceeds the projected
shadow count, a nonempty set of remaining coordinates has a common
integer t < d such that each point admits a one-point increase of a
trace starting at a member with exactly t points outside that set.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F P G : Finset (Finset α)}
    {Q R : Finset α} {d t k : ℕ} {x : α}

def Rising (d : ℕ) (F : Finset (Finset α)) (Q : Finset α) : Prop :=
  Q.Nonempty ∧ ∃ t : ℕ, t < d ∧ ∀ x ∈ Q, Rise F Q t x

def Safe (d : ℕ) (F : Finset (Finset α)) (Q : Finset α) : Prop :=
  ∀ R ⊆ Q, ¬ Rising d F R

theorem State.vc_zero (h : State F Q t 0 P G) (hv : P.vcDim ≤ 0) :
    P.card ≤ G.card := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨X,hx⟩
  · simp
  obtain ⟨A,_,_,hc,hh⟩ := h X hx
  have hne : (∅ : Finset α) ∈ G := hh _ (empty_subset _) (by simp) (by simp;omega)
  have hs : P.shatterer ⊆ {∅} := by
    intro S hS
    have hl := (mem_shatterer.mp hS).card_le_vcDim.trans hv
    exact mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero hl))
  have hh' := (card_le_card_shatterer _).trans (card_le_card hs)
  rw [card_singleton] at hh'
  exact hh'.trans (card_pos.mpr ⟨_,hne⟩)

theorem State.empty (h : State F ∅ t k P G) (hl : ∀ A ∈ F, t+k ≤ A.card) :
    P.card ≤ G.card := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨X,hx⟩
  · simp
  have hp (U : Finset α) (hu : U ∈ P) : U = ∅ := by
    obtain ⟨A,_,he,_⟩ := h U hu
    exact he.symm.trans (empty_inter _)
  have hc : P.card ≤ 1 := card_le_one.mpr (fun U hu V hv => (hp U hu).trans (hp V hv).symm)
  obtain ⟨A,ha,_,_,hh⟩ := h X hx
  have := hl A ha
  have he := hp X hx
  exact hc.trans (card_pos.mpr ⟨∅,hh _ (empty_subset _) (by simp) (by rw [he,card_empty];omega)⟩)

theorem State.obstruction (h : State F Q t k P G) (hv : P.vcDim ≤ k)
    (hl : ∀ A ∈ F, t+k ≤ A.card) (he : G.card < P.card) :
    ∃ R ⊆ Q, Rising (t+k) F R := by
  induction Q using Finset.strongInductionOn generalizing t k P G with
  | _ Q ih =>
    rcases Q.eq_empty_or_nonempty with rfl | hn
    · exact (he.not_ge (h.empty hl)).elim
    cases k with
    | zero => exact (he.not_ge (h.vc_zero hv)).elim
    | succ k =>
      by_cases hr : ∀ i ∈ Q, Rise F Q t i
      · exact ⟨Q,Subset.rfl,hn,t,by omega,hr⟩
      push Not at hr
      obtain ⟨x,hx,hno⟩ := hr
      have hs := erase_ssubset hx
      by_cases hp : (Sections.project x G).card < (Sections.project x P).card
      · obtain ⟨R,hR,hh⟩ := ih _ hs (h.project x) (project_vc hv x) hl hp
        exact ⟨R,hR.trans hs.1,hh⟩
      have hd : (Sections.double x G).card < (Sections.double x P).card := by
        have := section_count x G
        have := section_count x P
        omega
      have heq : t+1+k = t+(k+1) := by omega
      obtain ⟨R,hR,hh⟩ := ih _ hs (h.double hx hno) (double_vc hv x)
        (by rw [heq];exact hl) hd
      rw [heq] at hh
      exact ⟨R,hR.trans hs.1,hh⟩

theorem Safe.traces_le (h : Safe d F Q) (hv : F.vcDim ≤ d)
    (hl : ∀ A ∈ F, d ≤ A.card) :
    (traces Q F).card ≤ (traces Q (shadow d F)).card := by
  by_contra! he
  obtain ⟨R,hr,hh⟩ := (initial_state d F Q).obstruction (traces_vc hv Q)
    (by rw [Nat.zero_add];exact hl) he
  rw [Nat.zero_add] at hh
  exact h R hr hh

theorem Safe.sub (h : Safe d F Q) (hs : R ⊆ Q) : Safe d F R :=
  fun S hS => h S (hS.trans hs)

theorem Rising.used (h : Rising d F Q) : Q ⊆ usedPoints F := by
  obtain ⟨_,_,_,hh⟩ := h
  intro x hx
  obtain ⟨_,_,B,hb,_,he,_⟩ := hh _ hx
  exact in_used hb (mem_inter.mp (he.symm.subset (mem_insert_self _ _))).2

theorem Rise.close (h : Rise F Q t x) :
    ∃ A ∈ F, ∃ B ∈ F, A.card < B.card ∧ x ∈ B \ A ∧
      (A \ B).card ≤ t ∧ Disjoint Q (A \ B) := by
  obtain ⟨A,ha,B,hb,hx,he,hc,hl⟩ := h
  have hxB := (mem_inter.mp (he.symm.subset (mem_insert_self _ _))).2
  have hd : Disjoint Q (A \ B) := by
    refine disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨hia,hib⟩ := mem_sdiff.mp hu
    exact hib (mem_inter.mp (he.symm.subset (mem_insert_of_mem (mem_inter.mpr ⟨hi,hia⟩)))).2
  exact ⟨A,ha,B,hb,hl,mem_sdiff.mpr ⟨hxB,hx⟩,(card_le_card (subset_sdiff.mpr
    ⟨sdiff_subset,hd.symm⟩)).trans hc.le,hd⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.State.obstruction
#print axioms VCShadow.FieldProof.Safe.traces_le
#print axioms VCShadow.FieldProof.Rise.close
