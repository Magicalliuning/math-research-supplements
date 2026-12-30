import Dual

/-!
Finite rooted weighted tree comparison. Liuning Peng (@Magicalliuning)
with OpenAI Codex. Apache-2.0. See Dual.lean for the local cut argument.
-/
namespace RotorDual
open Finset Compass

variable {R : ℤ} {d : Pt → Compass} {rank : Pt → ℤ}

def low (ψ : Pt → ℤ) (e : Edge) := min (ψ e.2) (ψ (edgeTip e))

private theorem cut_face {s : Finset Pt} {e : Edge} (h : boundary s e) (ψ : Pt → ℤ) :
    ∃ f ∈ s, ¬ touching (s.erase f) e ∧ low ψ e ≤ ψ f := by
  by_cases a : e.2 ∈ s
  · have b : edgeTip e ∉ s := fun b => h (iff_of_true a b)
    refine ⟨e.2,a,?_,min_le_left _ _⟩
    rintro (m|m)
    · exact (mem_erase.mp m).1 rfl
    · exact b (mem_erase.mp m).2
  · have b : edgeTip e ∈ s := by by_contra b; exact h (iff_of_false a b)
    refine ⟨edgeTip e,b,?_,min_le_right _ _⟩
    rintro (m|m)
    · exact a (mem_erase.mp m).2
    · exact (mem_erase.mp m).1 rfl

/-- Every set of non-root faces can be paid for by equally many free edges,
each touching the set. No sign condition on the weights is required. -/
private theorem matching {r : Pt} (grow : Ranked R d rank) (hr : r ∈ faces R)
    (ψ : Pt → ℤ) (s : Finset Pt) (valid : s ⊆ faces R) (miss : r ∉ s) :
    ∃ A ⊆ free R d, A.card = s.card ∧ (∀ e ∈ A, touching s e) ∧
      ∑ e ∈ A, low ψ e ≤ ∑ f ∈ s, ψ f := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨e,he,bd⟩ := free_crossing grow valid hr miss hs
      obtain ⟨f,hf,absent,le⟩ := cut_face bd ψ
      have sub := erase_subset f s
      obtain ⟨A,ha,card,touch,est⟩ := ih (s.erase f) (erase_ssubset hf)
        (sub.trans valid) (fun z => miss (sub z))
      have ne : e ∉ A := fun h => absent (touch e h)
      refine ⟨insert e A,insert_subset he ha,?_,?_,?_⟩
      · rw [card_insert_of_notMem ne,card,card_erase_add_one hf]
      · intro g hg
        rcases mem_insert.mp hg with rfl|m
        · by_contra bad
          simp only [touching,not_or] at bad
          exact bd (iff_of_false bad.1 bad.2)
        · exact (touch g m).imp (fun x => sub x) (fun x => sub x)
      · rw [sum_insert ne,← add_sum_erase _ ψ hf]
        exact add_le_add le est
    · exact ⟨∅,by simp [not_nonempty_iff_eq_empty.mp hs]⟩

/-- The sharp weighted cut inequality, including the arbitrary root rebate. -/
theorem weighted (hR : 1 ≤ R) (grow : Ranked R d rank)
    {mark : Pt → Pt} (adj : ∀ v, mark v = (chosen d v).2 ∨ mark v = edgeTip (chosen d v))
    (ψ : Pt → ℤ) {r : Pt} (hr : r ∈ faces R) :
    ∑ e ∈ edges R, low ψ e ≤
      (∑ v ∈ verts R, ψ (mark v)) + (∑ f ∈ faces R, ψ f) - ψ r := by
  let sel := (verts R).image (chosen d)
  have sub : sel ⊆ edges R := by
    intro e h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact incident_mem hv _
  have sc : sel.card = (verts R).card := card_image_of_injOn (chosen_inj grow)
  obtain ⟨A,ha,ca,_,est⟩ := matching grow hr ψ _ (erase_subset r _) (notMem_erase _ _)
  have eq : A = free R d := by
    apply eq_of_subset_of_card_le ha
    change (edges R \ sel).card ≤ A.card
    rw [card_sdiff_of_subset sub,sc,ca,card_erase_of_mem hr]
    have := counts hR
    omega
  rw [eq] at est
  have onSel : ∑ e ∈ sel, low ψ e ≤ ∑ v ∈ verts R, ψ (mark v) := by
    unfold sel
    rw [sum_image (chosen_inj grow)]
    refine sum_le_sum fun v _ => ?_
    rcases adj v with h|h
    · rw [h]; exact min_le_left _ _
    · rw [h]; exact min_le_right _ _
  have all : (∑ e ∈ free R d, low ψ e) + (∑ e ∈ sel, low ψ e) =
      ∑ e ∈ edges R, low ψ e := sum_sdiff sub
  rw [← all,← sum_erase_add _ ψ hr,← add_assoc,add_sub_cancel_right,add_comm]
  exact add_le_add onSel est

theorem ranked_weight (hR : 1 ≤ R) {u : Pt → ℕ}
    (grow : Ranked R (fun v => lastDir true (u v)) rank) (ψ : Pt → ℤ) {r : Pt}
    (hr : r ∈ faces R) :
    ∑ e ∈ edges R, low ψ e ≤
      (∑ v ∈ verts R, ψ (faceMark true (u v) v)) + (∑ f ∈ faces R, ψ f) - ψ r :=
  weighted hR grow (mark := fun v => faceMark true (u v) v)
    (fun v => marker_adjacent true (u v) v) ψ hr

end RotorDual
#print axioms RotorDual.ranked_weight
