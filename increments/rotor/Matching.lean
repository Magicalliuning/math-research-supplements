import WorkCheck

/-!
A compact binary representative of the curl of the actual current.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
Uses the last-exit argument of @kamn (see Dual.lean) and the
free-edge cut argument in Weight.lean. Unlike a comparison for a given
weight function, this constructs one choice working for every weight.
-/
noncomputable section
namespace RotorDual
open Finset Compass
variable {R : ℤ} {d : Pt → Compass} {rank : Pt → ℤ}

def Binary (t : Edge → ℤ) := ∀ e, t e = 0 ∨ t e = 1
def bill (t : Edge → ℤ) (ψ : Pt → ℤ) (e : Edge) := ψ e.2 + t e * diff ψ e

private lemma pay {s : Finset Pt} {e : Edge} (h : boundary s e) :
    ∃ f ∈ s, ¬ touching (s.erase f) e ∧
      ∃ b : ℤ, (b = 0 ∨ b = 1) ∧ ∀ ψ : Pt → ℤ, ψ e.2 + b*diff ψ e = ψ f := by
  by_cases a : e.2 ∈ s
  · have b : edgeTip e ∉ s := fun b => h (iff_of_true a b)
    refine ⟨e.2,a,?_,0,Or.inl rfl,by simp⟩
    rintro (m|m)
    · exact (mem_erase.mp m).1 rfl
    · exact b (mem_erase.mp m).2
  · have b : edgeTip e ∈ s := by by_contra b; exact h (iff_of_false a b)
    refine ⟨edgeTip e,b,?_,1,Or.inr rfl,by intro ψ; simp [diff]⟩
    rintro (m|m)
    · exact a (mem_erase.mp m).2
    · exact (mem_erase.mp m).1 rfl

/-- Matching a free incident edge to each nonroot face, simultaneously. -/
private theorem assign {r : Pt} (grow : Ranked R d rank) (hr : r ∈ faces R)
    (s : Finset Pt) (valid : s ⊆ faces R) (miss : r ∉ s) :
    ∃ A ⊆ free R d, A.card = s.card ∧ (∀ e ∈ A, touching s e) ∧
    ∃ t : Edge → ℤ, Binary t ∧ ∀ ψ : Pt → ℤ, ∑ e ∈ A, bill t ψ e = ∑ f ∈ s, ψ f := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨e,he,bd⟩ := free_crossing grow valid hr miss hs
      obtain ⟨f,hf,no,b,hb,cost⟩ := pay bd
      have sub := erase_subset f s
      obtain ⟨A,ha,card,touch,t,ht,eq⟩ := ih (s.erase f) (erase_ssubset hf)
        (sub.trans valid) (fun z => miss (sub z))
      have ne : e ∉ A := fun h => no (touch e h)
      let u (a : Edge) := if a=e then b else t a
      refine ⟨insert e A,insert_subset he ha,?_,?_,u,?_,?_⟩
      · rw [card_insert_of_notMem ne,card,card_erase_add_one hf]
      · intro g hg
        rcases mem_insert.mp hg with rfl|m
        · by_contra bad
          simp only [touching,not_or] at bad
          exact bd (iff_of_false bad.1 bad.2)
        · exact (touch g m).imp (fun x => sub x) (fun x => sub x)
      · intro a; unfold u; split
        · exact hb
        · exact ht a
      · intro ψ
        have same : ∑ a ∈ A, bill u ψ a = ∑ a ∈ A, bill t ψ a := by
          apply sum_congr rfl
          intro a ma
          have neq : a ≠ e := fun h => ne (h ▸ ma)
          simp [bill,u,neq]
        have first : bill u ψ e = ψ f := by simpa only [bill,u,if_true] using cost ψ
        rw [sum_insert ne,same,eq,first,add_sum_erase _ _ hf]
    · refine ⟨∅,empty_subset _,?_,by simp,fun _ => 0,fun _ => Or.inl rfl,?_⟩ <;>
        simp [not_nonempty_iff_eq_empty.mp hs]

/-- Each selected last exit is assigned its marker. -/
theorem allocation (hR : 1 ≤ R) (grow : Ranked R d rank)
    {mark : Pt → Pt} (adj : ∀ v, mark v = (chosen d v).2 ∨ mark v = edgeTip (chosen d v))
    {r : Pt} (hr : r ∈ faces R) :
    ∃ t : Edge → ℤ, Binary t ∧ ∀ ψ : Pt → ℤ,
      ∑ e ∈ edges R, bill t ψ e =
      (∑ v ∈ verts R, ψ (mark v)) + ∑ f ∈ (faces R).erase r, ψ f := by
  classical
  let sel := (verts R).image (chosen d)
  have sub : sel ⊆ edges R := by
    intro e h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact incident_mem hv _
  have sc : sel.card = (verts R).card := card_image_of_injOn (chosen_inj grow)
  obtain ⟨A,ha,ca,_,u,hu,eq⟩ := assign grow hr _ (erase_subset r _) (notMem_erase _ _)
  have ae : A = free R d := by
    apply eq_of_subset_of_card_le ha
    change (edges R \ sel).card ≤ A.card
    rw [card_sdiff_of_subset sub,sc,ca,card_erase_of_mem hr]
    have := counts hR
    omega
  rw [ae] at eq
  let markBase (e : Edge) := ∃ v ∈ verts R, chosen d v = e ∧ mark v = e.2
  let t (e : Edge) := if e ∈ sel then (if markBase e then (0:ℤ) else 1) else u e
  refine ⟨t,?_,fun ψ => ?_⟩
  · intro e; unfold t; split
    · split <;> simp
    · exact hu e
  have a : (∑ e ∈ sel, bill t ψ e) = ∑ v ∈ verts R, ψ (mark v) := by
    unfold sel
    rw [sum_image (chosen_inj grow)]
    apply sum_congr rfl
    intro v hv
    have hi : chosen d v ∈ sel := mem_image_of_mem _ hv
    simp only [bill,t,if_pos hi]
    by_cases h : markBase (chosen d v)
    · obtain ⟨w,hw,ew,em⟩ := h
      have e := chosen_inj grow hw hv ew
      subst w
      rw [if_pos (show markBase (chosen d v) from ⟨v,hv,rfl,em⟩),zero_mul,add_zero,em]
    · have e := (adj v).resolve_left (fun e => h ⟨v,hv,rfl,e⟩)
      rw [if_neg h,one_mul,e,diff]
      ring
  have b : ∑ e ∈ free R d, bill t ψ e = ∑ f ∈ (faces R).erase r, ψ f := by
    rw [← eq ψ]
    apply sum_congr rfl
    intro e he
    have n : e ∉ sel := (mem_sdiff.mp he).2
    simp [bill,t,n]
  have all : (∑ e ∈ free R d, bill t ψ e) + (∑ e ∈ sel, bill t ψ e) =
      ∑ e ∈ edges R, bill t ψ e := sum_sdiff sub
  rw [← all,a,b,add_comm]

/-- With the northeast root, the all-west last exits assign every edge
to its base. This identity includes the outer three sides. -/
theorem base_count (R : ℤ) (ψ : Pt → ℤ) :
    ∑ e ∈ edges R, ψ e.2 =
    (∑ v ∈ verts R, ψ (sw v)) + ∑ f ∈ (faces R).erase (R,R), ψ f := by
  let a := (faces R).filter (fun v => v.1 < R)
  let b := (faces R).filter (fun v => v.2 < R)
  have ah : hedges R = {true} ×ˢ a := by
    ext ⟨q,x,y⟩
    simp [hedges,a,faces]
    omega
  have bv : vedges R = {false} ×ˢ b := by
    ext ⟨q,x,y⟩
    simp [vedges,b,faces]
    omega
  have ab : (verts R).image sw = a ∩ b := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨⟨i,j⟩,m,e⟩ := mem_image.mp h
      simp [sw,verts,a,b,faces] at m e ⊢
      omega
    · intro h
      refine mem_image.mpr ⟨(x+1,y+1),?_,by simp [sw]⟩
      simp [verts,a,b,faces] at h ⊢
      omega
  have uni : a ∪ b = (faces R).erase (R,R) := by
    ext ⟨x,y⟩
    simp [a,b,faces]
    omega
  have inj : Set.InjOn sw (verts R : Set Pt) := by
    rintro ⟨x,y⟩ _ ⟨u,v⟩ _ h
    simpa [sw] using h
  rw [edges,sum_union (disjoint_hv R),ah,bv,← sum_image inj,ab,← uni]
  simp only [sum_product,sum_singleton]
  rw [add_comm (∑ x ∈ a ∩ b, ψ x),sum_union_inter]

theorem representative (n : ℕ) (R : ℤ) (hR : 1 ≤ R) (hu : Supported R (U n)) :
    ∃ t : Edge → ℤ, Binary t ∧ ∀ ψ : Pt → ℤ,
    ∑ e ∈ edges R, (flow n e - t e)*diff ψ e = 0 := by
  have hr : (R,R) ∈ faces R := by simp [faces]; omega
  obtain ⟨t,ht,he⟩ := allocation hR (ordered n R)
    (mark := fun v => faceMark true (U n v) v) (fun v => marker_adjacent true (U n v) v) hr
  refine ⟨t,ht,fun ψ => ?_⟩
  have m := he ψ
  simp only [bill,sum_add_distrib,base_count] at m
  simp only [flow,sub_mul,sum_sub_distrib,curl hu]
  linarith only [m]

end RotorDual
end
#print axioms RotorDual.allocation
#print axioms RotorDual.base_count
#print axioms RotorDual.representative
