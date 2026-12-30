import CriticalTrace

/-!
# A strict increase followed by a repeated trace

Work above a missing trace P. Choose a positive tail whose trace is
as large as possible subject to growing under the matching. Realize
the enlarged trace on another positive tail. Its trace cannot grow
again, giving two distinct negative targets which agree on the test.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F R : Finset (Finset α)}
    {k : ℕ} {U V T P : Finset α} {x : α} {f : Finset α → Finset α}

theorem Paired.collision (h : Paired k F x R f) (ht : R.Shatters T)
    (hp : P ⊆ T) (ha : Absent F x T P) :
    ∃ U ∈ R, ∃ V ∈ R, P ⊆ T ∩ U ∧ T ∩ U ⊂ T ∩ V ∧
      T ∩ f U = T ∩ V ∧ T ∩ f V = T ∩ V ∧ f U ≠ f V := by
  classical
  let G := R.filter fun A => P ⊆ T ∩ A ∧ T ∩ A ⊂ T ∩ f A
  have hn : G.Nonempty := by
    obtain ⟨A,hA,he⟩ := ht hp
    obtain ⟨hb,hx,hs⟩ := mem_extensions.mp (h.target _ hA)
    exact ⟨A,mem_filter.mpr ⟨hA,he.symm.subset,
      ssubset_of_subset_of_ne (inter_subset_inter Subset.rfl hs)
        (fun hh => ha _ hb hx (hh.symm.trans he))⟩⟩
  obtain ⟨A,hA,hm⟩ := G.exists_max_image (fun V => (T ∩ V).card) hn
  obtain ⟨haR,hpa,hgrow⟩ := mem_filter.mp hA
  obtain ⟨B,hbR,he⟩ := ht (inter_subset_left : T ∩ f A ⊆ T)
  have hlt : T ∩ A ⊂ T ∩ B := he.symm ▸ hgrow
  have hstay : T ∩ f B = T ∩ B := by
    by_contra hh
    have hle := inter_subset_inter (Subset.rfl : T ⊆ T)
      (mem_extensions.mp (h.target _ hbR)).2.2
    have hmem : B ∈ G := mem_filter.mpr
      ⟨hbR,hpa.trans hlt.1,ssubset_of_subset_of_ne hle (Ne.symm hh)⟩
    exact (card_lt_card hlt).not_ge (hm B hmem)
  exact ⟨A,haR,B,hbR,hpa,hlt,he.symm,hstay,fun hh =>
    hlt.2 (congrArg (T ∩ ·) (h.distinct haR hbR hh)).symm.subset⟩

theorem Paired.outside (h : Paired k F x R f) (ha : IsAC F) (hu : U ∈ R) (hv : V ∈ R)
    (hg : T ∩ U ⊂ T ∩ V) (he : T ∩ f U = T ∩ f V) :
    ((U \ V) \ T).Nonempty ∧ ((f U \ f V) \ T).Nonempty ∧ ((f V \ f U) \ T).Nonempty := by
  have hne : U ≠ V := fun hh => hg.2 (congrArg (T ∩ ·) hh).symm.subset
  have hdiff {A B : Finset α} (hh : ¬ A ⊆ B) (ht : T ∩ A ⊆ T ∩ B) :
      ((A \ B) \ T).Nonempty := by
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hh
    exact ⟨i,mem_sdiff.mpr ⟨hi,fun hiT => (mem_sdiff.mp hi).2
      (mem_inter.mp (ht (mem_inter.mpr ⟨hiT,(mem_sdiff.mp hi).1⟩))).2⟩⟩
  have h1 := (mem_extensions.mp (h.target _ hu)).1
  have h2 := (mem_extensions.mp (h.target _ hv)).1
  have hneq : f U ≠ f V := fun hh => hne (h.distinct hu hv hh)
  exact ⟨hdiff (fun hs => hne (link_ac ha x U (h.tails hu) V (h.tails hv) hs)) hg.1,
    hdiff (fun hs => hneq (ha _ h1 _ h2 hs)) he.subset,
    hdiff (fun hs => hneq (ha _ h2 _ h1 hs).symm) he.symm.subset⟩

theorem Least.paired_test [Fintype α] (h : Least (k+1) F) (hx : x ∈ usedPoints F) :
    ∃ R f, Paired k F x R f ∧ ∃ T P, x ∉ T ∧ T.card = k+1 ∧ R.Shatters T ∧
      P ⊂ T ∧ Absent F x T P ∧
      2^(T.card-P.card) ≤ ((F.nonMemberSubfamily x).filter (fun B => P ⊂ T ∩ B)).card ∧
      ∃ U ∈ R, ∃ V ∈ R, P ⊆ T ∩ U ∧ T ∩ U ⊂ T ∩ V ∧ T ∩ f U = T ∩ V ∧
        T ∩ f V = T ∩ V ∧ ((U \ V) \ T).Nonempty ∧
        ((f U \ f V) \ T).Nonempty ∧ ((f V \ f U) \ T).Nonempty := by
  obtain ⟨D,g,hD⟩ := (h.demand hx).paired
  have hk := h.toResidualFamily.dimension
  obtain ⟨W,hn,hc,hw⟩ := hD.shattered h.ac h.large (h.below k (by omega) (by omega))
  obtain ⟨A,ha,habs,_⟩ := hD.forced h.vc hn hc hw
  obtain ⟨B,hb,C,hc',hab,hbc,hg,hg',_⟩ := hD.collision hw ha.1 habs
  exact ⟨D,g,hD,W,A,hn,hc,hw,ha,habs,hD.target_count hw ha.1 habs,
    B,hb,C,hc',hab,hbc,hg,hg',hD.outside h.ac hb hc' hbc (hg.trans hg'.symm)⟩

end VCShadow.Descent
#print axioms VCShadow.Descent.Paired.collision
#print axioms VCShadow.Descent.Least.paired_test
