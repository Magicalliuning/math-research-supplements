import TripleProjection

/-! A strictly bad two-point projection needs a missing lower-dimensional face. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x y z : α} {A : Finset α} {k d : ℕ}

theorem twin_through (hk : 1 ≤ k) (hl : Large (k+1) F) (hne : x ≠ y)
    (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A)
    (hz : z ∈ A) (hzx : z ≠ x) (hzy : z ≠ y) :
    ∃ S ∈ twins x y (shadow (k+1) F), S ⊆ A ∧ z ∈ S := by
  have hsub : ({z} : Finset α) ⊆ (A.erase x).erase y :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨hzx,hz⟩⟩)
  have hc : k ≤ ((A.erase x).erase y).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hy⟩),card_erase_of_mem hx]
    have := hl _ ha
    omega
  obtain ⟨S,hs,hS,hsc⟩ := exists_subsuperset_card_eq hsub
    (by rw [card_singleton]; exact hk) hc
  obtain ⟨hsx,hny⟩ := subset_erase.mp hS
  obtain ⟨hsa,hnx⟩ := subset_erase.mp hsx
  exact ⟨S,shadow_twins_inside hne ha hx hy hsa hsc hnx hny,hsa,singleton_subset_iff.mp hs⟩

theorem two_shadow_twins (hd : 2 ≤ d) (ht : Tight d F)
    (hac : IsAC F) (hl : Large d F) (hy : y ∈ nbr x F) :
    2 ≤ (twins x y (shadow d F)).card := by
  cases d with
  | zero => omega
  | succ k =>
    obtain ⟨hne,A,ha,hxa,hya⟩ := mem_nbr.mp hy
    have hsub : ({x,y} : Finset α) ⊆ A := insert_subset_iff.mpr
      ⟨hxa,singleton_subset_iff.mpr hya⟩
    obtain ⟨T,hT,hta,htc⟩ := exists_subsuperset_card_eq hsub
      (card_le_two.trans hd) (Nat.le_of_succ_le (hl A ha))
    have hm : T ∈ shadow (k+1) (F.erase A) := by
      rw [ht.erase_shadow (by omega) hl ha]
      exact mem_shadow.mpr ⟨htc,A,ha,hta⟩
    obtain ⟨_,B,hB,htb⟩ := mem_shadow.mp hm
    obtain ⟨hbA,hb⟩ := mem_erase.mp hB
    have hxb := htb (hT (mem_insert_self _ _))
    have hyb := htb (hT (mem_insert_of_mem (mem_singleton_self _)))
    obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ B from
      fun h => hbA (hac A ha B hb h).symm)
    obtain ⟨w,hw⟩ := sdiff_nonempty.mpr (show ¬ B ⊆ A from fun h => hbA (hac B hb A ha h))
    obtain ⟨hza,hzb⟩ := mem_sdiff.mp hz
    obtain ⟨hwb,hwa⟩ := mem_sdiff.mp hw
    obtain ⟨S,hs,_,hzs⟩ := twin_through (by omega : 1 ≤ k) hl hne.symm ha hxa hya hza
      (fun e => hzb (e.symm ▸ hxb)) (fun e => hzb (e.symm ▸ hyb))
    obtain ⟨U,hu,hub,_⟩ := twin_through (by omega : 1 ≤ k) hl hne.symm hb hxb hyb hwb
      (fun e => hwa (e.symm ▸ hxa)) (fun e => hwa (e.symm ▸ hya))
    by_contra! hh
    have he := card_le_one.mp (show (twins x y (shadow (k+1) F)).card ≤ 1 by omega)
      _ hs _ hu
    exact hzb (hub (he ▸ hzs))

theorem projected_face {S : Finset α} (hs : S ∈ shadow d (cut x y F)) :
    S ∈ cut x y (shadow d F) := by
  obtain ⟨hsc,A,ha,hsa⟩ := mem_shadow.mp hs
  obtain ⟨B,hb,rfl⟩ := in_cut.mp ha
  have hx : x ∉ S := fun h => notMem_erase x B (mem_erase.mp (hsa h)).2
  have hy : y ∉ S := fun h => notMem_erase y _ (hsa h)
  refine in_cut.mpr ⟨S,mem_shadow.mpr
    ⟨hsc,B,hb,hsa.trans ((erase_subset _ _).trans (erase_subset _ _))⟩,?_⟩
  rw [erase_eq_self.mpr hx,erase_eq_self.mpr hy]

variable [Fintype α]

theorem tight_cut_paid (hd : 3 ≤ d) (ht : Tight d F)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hy : y ∈ nbr x F) (hp : TracesPaid d F x y) :
    (cut x y F).card ≤ (cut x y (shadow d F)).card := by
  rcases (twins x y F).eq_empty_or_nonempty with he | hn
  · have hs : (cut x y F).shatterer ⊆ insert ∅ (cut x y (shadow d F)) := by
      intro S hS
      rcases S.eq_empty_or_nonempty with rfl | hne
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (hp _ (mem_shatterer.mp hS) hne)
    have h1 := ((card_le_card_shatterer _).trans (card_le_card hs)).trans (card_insert_le _ _)
    have h2 := two_shadow_twins (by omega) ht hac hl hy
    have h3 := cut_identity hac x y
    have h4 := cut_identity (shadow_ac d F) x y
    have h5 := ht.equal
    rw [he,card_empty] at h3
    omega
  · exact projection_bound_paid hac hv hl hd hp hn

theorem unpaid_witness (hd : 3 ≤ d) (ht : Tight d F)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hy : y ∈ nbr x F) (hbad : (cut x y (shadow d F)).card < (cut x y F).card) :
    ∃ S, (cut x y F).Shatters S ∧ S.Nonempty ∧ S.card < d ∧
      S ∉ cut x y (shadow d F) := by
  have hn : ¬ TracesPaid d F x y := fun hp =>
    hbad.not_ge (tight_cut_paid hd ht hac hv hl hy hp)
  unfold TracesPaid at hn
  push Not at hn
  obtain ⟨S,hs,hne,hn⟩ := hn
  refine ⟨S,hs,hne,?_,hn⟩
  have hle := hs.card_le_vcDim.trans (project_vc (project_vc hv x) y)
  apply lt_of_le_of_ne hle
  intro he
  exact hn (projected_face (mem_shadow.mpr ⟨he,hs.exists_superset⟩))

end VCShadow.Sections
#print axioms VCShadow.Sections.tight_cut_paid
#print axioms VCShadow.Sections.unpaid_witness
