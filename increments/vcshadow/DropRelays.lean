import LeastAnchor

/-!
# Mandatory transfer of a missing trace

Every chosen group of free incidences must supply a missing pattern
to the negative side. An untouched positive row has the same pattern.
For the group of all free rows any blocker of that untouched row
must introduce a point of the remaining test.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
   {d : ℕ} {x : α} {T P A B : Finset α}

def Absent (F : Finset (Finset α)) (x : α) (T P : Finset α) : Prop :=
  ∀ C ∈ F, x ∉ C → T ∩ C ≠ P

theorem missing_side (hv : F.vcDim ≤ d) (hn : x ∉ T) (hc : T.card = d)
    (ht : (F.memberSubfamily x).Shatters T) :
    ∃ P ⊆ T, Absent F x T P := by
  by_contra! hno
  have hn' : (F.nonMemberSubfamily x).Shatters T := by
    intro P hp
    have hh := hno P hp
    unfold Absent at hh
    push Not at hh
    obtain ⟨C,hC,hxC,he⟩ := hh
    exact ⟨C,mem_nonMemberSubfamily.mpr ⟨hC,hxC⟩,he⟩
  have := ((trace_split hn).mpr ⟨ht,hn'⟩).card_le_vcDim.trans hv
  rw [card_insert_of_notMem hn,hc] at this
  omega

theorem positive_sub (F G : Finset (Finset α)) (x : α) :
    positive F x G ⊆ F.memberSubfamily x := by
  intro U hu
  obtain ⟨hf,hn⟩ := mem_memberSubfamily.mp hu
  exact mem_memberSubfamily.mpr ⟨(mem_sdiff.mp hf).1,hn⟩

theorem Selection.fills (h : Selection F x G) (hn : x ∉ T)
    (hh : (negative F x G).Shatters T) (hp : P ⊆ T) (ha : Absent F x T P) :
    ∃ A ∈ G, T ∩ A = P := by
  obtain ⟨V,hv,he⟩ := hh hp
  rcases mem_union.mp hv with hh' | hh'
  · obtain ⟨hF,hn'⟩ := mem_nonMemberSubfamily.mp hh'
    exact (ha V hF hn' he).elim
  obtain ⟨C,hc,rfl⟩ := mem_image.mp hh'
  refine ⟨C,hc,?_⟩
  have hxc := (h.free _ hc).1
  rw [← he]
  exact (show T ∩ C = T ∩ C.erase x by
    calc
      _ = T ∩ insert x (C.erase x) := by rw [insert_erase hxc]
      _ = _ := inter_insert_of_notMem hn)

theorem Barrier.relay (h : Barrier d F) (hs : Selection F x G) :
    ∃ T P, x ∉ T ∧ T.card = d ∧ P ⊆ T ∧ Absent F x T P ∧
      (positive F x G).Shatters T ∧ (∃ A ∈ G, T ∩ A = P) ∧
      ∃ B ∈ F \ G, x ∈ B ∧ T ∩ B = P := by
  obtain ⟨T,hn,hc,ht,hh⟩ := h.everySelection x G hs
  obtain ⟨P,hp,ha⟩ := missing_side h.vc hn hc (ht.mono_left (positive_sub _ _ _))
  obtain ⟨B,hB,hb⟩ := ht hp
  exact ⟨T,P,hn,hc,hp,ha,ht,hs.fills hn hh hp ha,_,(mem_memberSubfamily.mp hB).1,
    mem_insert_self _ _,(inter_insert_of_notMem hn).trans hb⟩

theorem Barrier.forced_gain (h : Barrier d F) (hx : x ∈ usedPoints F) :
    ∃ T P U, x ∉ T ∧ T.card = d ∧ P ⊂ T ∧ (blocked F x).Shatters T ∧
      U ∈ blocked F x ∧ T ∩ U = P ∧ Absent F x T P ∧
      ∀ B ∈ F, x ∉ B → U ⊆ B → ∃ y ∈ T \ P, y ∈ B \ U := by
  obtain ⟨T,hc,ht⟩ := h.everyPoint x hx
  obtain ⟨R,hr,htr⟩ := ht.exists_superset
  have hn : x ∉ T := fun hh => (mem_blocked.mp hr).2.1 (htr hh)
  obtain ⟨P,hp,ha⟩ := missing_side h.vc hn hc (ht.mono_left blocked_sub)
  obtain ⟨U,hu,he⟩ := ht hp
  have grow (B : Finset α) (hb : B ∈ F) (hxB : x ∉ B) (hub : U ⊆ B) :
      ∃ y ∈ T \ P, y ∈ B \ U := by
    have hsub : P ⊆ T ∩ B := he.symm.subset.trans (inter_subset_inter Subset.rfl hub)
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ T ∩ B ⊆ P from fun hs =>
      ha _ hb hxB (Subset.antisymm hs hsub))
    obtain ⟨hi',hin⟩ := mem_sdiff.mp hi
    obtain ⟨hit,hib⟩ := mem_inter.mp hi'
    exact ⟨i,mem_sdiff.mpr ⟨hit,hin⟩,mem_sdiff.mpr ⟨hib,fun hh =>
      hin (he.subset (mem_inter.mpr ⟨hit,hh⟩))⟩⟩
  obtain ⟨_,_,B,hb,hxB,hub⟩ := mem_blocked.mp hu
  obtain ⟨i,hi,_⟩ := grow B hb hxB hub
  exact ⟨T,P,U,hn,hc,⟨hp,sdiff_nonempty.mp ⟨i,hi⟩⟩,ht,hu,he,ha,grow⟩

end VCShadow.Descent
#print axioms VCShadow.Descent.Barrier.relay
#print axioms VCShadow.Descent.Barrier.forced_gain
