import TraceTransfer
import SwapSections

/-!
# Coherent weights on the actual faces

For each member A and each face S in it, the weights on the d-faces
between S and A sum to the weight of S. Restricting to the faces
through one endpoint gives the same equations on an exchange family.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {c : Finset α → K} {d k : ℕ} {x : α}

def Coherent (d : ℕ) (F : Finset (Finset α)) (c : Finset α → K) : Prop :=
  (∀ S : Finset α, S.card ≤ d → c S ≠ 0) ∧
  ∀ A ∈ F, ∀ S ⊆ A, S.card ≤ d →
    (∑ T ∈ univ.filter (fun T : shadow d F => S ⊆ T.val ∧ T.val ⊆ A), c T.val) = c S

theorem Coherent.transfer (h : Coherent d F c) :
    Transfer d F (shadow d F) c := by
  refine ⟨h.1,?_⟩
  intro A ha
  refine ⟨fun T => if T.val ⊆ A then c T.val else 0,?_⟩
  intro S hs
  have hi (U : shadow d F) :
      (if S ⊆ U.val then if U.val ⊆ A then c U.val else 0 else 0) =
      (if S ⊆ U.val ∧ U.val ⊆ A then c U.val else 0) := by
    by_cases hh : S ⊆ U.val <;> simp [hh]
  unfold moment
  simp_rw [hi]
  by_cases hsa : S ⊆ A
  · rw [← sum_filter,h.2 A ha S hsa hs,if_pos hsa]
  rw [if_neg hsa]
  exact sum_eq_zero fun _ _ => if_neg fun hh => hsa (hh.1.trans hh.2)

theorem Transfer.coherent (h : Transfer d F (shadow d F) c) :
    Coherent d F c := by
  refine ⟨h.nz,?_⟩
  intro A ha S hsa hs
  obtain ⟨v,hv⟩ := h.rows A ha
  have he (T : shadow d F) : v T = if T.val ⊆ A then c T.val else 0 :=
    (moment_member v (shadow_ac _ _) T).symm.trans (hv _ (mem_shadow.mp T.property).1.le)
  have hh := hv S hs
  rw [if_pos hsa] at hh
  refine Eq.trans ?_ hh
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro T _
  by_cases hst : S ⊆ T.val <;> simp [hst,he T]

theorem Coherent.strip {G : Finset (Finset α)} (h : Coherent (k+1) F c)
    (hg : ∀ A ∈ G, x ∉ A ∧ insert x A ∈ F) :
    Coherent k G (fun S => c (insert x S)) := by
  refine ⟨fun S hs => h.1 _ ((card_insert_le _ _).trans (by omega)),?_⟩
  intro A ha S hsa hs
  obtain ⟨hxa,hax⟩ := hg _ ha
  have hxs : x ∉ S := fun hx => hxa (hsa hx)
  have he := h.2 _ hax _ (insert_subset_insert x hsa)
    (by rw [card_insert_of_notMem hxs];omega)
  refine Eq.trans ?_ he
  let D := shadow k G
  let H := shadow (k+1) F
  let L := univ.filter (fun T : D => S ⊆ T.val ∧ T.val ⊆ A)
  let R := univ.filter (fun U : H => insert x S ⊆ U.val ∧ U.val ⊆ insert x A)
  have hx (T : D) (ht : T ∈ L) : x ∉ T.val := fun hh =>
    hxa ((mem_filter.mp ht).2.2 hh)
  have ht (T : D) (ht : T ∈ L) : insert x T.val ∈ H :=
    mem_shadow.mpr ⟨by rw [card_insert_of_notMem (hx T ht),(mem_shadow.mp T.property).1],
      _,hax,insert_subset_insert _ (mem_filter.mp ht).2.2⟩
  have hi (U : H) (hu : U ∈ R) : x ∈ U.val :=
    (mem_filter.mp hu).2.1 (mem_insert_self _ _)
  have huA (U : H) (hu : U ∈ R) : U.val.erase x ⊆ A :=
    fun _ hh => (mem_insert.mp ((mem_filter.mp hu).2.2 (mem_erase.mp hh).2)).resolve_left
      (mem_erase.mp hh).1
  have hu (U : H) (hu : U ∈ R) : U.val.erase x ∈ D :=
    mem_shadow.mpr ⟨by rw [card_erase_of_mem (hi U hu),(mem_shadow.mp U.property).1];omega,
      A,ha,huA U hu⟩
  refine sum_bij' (s := L) (t := R)
    (fun T hT => ⟨_,ht T hT⟩) (fun U hU => ⟨_,hu U hU⟩) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨_,hst,hta⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨mem_univ _,insert_subset_insert _ hst,insert_subset_insert _ hta⟩
  · intro U hU
    have hsu : S ⊆ U.val := (subset_insert _ _).trans (mem_filter.mp hU).2.1
    exact mem_filter.mpr ⟨mem_univ _,subset_erase.mpr ⟨hsu,hxs⟩,huA U hU⟩
  · intro T hT
    exact Subtype.ext (erase_insert (hx T hT))
  · intro U hU
    exact Subtype.ext (insert_erase (hi U hU))
  · intro T _
    rfl

theorem Coherent.exchange (h : Coherent (k+1) F c) (hac : IsAC F) (x y : α) :
    Coherent k (twins x y F) (fun S => c (insert x S)) := by
  apply h.strip
  intro A ha
  obtain ⟨hx,_,hax,_⟩ := twins_lift hac ha
  exact ⟨hx,hax⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Coherent.strip
#print axioms VCShadow.FieldProof.Coherent.transfer
#print axioms VCShadow.FieldProof.Coherent.exchange
