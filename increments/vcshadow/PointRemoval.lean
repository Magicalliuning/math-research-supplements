import TighterSupport
import Mathlib.Data.Fintype.EquivFin

/-!
# Removing unused points without changing the finite test

All transfer lemmas use actual shadows. A complete layer on a proper
support is sent to a complete layer on the image of that support.
-/
namespace VCShadow.Sections
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset (Finset α)} {G : Finset (Finset β)} {f : α ↪ β} {d t : ℕ}

def relabel (f : α ↪ β) (F : Finset (Finset α)) := F.image (Finset.map f)

omit [DecidableEq α] in
theorem relabel_mem {A : Finset α} (ha : A ∈ F) : A.map f ∈ relabel f F :=
  mem_image_of_mem _ ha

omit [DecidableEq α] in
theorem relabel_size (f : α ↪ β) (F : Finset (Finset α)) :
    (relabel f F).card = F.card := card_image_of_injective _ (map_injective _)

omit [DecidableEq α] in
theorem relabel_inside {A : Finset α} {B : Finset β} (h : B ⊆ A.map f) :
    ∃ T ⊆ A, T.map f = B := by
  let T := A.filter fun i => f i ∈ B
  refine ⟨T,filter_subset _ _,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hj).2
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp (h hi)
    exact mem_map_of_mem f (mem_filter.mpr ⟨hj,hi⟩)

theorem relabel_shadow (d : ℕ) (f : α ↪ β) (F : Finset (Finset α)) :
    shadow d (relabel f F) = relabel f (shadow d F) := by
  ext B
  constructor
  · intro hb
    obtain ⟨hc,C,hC,hs⟩ := mem_shadow.mp hb
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hC
    obtain ⟨T,ht,rfl⟩ := relabel_inside hs
    rw [card_map] at hc
    exact relabel_mem (mem_shadow.mpr ⟨hc,A,ha,ht⟩)
  · intro hb
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hb
    obtain ⟨hc,A,ha,hs⟩ := mem_shadow.mp ht
    exact mem_shadow.mpr ⟨by rw [card_map,hc],A.map f,relabel_mem ha,map_subset_map.mpr hs⟩

theorem relabel_vc (hv : (relabel f F).vcDim ≤ d) : F.vcDim ≤ d := by
  apply vc_iff.mpr
  intro S hS
  have hsh : (relabel f F).Shatters (S.map f) := by
    intro T ht
    obtain ⟨U,hu,rfl⟩ := relabel_inside ht
    obtain ⟨A,ha,he⟩ := hS hu
    exact ⟨A.map f,relabel_mem ha,by rw [← map_inter,he]⟩
  have h := hsh.card_le_vcDim.trans hv
  rwa [card_map] at h

omit [DecidableEq α] in
theorem relabel_layer (f : α ↪ β) (h : Layer d F) : Layer d (relabel f F) := by
  obtain ⟨r,Q,hr,hq,rfl⟩ := h
  refine ⟨r,Q.map f,hr,by rw [card_map,hq],?_⟩
  rw [powersetCard_map,map_eq_image]
  rfl

theorem relabel_fail (h : Failure3 (relabel f F)) : Failure3 F := by
  refine ⟨?_,?_,relabel_vc h.vc,?_,?_,fun he => h.not_layer (relabel_layer f he)⟩
  · obtain ⟨B,hb⟩ := h.nonempty
    obtain ⟨A,ha,_⟩ := mem_image.mp hb
    exact ⟨A,ha⟩
  · intro A ha B hb hs
    exact map_injective f (h.ac _ (relabel_mem ha) _ (relabel_mem hb) (map_subset_map.mpr hs))
  · intro A ha
    have hc := h.large _ (relabel_mem ha)
    rwa [card_map] at hc
  · have hbad := h.bad
    rwa [relabel_shadow,relabel_size,relabel_size] at hbad

theorem relabel_used {i : α} : f i ∈ usedPoints (relabel f F) ↔ i ∈ usedPoints F := by
  rw [mem_used,mem_used]
  constructor
  · rintro ⟨B,hb,hib⟩
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
    exact ⟨A,ha,(mem_map' f).mp hib⟩
  · rintro ⟨A,ha,hia⟩
    exact ⟨A.map f,relabel_mem ha,mem_map_of_mem _ hia⟩

theorem relabel_cap (h : HoleCap (relabel f F) t) : HoleCap F t := by
  intro x hx y hy hxy
  apply le_trans _ (h _ (relabel_used.mpr hx) _ (relabel_used.mpr hy) (f.injective.ne hxy))
  rw [← card_map f]
  apply card_le_card
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
  obtain ⟨hu,hax,hay,hn⟩ := in_missing.mp ha
  refine in_missing.mpr ⟨relabel_used.mpr hu,f.injective.ne hax,f.injective.ne hay,?_⟩
  rintro ⟨B,hB,hx',hy',ha'⟩
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
  exact hn ⟨A,hA,(mem_map' f).mp hx',(mem_map' f).mp hy',(mem_map' f).mp ha'⟩

theorem full_representative (F : Finset (Finset α)) :
    ∃ (G : Finset (Finset (Fin (usedPoints F).card))) (f : Fin (usedPoints F).card ↪ α),
      relabel f G = F ∧ usedPoints G = univ := by
  classical
  let U := usedPoints F
  let e := U.equivFin
  let f : Fin U.card ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have hf (i : Fin U.card) : f i ∈ U := (e.symm i).property
  have hon : U ⊆ univ.map f := by
    intro i hi
    exact mem_map.mpr ⟨e ⟨i,hi⟩,mem_univ _,show (e.symm (e ⟨i,hi⟩)).val = i by simp⟩
  let G := univ.filter fun A : Finset (Fin U.card) => A.map f ∈ F
  have he : relabel f G = F := by
    ext A
    constructor
    · intro ha
      obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hb).2
    · intro ha
      obtain ⟨B,_,heq⟩ := relabel_inside ((in_used ha).trans hon)
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,heq.symm ▸ ha⟩,heq⟩
  refine ⟨G,f,he,eq_univ_of_forall ?_⟩
  intro i
  exact (relabel_used (f := f)).mp (by rw [he];exact hf i)

end VCShadow.Sections
