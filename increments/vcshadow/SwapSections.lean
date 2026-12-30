import DimensionTwo

/-!
# Projection and swaps in arbitrary dimension

For antichains, forgetting two coordinates loses precisely the number
of unordered pairs obtained by exchanging those two coordinates. This
applies to the shadow as well. The overlap is a lower-dimensional problem.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k : ℕ} {x y z : α} {A B S : Finset α}

theorem twins_iff (hac : IsAC F) :
    A ∈ twins x y F ↔ x ∉ A ∧ y ∉ A ∧ insert x A ∈ F ∧ insert y A ∈ F ∧ x ≠ y := by
  constructor
  · intro ha
    obtain ⟨hx,hy,h1,h2⟩ := twins_lift hac ha
    have hh := (mem_project.mp (mem_double.mp ha).2.2).1
    exact ⟨hx,hy,h1,h2,fun he => hh (mem_insert.mpr (Or.inl he))⟩
  · rintro ⟨hx,hy,h1,h2,hne⟩
    exact mem_double.mpr ⟨hy,mem_project.mpr ⟨hx,Or.inr h1⟩,
      mem_project.mpr ⟨by simp [hx,hne],Or.inl h2⟩⟩

theorem twins_rank (hac : IsAC F) (hl : Large (k+1) F) (x y : α) :
    Large k (twins x y F) := by
  intro A ha
  obtain ⟨hx,_,hA,_⟩ := twins_lift hac ha
  have h := hl _ hA
  rw [card_insert_of_notMem hx] at h
  omega

theorem cut_identity (hac : IsAC F) (x y : α) :
    (cut x y F).card + (twins x y F).card = F.card :=
  (section_count y (project x F)).trans (ac_project hac x)

theorem shadow_twins (hac : IsAC F) (x y : α) :
    shadow k (twins x y F) ⊆ twins x y (shadow (k+1) F) := by
  intro S hs
  obtain ⟨hc,A,ha,hsa⟩ := mem_shadow.mp hs
  obtain ⟨hx,hy,h1,h2,hne⟩ := (twins_iff hac).mp ha
  have hx' : x ∉ S := fun h => hx (hsa h)
  have hy' : y ∉ S := fun h => hy (hsa h)
  exact (twins_iff (shadow_ac _ _)).mpr ⟨hx',hy',mem_shadow.mpr
    ⟨by rw [card_insert_of_notMem hx',hc],_,h1,insert_subset_insert _ hsa⟩,
    mem_shadow.mpr ⟨by rw [card_insert_of_notMem hy',hc],_,h2,insert_subset_insert _ hsa⟩,hne⟩

def SolvesAt (α : Type*) [DecidableEq α] (d : ℕ) : Prop :=
  ∀ G : Finset (Finset α), G.Nonempty → IsAC G → G.vcDim ≤ d → Large d G →
    G.card ≤ (shadow d G).card ∧ (G.card = (shadow d G).card ↔ Layer d G)

theorem lower_step (h : SolvesAt α k) (hac : IsAC F)
    (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F) (x y : α) :
    (twins x y F).card ≤ (twins x y (shadow (k+1) F)).card := by
  rcases (twins x y F).eq_empty_or_nonempty with he | hn
  · rw [he,card_empty]; exact Nat.zero_le _
  exact (h _ hn (twins_ac hac x y) (double_vc (project_vc hv x) y)
    (twins_rank hac hl x y)).1.trans (card_le_card (shadow_twins hac x y))

theorem shadow_twins_inside (hne : x ≠ y) (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A)
    (hs : S ⊆ A) (hc : S.card = k) (hxs : x ∉ S) (hys : y ∉ S) :
    S ∈ twins x y (shadow (k+1) F) :=
  (twins_iff (shadow_ac _ _)).mpr ⟨hxs,hys,mem_shadow.mpr
    ⟨by rw [card_insert_of_notMem hxs,hc],A,ha,insert_subset_iff.mpr ⟨hx,hs⟩⟩,
    mem_shadow.mpr ⟨by rw [card_insert_of_notMem hys,hc],A,ha,
      insert_subset_iff.mpr ⟨hy,hs⟩⟩,hne⟩

theorem shadow_twins_support (hk : 1 ≤ k) (hl : Large (k+1) F)
    (hne : x ≠ y) (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A)
    (hz : z ∈ A) (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∈ usedPoints (twins x y (shadow (k+1) F)) := by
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
  exact mem_used.mpr ⟨S,shadow_twins_inside hne ha hx hy hsa hsc hnx hny,
    singleton_subset_iff.mp hs⟩

structure ExactSwap (k : ℕ) (F : Finset (Finset α)) (x y : α) : Prop where
  edge : y ∈ nbr x F
  full : Layer k (twins x y F)
  allFaces : shadow k (twins x y F) = twins x y (shadow (k+1) F)

theorem exactSwap_of_cut (hk : 1 ≤ k) (h : SolvesAt α k) (hac : IsAC F)
    (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F) (ht : Tight (k+1) F)
    (hy : y ∈ nbr x F) (he : (cut x y F).card ≤ (cut x y (shadow (k+1) F)).card) :
    ExactSwap k F x y := by
  have h1 := cut_identity hac x y
  have h2 := cut_identity (shadow_ac (k+1) F) x y
  have h3 := ht.equal
  have hge : (twins x y (shadow (k+1) F)).card ≤ (twins x y F).card := by omega
  obtain ⟨hne,A,ha,hxa,hya⟩ := mem_nbr.mp hy
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ {x,y} from fun hs => by
    have := (hl _ ha).trans ((card_le_card hs).trans card_le_two)
    omega)
  obtain ⟨hza,hzn⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at hzn
  obtain ⟨S,hs,_⟩ := mem_used.mp (shadow_twins_support hk hl hne.symm ha hxa hya hza
    hzn.1 hzn.2)
  have hn := card_pos.mp ((card_pos.mpr (show (twins x y (shadow (k+1) F)).Nonempty from
    ⟨S,hs⟩)).trans_le hge)
  obtain ⟨hle,hiff⟩ := h _ hn (twins_ac hac x y) (double_vc (project_vc hv x) y)
    (twins_rank hac hl x y)
  have hsub := shadow_twins (k := k) hac x y
  have := card_le_card hsub
  exact ⟨hy,hiff.mp (by omega),eq_of_subset_of_card_le hsub (hge.trans hle)⟩
end VCShadow.Sections
