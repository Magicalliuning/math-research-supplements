import CoreRank

/-!
# Counting the larger exchanges with both lifts

If fewer than twice as many members are available as the lower
obstruction requires, every exchange family satisfies the conjecture.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {m k d : ℕ} {x y : α}

theorem count_upper_twins (hac : IsAC F) (x y : α) :
    2 * (upper (m-1) (twins x y F)).card ≤ (upper m F).card := by
  let G := upper (m-1) (twins x y F)
  have ht (A : Finset α) (ha : A ∈ G) : A ∈ twins x y F := (upper_iff.mp ha).1
  have hx (A : Finset α) (ha : A ∈ G) := (twins_lift hac (ht A ha)).1
  have hy (A : Finset α) (ha : A ∈ G) := (twins_lift hac (ht A ha)).2.1
  have lift (i : α) (hn : ∀ A ∈ G, i ∉ A) (hf : ∀ A ∈ G, insert i A ∈ F) :
      (G.image (insert i)).card = G.card ∧ G.image (insert i) ⊆ upper m F := by
    constructor
    · apply card_image_of_injOn
      intro A ha B hb he
      have hh := congrArg (fun T : Finset α => T.erase i) he
      simpa only [erase_insert (hn A ha),erase_insert (hn B hb)] using hh
    intro U hu
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
    exact upper_iff.mpr ⟨hf A ha,by
      rw [card_insert_of_notMem (hn _ ha)]
      have := (upper_iff.mp ha).2
      omega⟩
  obtain ⟨hc1,h1⟩ := lift x hx (fun A ha => (twins_lift hac (ht A ha)).2.2.1)
  obtain ⟨hc2,h2⟩ := lift y hy (fun A ha => (twins_lift hac (ht A ha)).2.2.2)
  have hd : Disjoint (G.image (insert x)) (G.image (insert y)) := by
    refine disjoint_left.mpr ?_
    intro U hu hv
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨B,hb,he⟩ := mem_image.mp hv
    have hxy := ((twins_iff hac).mp (ht A ha)).2.2.2.2
    exact hx B hb ((mem_insert.mp (he.symm.subset (mem_insert_self _ _))).resolve_left hxy)
  have hle := card_le_card (union_subset h1 h2)
  rw [card_union_of_disjoint hd,hc1,hc2,← two_mul] at hle
  exact hle

theorem few_lower [Fintype α] (hk : 1 ≤ k) (hdm : k+1 < m)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hm : ∀ A ∈ F, m ≤ A.card)
    (hu : (upper m F).card < 2*(m+1)) (hne : (twins x y F).Nonempty) :
    (twins x y F).card ≤ (shadow k (twins x y F)).card ∧
      ((twins x y F).card = (shadow k (twins x y F)).card ↔ Layer k (twins x y F)) := by
  have hh := count_upper_twins (m := m) hac x y
  exact few_above_shadow hk (by omega : k < m-1) hne (twins_ac hac x y)
    (double_vc (project_vc hv x) y) (lower_minimum hac hm x y) (by omega)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.count_upper_twins
#print axioms VCShadow.FieldProof.few_lower
