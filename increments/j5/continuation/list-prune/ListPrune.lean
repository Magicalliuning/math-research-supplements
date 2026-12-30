import ListOrdered

/-! Remove requirements already covered by the order of the pure
partial-transpose prefix scores. The same order works on both sides
of the switch at the sixth position. -/
noncomputable section
open Set
namespace Qutrit.CommonList

def Below (i j : Fin 8) : Prop :=
  ∀ p : Triple, Ordered p →
    charge 5 6 p i ≤ charge 5 6 p j ∧ charge 6 5 p i ≤ charge 6 5 p j

theorem Below.trans {i j k : Fin 8} (h : Below i j) (g : Below j k) : Below i k :=
  fun p hp => ⟨(h p hp).1.trans (g p hp).1,(h p hp).2.trans (g p hp).2⟩

def paired (i j : Fin 8) : Prop :=
  (i,j) ∈ ([(7,6),(6,0),(6,5),(0,4),(5,4),(4,1),(1,3),(3,2)] : List (Fin 8 × Fin 8))

set_option maxHeartbeats 1000000 in
theorem score_order (i j : Fin 8) (h : paired i j) : Below i j := by
  intro p hp
  have h₀ := hp.1 0
  have h₁ := hp.1 1
  have h₂ := hp.1 2
  have h₃ := mul_nonneg h₀ h₁
  have h₄ := mul_nonneg h₀ h₂
  have h₅ := mul_le_mul_of_nonneg_right hp.2.2 h₂
  have h₆ := mul_le_mul_of_nonneg_right (hp.2.2.trans hp.2.1) h₂
  simp only [paired,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    constructor <;> norm_num [charge,halfForm,step] <;> linarith only [h₃,h₄,h₅,h₆,sq_nonneg (p 1),sq_nonneg (p 2)]

theorem restrict_iff {S T : Mask} {b : Fees} (h : T ⊆ S)
    (hcover : ∀ i ∈ S, i ∉ T → ∃ j ∈ T, Below j i ∧ b i ≤ b j) :
    ValidOn S b ↔ ValidOn T b := by
  refine ⟨fun hu x hx hg => hu x hx (fun i hi => hg i (fun h' => hi (h h'))),?_⟩
  intro hu
  obtain ⟨p,q,hp,hq,hm,hb⟩ := (ordered_dual _ _).mp hu
  refine (ordered_dual _ _).mpr ⟨p,q,hp,hq,hm,?_⟩
  intro i hi
  by_cases ht : i ∈ T
  · exact hb i ht
  obtain ⟨j,hj,hr,hl⟩ := hcover i hi ht
  exact hl.trans ((hb j hj).trans (add_le_add (hr p hp).1 (hr q hq).2))

def without34 : Mask := {i | i ≠ 2 ∧ i ≠ 3}

theorem prune34 {b : Fees} (h₃ : b 2 ≤ b 1) (h₄ : b 3 ≤ b 1) :
    Valid b ↔ ValidOn without34 b := by
  rw [← valid_univ]
  apply restrict_iff (subset_univ _)
  intro i _ hi
  have h : i = 2 ∨ i = 3 := by
    simpa only [without34,mem_setOf,not_and_or,not_not] using hi
  refine ⟨1,by simp [without34],?_⟩
  have he := score_order 1 3 (by unfold paired; decide)
  rcases h with rfl|rfl
  · exact ⟨he.trans (score_order 3 2 (by unfold paired; decide)),h₃⟩
  · exact ⟨he,h₄⟩

theorem prune3 {b : Fees} (h : b 2 ≤ b 3) :
    Valid b ↔ ValidOn {i | i ≠ 2} b := by
  rw [← valid_univ]
  apply restrict_iff (subset_univ _)
  intro i _ hi
  have he : i = 2 := by simpa using hi
  subst i
  exact ⟨3,by decide,score_order 3 2 (by unfold paired; decide),h⟩

theorem prune4 {b : Fees} (h : b 3 ≤ b 1) :
    Valid b ↔ ValidOn {i | i ≠ 3} b := by
  rw [← valid_univ]
  apply restrict_iff (subset_univ _)
  intro i _ hi
  have he : i = 3 := by simpa using hi
  subst i
  exact ⟨1,by decide,score_order 1 3 (by unfold paired; decide),h⟩

#print axioms score_order
#print axioms restrict_iff
#print axioms prune34
#print axioms prune3
#print axioms prune4
end Qutrit.CommonList
