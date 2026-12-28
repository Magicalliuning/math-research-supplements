import MarkedBonds

/-! Recording the nonroot components outside a marked bond gives a
nonempty subset of at most K-1 components, without losing the bond. -/
noncomputable section
open SimpleGraph Finset FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {X F : Edges n} {s : Fin n} {A S : Set (Fin n)}

def exterior (X : Edges n) (S : Set (Fin n)) :=
  {T ∈ regions X | ¬T ⊆ S}

lemma test_side (h : stable X S) (v : Fin n) :
    side v (g X) ∈ exterior X S ↔ v ∉ S := by
  rw [exterior,mem_filter,and_iff_right (here X v)]
  exact not_congr ⟨fun hs => hs (side_self X v),fun hv _ hw => (h.reach hw).mp hv⟩

def compat (F : Edges n) (s : Fin n) (A : Set (Fin n)) (X : Edges n) :=
  {S ∈ marked F s A | X ⊆ avoid F S}

lemma stable_of_compat (h : S ∈ compat F s A X) : stable X S :=
  stable_of_subset (avoid_ok _ _) (mem_filter.mp h).2

lemma count_compat (X F : Edges n) (s : Fin n) (A : Set (Fin n)) :
    (compat F s A X).card ≤ 2^((regions X).card-1)-1 := by
  let L := (regions X).erase (side s (g X))
  have he : L.card = (regions X).card-1 := card_erase_of_mem (here X s)
  rw [← he,← card_powerset,← card_erase_of_mem (mem_powerset.mpr (empty_subset L))]
  apply card_le_card_of_injOn (exterior X)
  · intro S h
    obtain ⟨hs,⟨t,_,ht⟩,_⟩ := mem_marked.mp (mem_filter.mp h).1
    have hv := stable_of_compat h
    refine mem_erase.mpr ⟨?_,mem_powerset.mpr ?_⟩
    · exact nonempty_iff_ne_empty.mp ⟨_,(test_side hv t).mpr ht⟩
    intro T hT
    exact mem_erase.mpr ⟨fun h' => (test_side hv s).mp (h' ▸ hT) hs,(mem_filter.mp hT).1⟩
  intro S h T h' hst
  ext v
  apply not_iff_not.mp
  rw [← test_side (stable_of_compat h) v,← test_side (stable_of_compat h') v,hst]

lemma copies_count (X F : Edges n) (s : Fin n) (A : Set (Fin n)) :
    copies (marked F s A) (avoid F) X = (compat F s A X).card := by
  have he : (∑ S ∈ marked F s A, if X ⊆ avoid F S then (1:ℝ) else 0)
      = ((compat F s A X).card:ℝ) := by rw [sum_boole]; rfl
  rw [← he]
  apply sum_congr rfl
  intro S _
  by_cases h : X ⊆ avoid F S <;> simp [inside,mark,h]

lemma copies_nn (X F : Edges n) (s : Fin n) (A : Set (Fin n)) :
    0 ≤ copies (marked F s A) (avoid F) X := by rw [copies_count]; positivity

lemma copies_big (X F : Edges n) (s : Fin n) (A : Set (Fin n)) :
    copies (marked F s A) (avoid F) X ≤ (2:ℝ)^(regions X).card := by
  rw [copies_count]
  have hi := (count_compat X F s A).trans ((Nat.sub_le _ _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)))
  exact_mod_cast hi

lemma copies_cover (hc : (g F).Connected) (hx : X ⊆ F) (s : Fin n) (A : Set (Fin n)) :
    mark (misses s A) X ≤ copies (marked F s A) (avoid F) X := by
  unfold mark
  split
  · rename_i h
    obtain ⟨S,hS,hu⟩ := has_bond hc hx h
    have hi : 1 ≤ (compat F s A X).card :=
      card_pos.mpr ⟨S,mem_filter.mpr ⟨hS,hu⟩⟩
    rw [copies_count]
    exact_mod_cast hi
  exact copies_nn _ _ _ _

def exactly_split (s : Fin n) (A : Set (Fin n)) (X : Edges n) :=
  misses s A X ∧ (regions X).card = 2

lemma copies_small (X F : Edges n) (s : Fin n) (A : Set (Fin n)) :
    copies (marked F s A) (avoid F) X * level components (↑(2:ℕ)) X ≤
      mark (exactly_split s A) X := by
  rw [copies_count,level,mark,mark]
  by_cases h : components X ≤ (↑(2:ℕ) : ℝ)
  · rw [if_pos h,mul_one]
    have hk : (regions X).card ≤ 2 := by unfold components at h; exact_mod_cast h
    by_cases hp : (compat F s A X).Nonempty
    · obtain ⟨S,hS⟩ := hp
      have hi := missed_of_bond (mem_filter.mp hS).1 (mem_filter.mp hS).2
      have hh := count_compat X F s A
      obtain ⟨t,_,ht⟩ := (show misses s A X from hi)
      have hn := mt (one_region s X).mp (fun hc => ht (hc s t))
      have hh' : 1 < (regions X).card := by unfold components at hn; exact_mod_cast lt_of_not_ge hn
      have he : (regions X).card = 2 := by omega
      rw [if_pos (show exactly_split s A X from ⟨hi,he⟩)]
      rw [he] at hh
      exact_mod_cast (show (compat F s A X).card ≤ 1 from hh)
    rw [not_nonempty_iff_eq_empty.mp hp,card_empty,Nat.cast_zero]
    split <;> norm_num
  rw [if_neg h,mul_zero]
  split <;> norm_num

#print axioms count_compat
#print axioms copies_cover
#print axioms copies_small
end OMA.S_half_connected_spanning_subgraphs.CutFlower
