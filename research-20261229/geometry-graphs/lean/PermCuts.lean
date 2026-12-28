import CutBridge

/-! A graph-level exact inclusion-exclusion identity. The indexing
objects are families of cuts, avoiding a separate enumeration of partitions. -/
noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.PermutationCore

variable {n : ℕ}

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Part (n : ℕ) := Finset (Finset (Fin n))

def cuts (r : Fin n) : Part n :=
  univ.filter (fun S => S.Nonempty ∧ r ∉ S)

def closed (H : Graph n) (S : Finset (Fin n)) :=
  ∀ i j, H.Adj i j → (i ∈ S ↔ j ∈ S)

def same (P : Part n) (i j : Fin n) := ∀ S ∈ P, i ∈ S ↔ j ∈ S

def cap (P : Part n) : Graph n where
  Adj i j := i ≠ j ∧ same P i j
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun S hs => (h.2 S hs).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma le_cap (H : Graph n) (P : Part n) :
    H ≤ cap P ↔ ∀ S ∈ P, closed H S := by
  constructor
  · exact fun h S hS i j e => (h e).2 S hS
  · exact fun h _ _ e => ⟨e.ne, fun S hS => h S hS _ _ e⟩

theorem connected_iff (r : Fin n) (H : Graph n) :
    H.Connected ↔ ∀ S ∈ cuts r, ¬closed H S := by
  constructor
  · intro hc S hS hclosed
    obtain ⟨_,⟨i,hi⟩,hr⟩ := mem_filter.mp hS
    exact hr ((CutFlower.reach_prop (· ∈ S) hclosed (hc.preconnected r i)).mpr hi)
  · intro h
    rw [connected_iff_exists_forall_reachable]
    refine ⟨r,?_⟩
    intro v
    by_contra hv
    let S : Finset (Fin n) := univ.filter fun i => ¬H.Reachable r i
    have hs (i) : i ∈ S ↔ ¬H.Reachable r i := by simp [S]
    have hS : S ∈ cuts r := mem_filter.mpr
      ⟨mem_univ _,⟨v,(hs v).mpr hv⟩,fun hr => (hs r).mp hr (Reachable.refl _)⟩
    apply h S hS
    intro i j he
    rw [hs,hs]
    exact not_congr ⟨fun hx => hx.trans he.reachable,fun hx => hx.trans he.symm.reachable⟩

theorem indicator (r : Fin n) (H : Graph n) :
    (if H.Connected then (1:ℤ) else 0) =
      ∑ P ∈ (cuts r).powerset, if H ≤ cap P then (-1:ℤ)^P.card else 0 := by
  let f := fun S => if closed H S then (-1:ℤ) else 0
  have hi : (if H.Connected then (1:ℤ) else 0) = ∏ S ∈ cuts r, (f S+1) := by
    by_cases h : H.Connected
    · rw [if_pos h]
      symm
      exact prod_eq_one fun S hs => by simp [f,(connected_iff r H).mp h S hs]
    rw [if_neg h]
    rw [connected_iff r H] at h
    push Not at h
    obtain ⟨S,hS,he⟩ := h
    exact (prod_eq_zero hS (by simp [f,he])).symm
  rw [hi,prod_add]
  refine sum_congr rfl fun P _ => ?_
  rw [prod_const_one,mul_one,le_cap]
  by_cases hp : ∀ S ∈ P, closed H S
  · rw [if_pos hp,←prod_const]
    exact prod_congr rfl fun S hs => if_pos (hp S hs)
  rw [if_neg hp]
  push Not at hp
  obtain ⟨S,hS,he⟩ := hp
  exact prod_eq_zero hS (if_neg he)

lemma card_as_sum {α : Type} [Fintype α] (p : α → Prop) :
    (({x | p x} : Set α).ncard : ℤ) = ∑ x : α, if p x then (1:ℤ) else 0 := by
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,←Set.ncard_coe_finset]
  congr 2
  ext i
  simp

def term (G : Graph n) (P : Part n) : ℤ :=
  (-1:ℤ)^P.card * 2^(G ⊓ cap P).edgeSet.ncard

theorem cut_formula (r : Fin n) (G : Graph n) :
    (connectingCount G : ℤ) = ∑ P ∈ (cuts r).powerset, term G P := by
  let _ : Fintype (Graph n) := Fintype.ofFinite _
  have hi (H : Graph n) :
      (if H ≤ G ∧ H.Connected then (1:ℤ) else 0) =
        ∑ P ∈ (cuts r).powerset, if H ≤ G ⊓ cap P then (-1:ℤ)^P.card else 0 := by
    by_cases h : H ≤ G
    · simpa only [le_inf_iff,h,true_and] using indicator r H
    simp [le_inf_iff,h]
  unfold connectingCount
  rw [card_as_sum]
  simp only [hi]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  have h : (2:ℤ)^(G ⊓ cap P).edgeSet.ncard =
      (({H | H ≤ G ⊓ cap P} : Set (Graph n)).ncard : ℤ) := by
    rw [all_count]
    simp
  rw [term,h,card_as_sum,mul_sum]
  apply sum_congr rfl
  intro H _
  split <;> simp

#print axioms indicator
#print axioms cut_formula
end OMA.S_half_connected_spanning_subgraphs.PermutationCore
