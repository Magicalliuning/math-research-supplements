import CoreCounting

/-!
# Pair expenses under a weighted upper-row count

Assume each larger row is charged one, plus one additional unit if it
is larger than m+1. At a weak overflow under the stated budget every
pair inside a larger row has a projection obstruction avoiding it.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {m k : ℕ} {A Q R : Finset α} {x y : α}

structure Light (k m : ℕ) (F : Finset (Finset α)) : Prop where
  two : 2 ≤ k
  room : k+1 < m
  ac : IsAC F
  vc : F.vcDim ≤ k+1
  minimum : ∀ A ∈ F, m ≤ A.card
  budget : charge m F ≤ 2*m+2
  many : m+2 < (upper m F).card
  bad : (shadow (k+1) F).card ≤ F.card

theorem Light.avoid (h : Light k m F)
    (ha : A ∈ upper m F) (hx : x ∈ A) (hy : y ∈ A) (hn : x ≠ y) :
    ∃ Q, x ∉ Q ∧ y ∉ Q ∧ TallCore m F Q := by
  have hk := h.two
  have hm := h.room
  have hu := h.budget
  unfold charge at hu
  have hl : Large (k+1) F := fun B hb => hm.trans_le (h.minimum B hb)
  have hbad : (cut x y (shadow (k+1) F)).card < (cut x y F).card := by
    by_contra! hc
    have hne := mem_nbr.mpr ⟨hn.symm,A,(upper_iff.mp ha).1,hx,hy⟩
    have ht := count_upper_twins (m := m) h.ac x y
    have hlow := few_above_two (by omega : 1 ≤ k) (by omega : k < m-1)
      (F := twins x y F)
    have he := exact_of_local (by omega : 1 ≤ k) h.ac hl h.bad hne hc
      (fun hnon => hlow hnon (twins_ac h.ac x y) (double_vc (project_vc h.vc x) y)
        (lower_minimum h.ac h.minimum x y) (by omega))
    have ha' := (upper_iff.mp ha).2
    have h1 := exchange_cost he (by omega) h.ac hl ha hx hy
    have h2 := choose_floor (by omega : 1 ≤ k) (by omega : 1+k ≤ A.card-1+k)
    rw [Nat.choose_one_right] at h2
    omega
  rw [cut_as_trace,cut_as_trace] at hbad
  obtain ⟨Q,hq,hc,_⟩ := excess_core hm.le h.vc h.minimum hbad
  exact ⟨Q,fun hi => notMem_erase _ _ (mem_erase.mp (hq hi)).2,
    fun hi => notMem_erase _ _ (hq hi),hc⟩

theorem Light.avoid_pair (h : Light k m F) (hr : R.card = 2)
    (hn : (through m F R).Nonempty) : ∃ P, Disjoint R P ∧ TallCore m F P := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hr
  obtain ⟨A,ha⟩ := hn
  obtain ⟨hu,hs⟩ := mem_filter.mp ha
  obtain ⟨hx,hy⟩ := insert_subset_iff.mp hs
  obtain ⟨P,hx',hy',hc⟩ := h.avoid hu hx (singleton_subset_iff.mp hy) hxy
  exact ⟨P,by simp [disjoint_insert_left,hx',hy'],hc⟩

theorem Light.smallest (h : Light k m F) :
    ∃ Q, TallCore m F Q ∧ Q.card = m+1 ∧
      ∀ R : Finset α, R.card = 2 → (through m F R).card ≤ m := by
  classical
  have hm := h.room
  have hk := h.two
  have hu := h.budget
  have hn := h.many
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < (upper m F).card by omega)
  have hc := (upper_iff.mp ha).2
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨P,_,_,hp⟩ := h.avoid ha hx hy hxy
  let G := univ.filter (TallCore m F)
  obtain ⟨Q,hq,hmin⟩ := G.exists_min_image card ⟨P,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  have hQ := (mem_filter.mp hq).2
  have hlarge := hQ.large
  have hcq : Q.card+1 ≤ charge m F := by
    unfold charge
    exact (hQ.count h.ac).trans (Nat.le_add_right _ _)
  let b := charge m F - (Q.card+1)
  have hb (R : Finset α) (hr : R.card = 2) : (through m F R).card ≤ b := by
    rcases (through m F R).eq_empty_or_nonempty with he | hne
    · rw [he,card_empty];omega
    obtain ⟨L,hd,hl⟩ := h.avoid_pair hr hne
    have hcost := hl.incompatible h.ac hr hd
    have := hmin L (mem_filter.mpr ⟨mem_univ _,hl⟩)
    unfold b
    omega
  have hcount := hQ.pair_counting h.ac (b := b)
    (fun R hr => hb R (mem_powersetCard.mp hr).2)
  obtain ⟨hsize,he⟩ := pair_numeric (by omega) hlarge (by unfold b;omega) hcount
  exact ⟨Q,hQ,hsize,fun R hr => (hb R hr).trans he.le⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Light.avoid
#print axioms VCShadow.FieldProof.Light.smallest
