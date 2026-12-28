import CubePivotal
import Mathlib.Tactic.FieldSimp

noncomputable section
open Finset
open scoped Classical
namespace BitEntropy
variable {E ι : Type*} [DecidableEq E] {A : Finset E → Prop}
  {D : ι → Finset E} {B : ι → Finset E → Prop}
  {S : ι → Finset E} {F : Finset E} {L : Finset ι} {i : ι} {r : ℕ}

def valid (F : Finset E) (S : ι → Finset E) (L : Finset ι) :=
  F.powerset.filter (fun x => ∀ i ∈ L, (x ∩ S i).Nonempty)

lemma pow_minus_card (W : Finset E) :
    ((W.powerset.erase ∅).card:ℝ) = (2:ℝ)^W.card-1 := by
  rw [card_erase_of_mem (by simp),card_powerset,Nat.cast_sub (one_le_pow₀ (by decide))]
  push_cast
  rfl

lemma valid_count (hs : ∀ i ∈ L, S i ⊆ F)
    (hw : ∀ i ∈ L, (S i).card = r)
    (hd : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (S i) (S j)) :
    ((valid F S L).card:ℝ) ≤ (2:ℝ)^F.card * ((2^r-1)/2^r)^L.card := by
  induction L using Finset.induction_on generalizing F with
  | empty => simp [valid,card_powerset]
  | @insert i L hi ih =>
    have h₁ : S i ⊆ F := hs i (mem_insert_self _ _)
    have h₂ : (S i).card = r := hw i (mem_insert_self _ _)
    have h₃ (j) (hj : j ∈ L) : Disjoint (S i) (S j) :=
      hd i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; exact hi hj)
    have h₄ (j) (hj : j ∈ L) : S j ⊆ F \ S i := by
      intro a ha
      exact mem_sdiff.mpr ⟨hs j (mem_insert_of_mem hj) ha,
        fun ha' => Finset.disjoint_left.mp (h₃ j hj) ha' ha⟩
    specialize ih h₄ (fun j hj => hw j (mem_insert_of_mem hj))
      (fun j hj k hk => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have hc : (valid F S (insert i L)).card ≤
        (valid (F \ S i) S L ×ˢ ((S i).powerset.erase ∅)).card := by
      apply card_le_card_of_injOn (fun x => (x \ S i,x ∩ S i))
      · intro x hx
        obtain ⟨hf,hh⟩ := mem_filter.mp hx
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
          (sdiff_subset_sdiff (mem_powerset.mp hf) (Subset.refl _)),?_⟩,?_⟩
        · intro j hj
          obtain ⟨a,ha⟩ := hh j (mem_insert_of_mem hj)
          obtain ⟨hx',ha'⟩ := mem_inter.mp ha
          exact ⟨a,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx',
            fun h' => Finset.disjoint_left.mp (h₃ j hj) h' ha'⟩,ha'⟩⟩
        · exact mem_erase.mpr ⟨(hh i (mem_insert_self _ _)).ne_empty,
            mem_powerset.mpr inter_subset_right⟩
      · intro x _ y _ he
        have hl : x \ S i = y \ S i := congrArg Prod.fst he
        have hr' : x ∩ S i = y ∩ S i := congrArg Prod.snd he
        exact (sdiff_union_inter x _).symm.trans
          ((congrArg₂ (· ∪ ·) hl hr').trans (sdiff_union_inter y _))
    rw [card_product] at hc
    have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
    rw [Nat.cast_mul,pow_minus_card,h₂] at hc'
    have he : F.card = (F \ S i).card+r := by
      have hm := card_le_card h₁
      rw [card_sdiff_of_subset h₁]
      omega
    apply le_trans hc'
    apply le_trans (mul_le_mul_of_nonneg_right ih
      (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))))
    rw [card_insert_of_notMem hi,he,pow_add,pow_succ]
    exact le_of_eq (by field_simp)

theorem single_cap (h : Rules A D B) (F : Finset E) (i : ι) :
    ((2:ℝ)^(F ∩ D i).card-1)*cnt F ∅ (B i) ≤ cnt F ∅ A := by
  let U := (F ∩ D i).powerset.erase ∅
  let P := cells F ∅ (B i)
  have hc : (U ×ˢ P).card ≤ (cells F ∅ A).card := by
    apply card_le_card_of_injOn (fun p => p.2 ∪ p.1)
    · rintro ⟨x,z⟩ hx
      obtain ⟨hx,hz⟩ := mem_product.mp hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      obtain ⟨hz,hb⟩ := mem_filter.mp hz
      rw [empty_union] at hb
      have hxs := mem_powerset.mp hx
      obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hne
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hz)
        (hxs.trans inter_subset_left)),?_⟩
      rw [empty_union]
      exact h.mono (insert_subset (mem_union_right _ he) subset_union_left)
        (h.hit (mem_inter.mp (hxs he)).2 hb).2
    · have inverse (p : Finset E × Finset E) (hp : p ∈ U ×ˢ P) :
          ((p.2 ∪ p.1) ∩ D i,(p.2 ∪ p.1) \ D i) = p := by
        obtain ⟨ha,hb⟩ := mem_product.mp hp
        have hleft : p.1 ⊆ D i := (mem_powerset.mp (mem_erase.mp ha).2).trans inter_subset_right
        have hbi := (mem_filter.mp hb).2
        rw [empty_union] at hbi
        have hright := Finset.disjoint_left.mp (away h hbi)
        apply Prod.ext
        · ext a
          simp only [mem_inter,mem_union]
          exact ⟨fun hh => hh.1.resolve_left (fun hz => hright hz hh.2),
            fun hh => ⟨Or.inr hh,hleft hh⟩⟩
        · ext a
          simp only [mem_sdiff,mem_union]
          exact ⟨fun hh => hh.1.resolve_right (fun hx => hh.2 (hleft hx)),
            fun hh => ⟨Or.inl hh,hright hh⟩⟩
      intro p hp q hq he
      exact (inverse p hp).symm.trans
        ((congrArg (fun W => (W ∩ D i,W \ D i)) he).trans (inverse q hq))
  rw [card_product] at hc
  have hh := Nat.cast_le (α := ℝ) |>.mpr hc
  unfold U at hh
  rw [Nat.cast_mul,pow_minus_card] at hh
  exact hh

#print axioms valid_count
#print axioms single_cap
end BitEntropy
