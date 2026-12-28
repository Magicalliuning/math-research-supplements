import DisjointCuts
import FirstSurplus
import SharedPivot

/-! The labels used at the initial bit are exactly the live minimum cuts.
If opening one bit can succeed, two distinct cuts cannot both be missed. -/
noncomputable section
open Finset
open scoped Classical
namespace BitEntropy

variable {E ι : Type*} [DecidableEq E] [Fintype ι] {A : Finset E → Prop}
  {D : ι → Finset E} {B : ι → Finset E → Prop} {F : Finset E} {r : ℕ}

def live (F : Finset E) (D : ι → Finset E) (B : ι → Finset E → Prop) (r : ℕ) :=
  univ.filter (fun i => 0 < cnt F ∅ (B i) ∧ (F ∩ D i).card = r)

def Other (F : Finset E) (D : ι → Finset E) (B : ι → Finset E → Prop) (r : ℕ) : ℝ :=
  ∑ i with i ∉ live F D B r, cnt F ∅ (B i)

def Distinguish (F : Finset E) (A : Finset E → Prop) (D : ι → Finset E)
    (B : ι → Finset E → Prop) : Prop :=
  ∀ i j, 0 < cnt F ∅ (B i) → 0 < cnt F ∅ (B j) → i ≠ j →
    ∀ x ⊆ F, ∀ e, A (insert e x) → (x ∩ D i).Nonempty ∨ (x ∩ D j).Nonempty

def Apart (F : Finset E) (D : ι → Finset E) (B : ι → Finset E → Prop) (r : ℕ) : Prop :=
  ∀ i ∈ live F D B r, ∀ j ∈ live F D B r, i ≠ j → Disjoint (F ∩ D i) (F ∩ D j)

lemma cnt_pos {P : Finset E → Prop} {x : Finset E} (hx : x ⊆ F) (hp : P x) :
    0 < cnt F ∅ P := by
  unfold cnt
  apply Nat.cast_pos.mpr
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_powerset.mpr hx,by rwa [empty_union]⟩⟩

omit [Fintype ι] in
lemma nonempty_cut (hw : Wide F D B r) (hr : 1 ≤ r) (i : ι)
    (hp : 0 < cnt F ∅ (B i)) : ∃ e, e ∈ D i := by
  obtain ⟨e,he⟩ := card_pos.mp (hr.trans (hw i hp))
  exact ⟨e,(mem_inter.mp he).2⟩

lemma hits_live (h : Rules A D B) (hw : Wide F D B r) (hr : 1 ≤ r)
    (hd : Distinguish F A D B) {x : Finset E} (hx : x ⊆ F)
    (ho : A x ∨ ∃ i ∉ live F D B r, B i x) :
    ∀ j ∈ live F D B r, (x ∩ (F ∩ D j)).Nonempty := by
  intro j hj
  have hj' := (mem_filter.mp hj).2.1
  have hu : (x ∩ D j).Nonempty := by
    rcases ho with hc|⟨i,hi,hb⟩
    · obtain ⟨e,he⟩ := nonempty_cut hw hr j hj'
      exact h.block he hc
    · have hp := cnt_pos hx hb
      obtain ⟨e,he⟩ := nonempty_cut hw hr i hp
      have ht := hd i j hp hj' (by rintro rfl; contradiction) x hx e (h.hit he hb).2
      exact ht.resolve_left (fun hh => hh.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (away h hb)))
  obtain ⟨e,he⟩ := hu
  obtain ⟨he₁,he₂⟩ := mem_inter.mp he
  exact ⟨e,mem_inter.mpr ⟨he₁,mem_inter.mpr ⟨hx he₁,he₂⟩⟩⟩

theorem live_bound (h : Rules A D B) (hw : Wide F D B r) (hr : 1 ≤ r)
    (hd : Distinguish F A D B) (ha : Apart F D B r) :
    cnt F ∅ A + Other F D B r ≤
      2^F.card * (((2:ℝ)^r-1)/2^r)^(live F D B r).card := by
  let L := live F D B r
  let S := fun i => F ∩ D i
  have hc := valid_count (F := F) (S := S) (L := L)
    (fun _ _ => inter_subset_left) (fun i hi => (mem_filter.mp hi).2.2) ha
  apply le_trans _ hc
  unfold Other
  simp_rw [sum_cells,empty_union]
  rw [sum_comm (s := univ.filter (fun i => i ∉ live F D B r)),← sum_add_distrib]
  unfold valid
  rw [← sum_boole]
  apply sum_le_sum
  intro x hx
  have hx' := mem_powerset.mp hx
  let U := (univ.filter (fun i => i ∉ live F D B r)).filter fun i => B i x
  rw [sum_boole]
  by_cases he : U.Nonempty
  · obtain ⟨i,hi⟩ := he
    obtain ⟨hi',hb⟩ := mem_filter.mp hi
    have hi'' := (mem_filter.mp hi').2
    have hhit := hits_live h hw hr hd hx' (Or.inr ⟨i,hi'',hb⟩)
    obtain ⟨e,he⟩ := nonempty_cut hw hr i (cnt_pos hx' hb)
    have hle : U.card ≤ 1 := Finset.card_le_one.mpr
      (fun _ hi _ hj => h.pair (mem_filter.mp hi).2 (mem_filter.mp hj).2)
    rw [if_pos hhit,if_neg (h.hit he hb).1,zero_add]
    exact_mod_cast hle
  · change (if A x then (1:ℝ) else 0) + (U.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,add_zero]
    by_cases hxA : A x
    · rw [if_pos hxA,if_pos (hits_live h hw hr hd hx' (Or.inl hxA))]
    rw [if_neg hxA]
    split <;> norm_num

lemma live_cap (h : Rules A D B) (F : Finset E) (r : ℕ) :
    ((2:ℝ)^r-1)*((∑ i, cnt F ∅ (B i))-Other F D B r) ≤
      (live F D B r).card*cnt F ∅ A := by
  let L := live F D B r
  let b := fun i => cnt F ∅ (B i)
  have hh : (∑ i, cnt F ∅ (B i))-Other F D B r = ∑ i ∈ L, b i := by
    unfold Other
    rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ live F D B r) b]
    simp [L,b]
  rw [hh,mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  have hc := single_cap h F i
  rw [(mem_filter.mp hi).2.2] at hc
  exact hc

#print axioms live_bound
#print axioms live_cap
end BitEntropy
