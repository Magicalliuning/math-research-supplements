import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto

/-! A cut can be used to lower bound the *total* pivotal probability.
The pivotal configuration need not induce that same cut. -/
noncomputable section
open Finset
open scoped Classical
namespace BitEntropy

variable {E ι : Type*} [DecidableEq E] {A : Finset E → Prop} {D : ι → Finset E}
    {B : ι → Finset E → Prop}

structure Rules (A : Finset E → Prop) (D : ι → Finset E) (B : ι → Finset E → Prop) : Prop where
  mono : Monotone A
  pair : ∀ ⦃i j x⦄, B i x → B j x → i = j
  hit : ∀ ⦃i e x⦄, e ∈ D i → B i x → ¬A x ∧ A (insert e x)
  block : ∀ ⦃i e y⦄, e ∈ D i → A y → (y ∩ D i).Nonempty
  pivotal : ∀ ⦃i e y⦄, e ∈ D i → e ∈ y → A y →
    ∃ z ⊆ y, z \ D i = y \ D i ∧ e ∉ z ∧ ¬A z ∧ A (insert e z)

def cells (R W : Finset E) (P : Finset E → Prop) :=
  R.powerset.filter fun x => P (W ∪ x)
def cnt (R W : Finset E) (P : Finset E → Prop) : ℝ :=
  (cells R W P).card
def pivot (A : Finset E → Prop) (e : E) (x : Finset E) :=
  ¬A x ∧ A (insert e x)

theorem cnt_nonneg (R W : Finset E) (P : Finset E → Prop) : 0 ≤ cnt R W P :=
  Nat.cast_nonneg _

theorem sum_cells (R W : Finset E) (P : Finset E → Prop) :
    cnt R W P = ∑ x ∈ R.powerset, if P (W ∪ x) then (1:ℝ) else 0 := by
  rw [sum_boole]
  rfl

variable {R W : Finset E} {e : E}

theorem cnt_split (W : Finset E) (he : e ∉ R) (P : Finset E → Prop) :
    cnt (insert e R) W P = cnt R W P + cnt R (insert e W) P := by
  have hd : Disjoint R.powerset (R.powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨z, _, rfl⟩ := mem_image.mp hy
    exact he (mem_powerset.mp hx (mem_insert_self _ _))
  have hi : Set.InjOn (insert e) (↑R.powerset : Set (Finset E)) := by
    intro x hx y hy h
    have hx' : e ∉ x := fun h' => he (mem_powerset.mp hx h')
    have hy' : e ∉ y := fun h' => he (mem_powerset.mp hy h')
    have H := congrArg (fun s : Finset E => s.erase e) h
    simpa [hx', hy'] using H
  rw [sum_cells,sum_cells,sum_cells,powerset_insert,sum_union hd,sum_image hi]
  simp only [union_insert,insert_union]

theorem delta (hm : Monotone A) (R W : Finset E) (e : E) :
    cnt R (insert e W) A - cnt R W A = cnt R W (pivot A e) := by
  rw [sum_cells,sum_cells,sum_cells,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [insert_union]
  by_cases h : A (W ∪ x)
  · simp [pivot,h,hm (subset_insert e _) h]
  simp [pivot,h]

theorem away (h : Rules A D B) {i : ι} {x : Finset E} (b : B i x) :
    Disjoint x (D i) := by
  rw [Finset.disjoint_left]
  intro e he hd
  obtain ⟨h₀,h₁⟩ := h.hit hd b
  rw [insert_eq_of_mem he] at h₁
  exact h₀ h₁

theorem no_open (h : Rules A D B) {i : ι} (hd : e ∈ D i) (R W : Finset E) :
    cnt R (insert e W) (B i) = 0 := by
  rw [sum_cells]
  apply sum_eq_zero
  intro x _
  apply if_neg
  intro b
  exact Finset.disjoint_left.mp (away h b) (mem_union_left _ (mem_insert_self _ _)) hd

theorem pivotal_total (h : Rules A D B) [Fintype ι] (R W : Finset E) (e : E) :
    ∑ i with e ∈ D i, cnt R W (B i) ≤ cnt R W (pivot A e) := by
  simp_rw [sum_cells]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases ha : pivot A e (W ∪ x)
  · rw [if_pos ha,sum_boole]
    have le : ((univ.filter fun i => e ∈ D i).filter fun i => B i (W ∪ x)).card ≤ 1 := by
      rw [Finset.card_le_one]
      exact fun i hi j hj => h.pair (mem_filter.mp hi).2 (mem_filter.mp hj).2
    exact_mod_cast le
  · rw [if_neg ha]
    apply le_of_eq
    apply sum_eq_zero
    intro i hi
    exact if_neg (fun hb => ha (h.hit (mem_filter.mp hi).2 hb))

private lemma outside (i : ι) (hW : Disjoint W (D i)) (x : Finset E) :
    (W ∪ x) \ D i = W ∪ (x \ D i) := by
  ext a
  by_cases hw : a ∈ W
  · simp [hw,Finset.disjoint_left.mp hW hw]
  simp [hw]

/-- An injection into (pivotal subconfigurations) × (nonempty subsets
of the remaining cut). This is the cut-dependent counting step. -/
theorem controller (h : Rules A D B) {i : ι} (hd : e ∈ D i) (he : e ∉ R)
    (hW : Disjoint W (D i)) (hR : Disjoint W R) :
    cnt (insert e R) W A ≤
      ((2:ℝ)^((R ∩ D i).card+1)-1)*cnt R W (pivot A e) := by
  let F := insert e R
  let U := (F ∩ D i).powerset.erase ∅
  let J := cells F W A
  let P := cells R W (pivot A e)
  have hw : e ∉ W := fun he' => Finset.disjoint_left.mp hW he' hd
  have dis : Disjoint W F := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    rcases mem_insert.mp ha' with rfl|hr
    · exact hw ha
    · exact Finset.disjoint_left.mp hR ha hr
  have lift (x : Finset E) (hx : x ∈ J) :
      ∃ z, z ∈ P ∧ z \ D i = x \ D i ∧ x ∩ D i ∈ U := by
    obtain ⟨hsub,hc⟩ := mem_filter.mp hx
    have hxf : x ⊆ F := mem_powerset.mp hsub
    have hu : x ∩ D i ∈ U := by
      apply mem_erase.mpr
      refine ⟨?_,mem_powerset.mpr (inter_subset_inter hxf (Subset.refl _))⟩
      obtain ⟨a,ha⟩ := h.block hd hc
      obtain ⟨ha,hd'⟩ := mem_inter.mp ha
      have hx' : a ∈ x := (mem_union.mp ha).resolve_left fun hm =>
        Finset.disjoint_left.mp hW hm hd'
      exact (show (x ∩ D i).Nonempty from ⟨a,mem_inter.mpr ⟨hx',hd'⟩⟩).ne_empty
    have hh : A (W ∪ insert e x) := h.mono (union_subset_union (Subset.refl _)
      (subset_insert e x)) hc
    obtain ⟨z,hz,ho,hn,hnc,hc'⟩ := h.pivotal hd (mem_union_right W (mem_insert_self _ x)) hh
    rw [outside i hW] at ho
    have hzW : W ⊆ z := by
      intro a ha
      have hh' : a ∈ z \ D i := ho.symm ▸ mem_union_left _ ha
      exact (mem_sdiff.mp hh').1
    have hzR : z \ W ⊆ R := by
      intro a ha
      obtain ⟨haz,haw⟩ := mem_sdiff.mp ha
      have hax := (mem_union.mp (hz haz)).resolve_left haw
      have hne : a ≠ e := fun h' => hn (h' ▸ haz)
      have hx' := (mem_insert.mp hax).resolve_left hne
      exact (mem_insert.mp (hxf hx')).resolve_left hne
    refine ⟨z \ W, mem_filter.mpr ⟨mem_powerset.mpr hzR,?_⟩,?_,hu⟩
    · rw [union_sdiff_of_subset hzW]
      exact ⟨hnc,hc'⟩
    · ext a
      have eqv : a ∈ z \ D i ↔ a ∈ W ∪ (insert e x \ D i) := by rw [ho]
      simp only [mem_sdiff,mem_union,mem_insert] at eqv ⊢
      have hw' : a ∈ x → a ∉ W := fun h' h'' => Finset.disjoint_left.mp dis h'' (hxf h')
      have he' : a = e → a ∈ D i := fun h' => h'.symm ▸ hd
      tauto
  choose! f hf using lift
  have hcard : J.card ≤ (U ×ˢ P).card := by
    apply card_le_card_of_injOn (fun x => (x ∩ D i,f x))
    · intro x hx
      exact mem_product.mpr ⟨(hf x hx).2.2,(hf x hx).1⟩
    · intro x hx y hy heq
      have h₁ : x ∩ D i = y ∩ D i := congrArg Prod.fst heq
      have h₂ : f x = f y := congrArg Prod.snd heq
      have h₃ := (hf x hx).2.1
      rw [h₂,(hf y hy).2.1] at h₃
      exact (sdiff_union_inter x (D i)).symm.trans
        ((congrArg₂ (· ∪ ·) h₃.symm h₁).trans (sdiff_union_inter y (D i)))
  have hc : U.card = 2^((R ∩ D i).card+1)-1 := by
    unfold U F
    rw [card_erase_of_mem (by simp),card_powerset,insert_inter_of_mem hd,
      card_insert_of_notMem (by simp [he])]
  rw [card_product,hc] at hcard
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hcard
  rw [Nat.cast_mul,Nat.cast_sub (one_le_pow₀ (by decide)),Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one] at hcast
  exact hcast

#print axioms pivotal_total
#print axioms controller
end BitEntropy
