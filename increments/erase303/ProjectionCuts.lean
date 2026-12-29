import Growth
/-!
# Actual dyadic cuts avoiding a boundary at several scales

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Both endpoints are rounded upwards when taking the copied positions. -/
def project (j k : ℕ) := (cut k + (2^j - 1)) / 2^j
def Crosses (j k : ℕ) : Prop :=
  ∃ i, project j k < cut i ∧ cut i < project j (k+1)
def inside (J N : ℕ) := (Finset.range N).filter (fun k => ∀ j ≤ J, ¬Crosses j k)
def atScale (s : ℕ) := Nat.findGreatest (fun n => cut n ≤ 2^s) (2^s)

theorem cut0 : cut 0 = 0 := rfl
theorem cut_le (s : ℕ) : cut (atScale s) ≤ 2^s :=
  Nat.findGreatest_spec (P:=fun n => cut n ≤ 2^s) (Nat.zero_le (2^s)) (by rw [cut0];exact Nat.zero_le _)
theorem cut_ge (s : ℕ) : 2^s < cut (atScale s+1) := by
  by_contra! h
  have e : atScale s+1 ≤ 2^s := (show atScale s+1 ≤ cut (atScale s+1) from longer_tape _).trans h
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest e h)
theorem atScale_mono : Monotone atScale := by
  intro n m h
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact Nat.le_findGreatest ((Nat.findGreatest_le _).trans le) ((cut_le n).trans le)

theorem width_by_index {s k : ℕ} (small : k ≤ 2^s) :
    (W k).length ≤ 2*s+7 := by
  by_contra! h
  let x := (cut k+3)/2
  have left : cut k+1 < 2*x := by unfold x;omega
  have right : 2*(x+(s+1))+1 < cut (k+1) := by rw [add];unfold x;omega
  have q := many left right
  rw [pow_succ'] at q
  have p : 0 < (2:ℕ)^s := by positivity
  omega

theorem linear_cut {s k : ℕ} (h : k ≤ 2^s+1) : cut k ≤ k*(2*s+7) := by
  induction k with
  | zero => simp [cut0]
  | succ k ih =>
    rw [add, Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (width_by_index (by omega))

theorem capacity_scale (s : ℕ) : 2^s < (atScale s+1)*(2*s+7) :=
  (cut_ge s).trans_le (linear_cut (Nat.succ_le_succ (Nat.findGreatest_le _)))

theorem up_iff (j k u : ℕ) : project j k ≤ u ↔ cut k ≤ u*2^j := by
  have p : 0 < 2^j := by positivity
  unfold project
  rw [Nat.div_le_iff_le_mul_add_pred p,mul_comm]
  omega

theorem proj_mono (j : ℕ) : Monotone (project j) := by
  intro m n le
  exact (up_iff _ _ _).mpr ((mono.monotone le).trans ((up_iff _ _ _).mp le_rfl))

theorem proj_zero (k : ℕ) : project 0 k = cut k := by simp [project]
theorem not_cross_zero (k : ℕ) : ¬Crosses 0 k := by
  rintro ⟨i,lo,hi⟩
  rw [proj_zero] at lo hi
  have := mono.lt_iff_lt.mp lo
  have := mono.lt_iff_lt.mp hi
  omega

theorem contain {j k : ℕ} (clean : ¬Crosses j k) :
    ∃ p, cut p ≤ project j k ∧ project j k < cut (p+1) ∧ project j (k+1) ≤ cut (p+1) := by
  obtain ⟨p,lo,hi⟩ := locate (project j k)
  exact ⟨p,lo,hi,le_of_not_gt (fun e => clean ⟨p+1,hi,e⟩)⟩

/-- A different old term boundary is needed for each crossing at a
fixed projection depth. Endpoints themselves do not count as crossings. -/
theorem crossing_count {j s : ℕ} (js : j ≤ s) :
    ((Finset.range (atScale s)).filter (Crosses j)).card ≤ atScale (s-j) := by
  classical
  let U := (Finset.range (atScale s)).filter (Crosses j)
  have data (x : ↥U) : ∃ i, project j x.val < cut i ∧ cut i < project j (x.val+1) :=
    (Finset.mem_filter.mp x.property).2
  choose i h using data
  have bound (x : ↥U) : 1 ≤ i x ∧ i x ≤ atScale (s-j) := by
    have lo := (h x).1
    have pos : 1 ≤ i x := by
      by_contra! a
      rw [show i x=0 by omega,cut0] at lo
      omega
    have lim : project j (atScale s) ≤ 2^(s-j) := by
      rw [up_iff,←pow_add,Nat.sub_add_cancel js];exact cut_le _
    have xl := Finset.mem_range.mp (Finset.mem_filter.mp x.property).1
    have le := ((h x).2.trans_le (proj_mono j (show x.val+1 ≤ atScale s from xl))).le.trans lim
    have ix : i x ≤ cut (i x) := longer_tape _
    exact ⟨pos,Nat.le_findGreatest (ix.trans le) le⟩
  let f (x : ↥U) : Fin (atScale (s-j)) := ⟨i x-1,by have := bound x;omega⟩
  have inj : Function.Injective f := by
    intro x y eq
    have v : i x-1=i y-1 := congrArg Fin.val eq
    have same : i x=i y := by have := bound x;have := bound y;omega
    have ax := h x
    have ay := h y
    rw [same] at ax
    apply Subtype.ext
    rcases lt_trichotomy x.val y.val with l|e|l
    · have z := proj_mono j (show x.val+1 ≤ y.val from l)
      omega
    · exact e
    · have z := proj_mono j (show y.val+1 ≤ x.val from l)
      omega
  simpa only [Fintype.card_coe,Fintype.card_fin,U] using Fintype.card_le_of_injective f inj

theorem survivor_count {J s : ℕ} (js : J ≤ s) :
    atScale s ≤ (inside J (atScale s)).card +
      ∑ j ∈ Finset.range J, atScale (s-(j+1)) := by
  let C (j : ℕ) := (Finset.range (atScale s)).filter (Crosses (j+1))
  have cover : Finset.range (atScale s) ⊆
      inside J (atScale s) ∪ (Finset.range J).biUnion C := by
    intro k hk
    by_cases h : ∀ j ≤ J, ¬Crosses j k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk,h⟩)
    push Not at h
    obtain ⟨_|j,hj,c⟩ := h
    · exact False.elim (not_cross_zero k c)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨hk,c⟩⟩)
  have t := Finset.card_le_card cover
  rw [Finset.card_range] at t
  exact t.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
    ((Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun j hj =>
      crossing_count (by have := Finset.mem_range.mp hj;omega)))) _))
end
end Suffix303
#print axioms Suffix303.survivor_count
