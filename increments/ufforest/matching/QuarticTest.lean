import IntervalTest
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.ComputeDegree

/-!
A finite exact test for the nonnegative quadrant. Inspired by
the discriminant in I. O. Bado, Triangle removal and edge correlations.
The factor 1-X ensures a zero right endpoint even for a constant
strictly negative discriminant. Liuning Peng with OpenAI Codex (GPT-6).
-/
noncomputable section
namespace ForestStability.Interval
open Polynomial Set
open scoped Classical

def disc (a b c : ℝ[X]) : ℝ[X] := (1-X)*(C 4*a*c-b^2)

def Certificate (a b c : ℝ[X]) : Prop :=
  Test a (-1) ∧ Test c (-1) ∧ Test (disc a b c) b

lemma disc_eval (a b c : ℝ[X]) (t : ℝ) :
    (disc a b c).eval t = (1-t)*(4*a.eval t*c.eval t-(b.eval t)^2) := by
  simp [disc]

lemma atOne {p : ℝ[X]} (h : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ p.eval t) : 0 ≤ p.eval 1 := by
  have sub : Ico (0:ℝ) 1 ⊆ {t | 0 ≤ p.eval t} := fun t ht => h t ht
  have cl := closure_minimal sub (isClosed_le continuous_const p.continuous)
  rw [closure_Ico zero_ne_one] at cl
  exact cl (right_mem_Icc.mpr zero_le_one)

lemma plain {p : ℝ[X]} : Test p (-1) ↔ ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ p.eval t := by
  constructor
  · intro h t ht
    exact valid p (-1) (by intro u _ hu; simp at hu) h ⟨ht.1,ht.2.le⟩ (by simp)
  intro h
  exact ⟨atOne h,fun _ => h 0 ⟨le_rfl,zero_lt_one⟩,
    fun t _ lo hi _ => h t ⟨lo.le,hi⟩⟩

theorem compact_test (a b c : ℝ[X]) :
    Certificate a b c ↔
      ∀ t ∈ Ico (0:ℝ) 1, ∀ y : ℝ, 0 ≤ y → 0 ≤ a.eval t*y^2 + b.eval t*y + c.eval t := by
  constructor
  · rintro ⟨ta,tc,td⟩ t ht
    have h₁ := plain.mp ta
    have h₂ := plain.mp tc
    refine (ray _ _ _).mpr ⟨h₁ _ ht,h₂ _ ht,?_⟩
    intro hn
    have bd : ∀ u ∈ Icc (0:ℝ) 1, b.eval u = 0 → 0 ≤ (disc a b c).eval u := by
      intro u hu z
      rw [disc_eval,z,zero_pow (by decide : 2 ≠ 0),sub_zero]
      rcases hu.2.eq_or_lt with e | e
      · rw [e,sub_self,zero_mul]
      have r : u ∈ Ico (0:ℝ) 1 := ⟨hu.1,e⟩
      exact mul_nonneg (sub_nonneg.mpr hu.2)
        (mul_nonneg (mul_nonneg (by norm_num) (h₁ _ r)) (h₂ _ r))
    have v := valid _ _ bd td (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1,ht.2.le⟩) hn
    rw [disc_eval] at v
    exact nonneg_of_mul_nonneg_right v (sub_pos.mpr ht.2)
  intro h
  have s (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) := (ray _ _ _).mp (h t ht)
  refine ⟨plain.mpr (fun t ht => (s t ht).1),plain.mpr (fun t ht => (s t ht).2.1),?_⟩
  have d (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) (neg : b.eval t < 0) :
      0 ≤ (disc a b c).eval t := by
    rw [disc_eval]
    exact mul_nonneg (sub_nonneg.mpr ht.2.le) ((s t ht).2.2 neg)
  exact ⟨by simp [disc],d 0 ⟨le_rfl,zero_lt_one⟩,fun t _ l r => d t ⟨l.le,r⟩⟩

def BiQuad (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ y, ∃ a b c : ℝ, ∀ x, F x y = a*x^2+b*x+c) ∧
  (∀ x, ∃ a b c : ℝ, ∀ y, F x y = a*y^2+b*y+c)

def row (F : ℝ → ℝ → ℝ) (y : ℝ) : ℝ[X] :=
  let f := F 0 y
  let h := (F 2 y - 2*F 1 y + f)/2
  C f*(1-X)^2 + C (F 1 y - f - h)*X*(1-X) + C h*X^2

def leading (F : ℝ → ℝ → ℝ) : ℝ[X] :=
  C (1/2:ℝ)*(row F 2 - C 2*row F 1 + row F 0)

def middle (F : ℝ → ℝ → ℝ) : ℝ[X] := row F 1 - row F 0 - leading F

def GridTest (F : ℝ → ℝ → ℝ) : Prop := Certificate (leading F) (middle F) (row F 0)

theorem bounds (F : ℝ → ℝ → ℝ) :
    (critical (leading F)).card ≤ 1 ∧ (critical (row F 0)).card ≤ 1 ∧
    (critical (disc (leading F) (middle F) (row F 0))).card ≤ 4 := by
  have hr (y : ℝ) : (row F y).natDegree ≤ 2 := by unfold row; dsimp only; compute_degree!
  have ha : (leading F).natDegree ≤ 2 := by
    unfold leading
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    refine natDegree_add_le_of_le (natDegree_sub_le_of_le (n := 2) (hr _) ?_) (hr _)
    exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hr _)
  have hb : (middle F).natDegree ≤ 2 := natDegree_sub_le_of_le
    (natDegree_sub_le_of_le (hr _) (hr _)) ha
  have hd : (disc (leading F) (middle F) (row F 0)).natDegree ≤ 5 := by
    unfold disc
    refine natDegree_mul_le_of_le (m := 1) (n := 4) (by compute_degree!) ?_
    refine natDegree_sub_le_of_le (m := 4) ?_ (natDegree_pow_le_of_le 2 hb)
    refine natDegree_mul_le_of_le (m := 2) (n := 2) ?_ (hr _)
    exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact ha)
  exact ⟨(size _).trans (Nat.sub_le_sub_right ha 1),
    (size _).trans (Nat.sub_le_sub_right (hr 0) 1),(size _).trans (Nat.sub_le_sub_right hd 1)⟩

lemma scaled_row {F : ℝ → ℝ → ℝ} (h : BiQuad F) {t : ℝ} (ht : t < 1) (y : ℝ) :
    (row F y).eval t = (1-t)^2 * F (t/(1-t)) y := by
  obtain ⟨a,b,c,e⟩ := h.1 y
  have ne := (sub_pos.mpr ht).ne'
  simp [row,e]
  field_simp
  ring

lemma scaled {F : ℝ → ℝ → ℝ} (h : BiQuad F) {t : ℝ} (ht : t < 1) (y : ℝ) :
    (leading F).eval t*y^2 + (middle F).eval t*y + (row F 0).eval t =
    (1-t)^2 * F (t/(1-t)) y := by
  obtain ⟨a,b,c,e⟩ := h.2 (t/(1-t))
  simp only [middle,leading,eval_add,eval_mul,eval_sub,eval_C,scaled_row h ht,e]
  ring

theorem grid_iff {F : ℝ → ℝ → ℝ} (h : BiQuad F) :
    GridTest F ↔ ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → 0 ≤ F x y := by
  rw [GridTest,compact_test]
  constructor
  · intro check x hx y hy
    let t := x/(1+x)
    have den : 0 < 1+x := by linarith
    have lo : 0 ≤ t := div_nonneg hx den.le
    have hi : t < 1 := (div_lt_iff₀ den).mpr (by linarith)
    have eq : t/(1-t) = x := by
      rw [div_eq_iff (sub_pos.mpr hi).ne']
      dsimp only [t]
      field_simp
      ring
    have z := check t ⟨lo,hi⟩ y hy
    rw [scaled h hi,eq] at z
    exact nonneg_of_mul_nonneg_right z (pow_pos (sub_pos.mpr hi) _)
  intro sign t ht y hy
  rw [scaled h ht.2]
  exact mul_nonneg (sq_nonneg _) (sign _ (div_nonneg ht.1 (sub_nonneg.mpr ht.2.le)) y hy)

end ForestStability.Interval
