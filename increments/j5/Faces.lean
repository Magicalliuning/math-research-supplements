import Qutrit

/-!
The 1,8 line is the invariant segment in Pei Li and Bang-Hai Wang,
"Absolute PPT Implies Absolute Separability for Two Qutrits", v0.9.0, §3.
We also use the 3,5 line. Its four affected gaps are disjoint from the
three affected gaps on the first line. The proof operates at a fixed frame.
-/
noncomputable section
namespace Qutrit

def edge : Spec := ![1,0,0,0,0,0,0,1,0]
def middle : Spec := ![0,0,1,0,1,0,0,0,0]
def move (x v : Spec) (t : ℝ) : Spec := x + t • v

def EdgeFace (x : Spec) : Prop := x 0 = x 1 ∨ x 6 = x 7 ∨ x 7 = x 8
def MidFace (x : Spec) : Prop := x 1 = x 2 ∨ x 2 = x 3 ∨ x 3 = x 4 ∨ x 4 = x 5
def Corner (x : Spec) : Prop := EdgeFace x ∧ MidFace x

theorem sorted {x : Spec} (h1 : x 1 ≤ x 0) (h2 : x 2 ≤ x 1)
    (h3 : x 3 ≤ x 2) (h4 : x 4 ≤ x 3) (h5 : x 5 ≤ x 4)
    (h6 : x 6 ≤ x 5) (h7 : x 7 ≤ x 6) (h8 : x 8 ≤ x 7) : Antitone x := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

theorem feasible_of_move {x v : Spec} (hx : Feasible x) (t : ℝ)
    (ho : Antitone (move x v t)) (hz : v 8 = 0)
    (ha : H (move x v t) 5 6 = H x 5 6)
    (hb : H (move x v t) 6 5 = H x 6 5) : Feasible (move x v t) := by
  refine ⟨ho, fun i => ?_, ha.symm ▸ hx.2.2.1, hb.symm ▸ hx.2.2.2⟩
  have h : 0 ≤ move x v t 8 := by simpa [move, hz] using hx.2.1 8
  exact h.trans (ho (Fin.le_last i))

theorem edge_step {x : Spec} (hx : Feasible x) (t : ℝ)
    (h1 : x 1 ≤ x 0 + t) (h7 : x 7 + t ≤ x 6) (h8 : x 8 ≤ x 7 + t) :
    Feasible (move x edge t) := by
  apply feasible_of_move hx t _ (by rfl)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H, move, edge]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H, move, edge]
  · apply sorted <;> simp [move, edge]
    · exact h1
    · exact hx.1 (show (1 : Fin 9) ≤ 2 by decide)
    · exact hx.1 (show (2 : Fin 9) ≤ 3 by decide)
    · exact hx.1 (show (3 : Fin 9) ≤ 4 by decide)
    · exact hx.1 (show (4 : Fin 9) ≤ 5 by decide)
    · exact hx.1 (show (5 : Fin 9) ≤ 6 by decide)
    · exact h7
    · exact h8

theorem mid_step {x : Spec} (hx : Feasible x) (t : ℝ)
    (h2 : x 2 + t ≤ x 1) (h3 : x 3 ≤ x 2 + t)
    (h4 : x 4 + t ≤ x 3) (h5 : x 5 ≤ x 4 + t) :
    Feasible (move x middle t) := by
  apply feasible_of_move hx t _ (by rfl)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H, move, middle]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H, move, middle]
  · apply sorted <;> simp [move, middle]
    · exact hx.1 (show (0 : Fin 9) ≤ 1 by decide)
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact hx.1 (show (5 : Fin 9) ≤ 6 by decide)
    · exact hx.1 (show (6 : Fin 9) ≤ 7 by decide)
    · exact hx.1 (show (7 : Fin 9) ≤ 8 by decide)

theorem combine {x v : Spec} {a b : ℝ} {U : Frame} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (l : Sep (orbit U (move x v (-a)))) (r : Sep (orbit U (move x v b))) :
    Sep (orbit U x) := by
  rcases ha.eq_or_lt with h|h
  · simpa [← h, move] using l
  have hp := add_pos_of_pos_of_nonneg h hb
  have he : b • move x v (-a) + a • move x v b = (a+b) • x := by
    funext i
    simp only [move, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hh := Sep.add (Sep.scale hb l) (Sep.scale ha r)
  rw [← orbit_scale, ← orbit_scale, ← orbit_add, he, orbit_scale] at hh
  simpa only [smul_smul, inv_mul_cancel₀ hp.ne', one_smul] using
    Sep.scale (inv_pos.mpr hp).le hh

theorem via_edge {x : Spec} {U : Frame} (hx : Feasible x)
    (h : ∀ y, Feasible y → EdgeFace y → Sep (orbit U y)) :
    Sep (orbit U x) := by
  let a := min (x 0 - x 1) (x 7 - x 8)
  let b := x 6 - x 7
  have ha : 0 ≤ a := le_min (sub_nonneg.mpr (hx.1 (by decide))) (sub_nonneg.mpr (hx.1 (by decide)))
  have hb : 0 ≤ b := sub_nonneg.mpr (hx.1 (by decide))
  have ha1 : a ≤ x 0 - x 1 := min_le_left _ _
  have ha8 : a ≤ x 7 - x 8 := min_le_right _ _
  unfold b at *
  apply combine (v := edge) ha hb
  · apply h _ (edge_step hx _ (by linarith) (by linarith) (by linarith))
    simp [EdgeFace, move, edge]
    rcases min_choice (x 0 - x 1) (x 7 - x 8) with h'|h'
    · left; unfold a; linarith
    · right; right; unfold a; linarith
  · apply h _ (edge_step hx _ (by linarith) (by linarith) (by linarith))
    simp [EdgeFace, move, edge]

theorem via_middle {x : Spec} {U : Frame} (hx : Feasible x) (he : EdgeFace x)
    (h : ∀ y, Feasible y → Corner y → Sep (orbit U y)) :
    Sep (orbit U x) := by
  let a := min (x 2 - x 3) (x 4 - x 5)
  let b := min (x 1 - x 2) (x 3 - x 4)
  have ha : 0 ≤ a := le_min (sub_nonneg.mpr (hx.1 (by decide))) (sub_nonneg.mpr (hx.1 (by decide)))
  have hb : 0 ≤ b := le_min (sub_nonneg.mpr (hx.1 (by decide))) (sub_nonneg.mpr (hx.1 (by decide)))
  have ha3 : a ≤ x 2 - x 3 := min_le_left _ _
  have ha5 : a ≤ x 4 - x 5 := min_le_right _ _
  have hb2 : b ≤ x 1 - x 2 := min_le_left _ _
  have hb4 : b ≤ x 3 - x 4 := min_le_right _ _
  have stay (t : ℝ) : EdgeFace (move x middle t) := by
    simpa [EdgeFace, move, middle] using he
  apply combine (v := middle) ha hb
  · refine h _ (mid_step hx _ (by linarith) (by linarith) (by linarith) (by linarith)) ⟨stay _, ?_⟩
    simp [MidFace, move, middle]
    rcases min_choice (x 2 - x 3) (x 4 - x 5) with h'|h'
    · right; left; unfold a; linarith
    · right; right; right; unfold a; linarith
  · refine h _ (mid_step hx _ (by linarith) (by linarith) (by linarith) (by linarith)) ⟨stay _, ?_⟩
    simp [MidFace, move, middle]
    rcases min_choice (x 1 - x 2) (x 3 - x 4) with h'|h'
    · left; unfold b; linarith
    · right; right; left; unfold b; linarith

theorem three_faces : Problem ↔ OnFace EdgeFace := by
  refine ⟨fun h x hx _ => homogeneous.mp h x hx, fun h => homogeneous.mpr ?_⟩
  intro x hx U hu
  exact via_edge hx fun y hy he => h y hy he U hu

theorem corners : Problem ↔ OnFace Corner := by
  refine ⟨fun h x hx _ => homogeneous.mp h x hx, fun h => three_faces.mpr ?_⟩
  intro x hx he U hu
  exact via_middle hx he fun y hy hc => h y hy hc U hu

#print axioms three_faces
#print axioms corners
end Qutrit
