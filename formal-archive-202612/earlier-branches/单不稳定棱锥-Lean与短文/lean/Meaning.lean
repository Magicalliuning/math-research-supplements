import Coordinates
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Pyramid

/-- Coordinates of the centroid specified by the tetrahedral fan. -/
noncomputable def centre (p : Data) (c : Point → Int) : ℝ :=
    (fourMoment p c : ℝ) / (4*(mass p : ℝ))

noncomputable def escape (p : Data) (i j : Nat) : ℝ :=
    ((x (v p i):ℝ) - centre p x) * ((x (v p j):ℝ) - x (v p i)) +
    ((y (v p i):ℝ) - centre p y) * ((y (v p j):ℝ) - y (v p i)) +
    ((z (v p i):ℝ) - centre p z) * ((z (v p j):ℝ) - z (v p i))

def unstable (p : Data) (i : Nat) : Prop :=
    i ≤ n p ∧ ∀ j, j ≤ n p → i ≠ j → escape p i j < 0

theorem centre_value (p : Data) (g : Point) (d : Int) (h : clears p g d = true)
    (c : Point → Int) (hc : c ∈ [x,y,z]) : centre p c = (c g:ℝ)/d := by
  simp only [clears,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have hd : (0:ℝ) < d := by exact_mod_cast h.1.1
  have hm : (0:ℝ) < mass p := by exact_mod_cast h.1.2
  have he : 4*(mass p:ℝ) * (c g:ℝ) = d * (fourMoment p c:ℝ) := by
    exact_mod_cast (h.2 c hc)
  unfold centre
  field_simp
  linarith only [he]

theorem scale_escape (p : Data) (g : Point) (d : Int) (h : clears p g d = true)
    (i j : Nat) : (prod (v p i) (v p j) g d : ℝ) = d * escape p i j := by
  have hh := h
  simp only [clears,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  have hd : (0:ℝ) < d := by exact_mod_cast hh.1.1
  unfold prod escape
  rw [centre_value p g d h x (by simp),centre_value p g d h y (by simp),
      centre_value p g d h z (by simp)]
  push_cast
  field_simp

theorem interpret (p : Data) (g : Point) (d : Int) (root : Nat)
    (h : clears p g d = true) (hs : strict p g d root = true) :
    unstable p root ∧
    (∀ i, i ≤ n p → i ≠ root → ∃ j, j ≤ n p ∧ i ≠ j ∧
       edge p i j = true ∧ 0 < escape p i j) := by
  have hh := h
  simp only [clears,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  have hd : (0:ℝ) < d := by exact_mod_cast hh.1.1
  simp only [strict,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,ids,
    List.mem_range,Nat.lt_succ_iff] at hs
  constructor
  · refine ⟨hs.1,?_⟩
    intro j hj hne
    have hi := hs.2 root hs.1
    simp only [beq_self_eq_true,if_true,List.all_eq_true,List.mem_range,
      Nat.lt_succ_iff,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hi
    have hp : (prod (v p root) (v p j) g d : ℝ) < 0 :=
      by exact_mod_cast (hi j hj).resolve_left hne
    rw [scale_escape p g d h] at hp
    exact neg_of_mul_neg_right hp hd.le
  · intro i hi hi'
    have a := hs.2 i hi
    simp only [beq_iff_eq,hi',if_false,List.any_eq_true,List.mem_range,
      Nat.lt_succ_iff,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨j,hj,he,hp⟩ := a
    have hne : i ≠ j := by
      intro hij
      subst j
      simp [edge] at he
    have hpos : (0:ℝ) < prod (v p i) (v p j) g d := by exact_mod_cast hp
    rw [scale_escape p g d h] at hpos
    exact ⟨j,hj,hne,he,pos_of_mul_pos_right hpos hd.le⟩

theorem only_root (p : Data) (g : Point) (d : Int) (root : Nat)
    (h : clears p g d = true) (hs : strict p g d root = true) :
    ∀ i, unstable p i ↔ i = root := by
  obtain ⟨hr,hb⟩ := interpret p g d root h hs
  intro i
  constructor
  · intro hu
    by_contra he
    obtain ⟨j,hj,hne,_,hp⟩ := hb i hu.1 he
    exact (lt_asymm (hu.2 j hj hne) hp)
  · intro h'; exact h' ▸ hr

theorem base_support (p : Data) (h : isBase p = true) :
    3 ≤ n p ∧ 0 < p.scale ∧ 0 < z p.top ∧
    (∀ i, i < n p → 0 < w p i ∧ ∀ j, j < n p → j ≠ i → j ≠ succ p i →
      0 < across (v p i) (v p (succ p i)) (v p j)) := by
  simp only [isBase, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    rim,List.mem_range,Bool.or_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1.1,h.1.1.2,h.1.2,?_⟩
  intro i hi
  refine ⟨(h.2 i hi).1,?_⟩
  intro j hj hn hm
  exact ((h.2 i hi).2 j hj).resolve_left (fun h' => h'.elim hn hm)

theorem reflected_vertices : n reflected + 1 = 16 ∧ mirror reflected = true ∧
    isBase reflected = true ∧ (∀ i, unstable reflected i ↔ i = 0) :=
  ⟨rfl, mirror16, base16, only_root _ _ _ _ mass16 signs16⟩
theorem independent_vertices : n independent + 1 = 15 ∧
    isBase independent = true ∧ (∀ i, unstable independent i ↔ i = 0) :=
  ⟨rfl, base15, only_root _ _ _ _ mass15 signs15⟩
theorem bereiter_vertices : n prior + 1 = 15 ∧
    isBase prior = true ∧ (∀ i, unstable prior i ↔ i = 10) :=
  ⟨rfl, baseB, only_root _ _ _ _ massB signsB⟩

#print axioms centre_value
#print axioms scale_escape
#print axioms interpret
#print axioms only_root
#print axioms base_support
#print axioms reflected_vertices
#print axioms independent_vertices
#print axioms bereiter_vertices
end Pyramid
