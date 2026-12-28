import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Pyramid
/-- Twice the area and the centroid numerator in a wedge fan. -/
def wedge (b : ℝ) (t : ℝ × ℝ × ℝ) : ℝ := t.1 * (t.2.1 + t.2.2 + b)
def stretch (l : ℝ) (t : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (l^2 * t.1, l * t.2.1, l * t.2.2)

theorem scaled_sum (b l : ℝ) (s : List (ℝ × ℝ × ℝ)) :
    ((s.map (stretch l)).map (wedge b)).sum =
    l^3 * (s.map (wedge b)).sum + b*l^2*(1-l)*(s.map Prod.fst).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold wedge stretch
    simp only
    ring

theorem prefix_tighten (b x y A B P T l : ℝ)
    (hb : 0 < b) (hxy : x < y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl : 0 < l) (hle : l ≤ 1)
    (hp : x+y+b ≤ 0 → P ≤ 0) (ht : 0 < x+y+b → 0 ≤ T)
    (hJ : 0 < P + A*(x+y+b) + T) :
    0 < l^3*P + b*l^2*(1-l)*B + l*A*(l*x+y+b) + T := by
  have h1 := sub_nonneg.mpr hle
  have h2 : 0 ≤ 1-l^3 := by
    have h3 : 0 ≤ (1-l)*(1+l+l^2) := by positivity
    linarith
  have bonus : 0 ≤ b*l^2*(1-l)*B := by positivity
  rcases le_or_gt (x+y+b) 0 with h|h
  · have hx : x ≤ 0 := by linarith
    have hleft := mul_nonpos_of_nonneg_of_nonpos h2 (hp h)
    have hw := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hA h1)
      (add_nonpos h (mul_nonpos_of_nonneg_of_nonpos hl.le hx))
    linarith only [hJ,bonus,hleft,hw]
  · have hx : 0 ≤ (x+y+b)+l*(x+y+b)-x := by
      rcases le_or_gt x 0 with hx|hx <;> linarith [mul_pos hl h]
    have hw := mul_nonneg (mul_nonneg (mul_nonneg hl.le hA) h1) hx
    have hright := mul_nonneg h2 (ht h)
    have hstart := mul_pos (pow_pos hl 3) hJ
    linarith only [hstart,bonus,hw,hright]

private theorem list_nonpos (v : List ℝ) (h : ∀ r ∈ v, r ≤ 0) : v.sum ≤ 0 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.sum_cons]
    exact add_nonpos (h a (by simp)) (ih (fun r hr => h r (by simp [hr])))

theorem tighten_fan (b x y A l t : ℝ) (s u : List (ℝ × ℝ × ℝ))
    (hb : 0 < b) (hxy : x < y) (hA : 0 ≤ A) (hl : 0 < l) (hle : l ≤ 1)
    (hs : ∀ a ∈ s, 0 ≤ a.1 ∧ a.2.1 ≤ x ∧ a.2.2 ≤ x)
    (hu : ∀ a ∈ u, 0 ≤ a.1 ∧ y ≤ a.2.1 ∧ y ≤ a.2.2)
    (ht : 0 ≤ t)
    (hJ : 0 < (s.map (wedge b)).sum + A*(x+y+b) + ((u.map (wedge b)).sum + t)) :
    0 < ((s.map (stretch l)).map (wedge b)).sum + l*A*(l*x+y+b) +
      ((u.map (wedge b)).sum + t) := by
  rw [scaled_sum]
  refine prefix_tighten b x y A _ _ _ l hb hxy hA ?_ hl hle ?_ ?_ hJ
  · apply List.sum_nonneg
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact (hs a ha).1
  · intro hw
    apply list_nonpos
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨ha1,ha2,ha3⟩ := hs a ha
    exact mul_nonpos_of_nonneg_of_nonpos ha1 (show a.2.1+a.2.2+b ≤ 0 by linarith)
  · intro hw
    apply add_nonneg _ ht
    apply List.sum_nonneg
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨ha1,ha2,ha3⟩ := hu a ha
    exact mul_nonneg ha1 (show 0 ≤ a.2.1+a.2.2+b by linarith)
#print axioms scaled_sum
#print axioms prefix_tighten
#print axioms tighten_fan
end Pyramid
