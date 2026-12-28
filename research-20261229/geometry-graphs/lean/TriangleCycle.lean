import FanPoints
import TetraIntegral

/-! Dual inequalities witnessed by triangles with common barycentric weights. -/
noncomputable section
open Set
namespace SquareFan

def face (g : Plane → ℝ) (x p q : Plane) : Func3 := fun u v w => g (blend x p q u v w)
def T (g : Plane → ℝ) (x p q : Plane) := tri (face g x p q)

variable {g : Plane → ℝ} {x p q r : Plane} {m : ℝ}

lemma face_cont (hg : Continuous g) (x p q : Plane) : Reg3 (face g x p q) := by
  unfold Reg3 face blend
  fun_prop

lemma T_flip (g : Plane → ℝ) (x p q : Plane) : T g x q p = T g x p q := by
  refine Eq.trans ?_ (tri_swap (face g x p q))
  apply tri_congr
  intro u v w _ _ _ _
  simp only [face,blend,add_comm (u • p)]

lemma T_rot (hg : Continuous g) (x p q : Plane) : T g p q x = T g x p q := by
  refine Eq.trans ?_ (tri_cycle (face_cont hg x p q))
  apply tri_congr
  intro u v w _ _ _ _
  unfold face blend
  rw [add_assoc,add_comm (u • x)]

lemma cycle_test (hg : Continuous g) (hx : x ∈ Q) (h : Test x g m)
    (hp : p ∈ Q) (hq : q ∈ Q) (hr : r ∈ Q) :
    3*m ≤ T g x p (-q) + T g x q (-r) + T g x r (-p) := by
  let F := face g x p (-q)
  let G := face g x q (-r)
  let H := face g x r (-p)
  have hf : Reg3 F := face_cont hg _ _ _
  have hh : Reg3 H := face_cont hg _ _ _
  have hj : Reg3 G := face_cont hg _ _ _
  have hG : Reg3 (fun u v w => G w u v) :=
    hj.comp (show Continuous (fun z : ℝ × ℝ × ℝ => (z.2.2,z.1,z.2.1)) by fun_prop)
  have hH : Reg3 (fun u v w => H v w u) :=
    hh.comp (show Continuous (fun z : ℝ × ℝ × ℝ => (z.2.1,z.2.2,z.1)) by fun_prop)
  change 3*m ≤ tri F + tri G + tri H
  rw [← tri_inv hj,← tri_cycle hh,← tri_add hf hG,
    ← tri_add (f := fun u v w => F u v w + G w u v) (hf.add hG) hH]
  refine le_trans (le_of_eq (tri_const (3*m)).symm) ?_
  apply tri_mono (f := fun _ _ _ => 3*m) continuous_const
    (show Reg3 (fun u v w => F u v w + G w u v + H v w u) from (hf.add hG).add hH)
  intro u v w hu hv hw hs
  exact h _ (blend_in hx hp (Q_neg hq) hu hv hw hs)
    _ (blend_in hx hq (Q_neg hr) hw hu hv (by linarith only [hs]))
    _ (blend_in hx hr (Q_neg hp) hv hw hu (by linarith only [hs]))
    (cyclic_sum x p q r u v w hs)

lemma diagonal_test (hg : Continuous g) (hx : x ∈ Q) (h : Test x g m) (hp : p ∈ Q) :
    m ≤ T g x p (-p) := by
  linarith only [cycle_test hg hx h hp hp hp]

lemma edges_test (hg : Continuous g) (hx : x ∈ Q) (h : Test x g m)
    (hp : p ∈ Q) (hq : q ∈ Q) :
    3*m ≤ T g x p q + T g x (-p) (-q) + T g x p (-p) := by
  have hh := cycle_test hg hx h hp hp (Q_neg hq)
  rw [neg_neg,T_flip g x (-p) (-q)] at hh
  linarith only [hh]

#print axioms cycle_test
end SquareFan
