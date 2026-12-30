import Mesh

/-! Mixed product expectations over four local real coordinate vectors.
Checking only diagonal mesh values would not imply the desired sign. -/
noncomputable section
open Set Matrix
open scoped ComplexConjugate
namespace Qutrit

def crossOp (a b c d : Point) : Op :=
  vecMulVec (productVec (vec a) (vec b)) (star (productVec (vec c) (vec d)))

theorem cross_same (a b : Point) :
    crossOp a b a b = outer (productVec (vec a) (vec b)) := rfl

def MeshPass (F : TestFn) (n : ℕ) : Prop :=
  ∀ a ∈ mesh n, ∀ b ∈ mesh n, ∀ c ∈ mesh n, ∀ d ∈ mesh n,
    dist a c ≤ 2 / (n : ℝ) → dist b d ≤ 2 / (n : ℝ) →
    0 ≤ F (crossOp a b c d)

theorem hull_linear (F : TestFn) (P : Point → Op)
    (hP : ∀ a b : Point, ∀ α β : ℝ, P (α • a + β • b) = α • P a + β • P b)
    {s : Set Point} {x : Point} (hx : x ∈ convexHull ℝ s) (hs : ∀ y ∈ s, 0 ≤ F (P y)) :
    0 ≤ F (P x) := by
  have hc : Convex ℝ {z | 0 ≤ F (P z)} := by
    intro a ha b hb α β hα hβ _
    change 0 ≤ F (P (α • a + β • b))
    rw [hP,map_add,map_smul,map_smul]
    exact add_nonneg (mul_nonneg hα ha) (mul_nonneg hβ hb)
  exact convexHull_min (show s ⊆ {z | 0 ≤ F (P z)} from fun y hy => hs y hy) hc hx

theorem grid_diagonal {n : ℕ} (hn : 2 ≤ n) {F : TestFn} (ht : MeshPass F n)
    {a b : Point} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    0 ≤ F (crossOp a b a b) := by
  refine hull_linear F (fun p => crossOp p b a b) ?_ (mesh_cover hn ha) ?_
  · intro p q α β
    ext i j
    simp [crossOp,vecMulVec_apply,vec_add,vec_scale,productVec,Complex.real_smul]; ring
  intro p hp
  refine hull_linear F (fun q => crossOp p q a b) ?_ (mesh_cover hn hb) ?_
  · intro u v α β
    ext i j
    simp [crossOp,vecMulVec_apply,vec_add,vec_scale,productVec,Complex.real_smul]; ring
  intro q hq
  refine hull_linear F (fun r => crossOp p q r b) ?_ (mesh_cover hn ha) ?_
  · intro u v α β
    ext i j
    simp [crossOp,vecMulVec_apply,vec_add,vec_scale,productVec,Complex.real_smul]; ring
  intro r hr
  refine hull_linear F (fun s => crossOp p q r s) ?_ (mesh_cover hn hb) ?_
  · intro u v α β
    ext i j
    simp [crossOp,vecMulVec_apply,vec_add,vec_scale,productVec,Complex.real_smul]; ring
  exact fun s hs => ht p hp.1 q hq.1 r hr.1 s hs.1 (near_dist hp hr) (near_dist hq hs)

theorem mesh_sound {n : ℕ} (hn : 2 ≤ n) {F : TestFn} (ht : MeshPass F n) :
    PositiveOnProducts F := by
  intro a b
  by_cases ha : a = 0
  · have he : productVec a b = 0 := by ext; simp [ha,productVec]
    simp [he,outer]
  by_cases hb : b = 0
  · have he : productVec a b = 0 := by ext; simp [hb,productVec]
    simp [he,outer]
  obtain ⟨p,hp,r,_,rfl⟩ := vec_factor ha
  obtain ⟨q,hq,s,_,rfl⟩ := vec_factor hb
  rw [scale_atom,map_smul]
  exact mul_nonneg (sq_nonneg _) (grid_diagonal hn ht hp hq)

def shifted (V : Frame) (w : Spec) (r : ℝ) : TestFn :=
  pairing (orbit V (fun i => w i - r))

theorem shift_eval {V : Frame} (hv : Unitary V) (w : Spec) (r : ℝ) (M : Op) :
    shifted V w r M = pairing (orbit V w) M - r * tr M := by
  have he : orbit V (fun i => w i - r) = orbit V w - r • (1 : Op) := by
    rw [expansion, expansion]
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, full_frame hv]
  change tr (_ * M) = tr (_ * M) - _
  rw [he, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, map_sub, map_smul,smul_eq_mul]

def GridCert (V : Frame) (w : Spec) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ n : ℕ, 2 ≤ n ∧ MeshPass (shifted V w r) n

theorem grid_strict {V : Frame} {w : Spec} (hg : GridCert V w) : StrictBlock V w := by
  obtain ⟨r,hr,n,hn,ht⟩ := hg
  exact ⟨r,hr,(block_iff V _).mpr (mesh_sound hn ht)⟩

#print axioms grid_strict
end Qutrit
