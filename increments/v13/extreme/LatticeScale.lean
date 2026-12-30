import VertexGrid
import Exact

/-! Clear the lattice denominator on the whole body, including its centroid. -/
open V13.Tet
namespace V13.Orbit.Motion

variable {N : ℕ} {ι : Type} {r : ι}

def actual (a : Lattice ι N) (i : ι) : P :=
  ⟨(a i 0).val - (N:ℤ),(a i 1).val - (N:ℤ),(a i 2).val - (N:ℤ)⟩

def anchors [Fintype ι] (a : Lattice ι N) (r : ι) : Bool :=
  decide ((∀ j, (a r j).val=N) ∧ ∀ k : Fin 3, ∃ i, ∀ j,
    (a i j).val = if j=k then 2*N else N)

theorem gridZero (p : 0 < N) (m : Fin (2*N+1)) : pointAt N m = 0 ↔ m.val=N := by
  have n : (0:ℝ) < N := by exact_mod_cast p
  unfold pointAt
  rw [div_eq_zero_iff,sub_eq_zero,Nat.cast_inj]
  simp [n.ne']

theorem gridOne (p : 0 < N) (m : Fin (2*N+1)) : pointAt N m = 1 ↔ m.val=2*N := by
  have n : (0:ℝ) < N := by exact_mod_cast p
  unfold pointAt
  rw [div_eq_iff n.ne',one_mul,← Nat.cast_inj (R:=ℝ) (m:=m.val) (n:=2*N)]
  push_cast
  constructor <;> intro h <;> linarith

theorem anchors_iff [Fintype ι] (p : 0 < N) (a : Lattice ι N) (r : ι) :
    anchors a r = true ↔ box (decode a) r := by
  have eq0 : decode a r = 0 ↔ ∀ j, (a r j).val=N := by
    constructor
    · intro h j
      apply (gridZero p _).mp
      change decode a r j = 0
      rw [h];rfl
    intro h
    ext j
    exact (gridZero p _).mpr (h j)
  have eq1 (i : ι) (k : Fin 3) :
      decode a i = axis k ↔ ∀ j, (a i j).val = if j=k then 2*N else N := by
    have e (j) : decode a i j = axis k j ↔
        (a i j).val = if j=k then 2*N else N := by
      change pointAt N (a i j) = (Pi.single k (1:ℝ) : Fin 3 → ℝ) j ↔ _
      rw [Pi.single_apply]
      by_cases h : j=k
      · rw [if_pos h,if_pos h];exact gridOne p _
      rw [if_neg h,if_neg h];exact gridZero p _
    constructor
    · intro h j
      exact (e j).mp (by rw [h])
    intro h
    ext j
    exact (e j).mpr (h j)
  have bd (i j) : |decode a i j| ≤ 1 := pointIn p (a i j)
  rw [anchors,decide_eq_true_eq,box,eq0]
  simp only [Set.mem_range,eq1,bd,implies_true,and_true]

theorem scaleLabels (p : 0 < N) (a : Lattice ι N) (i : ι) :
    labels (actual a) i = (N:ℝ) • decode a i := by
  have n : (0:ℝ) < N := by exact_mod_cast p
  ext j
  fin_cases j <;> simp [labels,actual,P.vec,pt,decode,pointAt] <;> field_simp

theorem scaleBody [Fintype ι] (p : 0 < N) {a : Lattice ι N} (b : box (decode a) r) :
    Body (hull (labels (actual a))) ∧ labels (actual a) r=0 ∧
    centroid (hull (labels (actual a))) = (N:ℝ) • centroid (hull (decode a)) := by
  have n : (0:ℝ) < N := by exact_mod_cast p
  let L : E ≃ₗ[ℝ] E :=
    { toFun := fun x => (N:ℝ) • x
      invFun := fun x => (N:ℝ)⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ n.ne' x
      right_inv := fun x => smul_inv_smul₀ n.ne' x
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun t x => smul_comm (N:ℝ) t x }
  have eq : labels (actual a) = L ∘ decode a := funext (scaleLabels p a)
  have h := fullBox b
  refine ⟨fullBody ?_,?_,?_⟩
  · rw [eq,linearHull]
    change (interior (L.toContinuousLinearEquiv.toHomeomorph '' hull (decode a))).Nonempty
    rw [← Homeomorph.image_interior]
    exact h.full.image _
  · rw [scaleLabels p,b.1,smul_zero]
  rw [eq,linearHull,linearCentroid h]
  rfl

end V13.Orbit.Motion
#print axioms V13.Orbit.Motion.anchors_iff
#print axioms V13.Orbit.Motion.scaleBody
