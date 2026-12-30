import CornerData
import Flatten
namespace Attain
open Shadow Chord Ambient
noncomputable section

open Pyramid (Point)
variable {p : Model} {g : Point} {d : ℤ} {r : ℕ}

def flat (p : Model) (i : ℕ) : E := vec ⟨atBase p i,0⟩
def base (p : Model) : Set E := Set.range fun i : Fin (size p) => flat p i
def apex (p : Model) := vec (tip p)
def pool (p : Model) := insert (apex p) (base p)
def body (p : Model) := convexHull ℝ (pool p)
def node (p : Model) (i : ℕ) := vec (toV (point p i))

theorem finite (p : Model) : (base p).Finite := Set.finite_range _
theorem finitePool (p : Model) : (pool p).Finite := (finite p).insert _

theorem flatMem (i : ℕ) (hi : i < size p) : flat p i ∈ base p :=
  ⟨⟨i,hi⟩,rfl⟩

theorem nodeFlat (i : ℕ) (hi : i < size p) : node p i = flat p i := by
  simp [node,flat,point,Pyramid.v,show i ≠ Pyramid.n p from hi.ne,atBase,toV,Pyramid.z]

theorem nodeTip (p : Model) : node p (size p) = apex p := by
  simp [node,size,point,Pyramid.v,apex,tip]

theorem nodeMem (i : ℕ) (hi : i < size p + 1) : node p i ∈ pool p := by
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|lt
  · rw [e,nodeTip];exact Set.mem_insert _ _
  rw [nodeFlat i lt]; exact Set.mem_insert_of_mem _ (flatMem i lt)

theorem index {x : E} (hx : x ∈ pool p) : ∃ i < size p + 1, node p i = x := by
  rcases Set.mem_insert_iff.mp hx with e | ⟨i,rfl⟩
  · exact ⟨_,Nat.lt_succ_self _,(nodeTip p).trans e.symm⟩
  exact ⟨i,Nat.lt_succ_of_lt i.isLt,nodeFlat _ i.isLt⟩

theorem bodyEq (h : Data p g d r) :
    body p = pyramid (rim p) (size p) (tip p) := by
  unfold body pool Ambient.pyramid vertices3 apex
  congr 2
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    exact ⟨⟨i,Nat.lt_succ_of_lt i.isLt⟩,by simp only [atVert i.isLt,flat]⟩
  rintro _ ⟨i,rfl⟩
  change vec ⟨rim p i,0⟩ ∈ base p
  rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with e|lt
  · have a : 0 < size p := lt_of_lt_of_le (by decide : 0 < 3) (facets h).1
    rw [e,(poly h).last,atVert a];exact flatMem _ a
  rw [atVert lt];exact flatMem _ lt

theorem noncol (h : Data p g d r) : ¬ Collinear ℝ (base p) := by
  have n := (facets h).1
  have h0 : 0 < size p := by omega
  have h1 : 1 < size p := by omega
  have h2 : 2 < size p := by omega
  have s : next p 0 = 1 := Nat.mod_eq_of_lt h1
  have t := (face h h0 h2).2 (by decide) (by rw [s];decide)
  rw [Border.D,atVert h0,atVert h1] at t
  intro k
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem (flatMem 0 h0)).mp k
  obtain ⟨a,ha⟩ := hv _ (flatMem 1 h1)
  obtain ⟨b,hb⟩ := hv _ (flatMem 2 h2)
  change flat p 1 = a • v + flat p 0 at ha
  change flat p 2 = b • v + flat p 0 at hb
  change 0 < (flat p 0 0-flat p 2 0)*(flat p 1 1-flat p 2 1) -
    (flat p 0 1-flat p 2 1)*(flat p 1 0-flat p 2 0) at t
  rw [ha,hb] at t
  simp [PiLp.add_apply, PiLp.smul_apply,smul_eq_mul] at t
  ring_nf at t
  exact lt_irrefl _ t

def floorPlane : Submodule ℝ E := LinearMap.ker (EuclideanSpace.proj (2:Fin 3)).toLinearMap

theorem horizontal (p : Model) : affineSpan ℝ (base p) ≤ floorPlane.toAffineSubspace := by
  apply affineSpan_le.mpr
  rintro _ ⟨i,rfl⟩
  change flat p i 2 = 0
  rfl

theorem off (h : Data p g d r) : apex p ∉ affineSpan ℝ (base p) :=
  fun e => (facets h).2.1.ne' (show apex p 2 = 0 from horizontal p e)

end
end Attain
