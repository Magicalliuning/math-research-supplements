import BabaiSeressSolvableStabilizers
import BabaiSeressProjectiveLine

/-! # Simultaneous elimination of projective-line regions of different sizes -/

namespace BabaiSeressProjectiveRegions

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressMarkedKernels
  BabaiSeressFivePointAction BabaiSeressNonabelianDiscrepancies
  BabaiSeressSolvableStabilizers BabaiSeressProjectiveLine
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}
  {v : Fin 5 ↪ X} {d : Alt X} {b : Mark}

/-- The samples are fixed before the fields and orbit charts are chosen.
Fields and orbit sizes may differ by region, and kernel words are measured
in the original generators throughout. -/
theorem quarter_of_projective_regions (F : ∀ t : Mark, Certificate S v d b t 3)
    (dp : (d,b) ∈ marked v) (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤) {m : ℕ} (pos : 0 < m)
    (K : Fin m → Type*) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    (e : ∀ i, Line (K i) ↪ Tail v) (model : ∀ i, sampleGroup F dp four →* Perm (Line (K i)))
    (acts : ∀ i h y, (action v h.val).val (e i y).val=(e i (model i h y)).val)
    (proj : ∀ i h, Twisted 1 (model i h))
    (covered : 4*(univ.filter (fun z => ∀ i, z ∉ univ.map ((e i).trans (Function.Embedding.subtype _)))).card
      ≤ Fintype.card X) :
    ∃ z : Alt X, z≠1 ∧
      Short S (4*m^2*(5*(letterCost (Fintype.card X) 3*59))) z ∧
      4*z.val.support.card≤Fintype.card X := by
  classical
  let H := sampleGroup F dp four
  let B (i : Fin m) := univ.map ((e i).trans (Function.Embedding.subtype _))
  let frame (i : Fin m) : Fin 3 → Line (K i) := ![none,some 0,some 1]
  let x (i : Fin m) (j : Fin 3) := e i (frame i j)
  let f (i : Fin m) : fixesTuple H (x i) →* PUnit.{1} := 1
  have kill (i : Fin m) (h : fixesTuple H (x i)) : model i h.val=1 := by
    have atFrame (j : Fin 3) : model i h.val (frame i j)=frame i j := by
      apply (e i).injective
      apply Subtype.ext
      rw [← acts]
      exact congrFun h.property j
    exact identity_of_three (proj i h.val) (by simp : (none : Line (K i))≠some 0)
      (by simp : (some 1 : Line (K i))≠none) (by simp : (some 1 : Line (K i))≠some 0)
      (atFrame 0) (atFrame 1) (atFrame 2)
  apply quarter_of_solvable_stabilizers F dp four dc gen pos B x covered _
    (fun _ => PUnit.{1}) f 0 (fun _ => Subsingleton.elim _ _) _
  · rintro i h z hz
    obtain ⟨y,_,rfl⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨model i h y,mem_univ _,(acts i h y).symm⟩
  · rintro i h _ z hz
    obtain ⟨y,_,rfl⟩ := mem_map.mp hz
    have eq := acts i h.val y
    rw [kill i h] at eq
    exact eq

end BabaiSeressProjectiveRegions
