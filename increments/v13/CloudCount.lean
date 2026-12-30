import CloudA
import CloudB

open Set
noncomputable section
namespace V13.Parity
open Tet

def count (v : Fin 13 → E) :=
  {x | unstable (hull v) (centroid (hull v)) x}.ncard

theorem countExact {w : Fin 13 → P} (s : Shape (labels w)) {d : ℤ} {m : P} (hd : 0 < d)
    (eq : m.vec = (d:ℝ) • centroid (hull (labels w))) (U : Finset (Fin 13))
    (test : ∀ i, i ∈ U ↔ ∀ j, j ≠ i → score w d m i j < 0) :
    count (labels w) = U.card := by
  have pd : (0:ℝ) < d := by exact_mod_cast hd
  let v := labels w
  let G := centroid (hull v)
  have scoreEq (i j) : score w d m i j < 0 ↔ inner ℝ (v i - G) (v j - v i) < 0 := by
    rw [← Int.cast_lt_zero (R:=ℝ),scoreSound _ eq]
    exact ⟨fun e => neg_of_mul_neg_right e pd.le,fun e => mul_neg_of_pos_of_neg pd e⟩
  have setEq : {x | unstable (hull v) G x} = v '' (U : Set (Fin 13)) := by
    ext x
    change unstable (hull v) G x ↔ _
    apply (boundaryIff (finite_range v) s.body.inside).trans
    constructor
    · rintro ⟨⟨i,rfl⟩,q⟩
      exact ⟨i,(test i).mpr fun j n => (scoreEq i j).mpr (q _ (mem_range_self j)
        (s.inj.ne n)),rfl⟩
    · rintro ⟨i,hi,rfl⟩
      refine ⟨mem_range_self i,?_⟩
      rintro _ ⟨j,rfl⟩ ne
      exact (scoreEq i j).mp ((test i).mp hi j (fun e => ne (congrArg v e)))
  exact congrArg Set.ncard setEq |>.trans
    ((ncard_image_of_injective _ s.inj).trans (ncard_coe_finset _))

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

theorem five : count CloudA.pts = 5 :=
  countExact CloudA.shape (d:=CloudA.D) (m:=CloudA.M) (by decide)
    CloudA.centroidEq {4,5,8,9,11} (by decide +kernel) |>.trans (by decide +kernel)

theorem eight : count CloudB.pts = 8 :=
  countExact CloudB.shape (d:=CloudB.D) (m:=CloudB.M) (by decide)
    CloudB.centroidEq {3,4,5,7,9,10,11,12} (by decide +kernel) |>.trans (by decide +kernel)

theorem sameMass : mass (hull CloudA.pts) = mass (hull CloudB.pts) := by
  have h := CloudA.volumeScale.trans (show mass ref * (CloudA.D:ℝ) =
    4 * mass (hull CloudB.pts) from CloudB.volumeScale.symm)
  linarith

theorem distinctG : centroid (hull CloudA.pts) ≠ centroid (hull CloudB.pts) := by
  intro e
  have h := CloudA.centroidEq
  rw [e] at h
  have diff : CloudA.M.vec = CloudB.M.vec := h.trans CloudB.centroidEq.symm
  have z := congrArg (fun x : E => x 2) diff
  change ((120:ℤ):ℝ) = ((-120:ℤ):ℝ) at z
  norm_num at z

end V13.Parity
