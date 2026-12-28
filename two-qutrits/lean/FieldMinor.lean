import MinorPos
import CoreField
import Homogeneous
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

theorem form_hom (Y : Op) : Hom 2 (fun a => rv Y (diagv a)) := by
  simp only [fdiag]
  refine Hom.sum _ fun i _ => ?_
  refine Hom.sum _ fun j _ => ?_
  exact ((Hom.coord i).mul (Hom.coord j)).right _
theorem point_hom (Y : Op) (d l h : ℝ) : Hom 2 (fun a => pointG Y d l h (diagv a)) := by
  simp only [pointG,norm_diag]
  exact ((Hom.scale _ (form_hom Y)).sub (Hom.scale _ (form_hom (Y*Y)))).sub (Hom.scale _ Hom.norm)

theorem charge_hom (X Q : Op) (D : Z3) (q : Bool) (p : Oct) :
    Hom 2 (fun a => chargeTerm X Q a D q p) :=
  ((Hom.scale (mult8 D p) (Hom.coord (lead p))).mul (Hom.coord (trail p))).right _
theorem area_hom (X Q : Op) (D : Z3) (q : Bool) :
    Hom 2 (fun a => areaReal X Q a D q) := by
  unfold areaReal
  refine Hom.sum _ fun b _ => ?_
  refine Hom.sum _ fun c _ => ?_
  refine Hom.sum _ fun v _ => ?_
  refine Hom.sum _ fun w _ => ?_
  refine Hom.sum _ fun g _ => ?_
  refine Hom.sum _ fun i _ => ?_
  refine Hom.sum _ fun h _ => ?_
  refine Hom.sum _ fun j _ => ?_
  exact charge_hom X Q D q _
theorem minor_hom (X Q : Op) (D : Z3) :
    Hom 2 (fun a => minorReal X Q a D) := (area_hom X Q D false).add (area_hom X Q D true)
theorem Dgood_of {D : Z3} (h : nonneg3 D) : Dgood D := by
  rw [nonneg3,decide_eq_true_eq] at h
  intro i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end
end Wave.SOS

#print axioms Wave.SOS.point_hom
#print axioms Wave.SOS.minor_hom
