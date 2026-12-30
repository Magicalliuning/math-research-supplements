import Orbit0
import Orbit1
import Orbit2
import Orbit3
import Orbit4
import Orbit5
import Orbit6
import Symmetry
import SampleFit

open Set
namespace V13.Tube

theorem everyRoot : ∀ r, rejectedRoot sample r := by
  intro r
  fin_cases r
  · exact reject0
  · exact reject1
  · exact reject2
  · exact reject3
  · exact reject4
  · exact reject5
  · exact reject6
  · exact reflRoot reject6
  · exact reflRoot reject5
  · exact reflRoot reject4
  · exact reflRoot reject3
  · exact reflRoot reject2
  · exact reflRoot reject1

theorem noSingle {v : Labels → E} {X : Fin 3 → E} (h : Shape v)
    (nz : ∃ j, X j ≠ 0) (near : fits v sample X 3) :
    ¬∃! x, unstable (hull v) (centroid (hull v)) x := by
  rintro ⟨x,hx,uniq⟩
  obtain ⟨r,rfl⟩ := ((boundaryIff (finite_range v) h.body.inside).mp hx).1
  exact everyRoot r v X h nz near (fun y => ⟨uniq y,by rintro rfl;exact hx⟩)

theorem fullOrbit (L : E ≃ₗ[ℝ] E) :
    ¬∃! x, unstable (hull (L ∘ Actual.pts)) (centroid (hull (L ∘ Actual.pts))) x := by
  have nz : ∃ i, (L ∘ Orbit.axis) i ≠ 0 := by
    refine ⟨0,fun e => ?_⟩
    have q : Orbit.axis 0 = 0 := L.injective (e.trans (map_zero L).symm)
    have no := congrArg (fun x : E => x 0) q
    norm_num [Orbit.axis,Pi.single_apply] at no
  apply noSingle (Orbit.linearShape Actual.shape L) nz
  intro i
  exact (Actual.close L i).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sizeNN _))

end V13.Tube

#check V13.Tube.everyRoot
#check V13.Tube.noSingle
#check V13.Tube.fullOrbit
#print V13.Tube.fits
#print V13.unstable
#print V13.centroid
#print axioms V13.Tube.noBranch
#print axioms V13.Tube.reflRoot
#print axioms V13.Tube.everyRoot
#print axioms V13.Tube.noSingle
#print axioms V13.Tube.fullOrbit
