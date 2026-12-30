import OrbitConfirm
import Orbit6
import Clusters
open Set V13.Orbit
noncomputable section
namespace V13.Tube

def hasCheck (r : Labels) := ∃ T, verify sample r [] T = true

theorem coverRoots (r : Labels) : hasCheck r ∨ hasCheck (mirror r) := by
  fin_cases r
  · exact .inl ⟨_,kernel0⟩
  · exact .inl ⟨_,kernel1⟩
  · exact .inl ⟨_,kernel2⟩
  · exact .inl ⟨_,kernel3⟩
  · exact .inl ⟨_,kernel4⟩
  · exact .inl ⟨_,kernel5⟩
  · exact .inl ⟨_,kernel6⟩
  · exact .inr ⟨_,kernel6⟩
  · exact .inr ⟨_,kernel5⟩
  · exact .inr ⟨_,kernel4⟩
  · exact .inr ⟨_,kernel3⟩
  · exact .inr ⟨_,kernel2⟩
  · exact .inr ⟨_,kernel1⟩

theorem many {ι : Type} [Fintype ι] {v : ι → E}
    {f : ι → Labels} {X : Fin 3 → E} (h : Shape v) (nz : ∃ i, X i ≠ 0)
    (c : clustered v f X) :
    ¬∃! x, unstable (hull v) (centroid (hull v)) x := by
  rintro ⟨x,hx,uniq⟩
  obtain ⟨r,rfl⟩ := ((boundaryIff (finite_range v) h.body.inside).mp hx).1
  have m : monoAt (hull v) (v r) := fun y => ⟨uniq y,by rintro rfl;exact hx⟩
  obtain ⟨p,w⟩ := works_of_mono h m
  rcases coverRoots (f r) with ⟨T,q⟩|⟨T,q⟩
  · exact clusterReject h w nz c q
  have non : ∃ i, reflect X i ≠ 0 := by
    obtain ⟨i,e⟩ := nz
    exact ⟨i,by fin_cases i <;> simpa [reflect] using e⟩
  exact clusterReject h w non (clusterReflect c) q

end V13.Tube
#check V13.Tube.many
#print V13.Tube.clustered
#print V13.Tube.nearPoint
#print axioms V13.Tube.freeBranch
#print axioms V13.Tube.clusterTree
#print axioms V13.Tube.coverRoots
#print axioms V13.Tube.many
