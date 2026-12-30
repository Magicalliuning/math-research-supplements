import PhysicalSOS
namespace Block
open Shadow Chord Ambient Border Unordered
noncomputable section
variable {S : Set Plane} {t : Shadow.V} {A : Set E} {q : E}

theorem closedWheel [Fintype (sites S)] (T : E ≃ᵃⁱ[ℝ] E) (pass : Books) (fin : S.Finite) (dim : full S)
    (high : 0<t.z) (inside : xy t.p ∈ convexHull ℝ S)
    (one : mono (T '' body S t)) :
    16 ≤ Fintype.card (Option (sites S)) := by
  let _ := nonemptySites fin dim
  obtain ⟨a⟩ := nonemptySites fin dim
  obtain ⟨d⟩ := circuit fin dim
  let r := d.rim fin dim (closedLift inside)
  let f := d.fan a t high
  have s : Star r f a :=
    ⟨⟨none,rfl⟩,(d.base a t high).length,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  rw [← original d a high] at one
  exact physicalIn pass T s (d.rimInject fin dim (closedLift inside))
    (fun _ => rfl) (listed d a high) one

theorem outerWheel [Fintype (sites (insert (xy t.p) S))] [Fintype (sites S)] (T : E ≃ᵃⁱ[ℝ] E)
    (pass : Books) (fin : S.Finite) (dim : full S)
    (high : 0<t.z) (out : xy t.p ∉ convexHull ℝ S)
    (one : mono (T '' body S t)) :
    15 ≤ Fintype.card (sites (insert (xy t.p) S)) ∧
    15 ≤ Fintype.card (Option (sites S)) := by
  let o : sites (insert (xy t.p) S) := ⟨_,newSite fin out⟩
  let _ : Nonempty (sites (insert (xy t.p) S)) := ⟨o⟩
  obtain ⟨d⟩ := circuit fin dim
  obtain ⟨e⟩ := circuit (fin.insert (xy t.p)) (fullInsert dim (xy t.p))
  have size := e.size
  have cap := extra (S:=S) (t:=t)
  let m := Fintype.card (sites (insert (xy t.p) S))-2
  let k := Fintype.card (sites S)-m
  have hm : 0<m := by unfold m;omega
  have hk : 0<k := by unfold k m;omega
  have len : Fintype.card (sites (insert (xy t.p) S))=m+2 := by unfold m;omega
  have total : Fintype.card (sites S)=m+k := by unfold k m;omega
  rw [total] at d
  obtain ⟨a,H⟩ := surviving d e o rfl len
  have ext := exteriorData high d e o rfl a hm hk len H
  rw [← original d a high] at one
  exact physicalOut pass T ext (e.rimInject e.fin e.dim (openLift S t)) (listed d a high) one

theorem overWheel (pass : Books) (fin : A.Finite)
    (nc : ¬Collinear ℝ A) (off : q ∉ affineSpan ℝ A)
    (one : mono (convexHull ℝ (insert q A)))
    (inside : foot A nc q ∈ convexHull ℝ A) :
    16 ≤ number (convexHull ℝ (insert q A)) := by
  obtain ⟨u⟩ := adapt nc off
  have fs := u.finite fin
  let _ := (finiteSites fs).fintype
  rw [u.solid] at one
  rw [u.bodyCount fin,Nat.card_eq_fintype_card]
  exact closedWheel u.T.symm pass fs u.dimension u.high (u.inside.mp inside) one

/-- Exterior projection, including aligned contact rays. -/
theorem beyondWheel (pass : Books) (fin : A.Finite)
    (nc : ¬Collinear ℝ A) (off : q ∉ affineSpan ℝ A)
    (one : mono (convexHull ℝ (insert q A)))
    (outside : foot A nc q ∉ convexHull ℝ A) :
    15 ≤ number (outline A nc q) ∧ 15 ≤ number (convexHull ℝ (insert q A)) := by
  obtain ⟨u⟩ := adapt nc off
  have fs := u.finite fin
  let _ := (finiteSites fs).fintype
  let _ := (finiteSites (fs.insert (xy u.t.p))).fintype
  rw [u.solid] at one
  rw [u.bodyCount fin,u.outlineCount,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact outerWheel u.T.symm pass fs u.dimension u.high (mt u.inside.mpr outside) one

end
end Block
