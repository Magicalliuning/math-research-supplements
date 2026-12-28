import Identity

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section

variable {S : Set Plane} {t : V} {m k : ℕ}
  [Fintype (sites (insert (xy t.p) S))]

theorem exteriorData (high : 0<t.z) (d : Circuit S (m+k))
    (e : Circuit (insert (xy t.p) S) (Fintype.card (sites (insert (xy t.p) S))))
    (o : sites (insert (xy t.p) S)) (ho : o.val=xy t.p)
    (a : sites S) (hm : 0<m) (hk : 0<k)
    (len : Fintype.card (sites (insert (xy t.p) S))=m+2)
    (arc : ∀ i, i≤m → (e.next^[i] (e.next o)).val=(d.next^[i] a).val) :
    Exterior (e.rim e.fin e.dim (openLift S t)) o (d.fan a t high) (d.walk a) m k := by
  let r := e.rim e.fin e.dim (openLift S t)
  have P (j : sites (insert (xy t.p) S)) : pt r j=pp j := pickPoint _
  have A (i : ℕ) (hi : i≤m) : pt r (e.next^[i] (e.next o))=d.walk a i := by
    rw [P,arc i hi];rfl
  obtain ⟨end1,end2,end3⟩ := wrap e o len
  refine ⟨?_,(A 0 (Nat.zero_le m)).symm,?_,?_,d.poly a,?_,hm,hk,d.base a t high,len,?_⟩
  · change labels S t (pick t o)=t
    rw [pick,dif_pos ho];rfl
  · change d.walk a m=pt r (e.prev o)
    rw [← end3];exact (A m le_rfl).symm
  · intro i _
    exact ⟨some (d.next^[i] a),rfl⟩
  · intro i j hi hij hj
    exact d.corner a i j hi hij hj
  intro i hi
  change pt r (e.next^[i] (e.next o))=rimList (d.walk a) t.p m i
  by_cases h : i≤m
  · rw [rimList,if_pos h];exact A i h
  rw [rimList,if_neg h]
  by_cases g : i=m+1
  · rw [if_pos g,g,end1,P,ho];rfl
  rw [if_neg g,show i=m+2 by omega,end2]
  exact A 0 (Nat.zero_le m)

theorem outsideList [Fintype (sites S)] (T : E ≃ᵃⁱ[ℝ] E) {U : Lens.Potentials}
    (pass : Lens.test U=true) (fin : S.Finite) (dim : full S)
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
  exact exteriorBound T pass ext (e.rimInject e.fin e.dim (openLift S t)) (listed d a high) one

end
end Unordered
