import Eight

namespace Words6
abbrev Touch := L6 → R8 → Slot → Prop
structure Cuts (P : Row) (T : Touch) : Prop extends Orders P where
  miss : ∀ x r, ¬ edge x r ↔ ∃ s, T x r s
  down : ∀ x r s z, T x r s → score P s z < score P s x → T z r s

variable {P : Row} {T : Touch}
theorem Cuts.near (H : Cuts P T) {x y r s}
    (D : ∀ z, edge z r ↔ z ≠ x ∧ z ≠ y) (C : T x r s) : Near P x y s := by
  intro z zx zy
  have ne := H.sep s x z zx.symm
  have no : ¬ score P s z < score P s x :=
    fun lt => (H.miss z r).mpr ⟨s,H.down x r s z C lt⟩ ((D z).mpr ⟨zx,zy⟩)
  exact lt_of_le_of_ne (le_of_not_gt no) ne

theorem Cuts.partner (H : Cuts P T) {x y} (A : Demand x y) : ∃ s, Near P x y s := by
  obtain ⟨r,hr⟩ := demand8 x y A
  obtain ⟨s,h⟩ := (H.miss x r).mp (fun e => ((hr x).mp e).1 rfl)
  exact ⟨s,H.near hr h⟩

theorem Cuts.bij (H : Cuts P T) : ∃ f : L6 ≃ Slot, ∀ x, Head P x (f x) := by
  apply slots
  intro x
  rcases partners x with h | ⟨y,z,w,a,b,c,xy,xz,xw,yz,yw,zw⟩
  · obtain ⟨s,hs⟩ := H.partner h
    exact ⟨s, fun z zx => hs z zx zx⟩
  obtain ⟨s,hs⟩ := H.partner a
  obtain ⟨t,ht⟩ := H.partner b
  obtain ⟨u,hu⟩ := H.partner c
  exact end_of_three H.toOrders xy xz xw yz yw zw hs ht hu

def Hit (T : Touch) (r : R8) (s : Slot) := ∃ x, T x r s

theorem Cuts.mono (H : Cuts P T) (f : L6 ≃ Slot) (heads : ∀ x, Head P x (f x))
    (b : Bool) (i j : I3) (h : Good (f 0) (f 1) (b,i) (b,j)) :
    ∃ r, Hit T r (b,i) ∧ Hit T r (b,j) ∧ ∀ k, ¬ Hit T r (!b,k) := by
  let x := f.symm (b,i)
  let y := f.symm (b,j)
  have px : f x = (b,i) := f.apply_symm_apply _
  have py : f y = (b,j) := f.apply_symm_apply _
  obtain ⟨r,D⟩ := demand8 x y (pullGood f _ _ h)
  have D' : ∀ z, edge z r ↔ z ≠ y ∧ z ≠ x := by
    intro z; exact (D z).trans and_comm
  have side : ∀ s, Hit T r s → s.1 = b := by
    rintro s ⟨z,hz⟩
    let u := f.symm s
    have p : f u = s := f.apply_symm_apply _
    have hu : T u r s := by
      by_cases e : z = u
      · exact e ▸ hz
      exact H.down z r s u hz ((p ▸ heads u : Head P u s) z e)
    have he := (H.miss u r).mpr ⟨s,hu⟩
    by_cases ux : u = x
    · rw [← p,ux,px]
    by_cases uy : u = y
    · rw [← p,uy,py]
    exact (he ((D u).mpr ⟨ux,uy⟩)).elim
  have hx : (f x).1 = b := by rw [px]
  have hy : (f y).1 = b := by rw [py]
  refine ⟨r,?_,?_,?_⟩
  · obtain ⟨⟨a,k⟩,hk⟩ := (H.miss x r).mp (fun e => ((D x).mp e).1 rfl)
    have eq : a = b := side _ ⟨x,hk⟩
    subst a
    have E := own_slot H.toOrders f heads (H.near D hk) hx hy
    rw [px] at E
    exact E.symm ▸ (show Hit T r (b,k) from ⟨x,hk⟩)
  · obtain ⟨⟨a,k⟩,hk⟩ := (H.miss y r).mp (fun e => ((D' y).mp e).1 rfl)
    have eq : a = b := side _ ⟨y,hk⟩
    subst a
    have E := own_slot H.toOrders f heads (H.near D' hk) hy hx
    rw [py] at E
    exact E.symm ▸ (show Hit T r (b,k) from ⟨y,hk⟩)
  · intro k h'
    have he : (!b) = b := side _ h'
    cases b <;> contradiction

theorem conflict (H : Cuts P T) : ∃ r s, r ≠ s ∧ ∀ k,
    (Hit T r (true,k) ∧ ¬ Hit T s (true,k)) ∨
    (Hit T s (false,prev k) ∧ ¬ Hit T r (false,prev k)) := by
  obtain ⟨f,hf⟩ := H.bij
  obtain ⟨a,b,c,d,A,B,g⟩ := allocation (f 0) (f 1) (f.injective.ne (by decide))
  obtain ⟨r,ra,rb,rn⟩ := H.mono f hf true a b A
  obtain ⟨s,sc,sd,sn⟩ := H.mono f hf false c d B
  refine ⟨r,s,fun e => sn a (e ▸ ra),fun k => ?_⟩
  rcases g k with ha | hb | hc | hd
  · exact .inl ⟨ha.symm ▸ ra,sn k⟩
  · exact .inl ⟨hb.symm ▸ rb,sn k⟩
  · exact .inr ⟨hc.symm ▸ sc,rn _⟩
  · exact .inr ⟨hd.symm ▸ sd,rn _⟩

#print axioms conflict
end Words6
