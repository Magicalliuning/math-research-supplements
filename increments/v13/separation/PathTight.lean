import RadiusEscape

/-! At eight labels the support obstruction leaves only an unbranched
path, with the root at an arbitrary position on that path. -/
open V13.Orbit V13.Separation V13.FanCover Set
noncomputable section
namespace V13.Diameter

variable {ι : Type} [Fintype ι] {X : ι → E} {r : ι} {p : ι → ι}

def twoArms (r : ι) (p : ι → ι) :=
  ∃ d : ι → ℕ, depthLaw r p d ∧ ∃ x y,
    d x+d y=7 ∧
    (∀ i, (∃ j ≤ d x, p^[j] x=i) ∨ (∃ j ≤ d y, p^[j] y=i)) ∧
    ∀ a ≤ d x, ∀ b ≤ d y, p^[a] x=p^[b] y → p^[a] x=r

theorem pathAtEight (size : Fintype.card ι ≤ 8) (far : distant r p 6) :
    Fintype.card ι=8 ∧ twoArms r p := by
  classical
  obtain ⟨d,hd,x,y,bad⟩ := far
  have root : r ∈ segment p (d x) x := mem.mpr ⟨d x,le_rfl,hd.reaches x⟩
  obtain ⟨b,hb,hbS,sz⟩ := hd.offCount root y
  obtain ⟨a,ha,e⟩ := mem.mp hbS
  rw [hd.length] at sz
  have gap : 6 < a+b := lt_of_not_ge (fun h => bad ⟨a,ha,b,hb,h,e⟩)
  have eq : a=d x := by omega
  subst a
  rw [hd.reaches] at e
  have dy : d y=b := by
    have t := hd.iter hb
    rw [← e,hd.1] at t
    omega
  have both (a : ℕ) (ha : a ≤ d x) (b : ℕ) (hb : b ≤ d y)
      (e : p^[a] x=p^[b] y) : p^[a] x=r := by
    have big : 6 < a+b := lt_of_not_ge (fun h => bad ⟨a,ha,b,hb,h,e⟩)
    rw [show a=d x by omega,hd.reaches]
  let S := segment p (d x) x
  let T := (segment p (d y) y).erase r
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi ti
    obtain ⟨ne,ht⟩ := Finset.mem_erase.mp ti
    obtain ⟨a,ha,ea⟩ := mem.mp hi
    obtain ⟨j,hj,ej⟩ := mem.mp ht
    exact ne (ea.symm.trans (both _ ha _ hj (ea.trans ej.symm)))
  have cardinal : (S ∪ T).card = Fintype.card ι := by
    have er : r ∈ segment p (d y) y := mem.mpr ⟨d y,le_rfl,hd.reaches y⟩
    rw [Finset.card_union_of_disjoint dis,show S.card=d x+1 from hd.length x,
      show T.card=(segment p (d y) y).card-1 from Finset.card_erase_of_mem er,hd.length]
    omega
  have full := Finset.eq_univ_of_card (S ∪ T) cardinal
  refine ⟨by omega,d,hd,x,y,by omega,fun i => ?_,both⟩
  have hi : i ∈ S ∪ T := by rw [full];exact Finset.mem_univ _
  exact (Finset.mem_union.mp hi).imp (fun h => mem.mp h)
    (fun h => mem.mp (Finset.mem_of_mem_erase h))

theorem observedPath {v : ι → E} {L : E →ₗ[ℝ] E} (bx : box v r)
    (tree : rooted r p) (nz : L ≠ 0) (ok : V13.Separation.allowed (observation v L) r p)
    (small : (Corners (observation v L)).ncard ≤ 8) :
    ∃ (a : Corners (observation v L)) (q : Corners (observation v L) → Corners (observation v L)),
      a.val = observation v L r ∧ (Corners (observation v L)).ncard = 8 ∧
      V13.Separation.allowed (fun j => j.val) a q ∧ twoArms a q := by
  classical
  let Y := observation v L
  have f : (Corners Y).Finite := (finite_range Y).subset extremePoints_convexHull_subset
  let _ := f.fintype
  obtain ⟨a,q,eq,down,pass⟩ := recoverCorners tree ok
  have nr : a.val ≠ 0 := by rw [eq];exact rootNotFlat bx (radius tree ok) nz
  have low : V13.Separation.support (fun j : Corners Y => j.val) 0 :=
    cornersSupport (observed (zeroSupport (fullBox bx)) L)
  have size : Fintype.card (Corners Y) ≤ 8 := by rw [fintypeCard_eq_ncard];exact small
  obtain ⟨s,arms⟩ := pathAtEight size (seven down pass nr low)
  exact ⟨a,q,eq,by rw [fintypeCard_eq_ncard] at s;exact s,pass,arms⟩

theorem mandatory (n : ℕ) : n < minimum ↔
    ∀ (r : Fin n) (p : Fin n → Fin n), rooted r p → distant r p 6 →
      ∀ v, box v r → excludes v r p := by
  rw [through]
  refine ⟨fun h r p t _ => h r p t,fun h r p t v b => ?_⟩
  by_contra pass
  obtain ⟨z,pos,good⟩ := failMetric pass
  obtain ⟨L,pair⟩ := fullFactor pos
  have move : V13.Separation.allowed (observation v L.toLinearMap) r p := by
    intro i n
    have le : inner ℝ (observation v L.toLinearMap i)
        (observation v L.toLinearMap i-observation v L.toLinearMap (p i)) ≤ 0 := by
      rw [obsDiff]
      exact (pair _ _).trans_le (good i n)
    rwa [inner_sub_right,real_inner_self_eq_norm_sq,sub_nonpos] at le
  have nz : L.toLinearMap ≠ 0 := by
    intro e
    obtain ⟨x,hx⟩ := exists_ne (0:E)
    exact hx (L.injective (by
      change L.toLinearMap x = L.toLinearMap 0
      rw [e];rfl))
  have nr := rootNotFlat b (radius t move) nz
  exact pass (h r p t (seven t move nr (observed (zeroSupport (fullBox b)) L.toLinearMap)) v b)

end V13.Diameter

#print V13.Diameter.twoArms
#print axioms V13.Diameter.pathAtEight
#print axioms V13.Diameter.observedPath
#print axioms V13.Diameter.mandatory
