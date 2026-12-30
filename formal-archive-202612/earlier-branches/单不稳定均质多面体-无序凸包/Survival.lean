import Lifting

namespace Unordered
open Shadow Chord Ambient Border
noncomputable section

variable {S : Set Plane} {p : Plane} {l n m : ℕ}

theorem consecutive (d : Circuit S n) (e : Circuit (insert p S) l)
    (a b : sites S) (x : sites (insert p S))
    (u : x.val=a.val) (v : (e.next x).val=b.val) : d.next a=b := by
  have h : b≠a := by
    intro eq
    exact e.move x (Subtype.ext (v.trans ((congrArg Subtype.val eq).trans u.symm)))
  by_contra ne
  have f := d.edge a b h (Ne.symm ne)
  have g := e.support e.fin x (d.next a).val (subset_convexHull ℝ _
    (Set.mem_insert_of_mem _ (sitesSub (d.next a).property)))
  rw [u,v,swap] at g
  linarith

/-- Starting just after the projected apex, the next m+1 corners
are all old extreme points in the original cyclic order. -/
theorem surviving (d : Circuit S n) (e : Circuit (insert p S) l)
    (o : sites (insert p S)) (ho : o.val=p) (len : l=m+2) :
    ∃ a : sites S, ∀ i, i≤m →
      (e.next^[i] (e.next o)).val=(d.next^[i] a).val := by
  have old (i : ℕ) (hi : i≤m) : (e.next^[i] (e.next o)).val ∈ sites S := by
    apply oldSite (e.next^[i] (e.next o)).property
    intro h
    have r : e.next^[i+1] o=o := by
      rw [Function.iterate_succ_apply]
      exact Subtype.ext (h.trans ho.symm)
    have j := e.unique o (i+1) 0 (by omega) (by omega) r
    omega
  let a : sites S := ⟨_,old 0 (Nat.zero_le _)⟩
  refine ⟨a,?_⟩
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    let b : sites S := ⟨_,old (i+1) hi⟩
    have u : (e.next (e.next^[i] (e.next o))).val=b.val := by
      exact congrArg Subtype.val (Function.iterate_succ_apply' e.next i (e.next o)).symm
    have step := consecutive d e (d.next^[i] a) b _ h u
    rw [Function.iterate_succ_apply' d.next,step]

theorem wrap (e : Circuit S l) (o : sites S) (len : l=m+2) :
    e.next^[m+1] (e.next o)=o ∧ e.next^[m+2] (e.next o)=e.next o ∧
    e.next^[m] (e.next o)=e.prev o := by
  have h : e.next^[m+1] (e.next o)=o := by
    rw [← Function.iterate_succ_apply e.next]
    simpa only [len] using e.last o
  refine ⟨h,by rw [← len,e.last],?_⟩
  rw [Function.iterate_succ_apply'] at h
  exact (e.back _).symm.trans (congrArg e.prev h)

end
end Unordered
