import Finish61

namespace DelacorteRadialBound.Eight
theorem eliminate61 (q : Layout) (h : inherited q) (p : q 19=61) : objective q ≤ 550468 := by
  by_contra! big
  have t := compress q (force q h big) big
  let r := (Equiv.swap (31:Fin 64) 63).trans q
  have eq : objective r = objective q := apply_profile pair32 q
  have bp : 550468 < objective r := by rw [eq]; exact big
  have tr : tight r := same_seats q t 31 63 (.inr ⟨rfl,rfl⟩)
  have rp : r 19 = 61 := by
    simpa only [r,Equiv.trans_apply,show Equiv.swap (31:Fin 64) 63 19=19 from by decide] using p
  have s := (choices32 q t big).2 p
  have z := (choices32 r tr bp).2 rp
  have ij := q.injective.ne (by decide : (31:Fin 64) ≠ 63)
  have a : r 31 = q 63 := by simp [r]
  have b : r 63 = q 31 := by simp [r]
  rcases s with u|u
  · exact big.not_ge (finish61 q (chain61 q t p u (by omega) big))
  exact bp.not_ge (finish61 r (chain61 r tr rp (by omega) (b.trans u) bp))

theorem only58 (q : Layout) (h : inherited q) (big : 550468 < objective q) :
    tight q ∧ q 19=58 := by
  have u := force q h big
  obtain ⟨_,_,_,_,_,_,_,_,_,_,s⟩ := u
  exact ⟨compress q (force q h big) big,s.resolve_right (fun p => big.not_ge (eliminate61 q h p))⟩
end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.eliminate61
#print axioms DelacorteRadialBound.Eight.eliminate61
#print axioms DelacorteRadialBound.Eight.only58
