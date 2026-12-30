import GreedyHull

/-! In a list of seven ordered labels, either some label is five
or more steps away, or one first child together with the root
covers all labels in three backward steps. -/

namespace V13.Separation

abbrev V7 := Fin 7

def orderedMap (p : V7 → V7) := p 0 = 0 ∧ ∀ i, i ≠ 0 → p i < i

set_option maxHeartbeats 1500000 in
theorem disjointArms {p : V7 → V7} (zero : p 0 = 0) (i j : V7)
    (li : p (p (p i)) ≠ 0) (lj : p (p (p j)) ≠ 0)
    (ti : p (p (p (p i))) = 0) (tj : p (p (p (p j))) = 0)
    (ne : p (p (p j)) ≠ p (p (p i))) : False := by
  let g : Fin 8 → V7 := ![i,p i,p (p i),p (p (p i)),j,p j,p (p j),p (p (p j))]
  have inj : Function.Injective g := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [g] at h ⊢ <;> grind
  have h := Fintype.card_le_of_injective g inj
  norm_num at h

theorem longArm {p : V7 → V7} (hp : orderedMap p)
    (escape : ∀ b, p b = 0 → ∃ j, p (p (p j)) ≠ 0 ∧ p (p (p j)) ≠ b) :
    ∃ i, p (p (p (p i))) ≠ 0 ∧ p (p (p (p (p i)))) = 0 := by
  classical
  let S := Finset.univ.filter fun i => p (p (p (p i))) ≠ 0
  have mem (i) : i ∈ S ↔ p (p (p (p i))) ≠ 0 := by simp [S]
  have non : S.Nonempty := by
    by_contra bad
    have h (i) : p (p (p (p i))) = 0 := by
      by_contra ne
      exact bad ⟨i,(mem i).mpr ne⟩
    obtain ⟨i,ni,_⟩ := escape 0 hp.1
    obtain ⟨j,nj,dis⟩ := escape (p (p (p i))) (h i)
    exact disjointArms hp.1 i j ni nj (h i) (h j) dis
  let i := S.min' non
  have hi := (mem i).mp (S.min'_mem non)
  have nz : i ≠ 0 := by intro e;apply hi;rw [e,hp.1,hp.1,hp.1,hp.1]
  refine ⟨i,hi,?_⟩
  by_contra bad
  exact (hp.2 i nz).not_ge (S.min'_le _ ((mem _).mpr bad))

theorem chainLeaf {p : V7 → V7} (hp : orderedMap p)
    {i : V7} (hi : p (p (p (p i))) ≠ 0) (eq : p (p (p (p (p i)))) = 0) :
    ∃ (f : V7 ≃ V7) (k : Fin 6), f 0 = 0 ∧
      (∀ j : Fin 5, p (f ⟨j.val+1,by omega⟩) = f ⟨j.val,by omega⟩) ∧
      p (f 6) = f k.castSucc := by
  classical
  let g : Fin 6 → V7 := ![0,p (p (p (p i))),p (p (p i)),p (p i),p i,i]
  have z : g 0 = 0 := rfl
  have step : ∀ j : Fin 5, p (g j.succ) = g j.castSucc := by
    intro j
    fin_cases j
    · exact eq
    all_goals rfl
  have rem {x : V7} (h : p x ≠ 0) : x ≠ 0 := fun e => h (e.symm ▸ hp.1)
  have nz (j : Fin 5) : g j.succ ≠ 0 := by
    fin_cases j
    · exact hi
    · exact rem hi
    · exact rem (rem hi)
    · exact rem (rem (rem hi))
    exact rem (rem (rem (rem hi)))
  have mono : StrictMono g := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    rw [← step j]
    exact hp.2 _ (nz j)
  have out : ∃ x, x ∉ Set.range g := by
    by_contra! bad
    have all : Function.Surjective g := fun j => bad j
    have q := Fintype.card_le_of_surjective g all
    norm_num [V7] at q
  obtain ⟨x,hx⟩ := out
  let f := Fin.snoc (α:=fun _ => V7) g x
  have last : f (Fin.last 6) = x := Fin.snoc_last _ _
  have old (j : Fin 6) : f j.castSucc = g j := Fin.snoc_castSucc _ _ _
  have inj : Function.Injective f := by
    intro j k d
    induction j using Fin.lastCases <;> induction k using Fin.lastCases
    · rfl
    · rename_i b
      rw [last,old] at d; exact (hx ⟨b,d.symm⟩).elim
    · rename_i a
      rw [last,old] at d;exact (hx ⟨a,d⟩).elim
    rename_i a b
    rw [old,old] at d
    exact congrArg Fin.castSucc (mono.injective d)
  have bij : Function.Bijective f := ⟨inj,Finite.surjective_of_injective inj⟩
  have nx : x ≠ 0 := fun e => hx ⟨0,z.trans e.symm⟩
  obtain ⟨j,hj⟩ := bij.2 (p x)
  have found : ∃ k : Fin 6, p x = f k.castSucc := by
    induction j using Fin.lastCases with
    | last =>
      rw [last] at hj
      exact ((hp.2 x nx).ne hj.symm).elim
    | cast k => exact ⟨k,hj.symm⟩
  obtain ⟨k,hk⟩ := found
  refine ⟨Equiv.ofBijective f bij,k,(old 0).trans z,fun j => ?_,(congrArg p last).trans hk⟩
  exact (congrArg p (old j.succ)).trans ((step j).trans (old j.castSucc).symm)

end V13.Separation
#print axioms V13.Separation.disjointArms
#print axioms V13.Separation.longArm
#print axioms V13.Separation.chainLeaf
