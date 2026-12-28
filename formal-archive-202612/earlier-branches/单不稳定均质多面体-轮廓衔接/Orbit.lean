import Splice

namespace Border
open Shadow Lens Mesh Real
noncomputable section

variable {ι κ : Type} {v : ι → V}
def pt (r : Rim v κ) (a : κ) := (v (r.i a)).p

/-- Local tests on the supplied true corners. The strict inequality
does not concern hidden labels or other lifts of a projected corner. -/
structure Sides (r : Rim v κ) (c : P) : Prop where
  inside : ∀ a, 0 < Shadow.turn c (pt r a) (pt r (r.next a))
  off : ∀ a b, b≠a → b≠r.next a → 0 < Shadow.turn (pt r a) (pt r (r.next a)) (pt r b)

variable {r : Rim v κ} {c : P}

theorem Sides.inverse (d : Sides r c) : Function.LeftInverse r.prev r.next := by
  intro a
  have b := r.ccw (r.next a)
  by_contra ne
  have g : r.prev (r.next a) ≠ r.next a := by
    intro e
    rw [e] at b;simp [Shadow.turn] at b
  have h := d.off a _ ne g
  have l := r.left (r.next a) (r.i a)
  unfold pt Shadow.turn at h
  unfold Shadow.turn at l
  linarith only [h,l]

theorem Sides.ne (d : Sides r c) (a : κ) : r.next a≠a := by
  intro e
  have t := d.inside a
  rw [e] at t;simp [Shadow.turn,mul_comm] at t

theorem Sides.injective (d : Sides r c) : Function.Injective (pt r) := by
  intro a b h
  by_contra ne
  have g : b≠r.next a := by
    intro e
    have t := d.inside a
    rw [h,e] at t;simp [Shadow.turn,mul_comm] at t
  have l := d.off a b (Ne.symm ne) g
  rw [h] at l;simp [Shadow.turn] at l

theorem Sides.pair (d : Sides r c) (a b : κ) (ne : a≠b) :
    0 < Shadow.turn (pt r a) (pt r (r.next a)) (pt r b) +
      Shadow.turn (pt r a) (pt r (r.next a)) (pt r (r.next b)) := by
  by_cases e : b=r.next a
  · subst b
    have h := r.ccw (r.next a)
    rw [d.inverse a] at h
    exact add_pos_of_nonneg_of_pos (r.right a _) h
  exact add_pos_of_pos_of_nonneg (d.off a b ne.symm e) (r.right a _)

variable [Fintype κ]

theorem Sides.firstReturn (d : Sides r c) (a : κ) :
    ∃ n, 3≤n ∧ n≤Fintype.card κ ∧ r.next^[n] a=a ∧
      ∀ i j : ℕ, i<n → j<n → r.next^[i] a=r.next^[j] a → i=j := by
  classical
  have shorter (i j : ℕ) (h : i<j) (e : r.next^[i] a=r.next^[j] a) :
      r.next^[j-i] a=a := by
    apply (d.inverse.iterate i).injective
    rw [← Function.iterate_add_apply,show i+(j-i)=j by omega,e]
  have ex : ∃ n, 0<n ∧ n≤Fintype.card κ ∧ r.next^[n] a=a := by
    obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card κ+1) => r.next^[i.val] a) (by simp)
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨j.val-i.val,by omega,by omega,shorter _ _ l e⟩
    exact ⟨i.val-j.val,by omega,by omega,shorter _ _ l e.symm⟩
  let n := Nat.find ex
  obtain ⟨pos,bnd,ret⟩ := Nat.find_spec ex
  change r.next^[n] a=a at ret
  have three : 3≤n := by
    have g : 0<n := pos
    by_contra! h
    rcases (show n=1 ∨ n=2 by omega) with e|e
    · rw [e] at ret; exact d.ne a ret
    · rw [e] at ret
      have t := d.inside (r.next a)
      change r.next (r.next a) = a at ret
      rw [ret] at t
      have u := d.inside a
      unfold Shadow.turn at t u
      linarith only [u,t]
  have uniq (i j : ℕ) (h : i<j) (l : j<n) (e : r.next^[i] a=r.next^[j] a) : False :=
    Nat.find_min ex (m:=j-i) (by change j-i<n; omega)
      ⟨by omega,by have g : n≤Fintype.card κ := bnd;omega,shorter i j h e⟩
  refine ⟨n,three,bnd,ret,?_⟩
  intro i j hi hj e
  exact le_antisymm (le_of_not_gt fun h => uniq _ _ h hi e.symm)
    (le_of_not_gt fun h => uniq _ _ h hj e)

end
end Border
