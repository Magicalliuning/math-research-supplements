import Table
import Mathlib.Data.List.Basic

namespace Pyramid.Kernel

theorem walk_at (C : Int) (dest : Row) (prev : List (Int × Row))
    (L R : List Ray) (hw : walk C dest prev L R = true)
    (k : Nat) (c : Int) (p : Row) (h : prev[k]? = some (c,p)) :
    ∃ l r, L[k]? = some l ∧ R[k]? = some r ∧ pairOK l r C c p dest = true := by
  induction k generalizing prev L R with
  | zero =>
    cases prev with
    | nil => simp at h
    | cons a as =>
      simp at h
      subst a
      cases L with
      | nil => simp [walk] at hw
      | cons l ls =>
        cases R with
        | nil => simp [walk] at hw
        | cons r rs =>
          simp only [walk,Bool.and_eq_true] at hw
          exact ⟨l,r,rfl,rfl,hw.1⟩
  | succ k ih =>
    cases prev with
    | nil => simp at h
    | cons a as =>
      cases L with
      | nil => simp [walk] at hw
      | cons l ls =>
        cases R with
        | nil => simp [walk] at hw
        | cons r rs =>
          simp only [walk,Bool.and_eq_true] at hw
          simp only [List.getElem?_cons_succ] at h ⊢
          exact ih _ _ _ hw.2 h

theorem visit_length (first : Bool) (ls rs g : List Ray) (out old : List Row)
    (prev : List (Int × Row)) (hv : visit first ls rs g out old prev = true) :
    g.length = out.length + 1 := by
  induction out generalizing g old prev with
  | nil =>
    cases g with
    | nil => simp [visit] at hv
    | cons a l =>
      cases l with
      | nil => rfl
      | cons b bs => simp [visit] at hv
  | cons v vs ih =>
    cases g with
    | nil => simp [visit] at hv
    | cons a l =>
      cases l with
      | nil => simp [visit] at hv
      | cons b bs =>
        simp only [visit,Bool.and_eq_true] at hv
        exact congrArg Nat.succ (ih _ _ _ hv.2)

theorem visit_at (first : Bool) (ls rs : List Ray) (i : Nat)
    (g : List Ray) (out old : List Row) (prev : List (Int × Row))
    (hv : visit first ls rs g out old prev = true) (v : Row)
    (hi : out[i]? = some v) :
    ∃ b rows, g[i+1]? = some b ∧ walk b.lo v rows ls rs = true ∧
       (∀ j, j ≤ i → ∀ a u, g[j+1]? = some a → old[j]? = some u →
         rows[i-j]? = some ((if first then D else a.lo),u)) ∧
       (∀ k, rows[i+1+k]? = prev[k]?) := by
  induction i generalizing g out old prev with
  | zero =>
    cases out with
    | nil => simp at hi
    | cons w ws =>
      simp at hi
      subst w
      cases g with
      | nil => simp [visit] at hv
      | cons a l =>
        cases l with
        | nil => simp [visit] at hv
        | cons b bs =>
          simp only [visit,Bool.and_eq_true] at hv
          refine ⟨b,_,rfl,hv.1,?_,?_⟩
          · intro j hj e u he hu
            obtain rfl : j = 0 := by omega
            cases old with
            | nil => simp at hu
            | cons d ds =>
              simp at he hu
              subst e u
              rfl
          · intro k
            rw [show 0+1+k = k+1 by omega]
            simp
  | succ i ih =>
    cases out with
    | nil => simp at hi
    | cons w ws =>
      simp only [List.getElem?_cons_succ] at hi
      cases g with
      | nil => simp [visit] at hv
      | cons a l =>
        cases l with
        | nil => simp [visit] at hv
        | cons b bs =>
          simp only [visit,Bool.and_eq_true] at hv
          obtain ⟨e,rows,he,hw,hrows,hprev⟩ := ih _ _ _ _ hv.2 hi
          refine ⟨e,rows,?_,hw,?_,?_⟩
          · exact he
          · intro j hj f u hf hu
            cases j with
            | zero =>
              rw [Nat.sub_zero,← Nat.add_zero (i+1), hprev 0]
              cases old with
              | nil => simp at hu
              | cons d ds =>
                simp at hf hu
                subst f u
                rfl
            | succ j =>
              rw [Nat.succ_sub_succ_eq_sub]
              exact hrows j (by omega) f u hf (by simpa using hu)
          · intro k
            rw [show i.succ+1+k = i+1+(k+1) by omega,hprev]
            simp

/-- Every j at or before i is checked with the correct offset, not just
the best predecessor suggested by an external program. -/
theorem covers_pair (first : Bool) (a : Ray) (bs : List Ray) (out old : List Row)
    (hv : layerOK first (a::bs) old out = true)
    (i j : Nat) (hji : j ≤ i) (v u : Row) (hi : out[i]? = some v)
    (hj : old[j]? = some u) (A B : Ray)
    (hA : bs[j]? = some A) (hB : bs[i]? = some B) :
    ∃ L R, bs[i-j]? = some L ∧
      (if first then a::bs else a::a::bs)[i-j]? = some R ∧
      pairOK L R B.lo (if first then D else A.lo) u v = true := by
  unfold layerOK at hv
  obtain ⟨b,rows,hb,hw,hr,_⟩ := visit_at first bs _ i (a::bs) out old [] hv v hi
  simp only [List.getElem?_cons_succ] at hb
  have he : b = B := Option.some.inj (hb.symm.trans hB)
  subst b
  exact walk_at _ _ _ _ _ hw _ _ _ (hr j hji A u hA hj)

#print axioms walk_at
#print axioms visit_length
#print axioms visit_at
#print axioms covers_pair
end Pyramid.Kernel
