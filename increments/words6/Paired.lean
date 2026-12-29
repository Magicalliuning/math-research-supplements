import Boundary
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-! Coordinates for the left letters of an explicit (k+1)-copy word.
The two copies around the distinguished boundary of a pair have
opposite internal order to its copies in the intervening layers. -/

namespace Words6.EvenSide.Construction

variable {k N : ℕ}

def stamp (N level tie : ℕ) := level * N + tie

theorem before {i j a b : ℕ} (ha : a < N) (hij : i < j) :
    stamp N i a < stamp N j b := by
  have le := Nat.mul_le_mul_right N (show i+1 ≤ j from hij)
  rw [Nat.succ_mul] at le
  unfold stamp
  omega

theorem under {i j a : ℕ} (ha : a < N) (hij : i < j) :
    stamp N i a < j*N := by
  simpa [stamp] using (before (b := 0) ha hij)

theorem stamp_inj {i j a b : ℕ} (ha : a < N) (hb : b < N)
    (e : stamp N i a = stamp N j b) : i = j ∧ a = b := by
  rcases lt_trichotomy i j with l | l | l
  · exact (ne_of_lt (before ha l) e).elim
  · subst j
    exact ⟨rfl,Nat.add_left_cancel e⟩
  exact (ne_of_gt (before hb l) e).elim

def idL (x : Port k) := 2*x.2.val + if x.1 then 1 else 0

def levelL (x : Port k) (t : ℕ) :=
  10*t + if t = x.2.val then (if x.1 then 11 else 13)
    else if t = x.2.val+1 then (if x.1 then 5 else 7) else 9

def locL (N : ℕ) (x : Port k) : Col := fun t => stamp N (levelL x t) (idL x)
def bound (k N : ℕ) := (10*k+14)*N

theorem idL_lt (big : 2*k ≤ N) (x : Port k) : idL x < N := by
  unfold idL
  split <;> omega

theorem idL_inj : Function.Injective (idL (k := k)) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ e
  cases b <;> cases c <;> simp [idL] at e ⊢ <;> omega

theorem l_range (x : Port k) (t : ℕ) :
    10*t+5 ≤ levelL x t ∧ levelL x t ≤ 10*t+13 ∧ 9 ≤ levelL x t := by
  unfold levelL
  split_ifs <;> omega

theorem runsL (big : 2*k ≤ N) (x : Port k) : Runs (k+1) (bound k N) (locL N x) := by
  intro i
  refine ⟨under (idL_lt big _) ?_,fun hi => before (idL_lt big _) ?_⟩
  · have := l_range x i.val
    omega
  · have := l_range x i.val
    have := l_range x (i.val+1)
    omega

theorem late (big : 2*k ≤ N) {x y : Port k} (ne : x.2 ≠ y.2) :
    locL N x y.2.val < locL N y y.2.val := by
  apply before (idL_lt big x)
  have nn : y.2.val ≠ x.2.val := fun e => ne (Fin.ext e.symm)
  unfold levelL
  split_ifs <;> omega

theorem interior (hk : 2 ≤ k) (i : Fin k) :
    ∃ t : Fin (k+1), t.val ≠ i.val ∧ t.val ≠ i.val+1 := by
  by_cases h : i.val = 0
  · exact ⟨⟨2,by omega⟩,by dsimp; omega,by dsimp; omega⟩
  exact ⟨⟨0,by omega⟩,by dsimp; omega,by dsimp; omega⟩

theorem turnsL (hk : 2 ≤ k) (big : 2*k ≤ N) {x y : Port k} (ne : x ≠ y) :
    ∃ t : Fin (k+1), locL N x t.val < locL N y t.val := by
  by_cases d : x.2 = y.2
  · obtain ⟨b,i⟩ := x
    obtain ⟨c,j⟩ := y
    change i = j at d
    subst j
    cases b <;> cases c
    · exact (ne rfl).elim
    · obtain ⟨t,p,q⟩ := interior hk i
      refine ⟨t,?_⟩
      simp [locL,levelL,idL,p,q,stamp]
    · refine ⟨⟨i.val,by omega⟩,?_⟩
      apply before (idL_lt big _)
      simp [levelL]
    exact (ne rfl).elim
  exact ⟨⟨y.2.val,by omega⟩,late big d⟩

theorem independentL (hk : 2 ≤ k) (big : 2*k ≤ N) :
    Independent (k+1) (bound k N) (locL (k := k) N) := by
  refine ⟨runsL big,fun x y ne => ⟨?_,?_⟩⟩
  · intro i j e
    exact ne (idL_inj (stamp_inj (idL_lt big x) (idL_lt big y) e).2)
  obtain ⟨i,h⟩ := turnsL hk big ne
  obtain ⟨j,g⟩ := turnsL hk big ne.symm
  exact fun alt => alt.elim (fun e => lt_asymm (e j).1 g) (fun e => lt_asymm (e i).1 h)

#print axioms independentL
end Words6.EvenSide.Construction
