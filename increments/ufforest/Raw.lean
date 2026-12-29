import FourSlack

/-! Recovering labelled partition data up to the one invisible direction.
Liuning Peng, developed with OpenAI Codex (GPT-6). -/
namespace ForestWords.Four
open scoped Classical

abbrev Table := Fin 15 → ℤ
def eta : Idx → ℤ := ![0,0,0,0,0,0,0,1,1,1,1,-1,-1,-1]
def visible (a : Table) (j : Idx) : ℤ := a j.castSucc + eta j * a 14

lemma uniqueColors {i j : Fin 15} : ker (colors i) = ker (colors j) ↔ i = j := by
  have unique : ∀ i j : Fin 15,
      (∀ a b, colors i a = colors i b ↔ colors j a = colors j b) → i = j := by decide +kernel
  constructor
  · intro h
    exact unique _ _ fun a b => by change ker (colors i) a b ↔ ker (colors j) a b; rw [h]
  · exact fun h => h ▸ rfl

set_option maxHeartbeats 3000000 in
lemma evalRow : ∀ i : Fin 15, ∀ j : Idx, decode (row i) j =
    2*((if i = j.castSucc then 1 else 0) + eta j * (if i = 14 then 1 else 0)) :=
  by decide +kernel

set_option maxHeartbeats 3000000 in
lemma inverseCheck : ∀ i j : Idx,
    ∑ k, inv i k * row k.castSucc j = if i = j then 2 else 0 := by decide +kernel

lemma decodeInj {x y : Vec} (h : decode x = decode y) : x = y := by
  have f (z : Vec) (j : Idx) : ∑ k, decode z k * row k.castSucc j = z j * 2 := by
    unfold decode
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum,inverseCheck]
    simp
  funext j
  have t := f x j
  rw [h,f] at t
  omega

variable {V : Type}
noncomputable def masses (p : Port → V) (R : Reln V) (l : List (Edge V)) : Table :=
  fun i => branch R (fun S => if pull p S = ker (colors i) then 1 else 0) l

noncomputable def raw (p : Port → V) (l : List (Edge V)) := masses p Eq l

theorem exactRead (p : Port → V) (R : Reln V) (h : Equivalence R)
    (l : List (Edge V)) (j : Idx) :
    decode (fun i => (score R l ((trial i).map (send p)) : ℤ)) j =
      2 * visible (masses p R l) j := by
  induction l generalizing R with
  | nil =>
    obtain ⟨i,k⟩ := cover (pullEqv p h)
    have e : (fun a => (score R [] ((trial a).map (send p)) : ℤ)) = row i := by
      funext a
      rw [score_nil,force_pull,k]
      unfold row
      rw [check_eq]
    rw [e,evalRow]
    simp only [visible,masses,branch,k,uniqueColors,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero]
  | cons e l ih =>
    have i1 := ih R h
    have i2 := ih _ (glue_equiv h e)
    by_cases r : R e.1 e.2
    · simp only [score_cons,if_pos r,add_zero,visible,masses,branch] at i1 ⊢
      exact i1
    · unfold decode at *
      simp only [score_cons,if_neg r,Nat.cast_add,add_mul,Finset.sum_add_distrib,
        visible,masses,branch] at i1 i2 ⊢
      linarith only [i1,i2]

theorem decoded (p : Port → V) (l : List (Edge V)) (j : Idx) :
    decode (signature p l) j = 2 * visible (raw p l) j :=
  exactRead p Eq eqEquiv l j

theorem raw_iff (p : Port → V) (l k : List (Edge V)) :
    signature p l = signature p k ↔ visible (raw p l) = visible (raw p k) := by
  constructor
  · intro h
    funext j
    have t := decoded p l j
    rw [h,decoded] at t
    omega
  · intro h
    apply decodeInj
    funext j
    rw [decoded,decoded,h]

end ForestWords.Four
