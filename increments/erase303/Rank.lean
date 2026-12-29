import Siblings
/-! Real index order on aligned block trees. Liuning Peng, with OpenAI Codex. -/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303

/-- A single periodic sequence prescribes every relative even place of
every concatenation in a decade of equal even width. -/
theorem common_lane {b L : ℕ} (hb : 0 < b) (ten : 10 ∣ b)
    (lb : (word b).length = L) (ev : L%2=0) :
    ∃ w : ℕ → ℕ, Function.Periodic w (L/2) ∧ w 0 ≠ 0 ∧
      ∀ ds : List (Fin 10), (chunk b ds).length = L*ds.length ∧
        ∀ j < L*ds.length, j%2=0 → (chunk b ds).getD j 0 = w (j/2) := by
  obtain ⟨x,rfl⟩ := ten
  have hx : 0 < x := by omega
  let w (j : ℕ) := (word (10*x)).getD (2*(j%(L/2))) 0
  have per : Function.Periodic w (L/2) := by
    intro j
    unfold w
    rw [Nat.add_mod_right]
  have zero : word (10*x) = word x ++ [0] := by simpa using unit_digit x hx 0
  have lx : (word x).length+1 = L := by rw [zero,List.length_append] at lb;exact lb
  have len (a : Fin 10) : (word (10*x+a.val)).length = L := by
    rw [unit_digit x hx a,List.length_append];exact lx
  have digits (a : Fin 10) (j) (hj : j < L) (p : j%2=0) :
      (word (10*x+a.val)).getD j 0 = w (j/2) := by
    unfold w
    rw [Nat.mod_eq_of_lt (by omega : j/2 < L/2),show 2*(j/2) = j by omega,
      unit_digit x hx a,zero,List.getD_append _ _ _ _ (by omega),List.getD_append _ _ _ _ (by omega)]
  refine ⟨w,per,?_,fun ds => ⟨chunk_length len ds,chunk_even len per ev digits ds⟩⟩
  simpa [w] using lead hb

/-- All nonempty nodes, even on separate branches and at unequal depths,
must occur in increasing numerical order among themselves. -/
theorem tree_order {b u : ℕ} (hb : 0 < b) (ten : 10 ∣ b) (even : EvenTree b u)
    (existsOne : InImage (node b u [0]))
    {ds es : List (Fin 10)} (hd : ds ≠ []) (he : es ≠ [])
    {k : ℕ} (val : a (k+1) = node b u es) (lt : node b u ds < node b u es) :
    ∃ i < k, a (i+1) = node b u ds := by
  let L := (word b).length
  obtain ⟨i,hi⟩ := existsOne
  obtain ⟨_,ph,ep⟩ := even [0] (by simp) i hi
  have wi : W i = word u ++ word b := by
    rw [W,hi,concat_digits]
    simp [chunk]
  rw [add,wi,List.length_append] at ep
  have ev : L%2=0 := by unfold L;omega
  obtain ⟨w,per,nz,lane⟩ := common_lane hb ten (show (word b).length = L from rfl) ev
  have ed := lane ds
  have ee := lane es
  obtain ⟨late,phase,_⟩ := even es he k val
  have wk : W k = word u ++ chunk b es := by rw [W,val,concat_digits]
  let m := node b u ds
  have wm : word m = word u ++ chunk b ds := concat_digits _ _ _
  have ml : (word m).length = (word u).length + L*ds.length := by rw [wm,List.length_append,ed.1]
  have kl : (W k).length = (word u).length + L*es.length := by rw [wk,List.length_append,ee.1]
  have mk : m < a (k+1) := by rw [val];exact lt
  have le : (word m).length ≤ (W k).length := le_of_not_gt fun h => mk.not_gt (shorter h)
  have lp : 0 < (word m).length := by
    have := Nat.mul_pos (headsize hb) (List.length_pos_of_ne_nil hd)
    change 0 < L*ds.length at this
    omega
  have mp : 0 < m := by
    by_contra! h
    simp [show m=0 by omega,word] at lp
  have agree (j) (hj : j < (word m).length) (p : (cut k+j)%2=0) :
      (word m).getD j 0 = (W k).getD j 0 := by
    rw [wm,wk]
    by_cases before : j < (word u).length
    · rw [List.getD_append _ _ _ _ before,List.getD_append _ _ _ _ before]
    rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),
      ed.2 _ (by omega) (by omega),ee.2 _ (by omega) (by omega)]
  have fit : Fits (stream k) m := by
    rcases le.eq_or_lt with eq|short
    · have sim : SelfSimilar (stream k) := (good k).1.2.2
      have small := strict_cap late
      apply (slot_iff sim (show (word m).length < cut k by omega)).mpr
      have old := (slot_iff sim (m:=a (k+1)) small).mp (step k).1.2.2
      refine ⟨fun j hj p => (agree j hj p).trans (old.1 j (hj.trans_eq eq) p),?_⟩
      rw [eq];exact old.2
    apply compatible short agree
    intro _
    rw [wk,ml,List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left,
      ee.2 _ (by omega) (by rw [Nat.mul_mod,ev];simp)]
    have e : L*ds.length/2 = L/2*ds.length := by
      have h := congrArg (fun z => z*ds.length) (show L = 2*(L/2) by omega)
      rw [h,mul_assoc];omega
    rw [e,periodic_zero per];exact nz
  obtain ⟨j,hj,q⟩ := List.mem_iff_getElem.mp (earlier mp fit mk)
  have jk := hj
  rw [terms_length] at jk
  have y := terms_getD_eq_a (N:=k) (n:=j+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ hj,q] at y
  exact ⟨j,jk,y.symm⟩
end Suffix303
#print axioms Suffix303.tree_order
