import Peaks
import Rows
/-!
# Replacing the free digits of an internal window on A303462

Liuning Peng (Magicalliuning), with OpenAI Codex.
The input records one term, an internal position and a replacement.
All replacement outputs must occur strictly earlier.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

theorem same_word_index {p q : ℕ} (eq : W p = W q) : p=q := by
  have aeq : a (p+1) = a (q+1) := by
    have h := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) eq
    simpa only [W,word,List.reverse_reverse,Nat.ofDigits_digits] using h
  let N := p+q+1
  have i : p < (terms N).length := by rw [terms_length];unfold N;omega
  have j : q < (terms N).length := by rw [terms_length];unfold N;omega
  have pp := terms_getD_eq_a (n:=p+1) (N:=N) (by omega) (by unfold N;omega)
  have qq := terms_getD_eq_a (n:=q+1) (N:=N) (by omega) (by unfold N;omega)
  rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ i] at pp
  rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ j] at qq
  exact (good N).1.1.getElem_inj_iff.mp (pp.trans (aeq.trans qq.symm))

def windowAt (y n : ℕ) : Fin n → ℕ := fun j => D (y+j.val)

def cutBack (p : ℕ) := 1 + (cut p + (W p).length)%2
def keepLen (p : ℕ) := (W p).length - cutBack p
def spare (p : ℕ) : Fin 2 → Fin 10 :=
  fun j => ⟨(W p).getD (keepLen p + j.val) 0,word_bound _ _⟩

def update {v : ℕ} (p o : ℕ) (f : Fin (v-1) → Fin 10) (j : ℕ) : ℕ :=
  if o+2 ≤ j ∧ j < o+2*v ∧ (cut p+j)%2=1 then
    if h : (j-o)/2-1 < v-1 then (f ⟨(j-o)/2-1,h⟩).val else 0
  else (W p).getD j 0

/-- The first pair is kept, to preserve the leading digit. The last
one or two positions of the host are outside the chosen window. -/
structure Painted (p o v i : ℕ) (f : Fin (v-1) → Fin 10) : Prop where
  space : o + 2*v+2 ≤ (W p).length
  size : (W i).length = keepLen p
  copy : ∀ j < keepLen p, (W i).getD j 0 = update (v:=v) p o f j

theorem crop {p o v : ℕ} (vpos : 0 < v) (space : o+2*v+2 ≤ (W p).length)
    (f : Fin (v-1) → Fin 10) : ∃ i < p, Painted p o v i f := by
  let r := keepLen p
  have small : r < (W p).length := by unfold r keepLen cutBack;omega
  have rp : 0 < r := by unfold r keepLen cutBack;omega
  have guard : (cut p+r)%2 ≠ 0 := by unfold r keepLen cutBack;omega
  have ok : Supports 0 (update (v:=v) p o f) := by
    constructor
    · intro j
      unfold update
      split
      · split
        · exact Fin.isLt _
        · decide
      · exact word_bound _ _
    · intro _
      rw [update, if_neg (by omega)]
      exact lead (step p).1.1
  obtain ⟨x,hx,l,e⟩ := large_word _ ok (r-1)
  rw [Nat.sub_add_cancel rp] at l e
  have fits : Fits (stream p) x := by
    apply compatible (l.trans_lt small)
    · rw [l]
      intro j hj ph
      rw [e j hj,update,if_neg (by omega)]
    rw [l]
    exact fun h => False.elim (guard h)
  obtain ⟨i,hi,q⟩ := List.mem_iff_getElem.mp (earlier hx fits (shorter (l.trans_lt small)))
  have ip := hi
  rw [terms_length] at ip
  have eq := terms_getD_eq_a (n:=i+1) (N:=p) (by omega) (by omega)
  rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ hi,q] at eq
  have w : W i = word x := by rw [W,←eq]
  exact ⟨i,ip,space,(by rw [w];exact l),fun j hj => by rw [w,e j hj]⟩

theorem projected_next (j k : ℕ) :
    project (j+1) k = (project j k + 1)/2 := by
  suffices e : ∀ z, project (j+1) k ≤ z ↔ (project j k + 1)/2 ≤ z from
    le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)
  intro z
  rw [up_iff,show (project j k+1)/2 ≤ z ↔ project j k ≤ z*2 by omega,
    up_iff,pow_succ',mul_assoc]

theorem copied (t : ℕ) : D (2*t) = D t := by
  have e : 2*t < cut (2*t+1) := lt_of_lt_of_le (by omega) (longer_tape _)
  rw [←stable e,←stable (show t < cut (2*t+1) by omega)]
  exact (good _).1.2.2 t e

theorem Painted.inner {p o v i : ℕ} {f : Fin (v-1) → Fin 10} (h : Painted p o v i f) :
    o+2*v ≤ keepLen p := by
  have := h.space
  unfold keepLen cutBack
  omega

/-- The cropped output and the offset recover the free assignment.
The offset and original parity also recover the next half-scale window. -/
theorem Painted.free {p o v i : ℕ} {f : Fin (v-1) → Fin 10} (h : Painted p o v i f)
    (j : Fin (v-1)) :
    (W i).getD (o+2*(j.val+1)+(1-(cut p+o)%2)) 0 = (f j).val := by
  have := h.inner
  rw [h.copy _ (by omega),update,if_pos (by omega)]
  simp only [show (o+2*(j.val+1)+(1-(cut p+o)%2)-o)/2-1 = j.val by omega,
    dif_pos j.isLt]

theorem Painted.forced {p o v i : ℕ} {f : Fin (v-1) → Fin 10} (h : Painted p o v i f)
    (j : Fin v) :
    (W i).getD (o+2*j.val+(cut p+o)%2) 0 = windowAt ((cut p+o+1)/2) v j := by
  have := h.inner
  have := h.space
  rw [h.copy _ (by omega),update,if_neg (by omega),←digit p _ (by omega)]
  unfold windowAt
  rw [show cut p+(o+2*j.val+(cut p+o)%2) = 2*((cut p+o+1)/2+j.val) by omega,copied]

/-- The original window and a suffix of at most two digits recover the
entire original term once the cropped output is given. -/
theorem Painted.recover {p q o v i : ℕ} {f g : Fin (v-1) → Fin 10}
    (h : Painted p o v i f) (h' : Painted q o v i g)
    (back : cutBack p = cutBack q) (extra : spare p = spare q)
    (old : windowAt (cut p+o) (2*v) = windowAt (cut q+o) (2*v)) : p=q := by
  have size : keepLen p = keepLen q := h.size.symm.trans h'.size
  have a := h.space
  have b := h'.space
  have sameLength : (W p).length = (W q).length := by
    unfold keepLen at size
    have s : cutBack p ≤ 2 := by unfold cutBack;omega
    omega
  apply same_word_index
  apply List.ext_getElem sameLength
  intro j hj hj'
  rw [←List.getD_eq_getElem _ 0 hj,←List.getD_eq_getElem _ 0 hj']
  by_cases large : keepLen p ≤ j
  · have sb : (W p).length ≤ keepLen p+2 := by unfold keepLen cutBack;omega
    let r : Fin 2 := ⟨j-keepLen p,by omega⟩
    have e := congrArg Fin.val (congrFun extra r)
    change (W p).getD (keepLen p+(j-keepLen p)) 0 =
      (W q).getD (keepLen q+(j-keepLen p)) 0 at e
    rw [←size,Nat.add_sub_of_le large] at e
    exact e
  by_cases mid : o ≤ j ∧ j < o+2*v
  · have e := congrFun old ⟨j-o,by omega⟩
    change D (cut p+o+(j-o)) = D (cut q+o+(j-o)) at e
    rw [Nat.add_assoc,Nat.add_assoc (cut q),Nat.add_sub_of_le mid.1,digit _ _ hj,digit _ _ hj'] at e
    exact e
  have e := (h.copy j (by omega)).symm.trans (h'.copy j (by omega))
  rw [update, if_neg (by omega),update,if_neg (by omega)] at e
  exact e

end
end Suffix303
#print axioms Suffix303.Painted.recover
