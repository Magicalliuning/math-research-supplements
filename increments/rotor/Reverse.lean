import Readout

noncomputable section
namespace RotorCycles
open Finset OMA.S_oeis_a402155

def digit (z : ZTable) : ZTable := fun v => z v % 4
def turns (z : ZTable) : ZTable := fun v => z v / 4

lemma reconstruct (z : ZTable) (v : ℤ × ℤ) : z v = 4*turns z v + digit z v := by
  unfold turns digit
  omega

lemma down_real {n : ℕ} {z : ZTable} (h : Balanced n z) (x y : ℤ) (hy : 1 ≤ y) :
    down (digit z) (turns z) x y = turns z (x,y-1) + injection n x y := by
  have bal := h.2.2 x y hy
  have e : ZA z x y = turns z (x,y+1) + turns z (x-1,y) +
      turns z (x,y-1) + turns z (x+1,y) + ZA (digit z) x y := by
    rw [← split_ZA]
    exact congrArg (fun w => ZA w x y) (funext (reconstruct z))
  unfold down
  linarith only [bal,e,reconstruct z (x,y)]

def capAt (z : ZTable) (H : ℕ) : Prop :=
  ∀ v, z v ≠ 0 → -(H:ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H

lemma enclose {n : ℕ} {z : ZTable} (h : Balanced n z) : ∃ H, capAt z H := by
  obtain ⟨S,hS⟩ := h.1
  refine ⟨S.sup (fun v => v.1.natAbs + v.2.natAbs),?_⟩
  intro v hv
  have b := le_sup (f:=fun w : ℤ × ℤ => w.1.natAbs+w.2.natAbs) (hS v hv)
  have a : 1 ≤ v.2 := by by_contra! e;exact hv (h.2.1 v (by omega))
  omega

theorem recover_interior {n H : ℕ} {z : ZTable} (h : Balanced n z) (b : capAt z H)
    (t : ℕ) (x y : ℤ) (hy : 1 ≤ y) (ht : (H:ℤ) < y+t) :
    sweep (digit z) t (x,y) = turns z (x,y) := by
  induction t generalizing x y with
  | zero =>
    have e : z (x,y) = 0 := by
      by_contra ne
      have p : y ≤ H := (b _ ne).2.2.2
      omega
    simp [sweep,turns,e]
  | succ t ih =>
    change down (digit z) (sweep (digit z) t) x (y+1) = _
    have eq : down (digit z) (sweep (digit z) t) x (y+1) =
        down (digit z) (turns z) x (y+1) := by
      unfold down
      rw [ih _ _ (by omega) (by omega), ih _ _ (by omega) (by omega),
          ih _ _ (by omega) (by omega), ih _ _ (by omega) (by omega)]
    rw [eq,down_real h _ _ (by omega)]
    simp [injection,show y ≠ 0 by omega]

theorem decode_of_balance {n H : ℕ} {z : ZTable} (h : Balanced n z) (b : capAt z H) :
    Decode n H (digit z) := by
  have hd : Digits H (digit z) := by
    constructor
    · intro v; unfold digit; omega
    · intro v e; apply b; intro f; simp [digit,f] at e
  refine ⟨hd,fun x => ?_⟩
  have e (a y : ℤ) (hy : 1 ≤ y) : book H (digit z) (a,y) = turns z (a,y) :=
    recover_interior h b _ _ _ hy (by omega)
  have eq : down (digit z) (book H (digit z)) x 1 = down (digit z) (turns z) x 1 := by
    unfold down
    rw [e _ _ le_rfl,e _ _ (by omega),e _ _ le_rfl,e _ _ le_rfl]
  have top := recurrence hd x 1 le_rfl
  rw [eq,down_real h x 1 le_rfl] at top
  simpa [turns,h.2.1 (x,0) le_rfl,injection] using top

theorem exists_array (n : ℕ) : ∃ H d, Decode n H d := by
  obtain ⟨H,b⟩ := enclose (actual n)
  exact ⟨H,digit (realTable n),decode_of_balance (actual n) b⟩

theorem exact_range (n : ℕ) (v : ℤ → ℤ) :
    (∀ m : ℤ, v m = (c n m : ℤ)) ↔
    ∃ H d, Decode n H d ∧ v = exitValue H d := by
  constructor
  · intro h
    obtain ⟨H,d,hd⟩ := exists_array n
    exact ⟨H,d,hd,funext fun m => (h m).trans (readout hd m).symm⟩
  · rintro ⟨H,d,hd,rfl⟩ m
    exact readout hd m

def digitScore (n H : ℕ) (d : ZTable) : ℤ :=
  2*(exitValue H d 0 + exitValue H d 1) - n

theorem score_iff :
    (∃ b : ℤ, ∀ n : ℕ, |2*((c n 0:ℤ)+c n 1)-n| ≤ b) ↔
    ∃ b : ℤ, ∀ (n H : ℕ) (d : ZTable), Decode n H d → |digitScore n H d| ≤ b := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,fun n H d hd => ?_⟩
    rw [digitScore,readout hd,readout hd]
    exact h n
  · rintro ⟨b,h⟩
    refine ⟨b,fun n => ?_⟩
    obtain ⟨H,d,hd⟩ := exists_array n
    simpa only [digitScore,readout hd] using h n H d hd

end RotorCycles
end

#print axioms RotorCycles.exists_array
#print axioms RotorCycles.exact_range
#print axioms RotorCycles.score_iff
