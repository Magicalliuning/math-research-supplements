import Budget
import TraceCheck
/-! Cross-phase consumption in an actual priority profile.
Liuning Peng (Magicalliuning), with OpenAI Codex. -/
open OMA.S_oeis_a303462 Erasure Suffix303
namespace Trace303

noncomputable def pending (m k : ℕ) (p : ℕ) := blockers m p \ stock k

def readAt (m : ℕ) (reference current : List ℕ) :=
  (Finset.Ico 1 m).filter fun x => fits (tape reference) x = true ∧ x ∉ current

theorem read_ok {m k p i : ℕ} (h : Chance m i) (e : phase i = p) :
    pending m k p = readAt m (terms i) (terms k) := by
  subst p
  ext x
  simp only [pending,Finset.mem_sdiff,blocker_iff,stock,List.mem_toFinset,
    readAt,Finset.mem_filter,Finset.mem_Ico,fits_iff (good i).1.2.2]
  by_cases lt : x < m
  · change _ ↔ (_ ∧ _) ∧ Fits (stream i) x ∧ _
    rw [profile_exact (k:=i) h lt.le]
    tauto
  · simp [lt]

theorem chance63 : Chance 73 63 := by
  have f : Fits (stream 63) 73 := inventory_loss.2.2.2.2.2.2.1
  have l : (word 73).length < cut 63 := by
    unfold cut stream
    rw [known_prefix (by decide)]
    decide +kernel
  exact ⟨l,(slot_iff (good _).1.2.2 l).mp f⟩

theorem consumed_elsewhere :
    pending 73 63 1 = {43,63} ∧ a 64 = 43 ∧ pending 73 64 1 = {63} ∧
    pending 73 67 1 = {63} ∧ phase 67 = 0 ∧ ¬Chance 73 67 ∧
    a 68 = 63 ∧ pending 73 68 1 = ∅ ∧
    phase 77 = 1 ∧ Chance 73 77 ∧ a 78 = 73 := by
  have e : phase 63 = 1 := inventory_loss.2.2.1
  refine ⟨?_,check_at (k:=63) (by decide) (by decide +kernel),?_,?_,?_,?_,
    check_at (k:=67) (by decide) (by decide +kernel),?_,inventory_loss.2.2.2.1,?_,
    check_at (k:=77) (by decide) (by decide +kernel)⟩
  · rw [read_ok chance63 e,known_prefix (by decide)]
    decide +kernel
  · rw [read_ok chance63 e,known_prefix (by decide),known_prefix (by decide)]
    decide +kernel
  · rw [read_ok chance63 e,known_prefix (by decide),known_prefix (by decide)]
    decide +kernel
  · unfold phase cut stream
    rw [known_prefix (by decide)]
    decide +kernel
  · intro h
    have f : fits (tape (terms 67)) 73 = true := (fits_iff (good _).1.2.2 _).mpr (chance_fit h)
    rw [known_prefix (by decide)] at f
    exact (by decide +kernel : ¬fits (tape (data.take 67)) 73 = true) f
  · rw [read_ok chance63 e,known_prefix (by decide),known_prefix (by decide)]
    decide +kernel
  · have f : Fits (stream 77) 73 := inventory_loss.2.2.2.2.2.2.2.1
    have l : (word 73).length < cut 77 := by
      unfold cut stream
      rw [known_prefix (by decide)]
      decide +kernel
    exact ⟨l,(slot_iff (good _).1.2.2 l).mp f⟩
end Trace303
#print axioms Trace303.consumed_elsewhere
