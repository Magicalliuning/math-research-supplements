import Stage606
import ProtocolProbe

/-!
# Failure of a six-digit state summary on the actual A301743 trajectory
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The cut after n terms chooses the OEIS term at position n+1.
-/
namespace Sum301.Trace
open OMA.S_oeis_a301743 Crossings

def Responds (a : ℕ → ℕ) (f : List ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n lag m, 12 ≤ n →
    digitStr (sums a) (n-1) = digitStr a n ++ lag →
    0 < m → (∀ i < n, a i ≠ m) →
    (∀ x, 0 < x → x < m → ∃ i < n, a i=x) →
    f (lag.take 6) ((digitStr a n).length%2) (lag.length%2) m = a n

theorem read_at {a : ℕ → ℕ} {f : List ℕ → ℕ → ℕ → ℕ → ℕ}
    (rule : Responds a f) {n x L W : ℕ} {b : Bool} (hn : 12 ≤ n)
    (h : AtCut a n x L W b) :
    f [4,0,7,5,1,4] (L%2) (W%2) 53 = x := by
  obtain ⟨hx,ht,⟨lag,hl,hw,hh⟩,_,absent,cover⟩ := h
  have he := rule n lag 53 hn hl (by decide) absent cover
  rwa [hh,ht,hw,hx] at he

theorem no_summary {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    ¬ ∃ f, Responds a f := by
  rintro ⟨f,rule⟩
  have h : f [4,0,7,5,1,4] 1 1 53 = 407 := read_at rule (by decide : 12 ≤ 548) (row548 ha)
  have g : f [4,0,7,5,1,4] 1 1 53 = 4075 := read_at rule (by decide : 12 ≤ 606) (row606 ha)
  exact (by decide : (407:ℕ) ≠ 4075) (h.symm.trans g)

theorem actual_offer {a : ℕ → ℕ} {n x L W : ℕ} {b : Bool}
    (h : AtCut a n x L W b) : Inventory.Before a n 4075 := by
  obtain ⟨_,_,⟨lag,hl,_,hh⟩,_⟩ := h
  refine ⟨1,4 :: lag.drop 6,by decide,?_⟩
  have he : D 4075 = [4,0,7,5] := by decide
  have hq := List.take_append_drop 6 lag
  rw [hh] at hq
  rw [hl,he,List.append_assoc]
  exact congrArg (digitStr a n ++ ·) hq.symm

theorem actual_rows {a : ℕ → ℕ} (ha : IsLexEarliest a) (b : Bool) :
    let n := if b then 606 else 548
    Inventory.Before a n 4075 ∧
    ((∃ i < n, a i = 407) ↔ Probe.used407 b = true) ∧
    a n = Probe.chosen b := by
  cases b
  · have h := row548 ha
    exact ⟨actual_offer h,h.2.2.2.1,h.1⟩
  · have h := row606 ha
    exact ⟨actual_offer h,h.2.2.2.1,h.1⟩

end Sum301.Trace

#print axioms Sum301.Trace.correct
#print axioms Sum301.Trace.run_correct
#print axioms Sum301.Trace.seed_correct
#print axioms Sum301.Trace.at_state
#print axioms Sum301.Trace.no_summary
#print axioms Sum301.Trace.actual_offer
#print axioms Sum301.Trace.actual_rows
