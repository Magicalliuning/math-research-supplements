import Frozen
import TraceCheck
/-! Two finite forecasts, each certified using only the starting prefix.
Liuning Peng (Magicalliuning), with OpenAI Codex. -/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure Suffix303
namespace Trace303

def probe (l : List ℕ) (R : List ℕ) (L m : ℕ) : Bool :=
  available l L m && (List.range m).all (fun j => !available l L j || R.contains j)

theorem probe_ok {l R : List ℕ} {T : ℕ → Prop} {L m : ℕ} (target : T m)
    (e : probe l R L m = true) : Gate l T R.toFinset L := by
  simp only [probe,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true] at e
  refine ⟨m,target,e.1,?_⟩
  intro x hx good
  have h := e.2 x hx
  simp [good] at h
  exact .inr (List.mem_toFinset.mpr h)

def first52 := data.take 52

theorem trace52 : terms 52 = first52 :=
  authentic (k:=0) (xs:=first52) (by change replay [] first52 = true;decide +kernel)

theorem cert52 : Frozen first52 (fun y => y=104 ∨ y=113) [103].toFinset := by
  apply equal_width (w:=3)
  · intro x h
    simp at h
    subst x;decide +kernel
  intro i hi
  have : i ≤ 1 := by simpa using hi
  interval_cases i
  · exact probe_ok (m:=104) (.inl rfl) (by decide +kernel)
  · exact probe_ok (m:=113) (.inr rfl) (by decide +kernel)

theorem after_prefix {l : List ℕ} {k j m : ℕ} (proof : terms k = l)
    (absent : m ∉ l) (hit : a (j+1) = m) : k ≤ j := by
  by_contra! h
  have e := terms_getD_eq_a (n:=j+1) (N:=k) (by omega) (by omega)
  have lt : j < l.length := by rw [←proof,terms_length];exact h
  rw [proof,Nat.add_sub_cancel,List.getD_eq_getElem _ _ lt,hit] at e
  exact absent (e ▸ List.getElem_mem lt)

theorem forecast52 : ∃ j ≥ 52, j < 54 ∧ (a (j+1) = 104 ∨ a (j+1) = 113) := by
  have h := cert52
  rw [←trace52] at h
  obtain ⟨j,hj,e⟩ := frozen_hit h
  refine ⟨j,?_,by simpa using hj,e⟩
  rcases e with e|e
  · apply after_prefix trace52 _ e;decide +kernel
  · apply after_prefix trace52 _ e;decide +kernel

def first96 := data ++ [114, 44, 116, 92, 93, 117, 84, 35, 140, 118, 94, 25, 64, 150, 121, 45, 160, 1110]

set_option maxHeartbeats 5000000 in
theorem trace96 : terms 96 = first96 :=
  authentic (k:=0) (xs:=first96) (by change replay [] first96 = true;decide +kernel)

theorem cert96 : Frozen first96 (fun y => y=133 ∨ y=141) [131,132].toFinset := by
  apply equal_width (w:=3)
  · intro x h
    simp at h
    rcases h with rfl|rfl <;> decide +kernel
  intro i hi
  have : i ≤ 2 := by
    rw [show [131,132].toFinset.card = 2 by decide] at hi
    exact hi
  interval_cases i
  · exact probe_ok (m:=133) (.inl rfl) (by decide +kernel)
  · exact probe_ok (m:=141) (.inr rfl) (by decide +kernel)
  · exact probe_ok (m:=133) (.inl rfl) (by decide +kernel)

theorem forecast96 : ∃ j ≥ 96, j < 99 ∧ (a (j+1) = 133 ∨ a (j+1) = 141) := by
  have h := cert96
  rw [←trace96] at h
  obtain ⟨j,hj,e⟩ := frozen_hit h
  rw [show [131,132].toFinset.card = 2 by decide] at hj
  refine ⟨j,?_,hj,e⟩
  rcases e with e|e
  · apply after_prefix trace96 _ e;decide +kernel
  · apply after_prefix trace96 _ e;decide +kernel
end Trace303
#print axioms Trace303.forecast52
#print axioms Trace303.forecast96
