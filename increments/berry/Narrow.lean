import Mesh
import Frontier

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryLattice
open OMA.S_finance_berry_two_armed_bandit
open BerryShift (BadStep flip frontier_iff)

def Resonant (n : ℕ) (u t : ℝ) : Prop :=
  ∃ i d : ℕ, 1 ≤ i ∧ 2*i < n ∧ d ≤ i ∧ (i:ℝ)*u < d ∧
    4*(d-i*u)*(t+n-1) < u*((n:ℝ)-2)^2

theorem restriction {k : ℕ} {a b c d : ℝ} (bad : BadStep k a b c d) :
    3 < ((k:ℝ)+1)*(1-c/(c+d)) ∧ Resonant (k+1) (1-c/(c+d)) (c+d) := by
  obtain ⟨ha,hb,hc,hd,hs,he,hr,prev,drop⟩ := bad
  have g := (flip k a b c d ha hb hc hd he prev).mpr drop
  have hn : ¬pullSecond (k+1) a b c d ≤ pullFirst (k+1) a b c d := (sub_neg.mp g).not_ge
  constructor
  · by_contra! h
    exact hn (BerryCrossing.high_mean (k+1) a b c d ha hb hc hd hs.le he.ge
      (by rwa [Nat.cast_succ, he]))
  have h1 : c+d+4 < a+b+((k:ℝ)+1) := hr.1
  have h2 : 2 < ((k+1:ℕ):ℝ) := by push_cast; linarith
  have h3 : 0 < 1-c/(c+d) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  let n : ℕ := k+1
  let u := 1-c/(c+d)
  let t := c+d
  have hden : 0 < 4*(t+n-1) := by unfold t n; linarith
  have hpos : 0 < u*((n:ℝ)-2)^2 := mul_pos h3 (pow_pos (sub_pos.mpr h2) _)
  let δ := u*((n:ℝ)-2)^2/(4*(t+n-1))
  have hδ : 0 < δ := div_pos hpos hden
  have heq : 4*δ*(t+n-1) = u*((n:ℝ)-2)^2 := by
    rw [mul_comm 4 δ,mul_assoc]
    exact div_mul_cancel₀ _ hden.ne'
  have hns : ¬ Separated n u δ := by
    intro sep
    exact hn (real_window n a b c d (c/(c+d)) δ ha hb hc hd hs.le le_rfl he.ge hδ sep heq.ge)
  unfold Separated at hns
  push Not at hns
  obtain ⟨i,f,hf,hfi,hd',hlo,hhi⟩ := hns
  refine ⟨i,f,hf,hfi,hd',hlo,?_⟩
  have hlt : (f:ℝ)-i*u < δ := by linarith
  change 4*((f:ℝ)-i*u)*(t+n-1) < u*((n:ℝ)-2)^2
  linarith only [heq,mul_lt_mul_of_pos_right hlt hden]

theorem remaining_iff :
    (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a + b ≤ c + d →
    c / (c + d) ≤ a / (a + b) → pullSecond N a b c d ≤ pullFirst N a b c d) ↔
    ¬ ∃ (k : ℕ) (a b c d : ℝ), BadStep k a b c d ∧
      3 < ((k:ℝ)+1)*(1-c/(c+d)) ∧ Resonant (k+1) (1-c/(c+d)) (c+d) := by
  rw [frontier_iff]
  constructor
  · rintro h ⟨k,a,b,c,d,bad,_⟩
    exact h ⟨k,a,b,c,d,bad⟩
  rintro h ⟨k,a,b,c,d,bad⟩
  exact h ⟨k,a,b,c,d,bad,restriction bad⟩

end BerryLattice
#print axioms BerryLattice.restriction
#print axioms BerryLattice.remaining_iff
