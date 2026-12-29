import Route

/-!
Simultaneous comparison of the two endpoint profiles.
Liuning Peng with OpenAI Codex, building on the sorted-displacement
construction of Chen, Fu, Wang and Zhou.
-/
namespace PrescribedSums
open Finset

structure Demands where
  a : ℕ
  b : ℕ
  u : Fin a → ℕ
  v : Fin b → ℕ
  hu : Monotone u
  hv : Monotone v
  pos : ∀ j, 1 ≤ v j

structure Matching (d : Demands) where
  S : Finset ℕ
  T : Finset ℕ
  up : S = route d.u T
  down : T = route d.v S

noncomputable def solve (d : Demands) : Matching d :=
  let h := simultaneous d.hu d.hv d.pos
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1,h.choose_spec.choose_spec.2⟩

variable {d e : Demands}

theorem Matching.sc (m : Matching d) : m.S.card = d.a := by rw [m.up,route_card d.hu]
theorem Matching.tc (m : Matching d) : m.T.card = d.b := by rw [m.down,route_card d.hv]

def Dominates (e d : Demands) : Prop :=
  d.a + d.b ≤ e.a+e.b ∧
  (∀ k, 1 ≤ k → tailCount d.u k ≤ tailCount e.u k) ∧
  ∀ k, 1 ≤ k → tailCount e.v k + (d.a+d.b) ≤ tailCount d.v k + (e.a+e.b)

theorem comparison (m : Matching d) (n : Matching e) (h : Dominates e d) (l : ℕ) :
    after m.S l ≤ after n.S l ∧
    after n.T l + (d.a+d.b) ≤ after m.T l + (e.a+e.b) := by
  obtain ⟨card,pos,neg⟩ := h
  induction l using Nat.strong_induction_on with
  | h l ih =>
    have t : after n.T l + (d.a+d.b) ≤ after m.T l + (e.a+e.b) := by
      let extra := (e.a+e.b)-(d.a+d.b)
      have le : after n.T l ≤ after m.T l + extra := by
        rw [n.down,m.down]
        apply route_compare e.hv d.hv _ _ _ _ 1 d.pos
        · intro k kl
          by_cases zero : k = 0
          · rw [zero]
            simp only [before,Nat.not_lt_zero,filter_false,card_empty]
            have eq := neg 1 le_rfl
            have all (D : Demands) : tailCount D.v 1 = D.b := by
              simp [tailCount,D.pos]
            rw [all d,all e] at eq
            dsimp [extra]; omega
          have hy := (ih k (by omega)).1
          have x := parts m.S k
          have y := parts n.S k
          rw [m.sc] at x
          rw [n.sc] at y
          dsimp [extra]; omega
        · intro k hk
          have := neg k hk
          dsimp [extra]; omega
      dsimp [extra] at le
      omega
    refine ⟨?_,t⟩
    rw [m.up,n.up]
    apply route_compare d.hu e.hu _ _ _ 0 0 (fun _ => Nat.zero_le _)
    · intro k kl
      have cmp : after n.T k + (d.a+d.b) ≤ after m.T k + (e.a+e.b) := by
        rcases lt_or_eq_of_le (show k ≤ l by omega) with lt|eq
        · exact (ih k lt).2
        · exact eq.symm ▸ t
      have x := parts m.T k
      have y := parts n.T k
      rw [m.tc] at x
      rw [n.tc] at y
      omega
    · intro k hk
      exact pos k hk

end PrescribedSums
