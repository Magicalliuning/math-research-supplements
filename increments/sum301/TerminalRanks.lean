import Transport
import Window

/-!
# Eventual sets of terminal digits must support a carry transition cycle
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Problem source: https://oeis.org/A301743.
-/

namespace Sum301.Transport
open OMA.S_oeis_a301743 Crossings

/-- R describes all sufficiently late units digits. P describes a
possibly rarer family of arbitrarily long terminal blocks. -/
def Repeats (a : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ K N, ∃ i ≥ N, ∀ k ≤ K, P (digit (a i) k)

def Successor (R P : ℕ → Prop) (z : ℕ) : Prop :=
  R z ∧ ∃ x y c, P x ∧ R y ∧ c ≤ 1 ∧ (x+y+c)%10 = z

theorem repeat_step {a : ℕ → ℕ} {s : ℕ} (cut : Guarded a s) (ha : Valid a)
    (R : ℕ → Prop) (nz : ∀ x, R x → x ≠ 0)
    (eventually : ∃ N, ∀ i ≥ N, R (a i%10)) {P : ℕ → Prop} (rep : Repeats a P) :
    Repeats a (Successor R P) := by
  intro K N
  obtain ⟨M,hM⟩ := stack cut ha R nz eventually K
  obtain ⟨H,I,hI⟩ := bounded_shift cut ha K (N+M)
  obtain ⟨B,hB⟩ := stack cut ha R nz eventually (H+K)
  obtain ⟨i,hi,hp⟩ := rep (H+K) (I+B)
  obtain ⟨j,hj,h,hh,eq⟩ := hI i (by omega)
  refine ⟨j,by omega,?_⟩
  intro k hk
  obtain ⟨c,hc,he⟩ := digit_add (a i) (a (i+1)) (h+k)
  exact ⟨hM j (by omega) _ hk,_,_,c,hp _ (Nat.add_le_add hh hk),
    hB (i+1) (by omega) _ (Nat.add_le_add hh hk),hc,he.symm.trans (eq k hk)⟩

/-- An increasing rank excludes an eventual finite alphabet. The
outgoing edge appends a partner digit and a possible incoming carry.
The test is necessary only. -/
theorem escape {a : ℕ → ℕ} {s : ℕ} (cut : Guarded a s) (ha : Valid a)
    (R : ℕ → Prop) (nz : ∀ x, R x → x ≠ 0) (rank : ℕ → ℕ)
    (inc : ∀ x y c, R x → R y → c ≤ 1 → R ((x+y+c)%10) →
      rank x < rank ((x+y+c)%10)) (N : ℕ) :
    ∃ i ≥ N, ¬ R (a i%10) := by
  by_contra! eventual
  have ev : ∃ M, ∀ i ≥ M, R (a i%10) := ⟨N,eventual⟩
  have grow (b : ℕ) : Repeats a (fun x => R x ∧ b ≤ rank x) := by
    induction b with
    | zero =>
      intro K B
      obtain ⟨M,hM⟩ := stack cut ha R nz ev K
      exact ⟨B+M,by omega,fun k hk => ⟨hM _ (by omega) _ hk,Nat.zero_le _⟩⟩
    | succ b ih =>
      intro K B
      obtain ⟨i,hi,all⟩ := repeat_step cut ha R nz ev ih K B
      refine ⟨i,hi,?_⟩
      intro k hk
      obtain ⟨hz,x,y,c,⟨hx,hb⟩,hy,hc,he⟩ := all k hk
      refine ⟨hz,?_⟩
      rw [←he] at hz ⊢
      exact hb.trans_lt (inc x y c hx hy hc hz)
  obtain ⟨i,_,h⟩ := grow ((Finset.range 10).sup rank + 1) 0 0
  have high := (h 0 le_rfl).2
  have low : rank (digit (a i) 0) ≤ (Finset.range 10).sup rank :=
    Finset.le_sup (Finset.mem_range.mpr (Nat.mod_lt _ (by decide : 0<10)))
  omega

theorem greedy_escape {a : ℕ → ℕ} (he : IsLexEarliest a)
    (R : ℕ → Prop) (nz : ∀ x, R x → x ≠ 0) (rank : ℕ → ℕ)
    (inc : ∀ x y c, R x → R y → c ≤ 1 → R ((x+y+c)%10) →
      rank x < rank ((x+y+c)%10)) (N : ℕ) :
    ∃ i ≥ N, ¬ R (a i%10) := by
  have ha := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex he).1
  have cut : Guarded a 12 := fun _ hi _ _ _ hm hd e =>
    OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut he ha hi hm hd e
  exact escape cut ha R nz rank inc N

theorem low_escape {a : ℕ → ℕ} (he : IsLexEarliest a) (N : ℕ) :
    ∃ i ≥ N, a i%10 = 0 ∨ 5 ≤ a i%10 := by
  obtain ⟨i,hi,h⟩ := greedy_escape he (fun x => 1 ≤ x ∧ x ≤ 4)
    (by intro x hx;omega) id (by intro x y c hx hy hc h;dsimp;omega) N
  exact ⟨i,hi,by omega⟩

theorem high_escape {a : ℕ → ℕ} (he : IsLexEarliest a) (N : ℕ) :
    ∃ i ≥ N, a i%10 ≤ 4 ∨ a i%10 = 9 := by
  obtain ⟨i,hi,h⟩ := greedy_escape he (fun x => 5 ≤ x ∧ x ≤ 8)
    (by intro x hx;omega) (fun x => 10-x) (by intro x y c hx hy hc h;omega) N
  exact ⟨i,hi,by omega⟩

end Sum301.Transport
