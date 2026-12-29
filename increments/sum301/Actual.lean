import Window
import OMAReductions.R_oeis_a301743_R1_H2_R2
import PrefixGrowth

/-!
# Ordinary prefix growth for the actual A301743 stream and the queue law

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The queue specification and guarded cut argument follow PR 385781
by @bjquinn. Original question: https://oeis.org/A301743.
-/

namespace Sum301
open OMA.S_oeis_a301743

theorem actual_guards {a : ℕ → ℕ} (ha : IsLexEarliest a) : Guarded a 12 := by
  intro i hi m d w hm hd e
  exact OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut ha
    (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1 hi hm hd e

theorem actual_growth_iff {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    FullGrowth (Prefixes a 12) ↔ FullGrowth (Set.range a) :=
  prefix_growth_iff (actual_guards ha)

def Queue (a : ℕ → ℕ) : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
  (∀ i ≤ 11, a i = [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0) ∧
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i+1)) n = digitStr a (n+1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n+1) ∧ (∀ i ≤ n, a i ≠ a (n+1)) ∧ C r (a (n+1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x)

theorem queue_guards {a : ℕ → ℕ} (ha : Queue a) : Guarded a 12 := by
  intro i hi m d w hm hd he
  cases i with
  | zero => omega
  | succ n =>
    obtain ⟨r,_,_,⟨_,_,u,hu,_⟩,least⟩ := ha.2 n (by omega)
    by_contra miss
    have hcut : ∃ z, (Nat.digits 10 r).reverse = (Nat.digits 10 m).reverse ++ z ∧
        ∀ v, z ≠ 0 :: v := by
      refine ⟨d :: (w ++ u),?_,by simp [hd]⟩
      change (Nat.digits 10 r).reverse = (Nat.digits 10 (a (n+1))).reverse ++ u at hu
      rw [hu,he,List.append_assoc,List.cons_append]
    have le := least m hm hcut (fun j hj eq => miss ⟨j,by omega,eq⟩)
    have len : (Nat.digits 10 (a (n+1))).length ≤ (Nat.digits 10 m).length :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
        (le.trans_lt ((Nat.digits_length_le_iff (by decide : 1 < 10) m).mp le_rfl))
    have he' := congrArg List.length he
    simp only [List.length_append,List.length_reverse,List.length_cons] at he'
    omega

theorem queue_growth_iff :
    OMA.R_oeis_a301743_R1_H2_R2.H1 ↔ ∀ a, Queue a → FullGrowth (Prefixes a 12) := by
  constructor
  · intro g a ha
    apply (prefix_growth_iff (queue_guards ha)).mpr
    intro b hb
    obtain ⟨k,hk⟩ := g a ha.1 ha.2 b hb
    exact ⟨k,fun S hs => hk S (fun i hi => hs _ hi ⟨i,rfl⟩)⟩
  · intro g a seed law
    have h : Queue a := ⟨seed,law⟩
    have full := (prefix_growth_iff (queue_guards h)).mp (g a h)
    intro b hb
    obtain ⟨k,hk⟩ := full b hb
    refine ⟨k,fun S hs => hk S ?_⟩
    rintro x hx ⟨i,rfl⟩
    exact hs i hx

end Sum301
