import GraphInput
import State

/-!
# Strong connectivity of the ordered odd-pair graph of A266191

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Uses @drdedge's proof of connectivity for the graph of A269363,
https://github.com/lefttosolve2/open-math-agents/pull/373742 .
The proof there credits @IvanTrendafilov for the carry argument
and descent. Its simultaneous repetition lemma is re-exported by
the replay script. No recurrence conjecture for either sequence
enters this file.
-/

namespace Odd266.Graph
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2 Odd266.Count
open Relation

abbrev Pair := ℕ × ℕ

def Region (p : Pair) : Prop :=
  Odd p.1 ∧ Odd p.2 ∧ (p.1 % 4 = 3 ∨ p.2 % 4 = 3)

def Move (p q : Pair) : Prop :=
  q.1 = p.2 ∧ Odd q.2 ∧ IsFibbinary (p.1 * p.2 * q.2)

abbrev Reach := ReflTransGen Move
def Both (p q : Pair) := Reach p q ∧ Reach q p

lemma Both.refl (p : Pair) : Both p p := ⟨.refl,.refl⟩
lemma Both.symm {p q : Pair} (h : Both p q) : Both q p := ⟨h.2,h.1⟩
lemma Both.trans {p q r : Pair} (a : Both p q) (b : Both q r) : Both p r :=
  ⟨a.1.trans b.1,b.2.trans a.2⟩

lemma cycle {x y z : ℕ} (hx : Odd x) (hy : Odd y) (hz : Odd z)
    (h : IsFibbinary (x*y*z)) : Both (x,y) (y,z) := by
  have h₁ : IsFibbinary (y*z*x) := by rwa [show y*z*x = x*y*z by ring]
  have h₂ : IsFibbinary (z*x*y) := by rwa [show z*x*y = x*y*z by ring]
  have h3 : Reach (y,z) (z,x) := .single ⟨rfl,hx,h₁⟩
  exact ⟨.single ⟨rfl,hz,h⟩,h3.tail ⟨rfl,hy,h₂⟩⟩

/-- Reconcile the different bit conventions in the two problem files. -/
lemma fib_equiv (x : ℕ) : OMA.S_oeis_a269363.IsFibbinary x ↔ IsFibbinary x := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.zero_testBit,Nat.add_comm 1]
    cases ha : x.testBit i <;> cases hb : x.testBit (i+1) <;> first | rfl | exact (h i ⟨ha,hb⟩).elim
  · intro hf i h
    have he := congrArg (fun n : ℕ => n.testBit i) hf
    change (x &&& (x >>> 1)).testBit i = (0:ℕ).testBit i at he
    rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.zero_testBit,Nat.add_comm 1,h.1,h.2] at he
    contradiction

lemma strip {x y : ℕ} (h : IsFibbinary (x*y)) : IsFibbinary (x * core y) := by
  apply (fibbinary_pow_two_mul_iff (padicValNat 2 y) _).mp
  rw [mul_left_comm,← core_spec]
  exact h

/-- A common neighbor can be required to absorb any fixed odd factor. -/
lemma lift {x y z t : ℕ} (ht : Odd t) (hz : 0 < z)
    (hx : IsFibbinary (x*z)) (hy : IsFibbinary (y*z)) :
    ∃ c : ℕ, Odd c ∧ IsFibbinary (x*t*c) ∧ IsFibbinary (y*t*c) := by
  obtain ⟨w,hw,h1,h2⟩ := FibbinaryScale.repeat_for_odd t _ _ (Nat.odd_iff.mp ht)
    ((fib_equiv _).mpr hx) ((fib_equiv _).mpr hy)
  refine ⟨core (z*w),core_odd (Nat.mul_pos hz hw),?_,?_⟩
  · apply strip
    rw [show x*t*(z*w) = x*z*(t*w) by ring]
    exact (fib_equiv _).mp h1
  · apply strip
    rw [show y*t*(z*w) = y*z*(t*w) by ring]
    exact (fib_equiv _).mp h2

lemma extension {x y : ℕ} (hx : Odd x) (hy : Odd y) :
    ∃ c : ℕ, Odd c ∧ IsFibbinary (x*y*c) := by
  have h1 : IsFibbinary 1 := by unfold IsFibbinary;decide
  obtain ⟨c,hc,h,_⟩ := lift (x:=1) (y:=1) (z:=1) (hx.mul hy) (by decide) h1 h1
  exact ⟨c,hc,by simpa only [one_mul] using h⟩

lemma replace_slot {x y z t : ℕ} (hx : Odd x) (hy : Odd y) (ht : Odd t)
    (hz : 0 < z) (ha : IsFibbinary (x*z)) (hb : IsFibbinary (y*z)) :
    Both (x,t) (y,t) ∧ Both (t,x) (t,y) := by
  obtain ⟨c,hc,h1,h2⟩ := lift ht hz ha hb
  have h3 : IsFibbinary (c*t*x) := by rwa [show c*t*x = x*t*c by ring]
  have h4 : IsFibbinary (c*t*y) := by rwa [show c*t*y = y*t*c by ring]
  exact ⟨(cycle hx ht hc h1).trans (cycle hy ht hc h2).symm,
    (cycle hc ht hx h3).symm.trans (cycle hc ht hy h4)⟩

abbrev Adj := fun p q : ℕ => OMA.S_oeis_a269363.IsFibbinary (p*q) ∧ p%4=3 ∧ q%4=3

/-- The loop at 3 permits the use of even walks. The second component
of the invariant supplies the penultimate vertex at the next step. -/
lemma slides {t x : ℕ} (ht : Odd t) (hx : x%4=3) :
    Both (3,t) (x,t) ∧ Both (t,3) (t,x) := by
  let P := fun v : ℕ => Both (3,t) (v,t) ∧ Both (t,3) (t,v)
  have aux {v : ℕ} (h : ReflTransGen Adj 3 v) :
      P v ∧ ∃ w, Adj w v ∧ P w := by
    induction h with
    | refl =>
      have p : P 3 := ⟨Both.refl _,Both.refl _⟩
      exact ⟨p,3,⟨OMA.R_oeis_a269363_R2.first_compatible,rfl,rfl⟩,p⟩
    | @tail a b _ hab ih =>
      obtain ⟨pa,w,⟨hw,hwr,har⟩,pw⟩ := ih
      obtain ⟨hf,ha,hb⟩ := hab
      have hh : IsFibbinary (b*a) := by rw [mul_comm];exact (fib_equiv _).mp hf
      obtain ⟨h₁,h₂⟩ := replace_slot
        (x:=w) (y:=b) (z:=a) (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
        ht (by omega) ((fib_equiv _).mp hw) hh
      exact ⟨⟨pw.1.trans h₁,pw.2.trans h₂⟩,a,⟨hf,ha,hb⟩,pa⟩
  exact (aux (OMA.solution 3 x rfl hx)).1

lemma hub33 {x y : ℕ} (hx : x%4=3) (hy : y%4=3) : Both (3,3) (x,y) :=
  (slides (by decide : Odd 3) hy).2.trans
    (slides (Nat.odd_iff.mpr (by omega) : Odd y) hx).1

lemma forced_third {x y z : ℕ} (hx : Odd x) (hy : Odd y) (hz : Odd z)
    (h : IsFibbinary (x*y*z)) (hr : x%4=1 ∧ y%4=3 ∨ x%4=3 ∧ y%4=1) : z%4=3 := by
  have hmod := odd_fibbinary_mod_four ((hx.mul hy).mul hz) h
  rw [Nat.mul_mod,Nat.mul_mod x y] at hmod
  have := Nat.odd_iff.mp hz
  rcases hr with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at hmod <;> omega

lemma hub {p : Pair} (hp : Region p) : Both (3,3) p := by
  obtain ⟨x,y⟩ := p
  change Odd x ∧ Odd y ∧ (x%4=3 ∨ y%4=3) at hp
  obtain ⟨hx,hy,hr⟩ := hp
  by_cases hh : x%4=3 ∧ y%4=3
  · exact hub33 hh.1 hh.2
  have hx' := Nat.odd_iff.mp hx
  have hy' := Nat.odd_iff.mp hy
  obtain ⟨z,hz,h⟩ := extension hx hy
  have h3 := forced_third hx hy hz h (by omega)
  rcases hr with h1|h2
  · have h' : IsFibbinary (z*x*y) := by rwa [show z*x*y=x*y*z by ring]
    exact (hub33 h3 h1).trans (cycle hz hx hy h')
  · exact (hub33 h2 h3).trans (cycle hx hy hz h).symm

theorem connected {p q : Pair} (hp : Region p) (hq : Region q) : Reach p q :=
  (hub hp).2.trans (hub hq).1

end Odd266.Graph
