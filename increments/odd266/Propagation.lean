import Door

/-!
# An exact one-step propagation criterion for the A266191 orbit
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Static input: @drdedge, A269363 R2.H1, PR #373742, with the carry argument
and descent credited there to @IvanTrendafilov. No recurrence claim for
the two-term sequence is used.
-/

namespace Odd266.Graph
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2 Odd266.State
open Relation

lemma scale_joint {x y t : ℕ} (ht : Odd t) (h : Joint x y) : Joint (t*x) (t*y) := by
  obtain ⟨z,hz,hx,hy⟩ := h
  obtain ⟨c,hc,h1,h2⟩ := lift ht hz hx hy
  exact ⟨c,hc.pos,by rwa [mul_comm t x],by rwa [mul_comm t y]⟩

/-- Any property of odd integers containing 1 and 3 and closed under
sharing a positive fibbinary multiplier holds for all odd integers. -/
theorem propagate (P : ℕ → Prop) (h1 : P 1) (h3 : P 3)
    (step : ∀ a b : ℕ, Odd a → Odd b → P a → Joint a b → P b)
    (u : ℕ) (hu : Odd u) : P u := by
  have h9 : P 9 := step 1 9 (by decide) (by decide) h1
    ⟨1,by decide,by unfold IsFibbinary;decide,by unfold IsFibbinary;decide⟩
  let Q := fun a : ℕ => P a ∧ P (3*a)
  have move (a b : ℕ) (ha : Odd a) (hb : Odd b) (h : Q a) (hj : Joint a b) : Q b :=
    ⟨step a b ha hb h.1 hj,step (3*a) (3*b) ((show Odd 3 by decide).mul ha)
      ((show Odd 3 by decide).mul hb) h.2 (scale_joint (by decide) hj)⟩
  have aux {v : ℕ} (h : ReflTransGen Adj 3 v) : Q v ∧ ∃ w, Adj w v ∧ Q w := by
    induction h with
    | refl =>
      have hq : Q 3 := ⟨h3,h9⟩
      exact ⟨hq,3,⟨OMA.R_oeis_a269363_R2.first_compatible,rfl,rfl⟩,hq⟩
    | @tail a b _ hab ih =>
      obtain ⟨pa,w,⟨hw,hwr,har⟩,pw⟩ := ih
      obtain ⟨hf,ha,hb⟩ := hab
      have hj : Joint w b := ⟨a,by omega,(fib_equiv _).mp hw,
        by rw [mul_comm];exact (fib_equiv _).mp hf⟩
      exact ⟨move w b (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) pw hj,
        a,⟨hf,ha,hb⟩,pa⟩
  by_cases h : u%4=3
  · exact (aux (OMA.solution 3 u rfl h)).1.1
  have hu' := Nat.odd_iff.mp hu
  have hq : Q (3*u) := (aux (OMA.solution 3 (3*u) rfl (by omega))).1
  have hj : Joint 9 1 := ⟨1,by decide,by unfold IsFibbinary;decide,by unfold IsFibbinary;decide⟩
  have hs := scale_joint hu hj
  rw [mul_one,show u*9=3*(3*u) by ring] at hs
  exact step _ u ((show Odd 3 by decide).mul ((show Odd 3 by decide).mul hu)) hu hq.2 hs

def Seen (u : ℕ) := ∃ n : ℕ, u ∈ terms n

lemma seen_one : Seen 1 := ⟨0,by simp [terms]⟩
lemma seen_three : Seen 3 := ⟨0,by simp [terms]⟩

lemma seen_of_late {u : ℕ} (hu : Odd u) (h : Late u) : Seen u :=
  occurs_of_cofinally_fibbinary hu.pos h

lemma late_of_return {u : ℕ} (h : Returns u) : Late u := by
  intro B
  obtain ⟨i,hi,⟨e,he⟩⟩ := h (B+4)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ i by omega)
  refine ⟨m,by omega,?_⟩
  have ht := triple_fibbinary (n := m+1) (by omega)
  rw [he,mul_assoc,mul_assoc] at ht
  rw [terms_getLastD,terms_dropLast_getLastD,mul_assoc]
  exact (fibbinary_pow_two_mul_iff _ _).mp ht

def Permutation : Prop :=
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k)

lemma all_late : Permutation ↔ ∀ u : ℕ, Odd u → Late u := by
  constructor
  · intro h u hu
    exact late_of_cross (permutation_iff.mp h u hu)
  intro h
  refine ⟨injection,fun k hk => ?_⟩
  obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  obtain ⟨m,hm⟩ := all_powers_of_cofinally_fibbinary hu.pos (h u hu) e
  obtain ⟨i,hi,_,he⟩ := mem_terms_iff_exists_a.mp hm
  exact ⟨i,hi,he⟩

/-- A one-step alternative at arbitrarily late real times need only
force a *single* visit. The separate R2.H3 hypothesis then gives all
levels. This replaces the two blanket odd-coverage hypotheses in R2. -/
theorem seen_criterion :
    Permutation ↔ OMA.R_oeis_a266191_R2.H3 ∧
      (∀ u : ℕ, Odd u → OftenDoor u → Seen u) := by
  constructor
  · intro h
    have hl := all_late.mp h
    exact ⟨fun u _ hu _ => hl u hu,fun u hu _ => seen_of_late hu (hl u hu)⟩
  rintro ⟨h,hstep⟩
  have hl (x : ℕ) (hx : Odd x) (hs : Seen x) : Late x := by
    obtain ⟨m,hm⟩ := hs
    exact h x m hx hm
  have close (x y : ℕ) (hx : Odd x) (hy : Odd y) (hs : Seen x) (hj : Joint x y) : Seen y :=
    hstep y hy (before_returns hx (returns_of_late hx (hl x hx hs)) hj)
  exact all_late.mpr fun u hu => hl u hu (propagate Seen seen_one seen_three close u hu)

/-- A second exact formulation starts from the two seed rays alone. -/
theorem seed_criterion :
    Permutation ↔ Late 1 ∧ Late 3 ∧ (∀ u : ℕ, Odd u → OftenDoor u → Late u) := by
  constructor
  · intro h
    have hl := all_late.mp h
    exact ⟨hl 1 (by decide),hl 3 (by decide),fun u hu _ => hl u hu⟩
  rintro ⟨h1,h3,hstep⟩
  refine all_late.mpr (propagate Late h1 h3 ?_)
  intro x y hx hy hl hj
  exact hstep y hy (before_returns hx (returns_of_late hx hl) hj)

/-- Any failure beyond the two seeds produces an odd target with
arbitrarily late legal one-step alternatives, all strictly undercut. -/
theorem obstruction (h1 : Late 1) (h3 : Late 3) (hn : ¬ Permutation) :
    ∃ u : ℕ, Odd u ∧ OftenDoor u ∧ ¬ Late u ∧
      ∃ B : ℕ, ∀ m : ℕ, B ≤ m → ∀ w : ℕ, Legal (terms m) w →
        Clear (terms m ++ [w]) u → a (m+4) < w := by
  have h : ¬ (∀ u : ℕ, Odd u → OftenDoor u → Late u) :=
    fun h => hn (seed_criterion.mpr ⟨h1,h3,h⟩)
  push Not at h
  obtain ⟨u,hu,ho,hf⟩ := h
  exact ⟨u,hu,ho,hf,bypass hf⟩

end Odd266.Graph
