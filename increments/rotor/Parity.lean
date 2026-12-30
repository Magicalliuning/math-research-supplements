import Local
import Moment

/-!
# Obstructions to resets
Liuning Peng (Magicalliuning), with OpenAI Codex (GPT-6).
The hypothesis Dipoles is supplied by @kamn's fixed_target_difference in the combined replay.
-/

noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155 Finset

def Dipoles : Prop := ∀ i : ℤ, ∃ b : ℝ, ∀ n : ℕ,
    |((c n i:ℝ)-n*q i) - ((c n 0:ℝ)-n*q 0)| ≤ b

def quiet (F : Finset (ℤ × ℤ)) (z : ZTable) : Prop := ∀ v ∈ F, z v % 4 = 0

lemma no_carry {n m : ℕ} {z w : ZTable} (hz : Balanced n z) (hw : Balanced m w)
    (h : ∀ v, z v % 4 = 0 ∨ w v % 4 = 0) (i : ℤ) :
    (c (n+m) i:ℤ) = c n i + (c m i:ℤ) := by
  have b := superpose hz hw ∅ (fun v h₁ h₂ => (h v).elim
    (fun e => (h₁ e).elim) (fun e => (h₂ e).elim)) {i}
  simp only [payment,sum_singleton,sum_empty,abs_nonpos_iff] at b
  omega

def linearOnProfiles (f : ℕ → ℤ) : Prop :=
  ∀ (n m : ℕ), (∀ i : ℤ, (c (n+m) i:ℤ) = c n i + (c m i:ℤ)) →
    f (n+m) = f n + f m

theorem rigid (f : ℕ → ℤ) (hf : linearOnProfiles f) (b : ℤ) (hb : ∀ n, |f n| ≤ b) :
    ∃ F : Finset (ℤ × ℤ), ∀ (n : ℕ) (z : ZTable), Balanced n z → quiet F z → f n = 0 := by
  classical
  let S := (Icc (-b) b).filter (fun i => ∃ n, f n = i)
  have mem (n : ℕ) : f n ∈ S := mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp (hb n)),n,rfl⟩
  have hs : S.Nonempty := ⟨_,mem 0⟩
  obtain ⟨l,el⟩ := (mem_filter.mp (min'_mem S hs)).2
  obtain ⟨r,er⟩ := (mem_filter.mp (max'_mem S hs)).2
  obtain ⟨X,hX⟩ := (actual l).1
  obtain ⟨Y,hY⟩ := (actual r).1
  refine ⟨X ∪ Y,fun n z hz hq => ?_⟩
  have at_time (m : ℕ) (cover : ∀ v, realTable m v ≠ 0 → v ∈ X ∪ Y) :
      f (n+m) = f n + f m := by
    apply hf
    apply no_carry hz (actual m)
    intro v
    by_cases h : realTable m v = 0
    · exact .inr (by simp [h])
    · exact .inl (hq v (cover v h))
  have lo := min'_le S (f (n+l)) (mem _)
  have hi := le_max' S (f (n+r)) (mem _)
  rw [← el,at_time l (fun v h => mem_union.mpr (.inl (hX v h)))] at lo
  rw [← er,at_time r (fun v h => mem_union.mpr (.inr (hY v h)))] at hi
  omega

def parityScore (n : ℕ) : ℤ :=
  2*(c n 0:ℤ)+6*(c n 1:ℤ)-10*(c n 2:ℤ)+2*(c n 3:ℤ)-n

lemma parity_bound (h : Dipoles) : ∃ b : ℤ, ∀ n : ℕ, |parityScore n| ≤ b := by
  obtain ⟨a,ha⟩ := h 1
  obtain ⟨b,hb⟩ := h 2
  obtain ⟨d,hd⟩ := h 3
  obtain ⟨k,hk⟩ := exists_int_gt (6*a+10*b+2*d)
  refine ⟨k,fun n => ?_⟩
  have h1 := abs_le.mp (ha n)
  have h2 := abs_le.mp (hb n)
  have h3 := abs_le.mp (hd n)
  have eq := congrArg (fun z : ℝ => (n:ℝ)*z) RotorMoment.identity
  have e : |(parityScore n:ℝ)| ≤ (k:ℝ) := by
    unfold parityScore
    rw [abs_le]
    push_cast
    constructor <;> linarith
  exact_mod_cast e

theorem parity_reset (h : Dipoles) :
    ∃ F : Finset (ℤ × ℤ), ∀ (n : ℕ) (z : ZTable), Balanced n z → quiet F z →
      parityScore n = 0 ∧ 2 ∣ n := by
  obtain ⟨b,hb⟩ := parity_bound h
  have hl : linearOnProfiles parityScore := by
    intro n m hnm
    unfold parityScore
    rw [hnm 0, hnm 1, hnm 2, hnm 3, Nat.cast_add]
    ring
  obtain ⟨F,hF⟩ := rigid _ hl b hb
  refine ⟨F,fun n z hz hq => ?_⟩
  have e := hF n z hz hq
  refine ⟨e,?_⟩
  unfold parityScore at e
  omega

end RotorCycles
end
#print axioms RotorCycles.rigid
#print axioms RotorCycles.parity_reset
