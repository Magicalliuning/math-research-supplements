import AnnulusApplication
import PrefixGrowth

/-!
# Two scalar tests for arbitrary guarded streams

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
Only the guard before digit 9 is used. The finite seed may have arbitrary
length. This isolates the common interface with JointWindows.erased_guard
from the previously published comparison of A301743 and A303462.
-/

namespace Sum301.GuardedCounts
open Sum301.Dyadic Sum301.Annulus
open OMA.R_oeis_a301743_R2
open scoped Classical

def OneGuard (a : ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ i ≥ s, ∀ m : ℕ, 0 < m →
    (Nat.digits 10 (10*m+9)).reverse <+: (Nat.digits 10 (a i)).reverse →
    ∃ j < i, a j=m

def Large (F : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ C : ℕ, ∃ r : ℕ, C*(10^k-1)^r < F (10^(k*r))

def Recurs (a : ℕ → ℕ) : Prop := ∀ N p : ℕ, 0 < p → Prefixes a N p

variable {a : ℕ → ℕ} {s : ℕ}

theorem weaken (g : Guarded a s) : OneGuard a s := by
  rintro i hi m hm ⟨tail,e⟩
  rw [Nat.add_comm (10*m), Nat.digits_add 10 (by decide) 9 m (by decide)
    (Or.inl (by decide)),List.reverse_cons,List.append_assoc] at e
  exact g i hi m 9 tail hm (by decide) e.symm

theorem large_recurs (g : OneGuard a s) (large : Large (hits a))
    (upper : Above (hits a)) : Recurs a := by
  intro N p hp
  let M := max s N
  let P := Prefixes a M
  let Q := fun x : ℕ => ∃ i, a i=x
  have closed (x : ℕ) (hx : P x) : P (x/10) := by
    by_cases h : x=0
    · simpa [h] using hx
    obtain ⟨i,hi,pre⟩ := hx
    have eq : Nat.digits 10 x = x%10 :: Nat.digits 10 (x/10) := by
      have e := Nat.digits_add 10 (by decide) (x%10) (x/10) (by omega) (by omega)
      rwa [Nat.mod_add_div] at e
    rw [eq,List.reverse_cons] at pre
    exact ⟨i,hi,(List.prefix_append _ _).trans pre⟩
  have col (x : ℕ) (h : P (10*x+9)) : x=0 ∨ Q x := by
    rcases Nat.eq_zero_or_pos x with z|pos
    · exact Or.inl z
    obtain ⟨i,hi,pre⟩ := h
    obtain ⟨j,_,eq⟩ := g i ((le_max_left _ _).trans hi) x pos pre
    exact Or.inr ⟨j,eq⟩
  have early (X : ℕ) : hits a X ≤ ((Finset.range X).filter P).card+M := by
    have sub : (Finset.range X).filter Q ⊆ (Finset.range X).filter P ∪
        (Finset.range M).image a := by
      intro x hx
      obtain ⟨h,i,e⟩ := Finset.mem_filter.mp hx
      rcases lt_or_ge i M with lo|hi
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr lo,e⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,i,hi,by rw [e]⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_range _).le) _))
  obtain ⟨i,hi,pre⟩ := all_positive P Q M closed col early large upper p hp
  exact ⟨i,(le_max_right _ _).trans hi,pre⟩

theorem exposes (g : OneGuard a s) (r : Recurs a) {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ i ≥ N, ∃ j < i, a j=m ∧
      (Nat.digits 10 (10*m+9)).reverse <+: (Nat.digits 10 (a i)).reverse := by
  obtain ⟨i,hi,pre⟩ := r (max s N) (10*m+9) (by omega)
  obtain ⟨j,hj,e⟩ := g i ((le_max_left _ _).trans hi) m hm pre
  exact ⟨i,(le_max_right _ _).trans hi,j,hj,e,pre⟩

theorem ratios_of_onto (pos : ∀ i, 0 < a i) (onto : ∀ m, 0 < m → ∃ i, a i=m) :
    Below (hits a) ∧ Above (hits a) := by
  have h (L : ℕ) : ∃ J, ∀ j ≥ J,
      2*L*hits a (2^j) ≤ L*hits a (2^(j+1))+hits a (2^j) ∧
      L*hits a (2^(j+1)) ≤ (2*L+1)*hits a (2^j) := by
    refine ⟨L,?_⟩
    intro j hj
    have lo : L < 2^j := lt_of_le_of_lt hj (Nat.lt_pow_self (by decide))
    have e : hits a (2^(j+1)) = 2*hits a (2^j)+1 := by
      rw [all_hits pos onto (by positivity),all_hits pos onto (by positivity),pow_succ']
      omega
    have t : L ≤ hits a (2^j) := by rw [all_hits pos onto (by positivity)];omega
    rw [e]
    constructor <;> nlinarith
  constructor
  · intro L
    obtain ⟨j,hj⟩ := h L
    exact ⟨j,fun i hi => (hj i hi).1⟩
  · intro L
    obtain ⟨j,hj⟩ := h L
    exact ⟨j,fun i hi => (hj i hi).2⟩

/-- No injectivity, sum equation, or global minimality assumption.
Either of two scalar inputs forces all positive prefixes to recur,
which supplies arbitrarily late exposing witnesses for every m. -/
theorem tests (pos : ∀ i, 0 < a i) (g : OneGuard a s) :
    ((∀ m, 0 < m → ∃ i, a i=m) ↔ Recurs a) ∧
    (Recurs a ↔ Large (hits a) ∧ Above (hits a)) ∧
    (Recurs a ↔ ∃ q, Regular (amount a) q) := by
  have back (r : Recurs a) (m : ℕ) (hm : 0 < m) : ∃ i, a i=m := by
    obtain ⟨_,_,j,_,eq,_⟩ := exposes g r hm 0
    exact ⟨j,eq⟩
  have via (q : ℝ) (h : Regular (amount a) q) : Recurs a :=
    fun N _ hp => frequent_prefix h hp N
  refine ⟨⟨fun o => via 2 (regular_of_onto pos o),back⟩,⟨?_,fun h => large_recurs g h.1 h.2⟩,
    ⟨fun r => ⟨2,regular_of_onto pos (back r)⟩,fun ⟨q,h⟩ => via q h⟩⟩
  intro r
  have o := back r
  have h := ratios_of_onto pos o
  have p : 1 ≤ hits a 2 := by rw [all_hits pos o (by decide)]
  exact ⟨decimal_growth (hits a) (hits_mono a) p h.1,h.2⟩

theorem actual_guard (ha : OMA.S_oeis_a301743.IsLexEarliest a) : OneGuard a 12 := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  apply weaken
  intro i hi m d w hm hd e
  exact guarded_cut ha hv hi hm hd e

end Sum301.GuardedCounts
