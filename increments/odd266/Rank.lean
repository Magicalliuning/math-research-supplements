import State
import Forbidden

/-!
# A266191. Finite competition and the first unfilled dyadic level
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).

Following greedy fairness from #344571 and the finite count in #392646,
the rank below removes already spent numbers and excludes competitors
that cannot possibly share a positive multiplier with the target.
No future term appears in this rank.
-/

namespace Odd266.State
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2
open Classical

def Joint (x y : ℕ) : Prop := ∃ p : ℕ, 0 < p ∧ IsFibbinary (x*p) ∧ IsFibbinary (y*p)

noncomputable def blockers (m x : ℕ) : Finset ℕ :=
  (Finset.range x).filter (fun y => 0 < y ∧ y ∉ terms m ∧ Joint x y)

noncomputable def rank (m x : ℕ) := (blockers m x).card

lemma separate (k d i j : ℕ) (hd : 0 < d) :
    ¬ Joint (2^i * (d * Ratio.u k)) (2^j * (d * Ratio.v k)) := by
  rintro ⟨p,hp,h1,h2⟩
  rw [mul_assoc,fibbinary_pow_two_mul_iff,mul_assoc,mul_left_comm] at h1 h2
  exact Ratio.no_common_multiplier k (d*p) (Nat.mul_pos hd hp) ⟨h1,h2⟩

lemma prefix_le {m n x : ℕ} (hmn : m ≤ n) (hx : x ∈ terms m) : x ∈ terms n := by
  obtain ⟨j,hj,hj',he⟩ := mem_terms_iff_exists_a.mp hx
  exact mem_terms_iff_exists_a.mpr ⟨j,hj,by omega,he⟩

lemma shrink {m n : ℕ} (h : m ≤ n) (x : ℕ) : blockers n x ⊆ blockers m x := by
  intro y hy
  obtain ⟨hl,hp,hm,hj⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hl,hp,fun he => hm (prefix_le h he),hj⟩

lemma together {x y m : ℕ} (hx : admissible x m) (hy : admissible y m) : Joint x y := by
  unfold admissible at hx hy
  rw [terms_getLastD,terms_dropLast_getLastD,mul_assoc] at hx hy
  exact ⟨_,Nat.mul_pos (a_pos (by omega)) (a_pos (by omega)),hx,hy⟩

lemma consumed (m : ℕ) : a (m+4) ∈ terms (m+1) :=
  mem_terms_iff_exists_a.mpr ⟨m+4,by omega,by omega,rfl⟩

/-- A legal opportunity either spends the target or permanently removes
at least one of its remaining joint competitors. -/
theorem descent {m x : ℕ} (hx : 0 < x) (hf : admissible x m)
    (hm : x ∉ terms (m+1)) : rank (m+1) x < rank m x := by
  have hw := spec m
  have hlt : a (m+4) < x := by
    refine lt_of_le_of_ne (least hx (fun h => hm (prefix_le (by omega) h)) hf) ?_
    intro e
    exact hm (e ▸ consumed m)
  have he : a (m+4) ∈ blockers m x :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,hw.1,hw.2.1,together hf hw.2.2⟩
  apply Finset.card_lt_card
  refine ⟨shrink (by omega) _,fun hsub => ?_⟩
  exact (Finset.mem_filter.mp (hsub he)).2.2.1 (consumed m)

/-- The bound is valid on any certified subset of the opportunity times,
including tests obtained by a local binary window. -/
theorem budget {m n x : ℕ} (hx : 0 < x) (hmn : m ≤ n)
    (A : Finset ℕ) (hi : ∀ i ∈ A, m ≤ i ∧ i < n ∧ admissible x i)
    (hm : x ∉ terms n) : A.card + rank n x ≤ rank m x := by
  let W := A.image (fun i => a (i+4))
  have hw : W.card = A.card := by
    refine Finset.card_image_of_injective _ ?_
    intro i j h
    have := injection (i+4) (j+4) (by omega) (by omega) h
    omega
  have ha : W ⊆ blockers m x := by
    intro y hy
    obtain ⟨i,hA,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hl,hr,hf⟩ := hi i hA
    have hwin := spec i
    have hv : a (i+4) < x := by
      refine lt_of_le_of_ne (least hx (fun h => hm (prefix_le hr.le h)) hf) ?_
      intro he
      exact hm (prefix_le hr (he ▸ consumed i))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv,hwin.1,
      fun h => hwin.2.1 (prefix_le hl h),together hf hwin.2.2⟩
  have hd : Disjoint W (blockers n x) := by
    apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨i,hA,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp h).2.2.1 (prefix_le (hi i hA).2.1 (consumed i))
  have hl := Finset.card_le_card (Finset.union_subset ha (shrink hmn x))
  rw [Finset.card_union_of_disjoint hd,hw] at hl
  exact hl

theorem force {m n x : ℕ} (hx : 0 < x) (hmn : m ≤ n)
    (A : Finset ℕ) (hi : ∀ i ∈ A, m ≤ i ∧ i < n ∧ admissible x i)
    (hc : rank m x < A.card + rank n x) : x ∈ terms n := by
  by_contra hm
  exact hc.not_ge (budget hx hmn A hi hm)

/-- Unbounded simultaneous tests imply a finite certificate against
the inventory at any starting time. -/
lemma trials {u : ℕ} (h : Late u) (m b : ℕ) :
    ∃ A : Finset ℕ, b ≤ A.card ∧ ∀ i ∈ A, m ≤ i ∧ admissible u i := by
  induction b with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ b ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨i,hi,hf⟩ := h (A.sup id + m + 1)
    have hn : i ∉ A := fun he => by
      have hh : i ≤ A.sup id := Finset.le_sup (f := id) he
      omega
    refine ⟨insert i A,by rw [Finset.card_insert_of_notMem hn];omega,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h'
    · exact ⟨by omega,hf⟩
    · exact ha _ h'

/-- It suffices to find enough opportunities for the first unfilled
level of every ray at every starting point. No hit of u is assumed. -/
theorem rank_iff {u : ℕ} : Late u ↔
    ∀ m : ℕ, ∃ A : Finset ℕ, rank m (offer m u) < A.card ∧
      ∀ i ∈ A, m ≤ i ∧ admissible u i := by
  constructor
  · intro h m
    exact trials h m (rank m (offer m u)+1)
  · intro h m
    obtain ⟨A,hA,ha⟩ := h m
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hA)
    exact ⟨i,ha i hi⟩

theorem advance_level {m u : ℕ} (hu : Odd u)
    (A : Finset ℕ) (hA : rank m (offer m u) < A.card)
    (ha : ∀ i ∈ A, m ≤ i ∧ admissible u i) :
    level m u < level (A.sup id + m + 1) u := by
  apply (levels hu.pos).mp
  change offer m u ∈ _
  refine force (by have := hu.pos;unfold offer;positivity) (by omega : m ≤ A.sup id + m + 1)
    A ?_ (hA.trans_le (Nat.le_add_right _ _))
  intro i hi
  have hl : i ≤ A.sup id := Finset.le_sup (f := id) hi
  exact ⟨(ha i hi).1,by omega,(scaled _ _ _).mpr (ha i hi).2⟩

end Odd266.State
