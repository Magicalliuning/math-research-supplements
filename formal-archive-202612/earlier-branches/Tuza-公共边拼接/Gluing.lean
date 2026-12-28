import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Card

namespace TuzaGluing
open Finset
variable {E : Type*} [DecidableEq E]

/-- Finite diminishing returns. -/
def DRank (r : Finset E → ℤ) : Prop :=
  ∀ A B C, A ⊆ B → Disjoint B C →
    r (B ∪ C) - r B ≤ r (A ∪ C) - r A

/-- If the outside packing is fixed, Y is the interface already used by
the selected group. The group can be reoptimized on Y and all restored edges. -/
theorem restore (T R Y : Finset E) (r : Finset E → ℤ)
    (dr : DRank r) (hR : R ⊆ T) (hy : Y ⊆ T \ R)
    (p q old outside : ℤ) (before : q = old + outside)
    (bound : old ≤ r Y) (after : r (Y ∪ R) + outside ≤ p) :
    r T - r (T \ R) ≤ p-q := by
  have hd : Disjoint (T \ R) R := by
    rw [disjoint_left]
    intro e he h
    exact (mem_sdiff.mp he).2 h
  have hu : (T \ R) ∪ R = T := by
    ext e
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hR h
    · intro h
      by_cases hm : e ∈ R
      · exact Or.inr hm
      · exact Or.inl ⟨h,hm⟩
  have hm := dr Y (T \ R) R hy hd
  rw [hu] at hm
  omega

theorem deletion (p q t z n : ℤ) (strict : 2*p<t)
    (proper : z≤2*q) (extend : t≤n+z) : 2*(p-q)<n := by omega

/-- Hypotheses in terms of the set of remaining resources. -/
def Reserve (T : Finset E) (r : Finset E → ℤ) : Prop :=
  ∀ X, X ⊆ T → X ≠ T → 2*(r T - r X) < ((T \ X).card : ℤ)

/-- A minimizer in the matroid union theorem must keep all resources.
The aggregate rank bound is then strict on every proper subset. -/
theorem reserve_transfer (T : Finset E) (r f : Finset E → ℤ)
    (res : Reserve T r)
    (upper : ∀ X, X ⊆ T → r X ≤ f X)
    (union_min : ∃ X, X ⊆ T ∧ r T = ((T \ X).card : ℤ) + f X) :
    r T = f T ∧ Reserve T f := by
  obtain ⟨X,hx,hmin⟩ := union_min
  have e : X = T := by
    by_contra h
    have lt := res X hx h
    have le := upper X hx
    omega
  subst X
  simp at hmin
  refine ⟨hmin, ?_⟩
  intro X hx ne
  have h := res X hx ne
  have l := upper X hx
  omega

theorem two_copies (n drop banned : ℤ) (h : 2*drop < n)
    (b : banned ≤ 1) : 2*drop ≤ n-banned := by omega

theorem one_copy (n drop banned : ℤ) (h : 2*drop < n)
    (b : banned ≤ 2) (avail : banned ≤ n) : drop ≤ n-banned := by omega

theorem deficient (n drop outside : ℤ) (h : 2*drop<n)
    (fail : outside<drop) (hn : 0≤outside) :
    drop+2≤n-outside ∧ 3≤n-outside := by omega

theorem three_obstruction (n drop outside : ℤ) (h : 2*drop<n)
    (fail : outside<drop) (hn : 0≤outside) (small : n-outside≤3) :
    n=3 ∧ drop=1 ∧ outside=0 := by omega

theorem union_cover (t p b f n : ℤ) (packing : p=b+(n+f))
    (cover : t≤n+2*(b+f)) : t+n≤2*p := by omega

theorem reduce (t p q n d : ℤ) (rest : t≤n+2*q) (gain : q+d≤p)
    (cheap : n≤2*d) : t≤2*p := by omega

/-- A positive singleton and a zero singleton give a removable pair
on a three-element interface. -/
theorem pair_gain (whole pair single empty : ℤ) (positive : 1≤pair)
    (mono : pair ≤ whole) (miss : single=0) (base : empty=0) :
    1 ≤ pair-empty ∧ 1 ≤ whole-single := by omega

theorem three_rank (n g : ℤ) (positive : 0<g) (small : n≤3)
    (strict : 2*g<n) : n=3 ∧ g=1 := by omega

theorem forest (nodes ports : ℤ) (strict : 2*nodes<ports) :
    ¬(ports≤2*nodes) := by omega

theorem flat_count (n a m : ℤ) (incidence : 2*(n-a)-a≤3*a)
    (indep : n-2*m≤a) (excluded : n=3*m → a≠m) : n-m<2*a := by omega

theorem parity_six (v k : ℤ) (e : 3≤v) (f : v≤4)
    (handshake : 2*k=v) : v=4 := by omega

theorem local_slack (b c g s : ℤ) (slack : c≤2*b-1)
    (touch : s≤3) (gain : 0<g) : c+s≤2*(b+g) := by omega

theorem local_defect (t p t' p' c d : ℤ)
    (cov : t≤t'+c) (pack : p'+d≤p) (budget : c≤2*d) :
    t-2*p≤t'-2*p' := by omega

#print axioms flat_count
#print axioms parity_six
#print axioms local_slack
#print axioms local_defect
#print axioms restore
#print axioms deletion
#print axioms reserve_transfer
#print axioms two_copies
#print axioms one_copy
#print axioms deficient
#print axioms three_obstruction
#print axioms union_cover
#print axioms reduce
#print axioms pair_gain
#print axioms three_rank
#print axioms forest
end TuzaGluing
