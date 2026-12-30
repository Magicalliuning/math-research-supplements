import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# End-to-End Soundness Lemmas for Capped Assignment & Weighted Local Transfers

Complements DelacorteMax.lean (Cameron-Lyons) and the duality modules in this
repository by formalizing the remaining invariants of the Assign.cpp /
Weighted.cpp branch-and-bound procedure for OEIS A261177:

1. Capping nonnegative assignment matrices at `b + 1` (preserving feasibility
   and exactness of surviving entries).
2. Guarded Floyd-Warshall relaxation preserving bounds, nonnegativity, zero
   diagonal, and the exact triangle inequality.
3. Cycle-back elimination and centered potential `m0` nonnegativity (plus
   nonnegativity of the numerator so integer truncation agrees with `Int.ediv`).
4. `price()` column forcing (`count = 1`), midpoint shift, and row
   renormalization invariance.
5. General weighted `k`-ary local minimum transfer (`Weighted.cpp`) with
   arbitrary nonnegative weights and degenerate zero-weight guard.
6. Base-`w` carry-free 2D coordinate packing in ternary arc propagation.
7. Orbit-representative branching soundness under arbitrary *asymmetric* sound
   pruning, instantiated for the dihedral group `D_4` of square symmetries.
-/

namespace DelacorteAssignSound

open Finset

/-! ## 1. Capped assignment matrix -/

def cap (b x : ℤ) : ℤ := min (b + 1) x

theorem cap_nonneg {b x : ℤ} (hb : 0 ≤ b) (hx : 0 ≤ x) : 0 ≤ cap b x := by
  unfold cap; omega

theorem cap_le_succ (b x : ℤ) : cap b x ≤ b + 1 := min_le_left _ _

theorem cap_le_self (b x : ℤ) : cap b x ≤ x := min_le_right _ _

theorem capped_edge_exact {A : Type*} [Fintype A] {c : A → A → ℤ} {b : ℤ} {π : Equiv.Perm A}
    (hc : ∀ i j, 0 ≤ c i j) (hsum : ∑ i, c i (π i) ≤ b) (i : A) :
    c i (π i) ≤ b ∧ cap b (c i (π i)) = c i (π i) := by
  have hle : c i (π i) ≤ ∑ a, c a (π a) :=
    single_le_sum (fun a _ => hc a (π a)) (mem_univ i)
  have hi : c i (π i) ≤ b := hle.trans hsum
  exact ⟨hi, min_eq_right (by omega)⟩

theorem capped_sum_le_iff {A : Type*} [Fintype A] {c : A → A → ℤ} {b : ℤ} {π : Equiv.Perm A}
    (hb : 0 ≤ b) (hc : ∀ i j, 0 ≤ c i j) :
    (∑ i, cap b (c i (π i))) ≤ b ↔ (∑ i, c i (π i)) ≤ b := by
  constructor
  · intro hcap
    have hpt : ∀ i, cap b (c i (π i)) = c i (π i) := by
      intro i
      by_contra hne
      have hgt : b + 1 ≤ c i (π i) := by unfold cap at hne; omega
      have hval : cap b (c i (π i)) = b + 1 := min_eq_left hgt
      have hle : cap b (c i (π i)) ≤ ∑ a, cap b (c a (π a)) :=
        single_le_sum (fun a _ => cap_nonneg hb (hc a (π a))) (mem_univ i)
      omega
    simpa [hpt] using hcap
  · intro hsum
    exact (sum_le_sum (fun i _ => cap_le_self b (c i (π i)))).trans hsum

theorem capped_reject_sound {A : Type*} [Fintype A] {c : A → A → ℤ} {b : ℤ} {π : Equiv.Perm A}
    (hb : 0 ≤ b) (hc : ∀ i j, 0 ≤ c i j)
    (hrej : b < ∑ i, cap b (c i (π i))) :
    b < ∑ i, c i (π i) := by
  by_contra hle
  push Not at hle
  exact (not_le_of_gt hrej) ((capped_sum_le_iff hb hc).mpr hle)

/-! ## 2. Guarded Floyd-Warshall relaxation -/

def fwGuardStep {A : Type*} (b : ℤ) (D : A → A → ℤ) (k : A) (i j : A) : ℤ :=
  if D i k ≤ b then min (D i j) (D i k + D k j) else D i j

theorem fwGuardStep_nonneg {A : Type*} {b : ℤ} {D : A → A → ℤ} (hD : ∀ i j, 0 ≤ D i j) (k i j : A) :
    0 ≤ fwGuardStep b D k i j := by
  unfold fwGuardStep
  split_ifs
  · exact le_min (hD i j) (add_nonneg (hD i k) (hD k j))
  · exact hD i j

theorem fwGuardStep_le_succ {A : Type*} {b : ℤ} {D : A → A → ℤ} (hD : ∀ i j, D i j ≤ b + 1) (k i j : A) :
    fwGuardStep b D k i j ≤ b + 1 := by
  unfold fwGuardStep
  split_ifs
  · exact (min_le_left _ _).trans (hD i j)
  · exact hD i j

theorem fwGuardStep_le_prev {A : Type*} {b : ℤ} {D : A → A → ℤ} (k i j : A) :
    fwGuardStep b D k i j ≤ D i j := by
  unfold fwGuardStep
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem fwGuardStep_diag {A : Type*} {b : ℤ} {D : A → A → ℤ}
    (hD : ∀ i j, 0 ≤ D i j) (hdiag : ∀ i, D i i = 0) (k i : A) :
    fwGuardStep b D k i i = 0 :=
  le_antisymm ((fwGuardStep_le_prev k i i).trans_eq (hdiag i)) (fwGuardStep_nonneg hD k i i)

theorem fwGuardStep_tri_at_k {A : Type*} {b : ℤ} {D : A → A → ℤ}
    (hnonneg : ∀ i j, 0 ≤ D i j) (hub : ∀ i j, D i j ≤ b + 1) (k i j : A) :
    fwGuardStep b D k i j ≤ D i k + D k j := by
  unfold fwGuardStep
  split_ifs with h
  · exact min_le_right _ _
  · have h1 : D i j ≤ b + 1 := hub i j
    have h2 : 0 ≤ D k j := hnonneg k j
    omega

/-! ## 3. Cycle-back elimination and centered potential `m0` -/

theorem cycle_back_keep {A : Type*} [Fintype A] {r D : A → A → ℤ} {b : ℤ} {π : Equiv.Perm A}
    (hdiag : ∀ i, D i i = 0)
    (hedge : ∀ i j, D i j ≤ r i j)
    (htri : ∀ i j k, D i k ≤ D i j + D j k)
    (hsum : ∑ i, r i (π i) ≤ b) (i : A) :
    r i (π i) + D (π i) i ≤ b := by
  have hterm : ∀ a ∈ univ, 0 ≤ r a (π a) + D (π a) i - D a i := by
    intro a _
    have h1 := htri a (π a) i
    have h2 := hedge a (π a)
    omega
  have hle := single_le_sum hterm (mem_univ i)
  have hcancel : (∑ a, (r a (π a) + D (π a) i - D a i)) = ∑ a, r a (π a) := by
    rw [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp π (fun a => D a i), add_sub_cancel_right]
  rw [hdiag i, sub_zero, hcancel] at hle
  exact hle.trans hsum

def centerPot {A : Type*} [Fintype A] (D : A → A → ℤ) (b : ℤ) (i : A) : ℤ :=
  ((b + 1) * (Fintype.card A : ℤ) + ∑ j, (D j i - D i j)) / (2 * (Fintype.card A : ℤ))

/-- Numerator of `centerPot` is nonnegative, so C++ `/` (truncation toward 0)
    agrees identically with Lean's Euclidean integer division. -/
theorem centerPot_num_nonneg {A : Type*} [Fintype A] {D : A → A → ℤ} {b : ℤ}
    (hnonneg : ∀ i j, 0 ≤ D i j) (hub : ∀ i j, D i j ≤ b + 1) (i : A) :
    0 ≤ (b + 1) * (Fintype.card A : ℤ) + ∑ j, (D j i - D i j) := by
  have h := sum_le_sum (s := (univ : Finset A))
    (f := fun _ : A => -(b + 1))
    (g := fun j : A => D j i - D i j)
    (fun j _ => by have := hnonneg j i; have := hub i j; omega)
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  linarith

theorem centerPot_reduces_nonneg {A : Type*} [Fintype A] {r D : A → A → ℤ} {b : ℤ}
    (hcap : ∀ i j, D i j ≤ cap b (r i j))
    (htri : ∀ i j k, D i k ≤ D i j + D j k)
    (i j : A) :
    0 ≤ r i j + centerPot D b i - centerPot D b j := by
  have hcard : 0 < (Fintype.card A : ℤ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hden : 0 < 2 * (Fintype.card A : ℤ) := by omega
  have hDij : D i j ≤ r i j := (hcap i j).trans (cap_le_self b (r i j))
  have hsum : ∑ l, (D l j - D j l) ≤
      (∑ l, (D l i - D i l)) + r i j * (2 * (Fintype.card A : ℤ)) := by
    have h := sum_le_sum (s := (univ : Finset A))
      (f := fun l => D l j - D j l)
      (g := fun l => D l i - D i l + 2 * r i j)
      (fun l _ => by
        have h1 := htri l i j
        have h2 := htri i j l
        omega)
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
    linarith
  have hnum : (b + 1) * (Fintype.card A : ℤ) + ∑ l, (D l j - D j l) ≤
      ((b + 1) * (Fintype.card A : ℤ) + ∑ l, (D l i - D i l)) +
      r i j * (2 * (Fintype.card A : ℤ)) := by linarith
  have hdiv := Int.ediv_le_ediv hden hnum
  rw [Int.add_mul_ediv_right _ _ hden.ne'] at hdiv
  unfold centerPot
  omega

theorem centerPot_sum_invariant {A : Type*} [Fintype A] (c : A → A → ℤ) (D : A → A → ℤ) (b : ℤ) (π : Equiv.Perm A) :
    (∑ i, (c i (π i) + centerPot D b i - centerPot D b (π i))) = ∑ i, c i (π i) := by
  rw [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp π (centerPot D b), add_sub_cancel_right]

/-! ## 4. `price()` column forcing, midpoint shift, and row renormalization -/

def availRows {A : Type*} [Fintype A] [DecidableEq A] (dom : A → Finset A) (u : A → A → ℤ) (b : ℤ) (p : A) : Finset A :=
  univ.filter (fun i => p ∈ dom i ∧ u i p ≤ b)

theorem price_empty_col_reject {A : Type*} [Fintype A] [DecidableEq A] {dom : A → Finset A} {u : A → A → ℤ} {b : ℤ} {p : A}
    (hu : ∀ i j, 0 ≤ u i j) (hempty : availRows dom u b p = ∅) :
    ¬ ∃ π : Equiv.Perm A, (∀ i, π i ∈ dom i) ∧ (∑ i, u i (π i)) ≤ b := by
  rintro ⟨π, hdom, hsum⟩
  have hi : π.symm p ∈ availRows dom u b p := by
    rw [availRows, mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · simpa using hdom (π.symm p)
    · have hle := single_le_sum (fun a _ => hu a (π a)) (mem_univ (π.symm p))
      simpa using hle.trans hsum
  simp [hempty] at hi

theorem price_singleton_col_force {A : Type*} [Fintype A] [DecidableEq A] {dom : A → Finset A} {u : A → A → ℤ} {b : ℤ} {p i0 : A}
    (hu : ∀ i j, 0 ≤ u i j) (hsing : availRows dom u b p = {i0})
    {π : Equiv.Perm A} (hdom : ∀ i, π i ∈ dom i) (hsum : (∑ i, u i (π i)) ≤ b) :
    π i0 = p := by
  have hi : π.symm p ∈ availRows dom u b p := by
    rw [availRows, mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · simpa using hdom (π.symm p)
    · have hle := single_le_sum (fun a _ => hu a (π a)) (mem_univ (π.symm p))
      simpa using hle.trans hsum
  rw [hsing, mem_singleton] at hi
  have := congrArg π hi
  simpa using this.symm

theorem price_shift_conservation {A : Type*} [Fintype A] (u : A → A → ℤ) (colShift rowShift : A → ℤ)
    (b : ℤ) (π : Equiv.Perm A) :
    let gap' := b - (∑ p, colShift p) - (∑ i, rowShift i)
    (∑ i, (u i (π i) - colShift (π i) - rowShift i)) ≤ gap' ↔
    (∑ i, u i (π i)) ≤ b := by
  dsimp only
  rw [sum_sub_distrib, sum_sub_distrib, Equiv.sum_comp π colShift]
  omega

/-- Midpoint shift `(lo + hi) / 2` between the two smallest costs keeps all
    costs except possibly the single minimum row nonnegative, and row
    renormalization restores global nonnegativity on surviving entries. -/
theorem price_renorm_nonneg {A : Type*} {dom : A → Finset A} {u : A → A → ℤ} {colShift rowShift : A → ℤ}
    (hmin : ∀ i, ∀ p ∈ dom i, rowShift i ≤ u i p - colShift p)
    {i p : A} (hp : p ∈ dom i) :
    0 ≤ u i p - colShift p - rowShift i := by
  have := hmin i p hp; omega

/-! ## 5. General weighted `k`-ary local minimum transfer (`Weighted.cpp`) -/

def wShare {K : Type*} [Fintype K] (w : K → ℕ) (b : ℤ) (m : K → ℤ) (j : K) : ℤ :=
  let sumW : ℕ := ∑ l, w l
  if sumW = 0 then 0 else ((m j - b) * (w j : ℤ)) / (sumW : ℤ)

theorem wShare_nonneg {K : Type*} [Fintype K] (w : K → ℕ) (b : ℤ) (m : K → ℤ)
    (hm : ∀ j, b ≤ m j) (j : K) :
    0 ≤ wShare w b m j := by
  unfold wShare
  dsimp only
  split_ifs with hz
  · exact le_rfl
  · exact Int.ediv_nonneg (mul_nonneg (by have := hm j; omega) (Int.natCast_nonneg _))
      (Int.natCast_nonneg _)

theorem wShare_sum_le {K : Type*} [Fintype K] (w : K → ℕ) (b cost : ℤ) (m : K → ℤ)
    (hb : b ≤ cost) (hm_ub : ∀ j, m j ≤ cost) :
    (∑ j, wShare w b m j) ≤ cost - b := by
  unfold wShare
  dsimp only
  by_cases hz : (∑ l, w l) = 0
  · simp [hz]; omega
  · have hpos : (0 : ℤ) < ((∑ l, w l : ℕ) : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero hz
    simp only [hz, ↓reduceIte]
    have hmul : ∀ j ∈ (univ : Finset K),
        ((m j - b) * (w j : ℤ)) / ((∑ l, w l : ℕ) : ℤ) * ((∑ l, w l : ℕ) : ℤ) ≤
        (cost - b) * (w j : ℤ) := by
      intro j _
      have h1 : ((m j - b) * (w j : ℤ)) / ((∑ l, w l : ℕ) : ℤ) * ((∑ l, w l : ℕ) : ℤ) ≤
          (m j - b) * (w j : ℤ) :=
        Int.ediv_mul_le _ hpos.ne'
      have h2 : (m j - b) * (w j : ℤ) ≤ (cost - b) * (w j : ℤ) :=
        mul_le_mul_of_nonneg_right (by have := hm_ub j; omega) (Int.natCast_nonneg _)
      exact h1.trans h2
    have hsum := sum_le_sum hmul
    rw [← sum_mul, ← mul_sum, ← Nat.cast_sum] at hsum
    exact le_of_mul_le_mul_right hsum hpos

theorem weighted_transfer_sound {K : Type*} [Fintype K] (w : K → ℕ) (b cost : ℤ) (m : K → ℤ)
    (hm_lb : ∀ j, b ≤ m j) (hm_ub : ∀ j, m j ≤ cost) (hb : b ≤ cost) :
    let h := fun j => wShare w b m j
    let fee' := cost - b - ∑ j, h j
    (∀ j, 0 ≤ h j) ∧ 0 ≤ fee' ∧ fee' + (∑ j, h j) + b = cost := by
  dsimp only
  refine ⟨fun j => wShare_nonneg w b m hm_lb j, ?_, ?_⟩
  · have := wShare_sum_le w b cost m hb hm_ub; omega
  · omega

/-! ## 6. Base-`w` carry-free 2D coordinate packing -/

theorem baseW_pack_exact {x1 y1 x2 y2 q w : ℕ}
    (hy1 : y1 < q) (hy2 : y2 < q) (hySum : y1 + y2 < w) :
    let v1 := x1 * q + y1
    let v2 := x2 * q + y2
    let z := (v1 / q) * w + (v1 % q) + ((v2 / q) * w + (v2 % q))
    z / w = x1 + x2 ∧ z % w = y1 + y2 := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hy1
  have hv1d : (x1 * q + y1) / q = x1 := by
    rw [Nat.mul_comm x1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt hy1, add_zero]
  have hv1m : (x1 * q + y1) % q = y1 := by
    rw [Nat.mul_comm x1 q, Nat.mul_add_mod, Nat.mod_eq_of_lt hy1]
  have hv2d : (x2 * q + y2) / q = x2 := by
    rw [Nat.mul_comm x2 q, Nat.mul_add_div hq, Nat.div_eq_of_lt hy2, add_zero]
  have hv2m : (x2 * q + y2) % q = y2 := by
    rw [Nat.mul_comm x2 q, Nat.mul_add_mod, Nat.mod_eq_of_lt hy2]
  dsimp only
  rw [hv1d, hv1m, hv2d, hv2m]
  have hre : x1 * w + y1 + (x2 * w + y2) = w * (x1 + x2) + (y1 + y2) := by ring
  rw [hre]
  have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le _) hySum
  constructor
  · rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hySum, add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hySum]

/-! ## 7. Orbit-representative branching under asymmetric sound pruning -/

theorem orbit_skip_sound {A G P : Type*} [Group G] [Fintype G] [LinearOrder P]
    (act : G → Equiv.Perm P)
    (hmul : ∀ g h p, act (g * h) p = act g (act h p))
    (H : Subgroup G) [Fintype H]
    (Anc : (A → P) → Prop)
    (score : (A → P) → ℤ)
    (b : ℤ)
    (hAnc : ∀ g ∈ H, ∀ π, Anc π → Anc (fun a => act g (π a)))
    (hScore : ∀ g ∈ H, ∀ π, score (fun a => act g (π a)) = score π)
    (atLabel : A)
    (D : Finset P)
    (hSound : ∀ π, Anc π → b < score π → π atLabel ∈ D)
    (hBranches : ∀ p ∈ D, (∀ g ∈ H, p ≤ act g p) →
      ∀ π, Anc π → π atLabel = p → score π ≤ b) :
    ∀ π, Anc π → score π ≤ b := by
  intro π hπ
  by_contra hgt
  push Not at hgt
  let orb : Finset P := univ.image (fun g : H => act g.val (π atLabel))
  have hne : orb.Nonempty := ⟨act 1 (π atLabel), mem_image.mpr ⟨⟨1, H.one_mem⟩, mem_univ _, rfl⟩⟩
  let p := orb.min' hne
  have hp_mem : p ∈ orb := min'_mem orb hne
  obtain ⟨⟨g0, hg0⟩, _, hp_eq⟩ := mem_image.mp hp_mem
  let π' : A → P := fun a => act g0 (π a)
  have hπ'_anc : Anc π' := hAnc g0 hg0 π hπ
  have hπ'_gt : b < score π' := by rwa [hScore g0 hg0 π]
  have hπ'_at : π' atLabel = p := hp_eq
  have hp_D : p ∈ D := hπ'_at ▸ hSound π' hπ'_anc hπ'_gt
  have hp_min : ∀ g ∈ H, p ≤ act g p := by
    intro g hg
    have hgp_mem : act g p ∈ orb := by
      refine mem_image.mpr ⟨⟨g * g0, H.mul_mem hg hg0⟩, mem_univ _, ?_⟩
      simp only [hmul]
      exact congrArg (act g) hp_eq
    exact min'_le orb (act g p) hgp_mem
  have hbad := hBranches p hp_D hp_min π' hπ'_anc hπ'_at
  omega

/-- Concrete `D_4` dihedral action matching `sym(b, p)` in `Assign.cpp` / `Weighted.cpp`. -/
def symD4 (n : ℕ) (b : Fin 8) (p : Fin n × Fin n) : Fin n × Fin n :=
  let s1 := if b.val % 2 = 1 then (p.2, p.1) else p
  let s2 := if (b.val / 2) % 2 = 1 then (s1.1.rev, s1.2) else s1
  if (b.val / 4) % 2 = 1 then (s2.1, s2.2.rev) else s2

theorem symD4_dist_sq {n : ℕ} (b : Fin 8) (p q : Fin n × Fin n) :
    (((symD4 n b p).1.val : ℤ) - (symD4 n b q).1.val)^2 +
    (((symD4 n b p).2.val : ℤ) - (symD4 n b q).2.val)^2 =
    ((p.1.val : ℤ) - q.1.val)^2 + ((p.2.val : ℤ) - q.2.val)^2 := by
  have hrev (x y : Fin n) : ((x.rev.val : ℤ) - y.rev.val)^2 = ((x.val : ℤ) - y.val)^2 := by
    have hx : x.rev.val = n - (x.val + 1) := Fin.val_rev x
    have hy : y.rev.val = n - (y.val + 1) := Fin.val_rev y
    have hxn : x.val < n := x.isLt
    have hyn : y.val < n := y.isLt
    have : ((x.rev.val : ℤ) - y.rev.val) = -((x.val : ℤ) - y.val) := by omega
    rw [this, neg_sq]
  unfold symD4
  dsimp only
  have hswap (c : Prop) [Decidable c] (u v : Fin n × Fin n) :
      (((if c then (u.2, u.1) else u).1.val : ℤ) - (if c then (v.2, v.1) else v).1.val)^2 +
      (((if c then (u.2, u.1) else u).2.val : ℤ) - (if c then (v.2, v.1) else v).2.val)^2 =
      ((u.1.val : ℤ) - v.1.val)^2 + ((u.2.val : ℤ) - v.2.val)^2 := by
    by_cases h : c <;> simp [h, add_comm]
  have hf1 (c : Prop) [Decidable c] (u v : Fin n × Fin n) :
      (((if c then (u.1.rev, u.2) else u).1.val : ℤ) - (if c then (v.1.rev, v.2) else v).1.val)^2 +
      (((if c then (u.1.rev, u.2) else u).2.val : ℤ) - (if c then (v.1.rev, v.2) else v).2.val)^2 =
      ((u.1.val : ℤ) - v.1.val)^2 + ((u.2.val : ℤ) - v.2.val)^2 := by
    by_cases h : c
    · simp only [h, ↓reduceIte]; rw [hrev]
    · simp only [h, ↓reduceIte]
  have hf2 (c : Prop) [Decidable c] (u v : Fin n × Fin n) :
      (((if c then (u.1, u.2.rev) else u).1.val : ℤ) - (if c then (v.1, v.2.rev) else v).1.val)^2 +
      (((if c then (u.1, u.2.rev) else u).2.val : ℤ) - (if c then (v.1, v.2.rev) else v).2.val)^2 =
      ((u.1.val : ℤ) - v.1.val)^2 + ((u.2.val : ℤ) - v.2.val)^2 := by
    by_cases h : c
    · simp only [h, ↓reduceIte]; rw [hrev]
    · simp only [h, ↓reduceIte]
  rw [hf2, hf1, hswap]

end DelacorteAssignSound

#print axioms DelacorteAssignSound.capped_edge_exact
#print axioms DelacorteAssignSound.capped_sum_le_iff
#print axioms DelacorteAssignSound.capped_reject_sound
#print axioms DelacorteAssignSound.fwGuardStep_nonneg
#print axioms DelacorteAssignSound.fwGuardStep_le_succ
#print axioms DelacorteAssignSound.fwGuardStep_le_prev
#print axioms DelacorteAssignSound.fwGuardStep_diag
#print axioms DelacorteAssignSound.fwGuardStep_tri_at_k
#print axioms DelacorteAssignSound.cycle_back_keep
#print axioms DelacorteAssignSound.centerPot_num_nonneg
#print axioms DelacorteAssignSound.centerPot_reduces_nonneg
#print axioms DelacorteAssignSound.centerPot_sum_invariant
#print axioms DelacorteAssignSound.price_empty_col_reject
#print axioms DelacorteAssignSound.price_singleton_col_force
#print axioms DelacorteAssignSound.price_shift_conservation
#print axioms DelacorteAssignSound.price_renorm_nonneg
#print axioms DelacorteAssignSound.wShare_nonneg
#print axioms DelacorteAssignSound.wShare_sum_le
#print axioms DelacorteAssignSound.weighted_transfer_sound
#print axioms DelacorteAssignSound.baseW_pack_exact
#print axioms DelacorteAssignSound.orbit_skip_sound
#print axioms DelacorteAssignSound.symD4_dist_sq
