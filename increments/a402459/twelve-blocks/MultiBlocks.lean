import DigitType
import Mathlib.Algebra.BigOperators.Fin

/-!
# Generic `r`-block prefix and suffix support budgets for ternary squares

Liuning Peng (@Magicalliuning), 29 December 2026.

Splits any `y < 3^(r * k)` into `r` equal base-`3^k` blocks and establishes
uniform lower-window (`A_m`) and upper-window (`B_m`) support bounds for all
`m ≤ 2 * r`, both for arbitrary ternary digits and for `{0, 1}`-only roots.

Pure Mathlib on Lean 4.33.1, zero ABC.
-/

namespace MultiBlocks

open DenseSquare SharpFour

/-- `i`-th base-`3^k` block of `y`. -/
def blk (k y i : ℕ) : ℕ := (y / 3 ^ (i * k)) % 3 ^ k

theorem blk_lt (k y i : ℕ) : blk k y i < 3 ^ k :=
  Nat.mod_lt _ (by positivity)

theorem wt_mod_pow (k z : ℕ) : wt k (z % 3 ^ k) = wt k z := by
  induction k generalizing z with
  | zero => simp [wt]
  | succ k ih =>
    rw [wt, wt, pow_succ']
    have hmod : z % (3 * 3 ^ k) % 3 = z % 3 := Nat.mod_mod_of_dvd z (dvd_mul_right 3 _)
    have hdiv : z % (3 * 3 ^ k) / 3 = (z / 3) % 3 ^ k := by
      rw [Nat.mod_mul_right_div_self]
    rw [hmod, hdiv, ih]

theorem wt2_mod_pow (k z : ℕ) : wt2 k (z % 3 ^ k) = wt2 k z := by
  induction k generalizing z with
  | zero => simp [wt2]
  | succ k ih =>
    rw [wt2, wt2, pow_succ']
    have hmod : z % (3 * 3 ^ k) % 3 = z % 3 := Nat.mod_mod_of_dvd z (dvd_mul_right 3 _)
    have hdiv : z % (3 * 3 ^ k) / 3 = (z / 3) % 3 ^ k := by
      rw [Nat.mod_mul_right_div_self]
    rw [hmod, hdiv, ih]

theorem blk_mod_eq {r k y i : ℕ} (hi : i < r) :
    blk k (y % 3 ^ (r * k)) i = blk k y i := by
  unfold blk
  have hle : (i + 1) * k ≤ r * k := Nat.mul_le_mul_right k hi
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hpow : 3 ^ (r * k) = 3 ^ (i * k) * (3 ^ k * 3 ^ d) := by
    rw [← pow_add, ← pow_add]
    congr 1; nlinarith
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

theorem blocks_sum_range (r k y : ℕ) (hy : y < 3 ^ (r * k)) :
    y = ∑ i ∈ Finset.range r, 3 ^ (i * k) * blk k y i := by
  induction r generalizing y with
  | zero =>
    simp at hy
    simp [hy]
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hlo : y % 3 ^ (r * k) < 3 ^ (r * k) := Nat.mod_lt _ (by positivity)
    have hih := ih (y % 3 ^ (r * k)) hlo
    have hsum_eq : ∑ i ∈ Finset.range r, 3 ^ (i * k) * blk k (y % 3 ^ (r * k)) i =
        ∑ i ∈ Finset.range r, 3 ^ (i * k) * blk k y i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [blk_mod_eq (Finset.mem_range.mp hi)]
    rw [hsum_eq] at hih
    have hhi_lt : y / 3 ^ (r * k) < 3 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ (r * k)), ← pow_add,
        show k + r * k = (r + 1) * k by ring]
      exact hy
    have htop : blk k y r = y / 3 ^ (r * k) := Nat.mod_eq_of_lt hhi_lt
    rw [htop, ← hih]
    exact (Nat.mod_add_div y (3 ^ (r * k))).symm

theorem blocks_sum {r k y : ℕ} (hy : y < 3 ^ (r * k)) :
    y = ∑ i : Fin r, 3 ^ (i.val * k) * blk k y i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 3 ^ (i * k) * blk k y i)]
  exact blocks_sum_range r k y hy

theorem blocks_wt_range (r k y : ℕ) :
    wt (r * k) y = ∑ i ∈ Finset.range r, wt k (blk k y i) := by
  induction r with
  | zero => simp [wt]
  | succ r ih =>
    rw [show (r + 1) * k = r * k + k by ring, wt_split, Finset.sum_range_succ, ih, blk, wt_mod_pow]

theorem blocks_wt (r k y : ℕ) :
    wt (r * k) y = ∑ i : Fin r, wt k (blk k y i.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => wt k (blk k y i))]
  exact blocks_wt_range r k y

theorem blocks_wt2_range (r k y : ℕ) :
    wt2 (r * k) y = ∑ i ∈ Finset.range r, wt2 k (blk k y i) := by
  induction r with
  | zero => simp [wt2]
  | succ r ih =>
    rw [show (r + 1) * k = r * k + k by ring, wt2_split, Finset.sum_range_succ, ih, blk, wt2_mod_pow]

theorem blocks_wt2 (r k y : ℕ) :
    wt2 (r * k) y = ∑ i : Fin r, wt2 k (blk k y i.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => wt2 k (blk k y i))]
  exact blocks_wt2_range r k y

theorem wt_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (n : ℕ) :
    wt n (∑ a ∈ s, f a) ≤ ∑ a ∈ s, wt n (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (wt_add n _ _).trans (Nat.add_le_add_left ih _)

/-- Square expansion over `Fin r × Fin r`. -/
theorem blocks_sq_eq {r k y : ℕ} (hy : y < 3 ^ (r * k)) :
    y ^ 2 = ∑ p : Fin r × Fin r,
      3 ^ ((p.1.val + p.2.val) * k) * (blk k y p.1.val * blk k y p.2.val) := by
  conv_lhs => rw [sq, blocks_sum hy]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [add_mul, pow_add]; ring

/-- Weight bound on any symmetric subset `P ⊆ Fin r × Fin r` of product terms. -/
theorem wt_sym_pairs {r k y n : ℕ} (P : Finset (Fin r × Fin r))
    (hsym : ∀ p : Fin r × Fin r, p ∈ P → (p.2, p.1) ∈ P) :
    wt n (∑ p ∈ P, 3 ^ ((p.1.val + p.2.val) * k) * (blk k y p.1.val * blk k y p.2.val)) ≤
      (∑ p ∈ P, wt k (blk k y p.1.val) * wt k (blk k y p.2.val)) +
        ∑ i : Fin r, wt k (blk k y i.val) := by
  let T : Fin r × Fin r → ℕ := fun p =>
    3 ^ ((p.1.val + p.2.val) * k) * (blk k y p.1.val * blk k y p.2.val)
  let W : Fin r × Fin r → ℕ := fun p => wt k (blk k y p.1.val) * wt k (blk k y p.2.val)
  let Pd := P.filter (fun p => p.1 = p.2)
  let Pl := P.filter (fun p => p.1 < p.2)
  let Pg := P.filter (fun p => p.2 < p.1)
  have hsplit : ∀ f : Fin r × Fin r → ℕ,
      ∑ p ∈ P, f p = (∑ p ∈ Pd, f p) + (∑ p ∈ Pl, f p) + (∑ p ∈ Pg, f p) := by
    intro f
    have h1 := (Finset.sum_filter_add_sum_filter_not P (fun p => p.1 = p.2) f).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p.1 = p.2))
      (fun p => p.1 < p.2) f).symm
    have hPl : (P.filter (fun p => ¬ p.1 = p.2)).filter (fun p => p.1 < p.2) = Pl := by
      ext p; simp only [Finset.mem_filter, Pl]; constructor
      · rintro ⟨⟨hp, _⟩, hlt⟩; exact ⟨hp, hlt⟩
      · rintro ⟨hp, hlt⟩; exact ⟨⟨hp, ne_of_lt hlt⟩, hlt⟩
    have hPg : (P.filter (fun p => ¬ p.1 = p.2)).filter (fun p => ¬ p.1 < p.2) = Pg := by
      ext p; simp only [Finset.mem_filter, Pg]; constructor
      · rintro ⟨⟨hp, hne⟩, hge⟩; exact ⟨hp, lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hne)⟩
      · rintro ⟨hp, hgt⟩; exact ⟨⟨hp, ne_of_gt hgt⟩, not_lt.mpr (le_of_lt hgt)⟩
    rw [hPl, hPg] at h2
    rw [h1, h2, add_assoc]
  have hbij : ∀ f : Fin r × Fin r → ℕ, (∀ p, f (p.2, p.1) = f p) →
      ∑ p ∈ Pg, f p = ∑ p ∈ Pl, f p := by
    intro f hf
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Pg, Pl, Finset.mem_filter] at hp ⊢
      exact ⟨hsym p hp.1, hp.2⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by cases q; rfl⟩
      simp only [Pg, Pl, Finset.mem_filter] at hq ⊢
      exact ⟨hsym q hq.1, hq.2⟩
    · intro p _; exact (hf p).symm
  have hTsym : ∀ p, T (p.2, p.1) = T p := by
    intro p; dsimp [T]; rw [add_comm p.2.val p.1.val, mul_comm (blk k y p.2.val)]
  have hWsym : ∀ p, W (p.2, p.1) = W p := by
    intro p; dsimp [W]; rw [mul_comm]
  have hTsum : ∑ p ∈ P, T p =
      (∑ p ∈ Pd, T p) + ∑ p ∈ Pl, 3 ^ ((p.1.val + p.2.val) * k) * (2 * blk k y p.1.val * blk k y p.2.val) := by
    rw [hsplit T, hbij T hTsym, add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_; dsimp [T]; ring
  have hWsum : ∑ p ∈ P, W p = (∑ p ∈ Pd, W p) + ∑ p ∈ Pl, 2 * W p := by
    rw [hsplit W, hbij W hWsym, add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_; ring
  have hwt_d : wt n (∑ p ∈ Pd, T p) ≤ (∑ p ∈ Pd, W p) + ∑ i : Fin r, wt k (blk k y i.val) := by
    have h1 := wt_finset_sum Pd T n
    have h2 : ∑ p ∈ Pd, wt n (T p) ≤ ∑ p ∈ Pd, (W p + wt k (blk k y p.1.val)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpeq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      dsimp [T, W]
      rw [hpeq, ← sq]
      have hm := (wt_move ((p.2.val + p.2.val) * k) n _).trans (wt_sq n k _ (blk_lt k y p.2.val))
      nlinarith only [hm]
    have h3 : ∑ p ∈ Pd, wt k (blk k y p.1.val) ≤ ∑ i : Fin r, wt k (blk k y i.val) := by
      have hmap : ∑ p ∈ Pd, wt k (blk k y p.1.val) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin r => (i, i) ∈ P), wt k (blk k y i.val) := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          have ⟨hP, hEq⟩ := Finset.mem_filter.mp hp
          rcases p with ⟨a, b⟩
          dsimp only at hEq ⊢
          subst hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hP
        · intro p₁ hp₁ p₂ hp₂ heq
          have e1 := (Finset.mem_filter.mp hp₁).2
          have e2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext heq (e1.symm.trans (heq.trans e2))
        · intro i hi
          exact ⟨(i, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
        · intro _ _; rfl
      rw [hmap]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [Finset.sum_add_distrib] at h2
    omega
  let C : Fin r × Fin r → ℕ := fun p =>
    3 ^ ((p.1.val + p.2.val) * k) * (2 * blk k y p.1.val * blk k y p.2.val)
  have hwt_l : wt n (∑ p ∈ Pl, C p) ≤ ∑ p ∈ Pl, 2 * W p := by
    have h1 := wt_finset_sum Pl C n
    refine h1.trans (Finset.sum_le_sum fun p _ => ?_)
    have hm := (wt_move ((p.1.val + p.2.val) * k) n _).trans
      (wt_cross n k k _ _ (blk_lt k y p.1.val) (blk_lt k y p.2.val))
    dsimp [C, W]; nlinarith only [hm]
  change wt n (∑ p ∈ P, T p) ≤ (∑ p ∈ P, W p) + ∑ i : Fin r, wt k (blk k y i.val)
  rw [hTsum, hWsum]
  have hadd := wt_add n (∑ p ∈ Pd, T p) (∑ p ∈ Pl, C p)
  change wt n (∑ p ∈ Pd, T p + ∑ p ∈ Pl, C p) ≤ _
  linarith only [hadd, hwt_d, hwt_l]

/-- Binary-digit (`{0, 1}`-only root) version of `wt_sym_pairs`, saving a factor of `2`. -/
theorem wt_sym_pairs_binary {r k y n : ℕ} (P : Finset (Fin r × Fin r))
    (hsym : ∀ p : Fin r × Fin r, p ∈ P → (p.2, p.1) ∈ P)
    (hbin : ∀ i : Fin r, wt2 k (blk k y i.val) = 0) :
    2 * wt n (∑ p ∈ P, 3 ^ ((p.1.val + p.2.val) * k) * (blk k y p.1.val * blk k y p.2.val)) ≤
      (∑ p ∈ P, wt k (blk k y p.1.val) * wt k (blk k y p.2.val)) +
        ∑ i : Fin r, wt k (blk k y i.val) := by
  let T : Fin r × Fin r → ℕ := fun p =>
    3 ^ ((p.1.val + p.2.val) * k) * (blk k y p.1.val * blk k y p.2.val)
  let W : Fin r × Fin r → ℕ := fun p => wt k (blk k y p.1.val) * wt k (blk k y p.2.val)
  let Pd := P.filter (fun p => p.1 = p.2)
  let Pl := P.filter (fun p => p.1 < p.2)
  let Pg := P.filter (fun p => p.2 < p.1)
  have hsplit : ∀ f : Fin r × Fin r → ℕ,
      ∑ p ∈ P, f p = (∑ p ∈ Pd, f p) + (∑ p ∈ Pl, f p) + (∑ p ∈ Pg, f p) := by
    intro f
    have h1 := (Finset.sum_filter_add_sum_filter_not P (fun p => p.1 = p.2) f).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p.1 = p.2))
      (fun p => p.1 < p.2) f).symm
    have hPl : (P.filter (fun p => ¬ p.1 = p.2)).filter (fun p => p.1 < p.2) = Pl := by
      ext p; simp only [Finset.mem_filter, Pl]; constructor
      · rintro ⟨⟨hp, _⟩, hlt⟩; exact ⟨hp, hlt⟩
      · rintro ⟨hp, hlt⟩; exact ⟨⟨hp, ne_of_lt hlt⟩, hlt⟩
    have hPg : (P.filter (fun p => ¬ p.1 = p.2)).filter (fun p => ¬ p.1 < p.2) = Pg := by
      ext p; simp only [Finset.mem_filter, Pg]; constructor
      · rintro ⟨⟨hp, hne⟩, hge⟩; exact ⟨hp, lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hne)⟩
      · rintro ⟨hp, hgt⟩; exact ⟨⟨hp, ne_of_gt hgt⟩, not_lt.mpr (le_of_lt hgt)⟩
    rw [hPl, hPg] at h2
    rw [h1, h2, add_assoc]
  have hbij : ∀ f : Fin r × Fin r → ℕ, (∀ p, f (p.2, p.1) = f p) →
      ∑ p ∈ Pg, f p = ∑ p ∈ Pl, f p := by
    intro f hf
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Pg, Pl, Finset.mem_filter] at hp ⊢
      exact ⟨hsym p hp.1, hp.2⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by cases q; rfl⟩
      simp only [Pg, Pl, Finset.mem_filter] at hq ⊢
      exact ⟨hsym q hq.1, hq.2⟩
    · intro p _; exact (hf p).symm
  have hTsym : ∀ p, T (p.2, p.1) = T p := by
    intro p; dsimp [T]; rw [add_comm p.2.val p.1.val, mul_comm (blk k y p.2.val)]
  have hWsym : ∀ p, W (p.2, p.1) = W p := by
    intro p; dsimp [W]; rw [mul_comm]
  have hTsum : ∑ p ∈ P, T p =
      (∑ p ∈ Pd, T p) + ∑ p ∈ Pl, 3 ^ ((p.1.val + p.2.val) * k) * (2 * blk k y p.1.val * blk k y p.2.val) := by
    rw [hsplit T, hbij T hTsym, add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_; dsimp [T]; ring
  have hWsum : ∑ p ∈ P, W p = (∑ p ∈ Pd, W p) + ∑ p ∈ Pl, 2 * W p := by
    rw [hsplit W, hbij W hWsym, add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_; ring
  have hwt_d : 2 * wt n (∑ p ∈ Pd, T p) ≤ (∑ p ∈ Pd, W p) + ∑ i : Fin r, wt k (blk k y i.val) := by
    have h1 := Nat.mul_le_mul_left 2 (wt_finset_sum Pd T n)
    rw [Finset.mul_sum] at h1
    have h2 : ∑ p ∈ Pd, 2 * wt n (T p) ≤ ∑ p ∈ Pd, (W p + wt k (blk k y p.1.val)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpeq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      dsimp [T, W]
      rw [hpeq, ← sq]
      have hm := (Nat.mul_le_mul_left 2 (wt_move ((p.2.val + p.2.val) * k) n _)).trans
        (wt_sq_binary (n := n) (blk_lt k y p.2.val) (hbin p.2))
      nlinarith only [hm]
    have h3 : ∑ p ∈ Pd, wt k (blk k y p.1.val) ≤ ∑ i : Fin r, wt k (blk k y i.val) := by
      have hmap : ∑ p ∈ Pd, wt k (blk k y p.1.val) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin r => (i, i) ∈ P), wt k (blk k y i.val) := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          have ⟨hP, hEq⟩ := Finset.mem_filter.mp hp
          rcases p with ⟨a, b⟩
          dsimp only at hEq ⊢
          subst hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hP
        · intro p₁ hp₁ p₂ hp₂ heq
          have e1 := (Finset.mem_filter.mp hp₁).2
          have e2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext heq (e1.symm.trans (heq.trans e2))
        · intro i hi
          exact ⟨(i, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
        · intro _ _; rfl
      rw [hmap]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [Finset.sum_add_distrib] at h2
    omega
  let C : Fin r × Fin r → ℕ := fun p =>
    3 ^ ((p.1.val + p.2.val) * k) * (2 * blk k y p.1.val * blk k y p.2.val)
  have hwt_l : 2 * wt n (∑ p ∈ Pl, C p) ≤ ∑ p ∈ Pl, 2 * W p := by
    have h1 := Nat.mul_le_mul_left 2 (wt_finset_sum Pl C n)
    rw [Finset.mul_sum] at h1
    refine h1.trans (Finset.sum_le_sum fun p _ => ?_)
    have hcb := wt_cross_binary (n := n) (blk_lt k y p.1.val) (blk_lt k y p.2.val) (hbin p.1) (hbin p.2)
    have hmv := wt_move ((p.1.val + p.2.val) * k) n (2 * blk k y p.1.val * blk k y p.2.val)
    dsimp [C, W]; omega
  change 2 * wt n (∑ p ∈ P, T p) ≤ (∑ p ∈ P, W p) + ∑ i : Fin r, wt k (blk k y i.val)
  rw [hTsum, hWsum]
  have hadd := wt_add n (∑ p ∈ Pd, T p) (∑ p ∈ Pl, C p)
  change 2 * wt n (∑ p ∈ Pd, T p + ∑ p ∈ Pl, C p) ≤ _
  linarith only [hadd, hwt_d, hwt_l]

/-- Prefix weight sum `A_m(w) = ∑_{i + j < m} w_i * w_j`. -/
def prefSum {r : ℕ} (w : Fin r → ℕ) (m : ℕ) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1.val + p.2.val < m), w p.1 * w p.2

/-- Suffix weight sum `B_m(w) = ∑_{2 * r ≤ i + j + m + 1} w_i * w_j`. -/
def suffSum {r : ℕ} (w : Fin r → ℕ) (m : ℕ) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => 2 * r ≤ p.1.val + p.2.val + m + 1), w p.1 * w p.2

/-- Generic lower-window budget for any `r` blocks and any `m` with `m * k ≤ n`. -/
theorem lower_budget {r k y n m : ℕ} (hy : y < 3 ^ (r * k)) (hmk : m * k ≤ n) :
    wt n (y ^ 2) + m * k ≤ n + prefSum (fun i : Fin r => wt k (blk k y i.val)) m + wt (r * k) y := by
  let T : Fin r × Fin r → ℕ := fun p =>
    3 ^ ((p.1.val + p.2.val) * k) * (blk k y p.1.val * blk k y p.2.val)
  let P := Finset.univ.filter (fun p : Fin r × Fin r => p.1.val + p.2.val < m)
  let Q := Finset.univ.filter (fun p : Fin r × Fin r => ¬ p.1.val + p.2.val < m)
  have hsq : y ^ 2 = (∑ p ∈ P, T p) + ∑ p ∈ Q, T p := by
    rw [blocks_sq_eq hy]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ T).symm
  have hdvd : 3 ^ (m * k) ∣ ∑ p ∈ Q, T p := by
    refine Finset.dvd_sum fun p hp => ?_
    have hge : m ≤ p.1.val + p.2.val := not_lt.mp (Finset.mem_filter.mp hp).2
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (Nat.mul_le_mul_right k hge)) _
  obtain ⟨q, hq⟩ := hdvd
  have hwtQ : wt n (∑ p ∈ Q, T p) ≤ n - m * k := by
    rw [hq]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
    rw [hd, wt_shift, Nat.add_sub_cancel_left]
    exact wt_le d q
  have hwtP := wt_sym_pairs (y := y) (k := k) (n := n) P (by
    intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega)
  change wt n (∑ p ∈ P, T p) ≤ _ at hwtP
  rw [hsq]
  have hadd := wt_add n (∑ p ∈ P, T p) (∑ p ∈ Q, T p)
  rw [blocks_wt]
  change wt n _ + m * k ≤ n + (∑ p ∈ P, wt k (blk k y p.1.val) * wt k (blk k y p.2.val)) + _
  have hsub : n - m * k + m * k = n := Nat.sub_add_cancel hmk
  linarith only [hadd, hwtP, hwtQ, hsub]

/-- Generic upper-window budget for any `r` blocks with `r^2 ≤ 3^c` (`c = 5` for `r = 12`). -/
theorem upper_budget {r k y n m c : ℕ} (hy : y < 3 ^ (r * k)) (hm : m ≤ 2 * r)
    (hrc : r * r ≤ 3 ^ c) :
    wt n (y ^ 2) + m * k ≤ 2 * r * k + c + suffSum (fun i : Fin r => wt k (blk k y i.val)) m + wt (r * k) y := by
  let T : Fin r × Fin r → ℕ := fun p =>
    3 ^ ((p.1.val + p.2.val) * k) * (blk k y p.1.val * blk k y p.2.val)
  let P := Finset.univ.filter (fun p : Fin r × Fin r => 2 * r ≤ p.1.val + p.2.val + m + 1)
  let Q := Finset.univ.filter (fun p : Fin r × Fin r => ¬ 2 * r ≤ p.1.val + p.2.val + m + 1)
  have hsq : y ^ 2 = (∑ p ∈ P, T p) + ∑ p ∈ Q, T p := by
    rw [blocks_sq_eq hy]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ T).symm
  have hQlt : ∑ p ∈ Q, T p < 3 ^ ((2 * r - m) * k + c) := by
    by_cases hQne : Q.Nonempty
    · have hterm : ∀ p ∈ Q, T p < 3 ^ ((2 * r - m) * k) := by
        intro p hp
        have hlt : p.1.val + p.2.val + 2 ≤ 2 * r - m := by
          have := (Finset.mem_filter.mp hp).2; omega
        have hxy : blk k y p.1.val * blk k y p.2.val < 3 ^ (2 * k) := by
          rw [two_mul, pow_add]
          exact Nat.mul_lt_mul_of_lt_of_lt (blk_lt k y p.1.val) (blk_lt k y p.2.val)
        have h1 : T p < 3 ^ ((p.1.val + p.2.val) * k) * 3 ^ (2 * k) :=
          Nat.mul_lt_mul_of_pos_left hxy (by positivity)
        rw [← pow_add, show (p.1.val + p.2.val) * k + 2 * k = (p.1.val + p.2.val + 2) * k by ring] at h1
        exact h1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k hlt))
      have hsum_lt : ∑ p ∈ Q, T p < ∑ _p ∈ Q, 3 ^ ((2 * r - m) * k) :=
        Finset.sum_lt_sum_of_nonempty hQne hterm
      rw [Finset.sum_const, smul_eq_mul] at hsum_lt
      have hcard : Q.card ≤ r * r := by
        have h1 : Q.card ≤ (Finset.univ : Finset (Fin r × Fin r)).card :=
          Finset.card_le_card (Finset.subset_univ Q)
        simpa [Fintype.card_prod, Fintype.card_fin] using h1
      calc ∑ p ∈ Q, T p < Q.card * 3 ^ ((2 * r - m) * k) := hsum_lt
        _ ≤ (r * r) * 3 ^ ((2 * r - m) * k) := Nat.mul_le_mul_right _ hcard
        _ ≤ 3 ^ c * 3 ^ ((2 * r - m) * k) := Nat.mul_le_mul_right _ hrc
        _ = 3 ^ ((2 * r - m) * k + c) := by rw [← pow_add, add_comm]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hQne, Finset.sum_empty]
      positivity
  have hwtQ : wt n (∑ p ∈ Q, T p) ≤ (2 * r - m) * k + c := wt_cap hQlt n
  have hwtP := wt_sym_pairs (y := y) (k := k) (n := n) P (by
    intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega)
  change wt n (∑ p ∈ P, T p) ≤ _ at hwtP
  rw [hsq]
  have hadd := wt_add n (∑ p ∈ P, T p) (∑ p ∈ Q, T p)
  rw [blocks_wt]
  have hsub : (2 * r - m) * k + m * k = 2 * r * k := by
    rw [← add_mul, Nat.sub_add_cancel hm]
  change wt n _ + m * k ≤ 2 * r * k + c + (∑ p ∈ P, wt k (blk k y p.1.val) * wt k (blk k y p.2.val)) + _
  linarith only [hadd, hwtP, hwtQ, hsub]

/-- Binary-digit (`{0, 1}`-only) lower-window budget. -/
theorem lower_budget_binary {r k y n m : ℕ} (hy : y < 3 ^ (r * k)) (hmk : m * k ≤ n)
    (h2 : wt2 (r * k) y = 0) :
    2 * wt n (y ^ 2) + 2 * m * k ≤ 2 * n + prefSum (fun i : Fin r => wt k (blk k y i.val)) m + wt (r * k) y := by
  have hbin : ∀ i : Fin r, wt2 k (blk k y i.val) = 0 := by
    rw [blocks_wt2] at h2
    intro i
    have := Finset.sum_eq_zero_iff.mp h2 i (Finset.mem_univ i)
    exact this
  let T : Fin r × Fin r → ℕ := fun p =>
    3 ^ ((p.1.val + p.2.val) * k) * (blk k y p.1.val * blk k y p.2.val)
  let P := Finset.univ.filter (fun p : Fin r × Fin r => p.1.val + p.2.val < m)
  let Q := Finset.univ.filter (fun p : Fin r × Fin r => ¬ p.1.val + p.2.val < m)
  have hsq : y ^ 2 = (∑ p ∈ P, T p) + ∑ p ∈ Q, T p := by
    rw [blocks_sq_eq hy]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ T).symm
  have hdvd : 3 ^ (m * k) ∣ ∑ p ∈ Q, T p := by
    refine Finset.dvd_sum fun p hp => ?_
    have hge : m ≤ p.1.val + p.2.val := not_lt.mp (Finset.mem_filter.mp hp).2
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (Nat.mul_le_mul_right k hge)) _
  obtain ⟨q, hq⟩ := hdvd
  have hwtQ : wt n (∑ p ∈ Q, T p) ≤ n - m * k := by
    rw [hq]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
    rw [hd, wt_shift, Nat.add_sub_cancel_left]
    exact wt_le d q
  have hwtP := wt_sym_pairs_binary (y := y) (k := k) (n := n) P (by
    intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega) hbin
  change 2 * wt n (∑ p ∈ P, T p) ≤ _ at hwtP
  rw [hsq]
  have hadd := wt_add n (∑ p ∈ P, T p) (∑ p ∈ Q, T p)
  rw [blocks_wt]
  change 2 * wt n _ + 2 * m * k ≤ 2 * n + (∑ p ∈ P, wt k (blk k y p.1.val) * wt k (blk k y p.2.val)) + _
  have hsub : n - m * k + m * k = n := Nat.sub_add_cancel hmk
  have h2mk : 2 * m * k = 2 * (m * k) := by ring
  linarith only [hadd, hwtP, hwtQ, hsub, h2mk]

/-- Binary-digit (`{0, 1}`-only) upper-window budget. -/
theorem upper_budget_binary {r k y n m c : ℕ} (hy : y < 3 ^ (r * k)) (hm : m ≤ 2 * r)
    (hrc : r * r ≤ 3 ^ c) (h2 : wt2 (r * k) y = 0) :
    2 * wt n (y ^ 2) + 2 * m * k ≤
      4 * r * k + 2 * c + suffSum (fun i : Fin r => wt k (blk k y i.val)) m + wt (r * k) y := by
  have hbin : ∀ i : Fin r, wt2 k (blk k y i.val) = 0 := by
    rw [blocks_wt2] at h2
    intro i
    exact Finset.sum_eq_zero_iff.mp h2 i (Finset.mem_univ i)
  let T : Fin r × Fin r → ℕ := fun p =>
    3 ^ ((p.1.val + p.2.val) * k) * (blk k y p.1.val * blk k y p.2.val)
  let P := Finset.univ.filter (fun p : Fin r × Fin r => 2 * r ≤ p.1.val + p.2.val + m + 1)
  let Q := Finset.univ.filter (fun p : Fin r × Fin r => ¬ 2 * r ≤ p.1.val + p.2.val + m + 1)
  have hsq : y ^ 2 = (∑ p ∈ P, T p) + ∑ p ∈ Q, T p := by
    rw [blocks_sq_eq hy]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ T).symm
  have hQlt : ∑ p ∈ Q, T p < 3 ^ ((2 * r - m) * k + c) := by
    by_cases hQne : Q.Nonempty
    · have hterm : ∀ p ∈ Q, T p < 3 ^ ((2 * r - m) * k) := by
        intro p hp
        have hlt : p.1.val + p.2.val + 2 ≤ 2 * r - m := by
          have := (Finset.mem_filter.mp hp).2; omega
        have hxy : blk k y p.1.val * blk k y p.2.val < 3 ^ (2 * k) := by
          rw [two_mul, pow_add]
          exact Nat.mul_lt_mul_of_lt_of_lt (blk_lt k y p.1.val) (blk_lt k y p.2.val)
        have h1 : T p < 3 ^ ((p.1.val + p.2.val) * k) * 3 ^ (2 * k) :=
          Nat.mul_lt_mul_of_pos_left hxy (by positivity)
        rw [← pow_add, show (p.1.val + p.2.val) * k + 2 * k = (p.1.val + p.2.val + 2) * k by ring] at h1
        exact h1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k hlt))
      have hsum_lt : ∑ p ∈ Q, T p < ∑ _p ∈ Q, 3 ^ ((2 * r - m) * k) :=
        Finset.sum_lt_sum_of_nonempty hQne hterm
      rw [Finset.sum_const, smul_eq_mul] at hsum_lt
      have hcard : Q.card ≤ r * r := by
        have h1 : Q.card ≤ (Finset.univ : Finset (Fin r × Fin r)).card :=
          Finset.card_le_card (Finset.subset_univ Q)
        simpa [Fintype.card_prod, Fintype.card_fin] using h1
      calc ∑ p ∈ Q, T p < Q.card * 3 ^ ((2 * r - m) * k) := hsum_lt
        _ ≤ (r * r) * 3 ^ ((2 * r - m) * k) := Nat.mul_le_mul_right _ hcard
        _ ≤ 3 ^ c * 3 ^ ((2 * r - m) * k) := Nat.mul_le_mul_right _ hrc
        _ = 3 ^ ((2 * r - m) * k + c) := by rw [← pow_add, add_comm]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hQne, Finset.sum_empty]
      positivity
  have hwtQ : wt n (∑ p ∈ Q, T p) ≤ (2 * r - m) * k + c := wt_cap hQlt n
  have hwtP := wt_sym_pairs_binary (y := y) (k := k) (n := n) P (by
    intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega) hbin
  change 2 * wt n (∑ p ∈ P, T p) ≤ _ at hwtP
  rw [hsq]
  have hadd := wt_add n (∑ p ∈ P, T p) (∑ p ∈ Q, T p)
  rw [blocks_wt]
  have hsub : (2 * r - m) * k + m * k = 2 * r * k := by
    rw [← add_mul, Nat.sub_add_cancel hm]
  have h2mk : 2 * m * k = 2 * (m * k) := by ring
  have h4rk : 4 * r * k = 2 * (2 * r * k) := by ring
  change 2 * wt n _ + 2 * m * k ≤
    4 * r * k + 2 * c + (∑ p ∈ P, wt k (blk k y p.1.val) * wt k (blk k y p.2.val)) + _
  linarith only [hadd, hwtP, hwtQ, hsub, h2mk, h4rk]

end MultiBlocks
