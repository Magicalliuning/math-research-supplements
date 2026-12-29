import GreenBounds

noncomputable section
namespace RotorLog
open Finset Real

/-! ## Caccioppoli `L¹` gradient bound on `GR R` -/

/-- The `L∞` half-plane radius `max(|x|, y)` (for `y ≥ 0`). -/
def rho (p : Pt) : ℕ := max p.1.natAbs p.2.toNat

/-- Source and target vertices of an oriented edge (matching `rgrad u e = u (etip e) - u (ebase e)`). -/
def etail : Edge → Pt
  | (true, x, y) => (x + 1, y + 1)
  | (false, x, y) => (x, y + 1)

def ehead : Edge → Pt
  | (true, x, y) => (x + 1, y)
  | (false, x, y) => (x + 1, y + 1)

lemma rgrad_eq_sub (u : Pt → ℝ) (e : Edge) : rgrad u e = u (etail e) - u (ehead e) := by
  rcases e with ⟨b, x, y⟩; cases b <;> rfl

lemma rho_step_le_one (e : Edge) (hy : 0 ≤ e.2.2) :
    |(rho (etail e) : ℝ) - (rho (ehead e) : ℝ)| ≤ 1 := by
  rcases e with ⟨b, x, y⟩
  have h1 : (rho (etail (b, x, y)) : ℤ) - rho (ehead (b, x, y)) ≤ 1 ∧
      (rho (ehead (b, x, y)) : ℤ) - rho (etail (b, x, y)) ≤ 1 := by
    cases b <;> simp only [etail, ehead, rho] <;> omega
  rw [abs_le]
  exact ⟨by exact_mod_cast (by omega : -1 ≤ (rho (etail (b, x, y)) : ℤ) - rho (ehead (b, x, y))),
         by exact_mod_cast (by omega : (rho (etail (b, x, y)) : ℤ) - rho (ehead (b, x, y)) ≤ 1)⟩

/-- Piecewise-linear cutoff supported in `(r/2, 4r)` and equal to `1` on `[r, 2r]`. -/
def eta (r : ℕ) (p : Pt) : ℝ :=
  let t : ℝ := (rho p : ℝ)
  if t ≤ (r : ℝ) / 2 then 0
  else if t ≤ (r : ℝ) then (2 * t - r) / r
  else if t ≤ 2 * (r : ℝ) then 1
  else if t ≤ 4 * (r : ℝ) then (4 * r - t) / (2 * r)
  else 0

lemma eta_zero_small {r : ℕ} (hr : 4 ≤ r) : eta r (0, 1) = 0 := by
  unfold eta rho
  have hr' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  simp only [Int.natAbs_zero, show (1 : ℤ).toNat = 1 by rfl, Nat.zero_max, Nat.cast_one]
  rw [if_pos (by linarith)]

lemma eta_eq_one' {r : ℕ} (hr : 1 ≤ r) {p : Pt} (h1 : r ≤ rho p) (h2 : rho p ≤ 2 * r) :
    eta r p = 1 := by
  unfold eta
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have ht1 : (r : ℝ) ≤ (rho p : ℝ) := by exact_mod_cast h1
  have ht2 : (rho p : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast h2
  rw [if_neg (by linarith)]
  by_cases h : (rho p : ℝ) ≤ (r : ℝ)
  · rw [if_pos h]
    have heq : (rho p : ℝ) = (r : ℝ) := by linarith
    rw [heq]
    have hr0 : (r : ℝ) ≠ 0 := by linarith
    field_simp [hr0]; ring
  · rw [if_neg h, if_pos ht2]

lemma eta_lipschitz {r : ℕ} (hr : 1 ≤ r) (t1 t2 : ℝ) :
    |(if t1 ≤ (r : ℝ) / 2 then 0 else if t1 ≤ (r : ℝ) then (2 * t1 - r) / r
      else if t1 ≤ 2 * (r : ℝ) then 1 else if t1 ≤ 4 * (r : ℝ) then (4 * r - t1) / (2 * r) else 0) -
     (if t2 ≤ (r : ℝ) / 2 then 0 else if t2 ≤ (r : ℝ) then (2 * t2 - r) / r
      else if t2 ≤ 2 * (r : ℝ) then 1 else if t2 ≤ 4 * (r : ℝ) then (4 * r - t2) / (2 * r) else 0)| ≤
    (2 / (r : ℝ)) * |t1 - t2| := by
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  let g (t : ℝ) := max 0 (min 1 (min ((2 * t - r) / r) ((4 * r - t) / (2 * r))))
  have heq : ∀ t : ℝ, (if t ≤ (r : ℝ) / 2 then 0 else if t ≤ (r : ℝ) then (2 * t - r) / r
      else if t ≤ 2 * (r : ℝ) then 1 else if t ≤ 4 * (r : ℝ) then (4 * r - t) / (2 * r) else 0) = g t := by
    intro t; dsimp [g]
    split_ifs with h1 h2 h3 h4
    · have hm1 : min ((2 * t - r) / r) ((4 * r - t) / (2 * r)) = (2 * t - r) / r :=
        min_eq_left (by rw [div_le_div_iff₀ hr' (by positivity)]; nlinarith only [h1, hr'])
      have hm2 : min 1 ((2 * t - r) / r) = (2 * t - r) / r :=
        min_eq_right (by rw [div_le_one hr']; linarith)
      rw [hm1, hm2, max_eq_left (by rw [div_nonpos_iff]; right; exact ⟨by linarith, hr'.le⟩)]
    · have hm1 : min ((2 * t - r) / r) ((4 * r - t) / (2 * r)) = (2 * t - r) / r :=
        min_eq_left (by rw [div_le_div_iff₀ hr' (by positivity)]; nlinarith only [h2, hr'])
      have hm2 : min 1 ((2 * t - r) / r) = (2 * t - r) / r :=
        min_eq_right (by rw [div_le_one hr']; linarith)
      rw [hm1, hm2, max_eq_right (by rw [div_nonneg_iff]; left; exact ⟨by linarith, hr'.le⟩)]
    · have hm1 : 1 ≤ min ((2 * t - r) / r) ((4 * r - t) / (2 * r)) :=
        le_min (by rw [le_div_iff₀ hr']; linarith) (by rw [le_div_iff₀ (by positivity)]; linarith)
      rw [min_eq_left hm1, max_eq_right (by norm_num)]
    · have hm1 : min ((2 * t - r) / r) ((4 * r - t) / (2 * r)) = (4 * r - t) / (2 * r) :=
        min_eq_right (by rw [div_le_div_iff₀ (by positivity) hr']; nlinarith only [h3, hr'])
      have hm2 : min 1 ((4 * r - t) / (2 * r)) = (4 * r - t) / (2 * r) :=
        min_eq_right (by rw [div_le_one (by positivity)]; linarith)
      rw [hm1, hm2, max_eq_right (by rw [div_nonneg_iff]; left; exact ⟨by linarith, by positivity⟩)]
    · have hm1 : min ((2 * t - r) / r) ((4 * r - t) / (2 * r)) = (4 * r - t) / (2 * r) :=
        min_eq_right (by rw [div_le_div_iff₀ (by positivity) hr']; nlinarith only [h3, hr'])
      have hm2 : min 1 ((4 * r - t) / (2 * r)) = (4 * r - t) / (2 * r) :=
        min_eq_right (by rw [div_le_one (by positivity)]; linarith)
      rw [hm1, hm2, max_eq_left (by rw [div_nonpos_iff]; right; exact ⟨by linarith, by positivity⟩)]
  rw [heq t1, heq t2]
  have h1 : |(2 * t1 - r) / r - (2 * t2 - r) / r| ≤ (2 / r) * |t1 - t2| := by
    have : (2 * t1 - r) / r - (2 * t2 - r) / r = (2 / r) * (t1 - t2) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
  have h2 : |(4 * r - t1) / (2 * r) - (4 * r - t2) / (2 * r)| ≤ (2 / r) * |t1 - t2| := by
    have : (4 * r - t1) / (2 * r) - (4 * r - t2) / (2 * r) = -(1 / (2 * r)) * (t1 - t2) := by ring
    rw [this, abs_mul, abs_neg, abs_of_pos (by positivity)]
    have : 1 / (2 * (r : ℝ)) ≤ 2 / (r : ℝ) := by rw [div_le_div_iff₀ (by positivity) hr']; linarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hmin : ∀ a b c d C : ℝ, |a - c| ≤ C → |b - d| ≤ C → |min a b - min c d| ≤ C := by
    intro a b c d C hac hbd
    rw [abs_le] at hac hbd ⊢
    constructor
    · exact le_sub_iff_add_le.mpr (le_min (by linarith [min_le_left c d]) (by linarith [min_le_right c d]))
    · exact sub_le_iff_le_add.mpr (by
        rcases le_total c d with h | h
        · rw [min_eq_left h]; linarith [min_le_left a b]
        · rw [min_eq_right h]; linarith [min_le_right a b])
  have hmax : ∀ a b c d C : ℝ, |a - c| ≤ C → |b - d| ≤ C → |max a b - max c d| ≤ C := by
    intro a b c d C hac hbd
    rw [abs_le] at hac hbd ⊢
    constructor
    · exact le_sub_iff_add_le.mpr (by
        rcases le_total c d with h | h
        · rw [max_eq_right h]; linarith [le_max_right a b]
        · rw [max_eq_left h]; linarith [le_max_left a b])
    · exact sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left c d]) (by linarith [le_max_right c d]))
  exact hmax 0 _ 0 _ _ (by simp; positivity) (hmin 1 _ 1 _ _ (by simp; positivity) (hmin _ _ _ _ _ h1 h2))

lemma eta_edge_diff {r : ℕ} (hr : 1 ≤ r) (e : Edge) (hy : 0 ≤ e.2.2) :
    |eta r (etail e) - eta r (ehead e)| ≤ 2 / (r : ℝ) := by
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  calc |eta r (etail e) - eta r (ehead e)|
      ≤ (2 / (r : ℝ)) * |(rho (etail e) : ℝ) - (rho (ehead e) : ℝ)| := eta_lipschitz hr _ _
    _ ≤ (2 / (r : ℝ)) * 1 := mul_le_mul_of_nonneg_left (rho_step_le_one e hy) (by positivity)
    _ = 2 / (r : ℝ) := mul_one _

/-- Elementary Caccioppoli algebraic inequality for all real numbers. -/
private lemma cacc_alg (a b s t : ℝ) :
    s ^ 2 * (a - b) ^ 2 ≤ 2 * (a - b) * (s ^ 2 * a - t ^ 2 * b) + 4 * (a ^ 2 + b ^ 2) * (s - t) ^ 2 := by
  nlinarith [sq_nonneg (s * (a + b) - 2 * t * b), sq_nonneg ((a - b) * (s - t))]

private lemma cacc_alg_sym (a b s t : ℝ) :
    max s t ^ 2 * (a - b) ^ 2 ≤
    2 * (a - b) * (s ^ 2 * a - t ^ 2 * b) + 4 * (a ^ 2 + b ^ 2) * (s - t) ^ 2 := by
  rcases le_total t s with h | h
  · rw [max_eq_left h]; exact cacc_alg a b s t
  · rw [max_eq_right h]
    have := cacc_alg b a t s
    linarith

/-- Annulus edges touching `{p ∈ box R : r ≤ rho p ≤ 2r}`. -/
def annEdges (r R : ℕ) : Finset Edge :=
  (edges ((R : ℤ) + 1)).filter fun e =>
    (etail e ∈ box R ∧ r ≤ rho (etail e) ∧ rho (etail e) ≤ 2 * r) ∨
    (ehead e ∈ box R ∧ r ≤ rho (ehead e) ∧ rho (ehead e) ≤ 2 * r)

private lemma wide_card_le (r : ℕ) (hr : 4 ≤ r) :
    ((edges (4 * (r : ℤ) + 1))).card ≤ 200 * r ^ 2 := by
  rw [edges, card_union_of_disjoint (by rw [disjoint_left]; simp [hedges, vedges])]
  simp only [hedges, vedges, card_product, card_singleton, one_mul, Int.card_Icc]
  have ha : (4 * (r : ℤ) + 1 - 1 + 1 - -(4 * (r : ℤ) + 1)).toNat = 8 * r + 2 := by omega
  have hb : (4 * (r : ℤ) + 1 + 1 - 0).toNat = 4 * r + 2 := by omega
  have hc : (4 * (r : ℤ) + 1 + 1 - -(4 * (r : ℤ) + 1)).toNat = 8 * r + 3 := by omega
  have hd : (4 * (r : ℤ) + 1 - 1 + 1 - 0).toNat = 4 * r + 1 := by omega
  rw [ha, hb, hc, hd]
  nlinarith

/-- Caccioppoli `L¹` bound on each even dyadic annulus `r ≥ 4`. -/
theorem GR_annulus_l1 {r R : ℕ} (hr : 4 ≤ r) (heven : 2 ∣ r) :
    ∑ e ∈ annEdges r R, |rgrad (GR R) e| ≤ 8000 := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rcases heven with ⟨m, hm_eq⟩
  let S : ℤ := (R : ℤ) + 1
  let test : Pt → ℝ := fun p => (eta r p) ^ 2 * GR R p
  have hzero : ∑ e ∈ edges S, rgrad (GR R) e * rgrad test e = 0 := by
    rw [rby_parts_lap R (fun p hp => by simp [test, GR_off hp]) (GR R)]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [GR_lap hv]
    by_cases h : v = (0, 1)
    · subst h
      have h0 : eta r (0, 1) = 0 := eta_zero_small hr
      simp [test, h0]
    · simp [h]
  have hL2 : ∑ e ∈ annEdges r R, (rgrad (GR R) e) ^ 2 ≤ 1020000 / (r : ℝ) ^ 2 := by
    have hsum1 : ∑ e ∈ annEdges r R, (rgrad (GR R) e) ^ 2 ≤
        ∑ e ∈ edges S, max (eta r (etail e)) (eta r (ehead e)) ^ 2 * (rgrad (GR R) e) ^ 2 := by
      calc ∑ e ∈ annEdges r R, (rgrad (GR R) e) ^ 2
          = ∑ e ∈ annEdges r R, max (eta r (etail e)) (eta r (ehead e)) ^ 2 * (rgrad (GR R) e) ^ 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            simp only [annEdges, mem_filter] at he
            have h1 : max (eta r (etail e)) (eta r (ehead e)) = 1 := by
              have hb : ∀ p, eta r p ≤ 1 := fun p => by
                unfold eta; dsimp only; split_ifs with a b c d
                · norm_num
                · rw [div_le_one (by positivity)]; linarith
                · norm_num
                · rw [div_le_one (by positivity)]; linarith
                · norm_num
              rcases he.2 with ⟨_, hlo, hhi⟩ | ⟨_, hlo, hhi⟩
              · exact le_antisymm (max_le (hb _) (hb _)) (by rw [← eta_eq_one' (by omega) hlo hhi]; exact le_max_left _ _)
              · exact le_antisymm (max_le (hb _) (hb _)) (by rw [← eta_eq_one' (by omega) hlo hhi]; exact le_max_right _ _)
            rw [h1, one_pow, one_mul]
        _ ≤ ∑ e ∈ edges S, max (eta r (etail e)) (eta r (ehead e)) ^ 2 * (rgrad (GR R) e) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    have hsum2 : ∑ e ∈ edges S, max (eta r (etail e)) (eta r (ehead e)) ^ 2 * (rgrad (GR R) e) ^ 2 ≤
        4 * ∑ e ∈ edges S, ((GR R (etail e)) ^ 2 + (GR R (ehead e)) ^ 2) *
          (eta r (etail e) - eta r (ehead e)) ^ 2 := by
      have hterm := Finset.sum_le_sum (s := edges S) fun e _ => by
        simpa only [rgrad_eq_sub, test] using cacc_alg_sym (GR R (etail e)) (GR R (ehead e)) (eta r (etail e)) (eta r (ehead e))
      have hrew1 : ∑ e ∈ edges S, 2 * (GR R (etail e) - GR R (ehead e)) *
            (eta r (etail e) ^ 2 * GR R (etail e) - eta r (ehead e) ^ 2 * GR R (ehead e)) = 0 := by
        have : ∑ e ∈ edges S, 2 * (GR R (etail e) - GR R (ehead e)) *
              (eta r (etail e) ^ 2 * GR R (etail e) - eta r (ehead e) ^ 2 * GR R (ehead e)) =
            2 * ∑ e ∈ edges S, rgrad (GR R) e * rgrad test e := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by simp only [rgrad_eq_sub, test]; ring
        rw [this, hzero, mul_zero]
      have hrew2 : ∑ e ∈ edges S, 4 * (GR R (etail e) ^ 2 + GR R (ehead e) ^ 2) *
            (eta r (etail e) - eta r (ehead e)) ^ 2 =
          4 * ∑ e ∈ edges S, ((GR R (etail e)) ^ 2 + (GR R (ehead e)) ^ 2) *
            (eta r (etail e) - eta r (ehead e)) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
      rw [Finset.sum_add_distrib, hrew1, zero_add, hrew2] at hterm
      simpa only [rgrad_eq_sub] using hterm
    let W : Finset Edge := edges (4 * (r : ℤ) + 1)
    have hterm_le : ∀ e ∈ edges S,
        ((GR R (etail e)) ^ 2 + (GR R (ehead e)) ^ 2) * (eta r (etail e) - eta r (ehead e)) ^ 2 ≤
        if e ∈ W then (2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2 else 0 := by
      intro e he
      have hy : 0 ≤ e.2.2 := by
        rcases e with ⟨b, x, y⟩; dsimp only
        simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc] at he
        rcases he with ⟨_, _, hy'⟩ | ⟨_, _, hy'⟩ <;> omega
      by_cases hdiff : eta r (etail e) = eta r (ehead e)
      · rw [hdiff, sub_self, zero_pow (by norm_num), mul_zero]; split_ifs <;> positivity
      · have hrho_bound : (r : ℝ) / 2 ≤ rho (etail e) ∧ (rho (etail e) : ℝ) ≤ 4 * (r : ℝ) ∧
            (r : ℝ) / 2 ≤ rho (ehead e) ∧ (rho (ehead e) : ℝ) ≤ 4 * (r : ℝ) := by
          have hd := rho_step_le_one e hy
          have hmem_one : (m < rho (etail e) ∧ rho (etail e) < 4 * r) ∨
              (m < rho (ehead e) ∧ rho (ehead e) < 4 * r) := by
            by_contra hno; push Not at hno
            have ez : ∀ p : Pt, (rho p ≤ m ∨ 4 * r ≤ rho p) → eta r p = 0 := by
              intro p hp; unfold eta; dsimp only
              have hrm : (r : ℝ) / 2 = (m : ℝ) := by rw [hm_eq]; push_cast; ring
              rcases hp with h | h
              · have hR' : (rho p : ℝ) ≤ (r : ℝ) / 2 := by rw [hrm]; exact_mod_cast h
                rw [if_pos hR']
              · have hR' : 4 * (r : ℝ) ≤ (rho p : ℝ) := by exact_mod_cast h
                split_ifs with a b c d
                · rfl
                · exfalso; linarith [show (4 : ℝ) ≤ r by exact_mod_cast hr]
                · exfalso; linarith [show (4 : ℝ) ≤ r by exact_mod_cast hr]
                · have : (rho p : ℝ) = 4 * r := by linarith
                  rw [this]; ring
                · rfl
            have ha := ez (etail e) (by by_cases h' : rho (etail e) ≤ m; exact Or.inl h'; exact Or.inr (hno.1 (by omega)))
            have hb := ez (ehead e) (by by_cases h' : rho (ehead e) ≤ m; exact Or.inl h'; exact Or.inr (hno.2 (by omega)))
            exact hdiff (ha.trans hb.symm)
          have hdZ : -1 ≤ (rho (etail e) : ℤ) - (rho (ehead e) : ℤ) ∧ (rho (etail e) : ℤ) - (rho (ehead e) : ℤ) ≤ 1 := by
            rw [abs_le] at hd
            exact ⟨by exact_mod_cast hd.1, by exact_mod_cast hd.2⟩
          have hrm : (r : ℝ) / 2 = (m : ℝ) := by rw [hm_eq]; push_cast; ring
          rw [hrm]
          rcases hmem_one with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by exact_mod_cast (by omega : m ≤ rho (etail e)),
                   by exact_mod_cast (by omega : rho (etail e) ≤ 4 * r),
                   by exact_mod_cast (by omega : m ≤ rho (ehead e)),
                   by exact_mod_cast (by omega : rho (ehead e) ≤ 4 * r)⟩
          · exact ⟨by exact_mod_cast (by omega : m ≤ rho (etail e)),
                   by exact_mod_cast (by omega : rho (etail e) ≤ 4 * r),
                   by exact_mod_cast (by omega : m ≤ rho (ehead e)),
                   by exact_mod_cast (by omega : rho (ehead e) ≤ 4 * r)⟩
        have heW : e ∈ W := by
          rcases e with ⟨b, x, y⟩; dsimp only at hy
          have h1 : rho (etail (b, x, y)) ≤ 4 * r := by exact_mod_cast hrho_bound.2.1
          have h2 : rho (ehead (b, x, y)) ≤ 4 * r := by exact_mod_cast hrho_bound.2.2.2
          cases b
          · simp only [W, edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc,
              etail, ehead, rho, Bool.false_eq_true, true_and, false_and, false_or] at h1 h2 ⊢
            omega
          · simp only [W, edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc,
              etail, ehead, rho, Bool.true_eq_false, true_and, false_and, or_false] at h1 h2 ⊢
            omega
        rw [if_pos heW]
        have hGR_le : ∀ p : Pt, (r : ℝ) / 2 ≤ rho p → 0 ≤ GR R p ∧ GR R p ≤ 4 * Real.pi / r := by
          rintro ⟨x, y⟩ hp
          by_cases hy1 : 1 ≤ y
          · have ⟨hnn, hdec⟩ := GR_decay (R := R) (x := x) hy1
            refine ⟨hnn, hdec.trans ?_⟩
            have hmax_eq : max |(x : ℝ)| (y : ℝ) = (rho (x, y) : ℝ) := by
              unfold rho
              have hy0 : (0 : ℝ) ≤ y := by exact_mod_cast (by omega : 0 ≤ y)
              have hyt : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
              have hxt : (x.natAbs : ℝ) = |(x : ℝ)| := by
                rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
              rw [Nat.cast_max, hxt, hyt]
            rw [hmax_eq]
            calc 2 * Real.pi / (rho (x, y) : ℝ)
                ≤ 2 * Real.pi / ((r : ℝ) / 2) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hp
              _ = 4 * Real.pi / r := by ring
          · have hnb : (x, y) ∉ box R := by simp [box]; omega
            rw [GR_off hnb]; exact ⟨le_rfl, by positivity⟩
        have ha := hGR_le (etail e) hrho_bound.1
        have hb := hGR_le (ehead e) hrho_bound.2.2.1
        have hd := eta_edge_diff (r := r) (by omega) e hy
        have hsq_a : (GR R (etail e)) ^ 2 ≤ (4 * Real.pi / r) ^ 2 := by nlinarith only [ha]
        have hsq_b : (GR R (ehead e)) ^ 2 ≤ (4 * Real.pi / r) ^ 2 := by nlinarith only [hb]
        have hsq_d : (eta r (etail e) - eta r (ehead e)) ^ 2 ≤ (2 / (r : ℝ)) ^ 2 := by
          have hpos : (0 : ℝ) ≤ 2 / (r : ℝ) := by positivity
          exact sq_le_sq.mpr (by rw [abs_of_nonneg hpos]; exact hd)
        nlinarith only [hsq_a, hsq_b, hsq_d, sq_nonneg (GR R (etail e)), sq_nonneg (GR R (ehead e)),
          sq_nonneg (eta r (etail e) - eta r (ehead e))]
    have hsum3 : ∑ e ∈ edges S, ((GR R (etail e)) ^ 2 + (GR R (ehead e)) ^ 2) *
          (eta r (etail e) - eta r (ehead e)) ^ 2 ≤
        (W.card : ℝ) * ((2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2) := by
      calc _ ≤ ∑ e ∈ edges S, if e ∈ W then (2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2 else 0 :=
            Finset.sum_le_sum hterm_le
        _ = ∑ e ∈ (edges S).filter (· ∈ W), ((2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2) := by
            rw [← Finset.sum_filter]
        _ ≤ ∑ _e ∈ W, ((2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun e he => (mem_filter.mp he).2) (fun _ _ _ => by positivity)
        _ = (W.card : ℝ) * ((2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hWc : (W.card : ℝ) ≤ 200 * (r : ℝ) ^ 2 := by exact_mod_cast wide_card_le r hr
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    calc ∑ e ∈ annEdges r R, (rgrad (GR R) e) ^ 2
        ≤ 4 * ((W.card : ℝ) * ((2 * (4 * Real.pi / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2)) :=
          hsum1.trans (hsum2.trans (mul_le_mul_of_nonneg_left hsum3 (by norm_num)))
      _ ≤ 4 * ((200 * (r : ℝ) ^ 2) * ((2 * (4 * 3.15 / (r : ℝ)) ^ 2) * (2 / (r : ℝ)) ^ 2)) := by
          gcongr
      _ ≤ 1020000 / (r : ℝ) ^ 2 := by
          field_simp [hr0.ne']; norm_num
  have hcard : (annEdges r R).card ≤ 50 * r ^ 2 := by
    have hsub : annEdges r R ⊆ edges (2 * (r : ℤ) + 1) := by
      intro e he
      simp only [annEdges, mem_filter] at he
      rcases e with ⟨b, x, y⟩
      have hy : 0 ≤ y := by
        simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc] at he
        rcases he.1 with ⟨_, _, hy'⟩ | ⟨_, _, hy'⟩ <;> omega
      rcases he.2 with ⟨_, _, hhi⟩ | ⟨_, _, hhi⟩
      · cases b
        · simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc,
            etail, rho, Bool.false_eq_true, true_and, false_and, false_or] at hhi ⊢
          omega
        · simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc,
            etail, rho, Bool.true_eq_false, true_and, false_and, or_false] at hhi ⊢
          omega
      · cases b
        · simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc,
            ehead, rho, Bool.false_eq_true, true_and, false_and, false_or] at hhi ⊢
          omega
        · simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc,
            ehead, rho, Bool.true_eq_false, true_and, false_and, or_false] at hhi ⊢
          omega
    calc (annEdges r R).card ≤ (edges (2 * (r : ℤ) + 1)).card := Finset.card_le_card hsub
      _ ≤ 50 * r ^ 2 := by
          rw [edges, card_union_of_disjoint (by rw [disjoint_left]; simp [hedges, vedges])]
          simp only [hedges, vedges, card_product, card_singleton, one_mul, Int.card_Icc]
          have ha : (2 * (r : ℤ) + 1 - 1 + 1 - -(2 * (r : ℤ) + 1)).toNat = 4 * r + 2 := by omega
          have hb : (2 * (r : ℤ) + 1 + 1 - 0).toNat = 2 * r + 2 := by omega
          have hc : (2 * (r : ℤ) + 1 + 1 - -(2 * (r : ℤ) + 1)).toNat = 4 * r + 3 := by omega
          have hd : (2 * (r : ℤ) + 1 - 1 + 1 - 0).toNat = 2 * r + 1 := by omega
          rw [ha, hb, hc, hd]; nlinarith
  have hcs : (∑ e ∈ annEdges r R, |rgrad (GR R) e|) ^ 2 ≤
      ((annEdges r R).card : ℝ) * ∑ e ∈ annEdges r R, (rgrad (GR R) e) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (annEdges r R) (fun _ => (1 : ℝ)) (fun e => |rgrad (GR R) e|)
    simpa [sq_abs] using this
  have hsq : (∑ e ∈ annEdges r R, |rgrad (GR R) e|) ^ 2 ≤ (8000 : ℝ) ^ 2 := by
    calc (∑ e ∈ annEdges r R, |rgrad (GR R) e|) ^ 2
        ≤ (50 * (r : ℝ) ^ 2) * (1020000 / (r : ℝ) ^ 2) :=
          hcs.trans (mul_le_mul (by exact_mod_cast hcard) hL2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      _ = 51000000 := by field_simp [hr0.ne']; norm_num
      _ ≤ (8000 : ℝ) ^ 2 := by norm_num
  nlinarith [Finset.sum_nonneg (s := annEdges r R) (fun e _ => abs_nonneg (rgrad (GR R) e))]

/-- Full `L¹` gradient bound: `∑ e ∈ edges (R+1), |rgrad (GR R) e| ≤ 25000 * log (R + 2)`. -/
theorem GR_l1_grad {R : ℕ} (hR : 1 ≤ R) :
    ∑ e ∈ edges ((R : ℤ) + 1), |rgrad (GR R) e| ≤ 25000 * Real.log ((R : ℝ) + 2) := by
  let core : Finset Edge := (edges ((R : ℤ) + 1)).filter fun e => rho (etail e) ≤ 4 ∧ rho (ehead e) ≤ 4
  let K : ℕ := Nat.log 2 R
  have hcov : ∀ e ∈ edges ((R : ℤ) + 1), rgrad (GR R) e ≠ 0 →
      e ∈ core ∨ ∃ j ∈ Icc 2 K, e ∈ annEdges (2 ^ j) R := by
    intro e he hne
    have hy : 0 ≤ e.2.2 := by
      rcases e with ⟨b, x, y⟩; dsimp only
      simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc] at he
      rcases he with ⟨_, _, hy'⟩ | ⟨_, _, hy'⟩ <;> omega
    have hstep := rho_step_le_one e hy
    have hmem : etail e ∈ box R ∨ ehead e ∈ box R := by
      by_contra hno; push Not at hno
      apply hne; rw [rgrad_eq_sub, GR_off hno.1, GR_off hno.2, sub_self]
    by_cases h4 : rho (etail e) ≤ 4 ∧ rho (ehead e) ≤ 4
    · exact Or.inl (mem_filter.mpr ⟨he, h4⟩)
    · right
      have hge4 : ∃ p, p ∈ box R ∧ 4 ≤ rho p ∧ (p = etail e ∨ p = ehead e) := by
        rw [abs_le] at hstep
        rcases hmem with hm | hm
        · refine ⟨etail e, hm, ?_, Or.inl rfl⟩
          by_contra hlt; push Not at hlt
          have h1 : (rho (etail e) : ℝ) ≤ 3 := by exact_mod_cast (by omega : rho (etail e) ≤ 3)
          have h2 : (rho (ehead e) : ℝ) ≤ 4 := by linarith
          exact h4 ⟨by omega, by exact_mod_cast h2⟩
        · refine ⟨ehead e, hm, ?_, Or.inr rfl⟩
          by_contra hlt; push Not at hlt
          have h1 : (rho (ehead e) : ℝ) ≤ 3 := by exact_mod_cast (by omega : rho (ehead e) ≤ 3)
          have h2 : (rho (etail e) : ℝ) ≤ 4 := by linarith
          exact h4 ⟨by exact_mod_cast h2, by omega⟩
      obtain ⟨p, hp, h4p, hp_eq⟩ := hge4
      have hpR : rho p ≤ R := by
        rcases p with ⟨x, y⟩; simp only [box, mem_product, mem_Icc] at hp; simp only [rho]; omega
      let j := Nat.log 2 (rho p)
      have hj2 : 2 ≤ j := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by norm_num; exact h4p)
      have hjK : j ≤ K := Nat.log_mono_right hpR
      have hlo : 2 ^ j ≤ rho p := Nat.pow_log_le_self 2 (by omega)
      have hhi : rho p ≤ 2 * 2 ^ j := by
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (rho p)
        rw [pow_succ'] at this; dsimp only [j]; omega
      refine ⟨j, mem_Icc.mpr ⟨hj2, hjK⟩, mem_filter.mpr ⟨he, ?_⟩⟩
      rcases hp_eq with rfl | rfl
      · exact Or.inl ⟨hp, hlo, hhi⟩
      · exact Or.inr ⟨hp, hlo, hhi⟩
  have hsum_cov : ∑ e ∈ edges ((R : ℤ) + 1), |rgrad (GR R) e| ≤
      (∑ e ∈ core, |rgrad (GR R) e|) + ∑ j ∈ Icc 2 K, ∑ e ∈ annEdges (2 ^ j) R, |rgrad (GR R) e| := by
    let U : Finset Edge := core ∪ (Icc 2 K).biUnion (fun j => annEdges (2 ^ j) R)
    have hsub : ∑ e ∈ edges ((R : ℤ) + 1), |rgrad (GR R) e| ≤ ∑ e ∈ U, |rgrad (GR R) e| := by
      calc ∑ e ∈ edges ((R : ℤ) + 1), |rgrad (GR R) e|
          = ∑ e ∈ (edges ((R : ℤ) + 1)).filter (fun e => rgrad (GR R) e ≠ 0), |rgrad (GR R) e| := by
            symm; apply Finset.sum_subset (filter_subset _ _)
            intro e he hne; simp only [mem_filter, not_and, not_not] at hne; simp [hne he]
        _ ≤ ∑ e ∈ U, |rgrad (GR R) e| := by
            apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
            intro e he; simp only [mem_filter] at he
            rcases hcov e he.1 he.2 with hc | ⟨j, hj, ha⟩
            · exact mem_union_left _ hc
            · exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, ha⟩)
    have hU : ∑ e ∈ U, |rgrad (GR R) e| ≤
        (∑ e ∈ core, |rgrad (GR R) e|) + ∑ j ∈ Icc 2 K, ∑ e ∈ annEdges (2 ^ j) R, |rgrad (GR R) e| := by
      have hu1 : ∑ e ∈ core ∪ (Icc 2 K).biUnion (fun j => annEdges (2 ^ j) R), |rgrad (GR R) e| ≤
          (∑ e ∈ core, |rgrad (GR R) e|) +
          ∑ e ∈ (Icc 2 K).biUnion (fun j => annEdges (2 ^ j) R), |rgrad (GR R) e| := by
        have h := Finset.sum_union_inter (s₁ := core) (s₂ := (Icc 2 K).biUnion (fun j => annEdges (2 ^ j) R))
          (f := fun e => |rgrad (GR R) e|)
        have hnn : 0 ≤ ∑ e ∈ core ∩ (Icc 2 K).biUnion (fun j => annEdges (2 ^ j) R), |rgrad (GR R) e| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have hu2 : ∑ e ∈ (Icc 2 K).biUnion (fun j => annEdges (2 ^ j) R), |rgrad (GR R) e| ≤
          ∑ j ∈ Icc 2 K, ∑ e ∈ annEdges (2 ^ j) R, |rgrad (GR R) e| := by
        have hbi : ∀ s : Finset ℕ, ∑ e ∈ s.biUnion (fun j => annEdges (2 ^ j) R), |rgrad (GR R) e| ≤
            ∑ j ∈ s, ∑ e ∈ annEdges (2 ^ j) R, |rgrad (GR R) e| := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hu := Finset.sum_union_inter (s₁ := annEdges (2 ^ a) R)
              (s₂ := s.biUnion (fun j => annEdges (2 ^ j) R)) (f := fun e => |rgrad (GR R) e|)
            have hnn : 0 ≤ ∑ e ∈ annEdges (2 ^ a) R ∩ s.biUnion (fun j => annEdges (2 ^ j) R), |rgrad (GR R) e| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            linarith
        exact hbi (Icc 2 K)
      linarith
    exact hsub.trans hU
  have hcore : ∑ e ∈ core, |rgrad (GR R) e| ≤ 1000 := by
    have hcard : core.card ≤ 120 := by
      have hsub : core ⊆ edges 5 := by
        intro e he; simp only [core, mem_filter] at he
        rcases e with ⟨b, x, y⟩
        have h1 := he.2.1; have h2 := he.2.2
        have hy : 0 ≤ y := by
          simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc] at he
          rcases he.1 with ⟨_, _, hy'⟩ | ⟨_, _, hy'⟩ <;> omega
        cases b
        · simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc,
            etail, ehead, rho, Bool.false_eq_true, true_and, false_and, false_or] at h1 h2 ⊢
          omega
        · simp only [edges, hedges, vedges, mem_union, mem_product, mem_singleton, mem_Icc,
            etail, ehead, rho, Bool.true_eq_false, true_and, false_and, or_false] at h1 h2 ⊢
          omega
      calc core.card ≤ (edges 5).card := Finset.card_le_card hsub
        _ ≤ 120 := by
            rw [edges, card_union_of_disjoint (by rw [disjoint_left]; simp [hedges, vedges])]
            simp only [hedges, vedges, card_product, card_singleton, one_mul, Int.card_Icc]
            decide
    have hpt : ∀ e ∈ core, |rgrad (GR R) e| ≤ 4 := by
      intro e _
      have hb : ∀ p : Pt, 0 ≤ GR R p ∧ GR R p ≤ 4 := fun p => by
        by_cases hy : 1 ≤ p.2
        · refine ⟨GR_nonneg R p, (GR_le_y hy).trans ?_⟩
          have : (1 : ℝ) ≤ p.2 := by exact_mod_cast hy
          exact div_le_self (by norm_num) this
        · rw [GR_off (by simp [box]; omega)]; exact ⟨le_rfl, by norm_num⟩
      have a := hb (etail e); have b := hb (ehead e)
      rw [rgrad_eq_sub, abs_le]; constructor <;> linarith
    calc ∑ e ∈ core, |rgrad (GR R) e|
        ≤ ∑ _e ∈ core, (4 : ℝ) := Finset.sum_le_sum hpt
      _ = (core.card : ℝ) * 4 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 120 * 4 := by gcongr; exact_mod_cast hcard
      _ ≤ 1000 := by norm_num
  have hann : ∑ j ∈ Icc 2 K, ∑ e ∈ annEdges (2 ^ j) R, |rgrad (GR R) e| ≤
      ((Icc 2 K).card : ℝ) * 8000 := by
    calc _ ≤ ∑ _j ∈ Icc 2 K, (8000 : ℝ) := Finset.sum_le_sum fun j hj =>
            GR_annulus_l1 (by
              simp only [mem_Icc] at hj
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1)
              (dvd_pow_self 2 (by simp only [mem_Icc] at hj; omega))
      _ = ((Icc 2 K).card : ℝ) * 8000 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hK_le : ((Icc 2 K).card : ℝ) ≤ Real.log ((R : ℝ) + 2) / Real.log 2 := by
    have hc : (Icc 2 K).card ≤ K := by rw [Nat.card_Icc]; omega
    have hpow : (2 : ℝ) ^ K ≤ (R : ℝ) + 2 := by
      have : 2 ^ K ≤ R := Nat.pow_log_le_self 2 (by omega)
      have : (2 ^ K : ℝ) ≤ (R : ℝ) := by exact_mod_cast this
      linarith
    have hlog : (K : ℝ) * Real.log 2 ≤ Real.log ((R : ℝ) + 2) := by
      calc (K : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ K) := (Real.log_pow 2 K).symm
        _ ≤ Real.log ((R : ℝ) + 2) := Real.log_le_log (by positivity) hpow
    calc ((Icc 2 K).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hc
      _ ≤ Real.log ((R : ℝ) + 2) / Real.log 2 := by
          rw [le_div_iff₀ (Real.log_pos (by norm_num))]; exact hlog
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog3 : (1 : ℝ) < Real.log ((R : ℝ) + 2) := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have h3 : (3 : ℝ) ≤ (R : ℝ) + 2 := by linarith only [hR1]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      _ ≤ Real.log ((R : ℝ) + 2) := Real.log_le_log (by norm_num) h3
  have hdiv_le : Real.log ((R : ℝ) + 2) / Real.log 2 ≤ 2 * Real.log ((R : ℝ) + 2) := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith
  nlinarith [hsum_cov, hcore, hann, hK_le, hdiv_le, hlog3]

end RotorLog
end
