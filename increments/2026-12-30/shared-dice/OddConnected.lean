import TriMatch
import Mathlib.Analysis.MeanInequalities

/-!
Universal even-component peeling and tight-Hall (`|N_S(I)| = |I|`) peeling for arbitrary
odd player counts `n = |S| + 2k ≥ 5`.

Main theorems:
- `even_comp_bound` / `even_comp_peel`: any live-disconnected even component `A` of size `2r`
  inside `S = A ∪ B` is simultaneously dominated on both Heads and Tails by `r` detached pairs
  at a single common bias `u : I` (`floorPay p t (A ∪ B) k a ≤ floorPay p t B (k + r) u'`).
- `hall_eq_bound` / `hall_eq_peel`: any nonempty independent set `I ⊆ S` with neighborhood
  `C = N_S(I)` peels `I ∪ C` into `|I|` detached pairs at a single common bias `u : I`
  (`floorPay p t S k a ≤ floorPay p t (S \ (I ∪ C)) (k + |I|) u'`).
- `five_connected`: every 5-player witness beating `max groupPairsValues ((n-3)/2)` (for all
  odd `n = 5 + 2k ≥ 5`) is live-connected.
- `five_strict_hall`: every 5-player witness beating `w_m` satisfies strict Hall (`|I| + 1 ≤ |N_S(I)|`
  for every nonempty independent `I ⊆ S`).
- `seven_no_even_comp_ge_four`: every 7-player witness beating `w_m` (for all odd `n = 7 + 2k ≥ 7`)
  has no live-disconnected component of size 4 or 6 (eliminating all `3+4` and `1+6` splits at
  any edge count, including `C₃ + C₄`, `C₃ + diamond`, `C₃ + K₄`).
- `seven_strict_hall_ge_two`: every 7-player witness beating `w_m` satisfies `|I| + 1 ≤ |N_S(I)|`
  for every independent set `I ⊆ S` with `2 ≤ |I|` (eliminating all twin degree-2 pairs / `C₄`
  pockets / `|I| = |N| = 2, 3` cuts at any edge count).
- `terminal_no_size_two_comp` & `seven_terminal_connected`: no `terminal` team has a live-disconnected
  size-2 component, so every 7-player `terminal` witness beating `w_m` is live-connected.
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice.OddConnected

open BinaryReduction BinaryReduction.Rigidity SignedPair Information HallSparse TriMatch

noncomputable section

/-- Combine `k` detached pairs at bias `a` and `r` detached pairs at bias `c` into
`k + r` detached pairs at a single common bias `u`. -/
theorem equalize_many (a c : I) (k r : ℕ) :
    ∃ u : I, ∀ b : Bool, (prob a b) ^ k * (prob c b) ^ r ≤ (prob u b) ^ (k + r) := by
  induction r generalizing a k with
  | zero =>
    exact ⟨a, fun b => by simp⟩
  | succ r ih =>
    obtain ⟨v, hv⟩ := equalize a c k
    obtain ⟨u, hu⟩ := ih v (k + 1)
    refine ⟨u, fun b => ?_⟩
    have hstep : (prob a b) ^ k * (prob c b) ^ (r + 1) =
        ((prob a b) ^ k * prob c b) * (prob c b) ^ r := by rw [pow_succ']; ring
    have h1 : ((prob a b) ^ k * prob c b) * (prob c b) ^ r ≤
        (prob v b) ^ (k + 1) * (prob c b) ^ r :=
      mul_le_mul_of_nonneg_right (hv b) (pow_nonneg (prob_nonneg c b) r)
    have h2 : (prob v b) ^ (k + 1) * (prob c b) ^ r ≤ (prob u b) ^ (k + 1 + r) := hu b
    rw [hstep, show k + (r + 1) = k + 1 + r by omega]
    exact h1.trans h2

/-- Finite AM-GM in product form: for nonnegative `f : α → ℝ` on a nonempty `Finset s`,
`∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / s.card) ^ s.card`. -/
lemma prod_le_avg_pow {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ s.card := by
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  let w : α → ℝ := fun _ => (1 : ℝ) / (s.card : ℝ)
  have hw_nn : ∀ i ∈ s, 0 ≤ w i := fun _ _ => by dsimp only [w]; positivity
  have hw_sum : ∑ i ∈ s, w i = 1 := by
    simp only [w, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have ham := Real.geom_mean_le_arith_mean_weighted s w f hw_nn hw_sum hf
  have hlhs : ∏ i ∈ s, f i ^ w i = (∏ i ∈ s, f i) ^ ((1 : ℝ) / (s.card : ℝ)) := by
    rw [Real.finsetProd_rpow s f hf]
  have hrhs : ∑ i ∈ s, w i * f i = (∑ i ∈ s, f i) / (s.card : ℝ) := by
    simp only [w, one_div]
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rw [hlhs, hrhs] at ham
  have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) ham s.card
  have hrpow : ((∏ i ∈ s, f i) ^ ((1 : ℝ) / (s.card : ℝ))) ^ s.card = ∏ i ∈ s, f i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn]
    have : ((1 : ℝ) / (s.card : ℝ)) * (s.card : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  rwa [hrpow] at hpow

/-- Average marginal head probability over a nonempty set of players lies in `I`. -/
def avgBias {n : ℕ} (p : Die n → I) (t : Table n) (A : Finset (Fin n)) (hA : A.Nonempty) : I :=
  ⟨(∑ i ∈ A, avg p (fun z => face true (t i fun d => z d.val))) / (A.card : ℝ), by
    have hc_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (avg_face_range p t true i).1) hc_pos.le, ?_⟩
    rw [div_le_one hc_pos]
    calc ∑ i ∈ A, avg p (fun z => face true (t i fun d => z d.val))
        ≤ ∑ _i ∈ A, (1 : ℝ) := Finset.sum_le_sum fun i _ => (avg_face_range p t true i).2
      _ = (A.card : ℝ) := by simp⟩

/-- Both Heads and Tails products of marginals over `A` are bounded by `prob (avgBias) b ^ A.card`. -/
lemma prod_avg_face_le {n : ℕ} (p : Die n → I) (t : Table n) (A : Finset (Fin n))
    (hA : A.Nonempty) (b : Bool) :
    ∏ i ∈ A, avg p (fun z => face b (t i fun d => z d.val)) ≤
      (prob (avgBias p t A hA) b) ^ A.card := by
  have hc_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have h1 := prod_le_avg_pow A hA (fun i => avg p (fun z => face b (t i fun d => z d.val)))
    (fun i _ => (avg_face_range p t b i).1)
  refine h1.trans_eq (congrArg (· ^ A.card) ?_)
  cases b
  · simp only [prob, Bool.false_eq_true, ↓reduceIte, avgBias]
    simp_rw [avg_face_compl p t]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div, div_self hc_pos.ne']
  · simp only [prob, ↓reduceIte, avgBias]

/-- Two-sided Finner bound for any even-sized team `A` (`|A| = 2r`):
`col p t A b ≤ (prob u b) ^ r` simultaneously for both `b = true` and `b = false`. -/
theorem even_col_le {n : ℕ} (p : Die n → I) (t : Table n) {A : Finset (Fin n)}
    {r : ℕ} (hr : 0 < r) (hA : A.card = 2 * r) :
    ∃ u : I, ∀ b : Bool, col p t A b ≤ (prob u b) ^ r := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨avgBias p t A hAne, fun b => ?_⟩
  have hsq : (col p t A b) ^ 2 ≤ ((prob (avgBias p t A hAne) b) ^ r) ^ 2 := by
    calc (col p t A b) ^ 2
        ≤ ∏ i ∈ A, avg p (fun z => face b (t i fun d => z d.val)) := col_sq_le_prod p t A b
      _ ≤ (prob (avgBias p t A hAne) b) ^ A.card := prod_avg_face_le p t A hAne b
      _ = ((prob (avgBias p t A hAne) b) ^ r) ^ 2 := by rw [hA, mul_comm, pow_mul]
  have hnn : 0 ≤ (prob (avgBias p t A hAne) b) ^ r := pow_nonneg (prob_nonneg _ b) r
  have hc_nn : 0 ≤ col p t A b := col_nn p t A b
  nlinarith [sq_nonneg (col p t A b - (prob (avgBias p t A hAne) b) ^ r)]

/-- Even-component bound: if `A` (`|A| = 2r`, `r > 0`) has no live edge to `B`,
then `col p t (A ∪ B) b ≤ (prob u b) ^ r * col p t B b` for both `b`. -/
theorem even_comp_bound {n : ℕ} (p : Die n → I) (t : Table n) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j)
    {r : ℕ} (hr : 0 < r) (hA : A.card = 2 * r) :
    ∃ u : I, ∀ b : Bool, col p t (A ∪ B) b ≤ (prob u b) ^ r * col p t B b := by
  obtain ⟨u, hu⟩ := even_col_le p t hr hA
  refine ⟨u, fun b => ?_⟩
  rw [col_union_sep p t hdisj hsep b]
  exact mul_le_mul_of_nonneg_right (hu b) (col_nn p t B b)

/-- Even-component peeling: peeling a live-disconnected even component `A` (`|A| = 2r`)
from `S = A ∪ B` never lowers `floorPay`, moving from `(A ∪ B, k)` to `(B, k + r)`. -/
theorem even_comp_peel {n k r : ℕ} (p : Die n → I) (t : Table n) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j)
    (hr : 0 < r) (hA : A.card = 2 * r) (a : I) :
    ∃ u : I, floorPay p t (A ∪ B) k a ≤ floorPay p t B (k + r) u := by
  obtain ⟨c, hc⟩ := even_comp_bound p t hdisj hsep hr hA
  obtain ⟨u, hu⟩ := equalize_many a c k r
  refine ⟨u, min_le_min ?_ ?_⟩
  · calc (a : ℝ) ^ k * col p t (A ∪ B) true
        ≤ (a : ℝ) ^ k * ((c : ℝ) ^ r * col p t B true) :=
          mul_le_mul_of_nonneg_left (hc true) (pow_nonneg a.property.1 k)
      _ = ((prob a true) ^ k * (prob c true) ^ r) * col p t B true := by simp [prob, mul_assoc]
      _ ≤ (prob u true) ^ (k + r) * col p t B true :=
          mul_le_mul_of_nonneg_right (hu true) (col_nn p t B true)
      _ = (u : ℝ) ^ (k + r) * col p t B true := by simp [prob]
  · calc (1 - (a : ℝ)) ^ k * col p t (A ∪ B) false
        ≤ (1 - (a : ℝ)) ^ k * ((1 - (c : ℝ)) ^ r * col p t B false) :=
          mul_le_mul_of_nonneg_left (hc false) (pow_nonneg (sub_nonneg.mpr a.property.2) k)
      _ = ((prob a false) ^ k * (prob c false) ^ r) * col p t B false := by simp [prob, mul_assoc]
      _ ≤ (prob u false) ^ (k + r) * col p t B false :=
          mul_le_mul_of_nonneg_right (hu false) (col_nn p t B false)
      _ = (1 - (u : ℝ)) ^ (k + r) * col p t B false := by simp [prob]

/-- Tight-Hall bound: for any nonempty independent set `Iset ⊆ S` whose internal neighbors
all lie in `C ⊆ S`, `col p t S b ≤ (prob u b) ^ Iset.card * col p t (S \ (Iset ∪ C)) b`. -/
theorem hall_eq_bound {n : ℕ} (p : Die n → I) (t : Table n) {S Iset C : Finset (Fin n)}
    (hI : Iset ⊆ S) (hI_ne : Iset.Nonempty)
    (hII : ∀ i ∈ Iset, ∀ j ∈ Iset, ¬ Adj p i j)
    (hN : ∀ i ∈ Iset, ∀ j ∈ S, Adj p i j → j ∈ C) :
    ∃ u : I, ∀ b : Bool, col p t S b ≤ (prob u b) ^ Iset.card * col p t (S \ (Iset ∪ C)) b := by
  let B := S \ (Iset ∪ C)
  have hdisj : Disjoint Iset B := Finset.disjoint_left.mpr fun x hx hB =>
    (Finset.mem_sdiff.mp hB).2 (Finset.mem_union_left _ hx)
  have hsub : Iset ∪ B ⊆ S := Finset.union_subset hI Finset.sdiff_subset
  have hIB : ∀ i ∈ Iset, ∀ j ∈ B, ¬ Adj p i j := fun i hi j hj hij =>
    (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_right _ (hN i hi j (Finset.mem_sdiff.mp hj).1 hij))
  refine ⟨avgBias p t Iset hI_ne, fun b => ?_⟩
  have hcol_IB : col p t (Iset ∪ B) b =
      (∏ i ∈ Iset, avg p (fun z => face b (t i fun d => z d.val))) * col p t B b := by
    unfold col
    have hun : unanimous t (Iset ∪ B) b =
        fun z => (∏ i ∈ Iset, face b (t i fun d => z d.val)) * unanimous t B b z := by
      funext z; unfold unanimous; exact Finset.prod_union hdisj
    rw [hun]
    exact indep_avg p hdisj hII hIB _
      (fun i _ z u hz => congrArg (face b) (congrArg (t i)
        (funext fun d => hz d.val ⟨i, Finset.mem_singleton_self _, d.property⟩)))
      (fun z u hz => Finset.prod_congr rfl fun r hr => congrArg (face b) (congrArg (t r)
        (funext fun d => hz d.val ⟨r, hr, d.property⟩)))
  calc col p t S b
      ≤ col p t (Iset ∪ B) b := col_mono p t hsub b
    _ = (∏ i ∈ Iset, avg p (fun z => face b (t i fun d => z d.val))) * col p t B b := hcol_IB
    _ ≤ (prob (avgBias p t Iset hI_ne) b) ^ Iset.card * col p t B b :=
        mul_le_mul_of_nonneg_right (prod_avg_face_le p t Iset hI_ne b) (col_nn p t B b)

/-- Tight-Hall peeling: peeling an independent set `Iset ⊆ S` together with a cover `C ⊆ S`
of its internal neighborhood never lowers `floorPay`, moving from `(S, k)` to
`(S \ (Iset ∪ C), k + |Iset|)`. When `|C| = |Iset|`, `|S \ (Iset ∪ C)| + 2*(k + |Iset|) = n`. -/
theorem hall_eq_peel {n k : ℕ} (p : Die n → I) (t : Table n) {S Iset C : Finset (Fin n)}
    (hI : Iset ⊆ S) (hI_ne : Iset.Nonempty)
    (hII : ∀ i ∈ Iset, ∀ j ∈ Iset, ¬ Adj p i j)
    (hN : ∀ i ∈ Iset, ∀ j ∈ S, Adj p i j → j ∈ C) (a : I) :
    ∃ u : I, floorPay p t S k a ≤ floorPay p t (S \ (Iset ∪ C)) (k + Iset.card) u := by
  obtain ⟨c, hc⟩ := hall_eq_bound p t hI hI_ne hII hN
  obtain ⟨u, hu⟩ := equalize_many a c k Iset.card
  refine ⟨u, min_le_min ?_ ?_⟩
  · calc (a : ℝ) ^ k * col p t S true
        ≤ (a : ℝ) ^ k * ((c : ℝ) ^ Iset.card * col p t (S \ (Iset ∪ C)) true) :=
          mul_le_mul_of_nonneg_left (hc true) (pow_nonneg a.property.1 k)
      _ = ((prob a true) ^ k * (prob c true) ^ Iset.card) * col p t (S \ (Iset ∪ C)) true := by
          simp [prob, mul_assoc]
      _ ≤ (prob u true) ^ (k + Iset.card) * col p t (S \ (Iset ∪ C)) true :=
          mul_le_mul_of_nonneg_right (hu true) (col_nn p t _ true)
      _ = (u : ℝ) ^ (k + Iset.card) * col p t (S \ (Iset ∪ C)) true := by simp [prob]
  · calc (1 - (a : ℝ)) ^ k * col p t S false
        ≤ (1 - (a : ℝ)) ^ k * ((1 - (c : ℝ)) ^ Iset.card * col p t (S \ (Iset ∪ C)) false) :=
          mul_le_mul_of_nonneg_left (hc false) (pow_nonneg (sub_nonneg.mpr a.property.2) k)
      _ = ((prob a false) ^ k * (prob c false) ^ Iset.card) * col p t (S \ (Iset ∪ C)) false := by
          simp [prob, mul_assoc]
      _ ≤ (prob u false) ^ (k + Iset.card) * col p t (S \ (Iset ∪ C)) false :=
          mul_le_mul_of_nonneg_right (hu false) (col_nn p t _ false)
      _ = (1 - (u : ℝ)) ^ (k + Iset.card) * col p t (S \ (Iset ∪ C)) false := by simp [prob]

/-- Helper: if `S` beats `w_m`, any live-disconnected even component `A` (`|A| = 2r`, `r > 0`)
leaves a strictly smaller witness `B` (`|B| ≥ 5`) beating `w_m` with `k + r` detached pairs. -/
theorem even_comp_reduces {n k r : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j)
    (hr : 0 < r) (hA : A.card = 2 * r) (hs : n = (A ∪ B).card + 2 * k)
    (a : I) {w : ℝ} (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t (A ∪ B) k a) :
    5 ≤ B.card ∧ ∃ u : I, w < floorPay p t B (k + r) u := by
  obtain ⟨u, hu⟩ := even_comp_peel p t hdisj hsep hr hA a
  have hcard_u : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hB_gt : w < floorPay p t B (k + r) u := hgt.trans_le hu
  have hB5 := witness_card_ge_five ho hn p t (S := B) (k := k + r) (by omega) u hw hB_gt
  exact ⟨hB5, u, hB_gt⟩

/-- **Connectedness of 5-player witnesses** (all odd `n = 5 + 2k ≥ 5`):
no 5-player witness beating `max groupPairsValues ((n - 3) / 2)` admits a nontrivial
live-disconnected partition `S = A ∪ B`. -/
theorem five_connected {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S A B : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 5)
    (hAB : S = A ∪ B) (hdisj : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    floorPay p t S k a ≤ w := by
  by_contra! hgt
  rw [hAB] at hs hS hgt
  have hsum : A.card + B.card = 5 := by rw [← Finset.card_union_of_disjoint hdisj, hS]
  have hAp : 0 < A.card := hAne.card_pos
  have hBp : 0 < B.card := hBne.card_pos
  rcases Nat.even_or_odd A.card with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h5 := (even_comp_reduces ho hn p t hdisj hsep (r := r) (by omega) (by omega) hs a hw hgt).1
    omega
  · have hBeven : B.card = 2 * (2 - r) := by omega
    have hsep' : ∀ i ∈ B, ∀ j ∈ A, ¬ Adj p i j := fun i hi j hj h => hsep j hj i hi h.symm
    have hgt' : w < floorPay p t (B ∪ A) k a := by rwa [Finset.union_comm]
    have hs' : n = (B ∪ A).card + 2 * k := by rwa [Finset.union_comm]
    have h5 := (even_comp_reduces ho hn p t hdisj.symm hsep' (r := 2 - r) (by omega) hBeven hs' a hw hgt').1
    omega

/-- **Strict Hall for 5-player witnesses** (all odd `n = 5 + 2k ≥ 5`):
every nonempty independent set `Iset ⊆ S` has neighborhood `|N_S(Iset)| ≥ |Iset| + 1`. -/
theorem five_strict_hall {n k : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (p : Die n → I) (t : Table n) {S Iset C : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 5)
    (hI : Iset ⊆ S) (hC : C ⊆ S) (hI_ne : Iset.Nonempty)
    (hII : ∀ i ∈ Iset, ∀ j ∈ Iset, ¬ Adj p i j)
    (hN : ∀ i ∈ Iset, ∀ j ∈ S, Adj p i j → j ∈ C) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    Iset.card + 1 ≤ C.card := by
  by_contra! hle
  let C' : Finset (Fin n) := C \ Iset
  have hC'_sub : C' ⊆ S := Finset.sdiff_subset.trans hC
  have hdisj : Disjoint Iset C' := Finset.disjoint_sdiff
  have hC'_le : C'.card ≤ Iset.card := (Finset.card_le_card Finset.sdiff_subset).trans (by omega)
  have hN' : ∀ i ∈ Iset, ∀ j ∈ S, Adj p i j → j ∈ C' := fun i hi j hj hij =>
    Finset.mem_sdiff.mpr ⟨hN i hi j hj hij, fun hjI => hII i hi j hjI hij⟩
  have hhh : HallFree p S :=
    (odd_liveIn_ge_of_gt ho hn p t hs (m' := 1) (by omega) rfl hw a hgt).1
  have hC'_ge : Iset.card ≤ C'.card := by
    by_contra! hlt
    exact hhh ⟨Iset, C', hI, hC'_sub, hdisj, hlt, hII, hN'⟩
  have hC'_eq : C'.card = Iset.card := le_antisymm hC'_le hC'_ge
  obtain ⟨u, hu⟩ := hall_eq_peel p t hI hI_ne hII hN' a
  let B := S \ (Iset ∪ C')
  have hIC_sub : Iset ∪ C' ⊆ S := Finset.union_subset hI hC'_sub
  have hIC_card : (Iset ∪ C').card = 2 * Iset.card := by
    rw [Finset.card_union_of_disjoint hdisj, hC'_eq]; omega
  have hB_card : B.card + 2 * Iset.card = S.card := by
    have := Finset.card_sdiff_add_card_eq_card hIC_sub
    dsimp only [B]; omega
  have hI_pos : 0 < Iset.card := hI_ne.card_pos
  have hB_gt : w < floorPay p t B (k + Iset.card) u := hgt.trans_le hu
  have hB5 := witness_card_ge_five ho hn p t (S := B) (k := k + Iset.card) (by omega) u hw hB_gt
  omega

/-- **Elimination of `3+4` and `1+6` disconnected 7-player splits** (all odd `n = 7 + 2k ≥ 7`):
if a 7-player witness `S` beating `w_m` splits as `S = A ∪ B` with no live edge between `A` and `B`
and `|A| = 2r > 0`, then necessarily `r = 1`, `|A| = 2`, `|B| = 5` (and `B` beats `w_m` with `k + 1` pairs). -/
theorem seven_even_comp_is_two {n k r : ℕ} (ho : Odd n) (hn : 7 ≤ n)
    (p : Die n → I) (t : Table n) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j)
    (hr : 0 < r) (hA : A.card = 2 * r) (h7 : (A ∪ B).card = 7)
    (hs : n = (A ∪ B).card + 2 * k) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t (A ∪ B) k a) :
    r = 1 ∧ A.card = 2 ∧ B.card = 5 ∧ ∃ u : I, w < floorPay p t B (k + 1) u := by
  obtain ⟨hB5, u, hu⟩ := even_comp_reduces ho (by omega) p t hdisj hsep hr hA hs a hw hgt
  have hsum : A.card + B.card = 7 := by rw [← Finset.card_union_of_disjoint hdisj, h7]
  have hr1 : r = 1 := by omega
  subst hr1
  exact ⟨rfl, hA, by omega, u, hu⟩

/-- **Strict Hall for independent sets of size `≥ 2` in 7-player witnesses** (all odd `n = 7 + 2k ≥ 7`):
every independent set `Iset ⊆ S` with `2 ≤ |Iset|` has neighborhood `|N_S(Iset)| ≥ |Iset| + 1`.
This immediately eliminates all twin degree-2 pairs (`|I| = |N| = 2`, e.g., `C₄` with two opposite
degree-2 vertices) and all `|I| = |N| = 3` bipartite cuts at arbitrary edge counts. -/
theorem seven_strict_hall_ge_two {n k : ℕ} (ho : Odd n) (_hn : 7 ≤ n)
    (p : Die n → I) (t : Table n) {S Iset C : Finset (Fin n)}
    (hs : n = S.card + 2 * k) (hS : S.card = 7)
    (hI : Iset ⊆ S) (hC : C ⊆ S) (hI2 : 2 ≤ Iset.card)
    (hII : ∀ i ∈ Iset, ∀ j ∈ Iset, ¬ Adj p i j)
    (hN : ∀ i ∈ Iset, ∀ j ∈ S, Adj p i j → j ∈ C) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w)
    (hgt : w < floorPay p t S k a) :
    Iset.card + 1 ≤ C.card := by
  by_contra! hle
  let C' : Finset (Fin n) := C \ Iset
  have hC'_sub : C' ⊆ S := Finset.sdiff_subset.trans hC
  have hdisj : Disjoint Iset C' := Finset.disjoint_sdiff
  have hC'_le : C'.card ≤ Iset.card := (Finset.card_le_card Finset.sdiff_subset).trans (by omega)
  have hN' : ∀ i ∈ Iset, ∀ j ∈ S, Adj p i j → j ∈ C' := fun i hi j hj hij =>
    Finset.mem_sdiff.mpr ⟨hN i hi j hj hij, fun hjI => hII i hi j hjI hij⟩
  have hhh : HallFree p S :=
    (odd_liveIn_ge_of_gt ho (by omega) p t hs (m' := 2) (by omega) rfl hw a hgt).1
  have hC'_ge : Iset.card ≤ C'.card := by
    by_contra! hlt
    exact hhh ⟨Iset, C', hI, hC'_sub, hdisj, hlt, hII, hN'⟩
  have hC'_eq : C'.card = Iset.card := le_antisymm hC'_le hC'_ge
  have hI_ne : Iset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hall_eq_peel p t hI hI_ne hII hN' a
  let B := S \ (Iset ∪ C')
  have hIC_sub : Iset ∪ C' ⊆ S := Finset.union_subset hI hC'_sub
  have hIC_card : (Iset ∪ C').card = 2 * Iset.card := by
    rw [Finset.card_union_of_disjoint hdisj, hC'_eq]; omega
  have hB_card : B.card + 2 * Iset.card = S.card := by
    have := Finset.card_sdiff_add_card_eq_card hIC_sub
    dsimp only [B]; omega
  have hB_gt : w < floorPay p t B (k + Iset.card) u := hgt.trans_le hu
  have hB5 := witness_card_ge_five ho (by omega) p t (S := B) (k := k + Iset.card) (by omega) u hw hB_gt
  omega

/-- No `terminal` team `S` can have a live-disconnected component of size `2`. -/
theorem terminal_no_size_two_comp {n : ℕ} (p : Die n → I) (t : Table n)
    {S A B : Finset (Fin n)} (hterm : SignedPair.terminal p t S)
    (hAB : S = A ∪ B) (hdisj : Disjoint A B) (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j) :
    A.card ≠ 2 := by
  intro hA2
  obtain ⟨i, j, hij, hAeq⟩ := Finset.card_eq_two.mp hA2
  have hiA : i ∈ A := by rw [hAeq]; simp
  have hjA : j ∈ A := by rw [hAeq]; simp
  have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hiA
  have hjB : j ∉ B := Finset.disjoint_left.mp hdisj hjA
  have hS_ins : S = insert i (insert j B) := by
    rw [hAB, hAeq, Finset.insert_union, Finset.singleton_union]
  obtain ⟨u, hu⟩ := even_comp_bound p t hdisj hsep (r := 1) (by decide) hA2
  have hpass : SignedPair.passes p t B i j := by
    rw [SignedPair.passes_iff p t hij hiB hjB]
    refine ⟨u, fun b => ?_⟩
    have h1 := hu b
    rw [pow_one, ← hAB, hS_ins] at h1
    exact h1
  exact hterm i j B hij hiB hjB hS_ins hpass

/-- **Connectedness of 7-player `terminal` witnesses** (all odd `n = 7 + 2k ≥ 7`, directly
strengthening upstream `R3.H2` at `|S| = 7`): every 7-player `terminal` witness beating `w_m`
is live-connected (no nontrivial live-disconnected partition `S = A ∪ B`). -/
theorem seven_terminal_connected {n k : ℕ} (ho : Odd n) (hn : 7 ≤ n)
    (p : Die n → I) (t : Table n) {S A B : Finset (Fin n)}
    (hterm : SignedPair.terminal p t S)
    (hs : n = S.card + 2 * k) (hS : S.card = 7)
    (hAB : S = A ∪ B) (hdisj : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hsep : ∀ i ∈ A, ∀ j ∈ B, ¬ Adj p i j) (a : I) {w : ℝ}
    (hw : IsGreatest (groupPairsValues ((n - 3) / 2)) w) :
    floorPay p t S k a ≤ w := by
  by_contra! hgt
  have h7 : (A ∪ B).card = 7 := hAB ▸ hS
  have hsum : A.card + B.card = 7 := by rw [← Finset.card_union_of_disjoint hdisj, h7]
  have hAp : 0 < A.card := hAne.card_pos
  have hBp : 0 < B.card := hBne.card_pos
  rcases Nat.even_or_odd A.card with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h2 := (seven_even_comp_is_two ho hn p t hdisj hsep (r := r) (by omega) (by omega) h7
      (hAB ▸ hs) a hw (hAB ▸ hgt)).2.1
    exact terminal_no_size_two_comp p t hterm hAB hdisj hsep h2
  · have hBeven : B.card = 2 * (3 - r) := by omega
    have hsep' : ∀ i ∈ B, ∀ j ∈ A, ¬ Adj p i j := fun i hi j hj h => hsep j hj i hi h.symm
    have hAB' : S = B ∪ A := by rw [hAB, Finset.union_comm]
    have h2 := (seven_even_comp_is_two ho hn p t hdisj.symm hsep' (r := 3 - r) (by omega) hBeven
      (hAB' ▸ hS) (hAB' ▸ hs) a hw (hAB' ▸ hgt)).2.1
    exact terminal_no_size_two_comp p t hterm hAB' hdisj.symm hsep' h2

end
end OMA.S_matching_pennies_pairwise_shared_dice.OddConnected
