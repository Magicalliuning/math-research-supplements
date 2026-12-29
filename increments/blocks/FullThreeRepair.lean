import WideRepair

/-!
Extending `Savings.Wide` from `c + 4 ≤ 3n` all the way to `c ≤ 3n` under `2K ≤ n`.
Three ideas eliminate the last four values `c ∈ {3n-3, 3n-2, 3n-1, 3n}`:
1. A donor-side tie exchange (`exchange_donor_tie`) closes `rigid_full` at `c = 3n`.
2. Minimizing `excess c s P` over `Worst` pools rules out the sole `a = 2, δ = 1, u = 0`
   over-average row family using `y₂ ≥ y₃`.
3. Direct subbag exchanges against `5 × {k}` (`c = 3n - 3`) and `6 × {5}` (`c = 3n, n = 13`)
   rule out the only two `a ≥ 3` tight over-average row shapes permitted by `2c ≤ Kn` and `2K ≤ n`.
Liuning Peng with Antigravity.
-/
namespace Savings.FullThree
open Savings.Shift Savings.Support Savings.Wide
open Savings.Odd (twos twos_weight twos_sum twos_pos substitute)
variable {s b c k p : ℕ} {P : Pool} {A B R T U : Bag}

def excessRow (c s : ℕ) (X : Bag) : ℕ := X.sum - s - units c X
def excess (c s : ℕ) (P : Pool) : ℕ := (P.map (excessRow c s)).sum

lemma excess_cons (c s : ℕ) (X : Bag) (W : Pool) :
    excess c s (X ::ₘ W) = excessRow c s X + excess c s W := by
  simp [excess]

lemma raw_eq_excess (cs : c + b = 2 * s) (leg : Legal c A) :
    6 * s - 2 * b < charge raw A ↔ s + units c A < A.sum := by
  rw [raw_total]
  have := leg.cap
  unfold units weight at *
  omega

lemma excessRow_pos_iff (cs : c + b = 2 * s) (leg : Legal c A) :
    0 < excessRow c s A ↔ 6 * s - 2 * b < charge raw A := by
  rw [raw_eq_excess cs leg]
  unfold excessRow
  omega

structure WorstRaw (c s : ℕ) (P : Pool) (B : Bag) : Prop where
  worst : Worst c s P B
  min_ex : ∀ Q : Pool, ∀ C ∈ Q, Best c s Q → Q.card = P.card → Q.sum = P.sum →
    C.sum < s → units c C = units c B → excess c s P ≤ excess c s Q

lemma worst_raw_exists (w : Worst c s P B) :
    ∃ Q C, Q.card = P.card ∧ Q.sum = P.sum ∧ WorstRaw c s Q C := by
  classical
  let H := fun r => ∃ Q : Pool, ∃ C ∈ Q, Best c s Q ∧ Q.card = P.card ∧
    Q.sum = P.sum ∧ C.sum < s ∧ units c C = units c B ∧ excess c s Q = r
  have ex : ∃ r, H r := ⟨_, P, B, w.mem, w.best, rfl, rfl, w.bad, rfl, rfl⟩
  obtain ⟨Q, C, hc, hq, card, tot, bc, hu, hex⟩ := Nat.find_spec ex
  refine ⟨Q, C, card, tot, ⟨hq, hc, bc, ?_⟩, ?_⟩
  · intro Z hz cn ze X hx bx
    rw [hu]
    exact w.max Z hz (cn.trans card) (ze.trans tot) X hx bx
  · intro Z X hx hz cn ze bx hxu
    rw [hex]
    exact Nat.find_min' ex ⟨Z, X, hx, hz, cn.trans card, ze.trans tot, bx, hxu.trans hu, rfl⟩

lemma eq_replicate_of_ge_sum {a : ℕ} (hge : ∀ x ∈ A, a ≤ x) (hsum : A.sum = a * A.card) :
    A = Multiset.replicate A.card a := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons x A ih =>
    have hx := hge x (by simp)
    have hrest (y) (hy : y ∈ A) := hge y (by simp [hy])
    have hc := card_cost hrest
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ] at hsum
    have hxe : x = a := by omega
    have hAe : A.sum = a * A.card := by omega
    have h := ih hrest hAe
    rw [hxe, Multiset.card_cons, Multiset.replicate_succ]
    exact congrArg (a ::ₘ ·) h

/-- Exact classification of tight over-average rows for `2K ≤ n`, `c ≤ 3n`, `2c ≤ Kn`. -/
lemma raw_cap_cases (pos : Pos A) (cap : weight A + b ≤ 2 * s) (tight : Tight s A)
    (cs : c + b = 2 * s) (kn : 2 * k + 2 + b ≤ s) (margin : 2 * b ≤ s)
    (hk5 : 5 ≤ k) (hn12 : 12 + b ≤ s)
    (width : ∀ i ∈ A, i ≤ k) (over : 6 * s - 2 * b < charge raw A) :
    (s ≤ 2 * b + 3 ∧ units c A = 0 ∧ A.sum = s + 1 ∧ A.card = s - b - 1 ∧
        (∀ x ∈ A, 2 ≤ x) ∧ s - b - 4 ≤ A.count 2) ∨
    (s = 2 * b + 3 ∧ s - b = 2 * k + 2 ∧ A = Multiset.replicate 5 k) ∨
    (s = 2 * b ∧ s - b = 13 ∧ k = 5 ∧ A = Multiset.replicate 6 5) := by
  have leg : Legal c A := ⟨pos, by omega⟩
  have hsum_gt : s + units c A < A.sum := (raw_eq_excess cs leg).mp over
  have hcapA := leg.cap
  let u := units c A
  have wu : weight A + u = c := Nat.add_sub_of_le hcapA
  let n := s - b
  have hn_eq : s = n + b := by dsimp [n]; omega
  have hc_eq : c = 2 * n + b := by dsimp [n]; omega
  have hd_eq : s ≤ 2 * n := by dsimp [n]; omega
  let d := 2 * n - s
  have hds : s + d = 2 * n := by dsimp [d]; omega
  have hdb : s = 2 * b + d := by dsimp [d, n]; omega
  have hkn_n : 2 * k + 2 ≤ n := by dsimp [n]; omega
  have hn_12 : 12 ≤ n := by dsimp [n]; omega
  let δ := A.sum - s
  have hδ_pos : u + 1 ≤ δ := by dsimp [δ, u]; omega
  have hA_card : A.card + δ + u = n := by
    unfold weight at wu
    dsimp [δ, n, u] at *
    omega
  by_cases zero : A.card = 0
  · rw [Multiset.card_eq_zero.mp zero] at hsum_gt
    simp at hsum_gt
  obtain ⟨a, R, e, lo⟩ := min_item (B := A) (by omega)
  have aa : a ∈ A := by rw [e]; simp
  have pa := pos a aa
  have ak := width a aa
  have t := tight a R e
  have hR_card : R.card + 1 = A.card := by rw [e, Multiset.card_cons]
  have hR_sum : a + R.sum = A.sum := by rw [e, Multiset.sum_cons]
  have hR_ge : a * R.card ≤ R.sum := card_cost (fun i hi => lo i (by rw [e]; simp [hi]))
  have hδ_lt : δ + 1 ≤ a := by dsimp [δ]; omega
  have ha2 : 2 ≤ a := by omega
  by_cases a2 : a = 2
  · left
    have hδ1 : δ = 1 := by omega
    have hu0 : u = 0 := by omega
    have hAc : A.card = n - 1 := by omega
    have hAs : A.sum = s + 1 := by omega
    have hall : ∀ x ∈ A, 2 ≤ x := fun x hx => by have := lo x hx; omega
    have hcnt2 : n - 4 ≤ A.count 2 := by
      have aux : ∀ X : Bag, (∀ x ∈ X, 2 ≤ x) → 3 * X.card ≤ X.sum + X.count 2 := by
        intro X hX
        induction X using Multiset.induction_on with
        | empty => simp
        | cons x X ih =>
          have hx := hX x (by simp)
          have hih := ih (fun y hy => hX y (by simp [hy]))
          rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]
          split_ifs <;> omega
      have h3 := aux A hall
      omega
    have hd3 : d ≤ 3 := by
      have h2 := card_cost hall
      omega
    exact ⟨by omega, hu0, hAs, by omega, hall, by omega⟩
  have ha3 : 3 ≤ a := by omega
  have hr_lb : n ≤ R.card + 2 * a - 2 := by omega
  by_cases mid : 2 * a + 4 ≤ n
  · -- Concave quadratic: (a - 3)(n - 4 - 2a) ≥ 0 kills all 3 ≤ a ≤ (n-4)/2.
    have hquad : 2 * n - 1 + (n - 11) ≤ a * (n + 2 - 2 * a) := by
      have hz : (0 : ℤ) ≤ ((a : ℤ) - 3) * ((n : ℤ) - 4 - 2 * (a : ℤ)) :=
        mul_nonneg (by omega) (by omega)
      have hcast : ((2 * n - 1 + (n - 11) : ℕ) : ℤ) ≤ ((a * (n + 2 - 2 * a) : ℕ) : ℤ) := by
        push_cast [show 1 ≤ 2 * n by omega, show 11 ≤ n by omega, show 2 * a ≤ n + 2 by omega]
        linarith
      exact_mod_cast hcast
    have hmul : a * (n + 2 - 2 * a) ≤ a * R.card :=
      Nat.mul_le_mul_left a (by omega)
    omega
  have htight_a : a = k := by omega
  subst a
  have hsum_ub : A.sum ≤ k * A.card := by
    have aux : ∀ X : Bag, (∀ x ∈ X, x ≤ k) → X.sum ≤ k * X.card := by
      intro X hX
      induction X using Multiset.induction_on with
      | empty => simp
      | cons x X ih =>
        have hx := hX x (by simp)
        have hih := ih (fun y hy => hX y (by simp [hy]))
        rw [Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]; omega
    exact aux A width
  have hn_cases : n = 2 * k + 2 ∨ n = 2 * k + 3 := by omega
  rcases hn_cases with hne | hno
  · right; left
    have hr4 : R.card = 4 := by
      by_contra hne4
      have hr5 : 5 ≤ R.card := by omega
      have := Nat.mul_le_mul_left k hr5
      omega
    have hδk : δ = k - 1 := by omega
    have hAc5 : A.card = 5 := by omega
    have hd3 : d = 3 := by
      rw [hAc5] at hsum_ub
      have := Nat.mul_le_mul_left k (show 4 ≤ R.card by omega)
      omega
    have hAs5k : A.sum = 5 * k := by omega
    have hrep := eq_replicate_of_ge_sum (fun x hx => lo x hx) (by rw [hAc5]; omega)
    rw [hAc5] at hrep
    exact ⟨by omega, hne, hrep⟩
  · right; right
    have hr5 : R.card = 5 := by
      by_contra hne5
      have hr6 : 6 ≤ R.card := by omega
      have := Nat.mul_le_mul_left k hr6
      omega
    have hAc6 : A.card = 6 := by omega
    have h5k : 5 * k ≤ s - 1 := by
      have := Nat.mul_le_mul_left k (show 5 ≤ R.card by omega)
      omega
    have hk_eq5 : k = 5 := by omega
    have hd0 : d = 0 := by omega
    have hn13 : n = 13 := by omega
    subst k
    have hrep := eq_replicate_of_ge_sum (fun x hx => lo x hx) (by rw [hAc6]; omega)
    rw [hAc6] at hrep
    exact ⟨by omega, hn13, rfl, hrep⟩

lemma take_two_ones (h : 2 ≤ A.count 1) : ∃ U, A = 1 ::ₘ 1 ::ₘ U := by
  obtain ⟨U, e⟩ := take_rep (x := 1) (r := 2) h
  exact ⟨U, by simpa [Multiset.replicate_succ] using e⟩

lemma count_one_gt_of_total {v : ℕ} (_hv : 2 ≤ v)
    (htot : P.sum.count v ≤ P.sum.count 1)
    (ha : A ∈ P) (hA1 : A.count 1 = 0) (hAv : 1 ≤ A.count v) :
    ∃ D ∈ P, D.count v < D.count 1 := by
  by_contra! all
  have sum_le : ∀ X : Pool, (∀ D ∈ X, D ∈ P) → X.sum.count 1 ≤ X.sum.count v := by
    intro X hX
    induction X using Multiset.induction_on with
    | empty => simp
    | cons D X ih =>
      have := all D (hX D (by simp))
      have := ih (fun Y hy => hX Y (by simp [hy]))
      rw [Multiset.sum_cons, Multiset.count_add, Multiset.count_add]; omega
  obtain ⟨X, e⟩ := Multiset.exists_cons_of_mem ha
  have hX := sum_le X (fun Y hy => by rw [e]; simp [hy])
  rw [e, Multiset.sum_cons, Multiset.count_add, Multiset.count_add] at htot
  omega

set_option maxHeartbeats 600000 in
/-- Kill any over-average row `A` with `s + 1 ≤ A.sum`, `A.count 1 = 0`, `k / 2 + 2 ≤ A.count 2`,
and `units c A = 0` (or `s + units c A < A.sum`) — handles both Family 1 and Case C at `c ∈ {3n-1, 3n}`. -/
lemma kill_family1 (w : WorstRaw c s P B) (cs : c + b = 2 * s) (margin : 2 * b ≤ s)
    (kn : 2 * k + 2 + b ≤ s) (hn12 : 12 + b ≤ s) (ds : s ≤ 2 * b + 3)
    (width : Fits k P) (many : 2 ≤ units c B) (ha : A ∈ P)
    (hover : s + units c A < A.sum)
    (hA1 : A.count 1 = 0) (hcnt2 : k / 2 + 2 ≤ A.count 2)
    (y23 : P.sum.count 2 ≤ P.sum.count 1) : False := by
  have hbest := w.worst.best
  have bad := w.worst.bad
  have lb := hbest.ok _ w.worst.mem
  have la := hbest.ok _ ha
  have ab : A ≠ B := by intro e; rw [e] at hover; omega
  have hA2_pos : 1 ≤ A.count 2 := by omega
  have hAs : s + 1 ≤ A.sum := by omega
  -- Case 1: B.count 1 ≥ 1 -> swap {1} from B with {2} from A.
  by_cases b1 : 1 ≤ B.count 1
  · obtain ⟨U, eB⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp b1)
    obtain ⟨V, eA⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp hA2_pos)
    let B' := 2 ::ₘ U
    let A' := 1 ::ₘ V
    have wB : weight B = weight U + 1 + 1 := by rw [eB, weight_cons]
    have wA : weight A = weight V + 2 + 1 := by rw [eA, weight_cons]
    have wB' : weight B' = weight U + 2 + 1 := weight_cons _ _
    have wA' : weight A' = weight V + 1 + 1 := weight_cons _ _
    have pU : Pos U := (pos_cons.mp (eB ▸ lb.pos : Pos (1 ::ₘ U))).2
    have pV : Pos V := (pos_cons.mp (eA ▸ la.pos : Pos (2 ::ₘ V))).2
    unfold units at many
    have lB' : Legal c B' := ⟨pos_cons.mpr ⟨by omega, pU⟩, by have := lb.cap; omega⟩
    have lA' : Legal c A' := ⟨pos_cons.mpr ⟨by omega, pV⟩, by have := la.cap; omega⟩
    obtain ⟨F, eF⟩ := Multiset.exists_cons_of_mem w.worst.mem
    obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem (show A ∈ F by
      rw [eF, Multiset.mem_cons] at ha; exact ha.resolve_left ab)
    have pool : P = B ::ₘ A ::ₘ W := by rw [eF, eW]
    let Q := B' ::ₘ A' ::ₘ W
    have same : Q.sum = P.sum := by
      simp only [Q, pool, B', A', eB, eA, ← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]; ac_rfl
    have valid (X) (hx : X ∈ Q) : Legal c X := by
      simp only [Q, Multiset.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact lB'
      · exact lA'
      · exact hbest.ok X (by rw [pool]; simp [hx])
    have best := hbest.best Q (by simp [Q, pool]) same valid
    simp only [pool, Q, cost, Multiset.map_cons, Multiset.sum_cons, B', A', eB, eA, loss] at best hAs bad
    omega
  -- Now B.count 1 = 0
  have hB1 : B.count 1 = 0 := by omega
  -- Case 2: some D ∈ P has D.count 1 ≥ 2 -> 3-row swap (A, B, D) drops cost by 1.
  by_cases d2 : ∃ D ∈ P, 2 ≤ D.count 1
  · obtain ⟨D, hd, hd1⟩ := d2
    have dA : D ≠ A := by intro e; rw [e] at hd1; omega
    have dB : D ≠ B := by intro e; rw [e] at hd1; omega
    have ld := hbest.ok _ hd
    obtain ⟨V, eA⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp hA2_pos)
    obtain ⟨U, eD⟩ := take_two_ones hd1
    let A' := 1 ::ₘ V
    let B' := 1 ::ₘ B
    let D' := 2 ::ₘ U
    have wA : weight A = weight V + 2 + 1 := by rw [eA, weight_cons]
    have wD : weight D = weight U + 1 + 1 + 1 + 1 := by rw [eD, weight_cons, weight_cons]
    have wA' : weight A' = weight V + 1 + 1 := weight_cons _ _
    have wB' : weight B' = weight B + 1 + 1 := weight_cons _ _
    have wD' : weight D' = weight U + 2 + 1 := weight_cons _ _
    have pV : Pos V := (pos_cons.mp (eA ▸ la.pos : Pos (2 ::ₘ V))).2
    have pU : Pos U := (pos_cons.mp (pos_cons.mp (eD ▸ ld.pos : Pos (1 ::ₘ 1 ::ₘ U))).2).2
    unfold units at many
    have lA' : Legal c A' := ⟨pos_cons.mpr ⟨by omega, pV⟩, by have := la.cap; omega⟩
    have lB' : Legal c B' := ⟨pos_cons.mpr ⟨by omega, lb.pos⟩, by have := lb.cap; omega⟩
    have lD' : Legal c D' := ⟨pos_cons.mpr ⟨by omega, pU⟩, by have := ld.cap; omega⟩
    obtain ⟨F, eF⟩ := Multiset.exists_cons_of_mem w.worst.mem
    obtain ⟨G, eG⟩ := Multiset.exists_cons_of_mem (show A ∈ F by
      rw [eF, Multiset.mem_cons] at ha; exact ha.resolve_left ab)
    obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem (show D ∈ G by
      rw [eF, eG, Multiset.mem_cons, Multiset.mem_cons] at hd
      exact (hd.resolve_left dB).resolve_left dA)
    have pool : P = B ::ₘ A ::ₘ D ::ₘ W := by rw [eF, eG, eW]
    let Q := B' ::ₘ A' ::ₘ D' ::ₘ W
    have same : Q.sum = P.sum := by
      simp only [Q, pool, B', A', D', eA, eD, ← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]; ac_rfl
    have valid (X) (hx : X ∈ Q) : Legal c X := by
      simp only [Q, Multiset.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact lB'
      · exact lA'
      · exact lD'
      · exact hbest.ok X (by rw [pool]; simp [hx])
    have best := hbest.best Q (by simp [Q, pool]) same valid
    simp only [pool, Q, cost, Multiset.map_cons, Multiset.sum_cons, B', A', D', eA, eD, loss] at best hAs bad
    omega
  -- Now every D ∈ P has D.count 1 ≤ 1; by y₂ ≥ y₃ and A.count 1 = 0 < A.count 2, find D with count 1 = 1, count 2 = 0.
  push Not at d2
  have exD : ∃ D ∈ P, D.count 1 = 1 ∧ D.count 2 = 0 := by
    by_contra! no
    have all : ∀ D ∈ P, D.count 1 ≤ D.count 2 := by
      intro D hd
      have h1le := d2 D hd
      by_cases h1 : D.count 1 = 1
      · have h2ne := no D hd h1; omega
      · omega
    have sum_le : ∀ X : Pool, (∀ D ∈ X, D ∈ P) → X.sum.count 1 ≤ X.sum.count 2 := by
      intro X hX
      induction X using Multiset.induction_on with
      | empty => simp
      | cons D X ih =>
        have := all D (hX D (by simp))
        have := ih (fun Y hy => hX Y (by simp [hy]))
        rw [Multiset.sum_cons, Multiset.count_add, Multiset.count_add]; omega
    obtain ⟨X, e⟩ := Multiset.exists_cons_of_mem ha
    have hX := sum_le X (fun Y hy => by rw [e]; simp [hy])
    rw [e, Multiset.sum_cons, Multiset.count_add, Multiset.count_add] at y23
    omega
  obtain ⟨D, hd, hd1, hd2⟩ := exD
  have dA : D ≠ A := by intro e; rw [e] at hd1; omega
  have dB : D ≠ B := by intro e; rw [e] at hd1; omega
  have ld := hbest.ok _ hd
  obtain ⟨U, eD⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp (by omega : 0 < D.count 1))
  have pU : Pos U := (pos_cons.mp (eD ▸ ld.pos : Pos (1 ::ₘ U))).2
  -- Subcase 3a: D.sum > s -> move {1} from D to B.
  by_cases dgt : s < D.sum
  · let B' := 1 ::ₘ B
    have wD : weight D = weight U + 1 + 1 := by rw [eD, weight_cons]
    have wB' : weight B' = weight B + 1 + 1 := weight_cons _ _
    unfold units at many
    have lB' : Legal c B' := ⟨pos_cons.mpr ⟨by omega, lb.pos⟩, by have := lb.cap; omega⟩
    have lU : Legal c U := ⟨pU, by have := ld.cap; omega⟩
    obtain ⟨F, eF⟩ := Multiset.exists_cons_of_mem w.worst.mem
    obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem (show D ∈ F by
      rw [eF, Multiset.mem_cons] at hd; exact hd.resolve_left dB)
    have pool : P = B ::ₘ D ::ₘ W := by rw [eF, eW]
    let Q := B' ::ₘ U ::ₘ W
    have same : Q.sum = P.sum := by
      simp only [Q, pool, B', eD, ← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]; ac_rfl
    have valid (X) (hx : X ∈ Q) : Legal c X := by
      simp only [Q, Multiset.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact lB'
      · exact lU
      · exact hbest.ok X (by rw [pool]; simp [hx])
    have best := hbest.best Q (by simp [Q, pool]) same valid
    simp only [pool, Q, cost, Multiset.map_cons, Multiset.sum_cons, B', eD, loss] at best dgt bad
    omega
  -- Subcase 3b: D.sum < s -> U has all items ≥ 2, so units c D ≥ 1; swap {1} (D) ↔ {2} (A).
  by_cases dlt : D.sum < s
  · have hU_ge2 : ∀ x ∈ U, 2 ≤ x := by
      intro x hx
      have px := pU x hx
      by_contra! hx1
      have : x = 1 := by omega
      subst x
      have hc1 : 1 ≤ U.count 1 := Multiset.count_pos.mpr hx
      rw [eD, Multiset.count_cons_self] at hd1; omega
    have hU2 : 2 * U.card ≤ U.sum := card_cost hU_ge2
    have hD_cap := ld.cap
    have huD : 1 ≤ units c D := by
      unfold units
      rw [eD, weight_cons] at hD_cap ⊢
      rw [eD, Multiset.sum_cons] at dlt
      unfold weight at hD_cap ⊢
      omega
    obtain ⟨V, eA⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp hA2_pos)
    let D' := 2 ::ₘ U
    let A' := 1 ::ₘ V
    have wD : weight D = weight U + 1 + 1 := by rw [eD, weight_cons]
    have wA : weight A = weight V + 2 + 1 := by rw [eA, weight_cons]
    have wD' : weight D' = weight U + 2 + 1 := weight_cons _ _
    have wA' : weight A' = weight V + 1 + 1 := weight_cons _ _
    have pV : Pos V := (pos_cons.mp (eA ▸ la.pos : Pos (2 ::ₘ V))).2
    unfold units at huD
    have lD' : Legal c D' := ⟨pos_cons.mpr ⟨by omega, pU⟩, by omega⟩
    have lA' : Legal c A' := ⟨pos_cons.mpr ⟨by omega, pV⟩, by have := la.cap; omega⟩
    obtain ⟨F, eF⟩ := Multiset.exists_cons_of_mem hd
    obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem (show A ∈ F by
      rw [eF, Multiset.mem_cons] at ha; exact ha.resolve_left dA.symm)
    have pool : P = D ::ₘ A ::ₘ W := by rw [eF, eW]
    let Q := D' ::ₘ A' ::ₘ W
    have same : Q.sum = P.sum := by
      simp only [Q, pool, D', A', eD, eA, ← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]; ac_rfl
    have valid (X) (hx : X ∈ Q) : Legal c X := by
      simp only [Q, Multiset.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact lD'
      · exact lA'
      · exact hbest.ok X (by rw [pool]; simp [hx])
    have best := hbest.best Q (by simp [Q, pool]) same valid
    simp only [pool, Q, cost, Multiset.map_cons, Multiset.sum_cons, D', A', eD, eA, loss] at best hAs dlt
    omega
  -- Subcase 3c: D.sum = s, D.count 1 = 1, D.count 2 = 0 -> pick q ∈ U (3 ≤ q ≤ k), swap q ↔ r*{2} to drop excess.
  have hDs : D.sum = s := by omega
  have hU_ge3 : ∀ x ∈ U, 3 ≤ x := by
    intro x hx
    have px := pU x hx
    have h1 : x ≠ 1 := by
      intro e; subst x
      have := Multiset.count_pos.mpr hx
      rw [eD, Multiset.count_cons_self] at hd1; omega
    have h2 : x ≠ 2 := by
      intro e; subst x
      have := Multiset.count_pos.mpr hx
      rw [eD, Multiset.count_cons_of_ne (by decide)] at hd2; omega
    omega
  have hU_sum : U.sum = s - 1 := by rw [eD, Multiset.sum_cons] at hDs; omega
  have hU_nz : 1 ≤ U.card := by
    by_contra! hz
    rw [Multiset.card_eq_zero.mp (by omega : U.card = 0)] at hU_sum
    simp at hU_sum; omega
  obtain ⟨q, U', eU, _⟩ := min_item hU_nz
  have hqU : q ∈ U := by rw [eU]; simp
  have hq3 : 3 ≤ q := hU_ge3 q hqU
  have hqk : q ≤ k := inside width hd q (by rw [eD]; simp [hqU])
  have hU'_ge3 : ∀ x ∈ U', 3 ≤ x := fun x hx => hU_ge3 x (by rw [eU]; simp [hx])
  have hU'_card : 3 * U'.card ≤ U'.sum := card_cost hU'_ge3
  have hU'_sum : q + U'.sum = s - 1 := by rw [eU, Multiset.sum_cons] at hU_sum; omega
  have hD_card : D.card = U'.card + 2 := by rw [eD, eU, Multiset.card_cons, Multiset.card_cons]
  have hD_cap := ld.cap
  have huD_eq : units c D = s - b - U'.card - 2 := by
    unfold units; unfold weight at hD_cap ⊢; omega
  -- Swap {q} from D with r copies of {2} from A: r = q/2 if even, q/2 + 1 if odd.
  let r := if q % 2 = 0 then q / 2 else q / 2 + 1
  have hr_fit : r ≤ A.count 2 := by dsimp [r]; split_ifs <;> omega
  have hq_vs_r : q = 2 * r ∨ q + 1 = 2 * r := by dsimp [r]; split_ifs <;> omega
  have huD_lb : (if q % 2 = 0 then r - 1 else r + 1) ≤ units c D := by
    dsimp [r]
    split_ifs <;> omega
  obtain ⟨V, eA⟩ := take_rep hr_fit
  let A' := q ::ₘ V
  let D' := 1 ::ₘ (Multiset.replicate r 2 + U')
  have hrep_card : (Multiset.replicate r 2).card = r := by simp
  have hrep_sum : (Multiset.replicate r 2).sum = 2 * r := by simp [mul_comm]
  have hrep_w : weight (Multiset.replicate r 2) = 3 * r := by unfold weight; rw [hrep_sum, hrep_card]; omega
  have hrep_pos : Pos (Multiset.replicate r 2) := fun x hx => by
    rw [Multiset.mem_replicate] at hx; omega
  have wA : weight A = 3 * r + weight V := by rw [eA, weight_add, hrep_w]
  have wA' : weight A' = weight V + q + 1 := weight_cons _ _
  have wD : weight D = weight U' + q + 1 + 1 + 1 := by rw [eD, eU, weight_cons, weight_cons]
  have wD' : weight D' = 3 * r + weight U' + 1 + 1 := by
    dsimp [D']; rw [weight_cons, weight_add, hrep_w]
  have pV : Pos V := (pos_add.mp (eA ▸ la.pos : Pos (Multiset.replicate r 2 + V))).2
  have pU' : Pos U' := (pos_cons.mp (eU ▸ pU : Pos (q ::ₘ U'))).2
  have lA' : Legal c A' := ⟨pos_cons.mpr ⟨by omega, pV⟩, by have := la.cap; omega⟩
  have lD' : Legal c D' := ⟨pos_cons.mpr ⟨by omega, pos_add.mpr ⟨hrep_pos, pU'⟩⟩, by
    unfold units at huD_lb; dsimp [r] at huD_lb ⊢; split_ifs at huD_lb <;> omega⟩
  have sA : A.sum = 2 * r + V.sum := by rw [eA, Multiset.sum_add, hrep_sum]
  have sA' : A'.sum = q + V.sum := Multiset.sum_cons _ _
  have sD' : D'.sum = 1 + 2 * r + U'.sum := by
    dsimp [D']; rw [Multiset.sum_cons, Multiset.sum_add, hrep_sum]; omega
  obtain ⟨F, eF⟩ := Multiset.exists_cons_of_mem w.worst.mem
  obtain ⟨G, eG⟩ := Multiset.exists_cons_of_mem (show A ∈ F by
    rw [eF, Multiset.mem_cons] at ha; exact ha.resolve_left ab)
  obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem (show D ∈ G by
    rw [eF, eG, Multiset.mem_cons, Multiset.mem_cons] at hd
    exact (hd.resolve_left dB).resolve_left dA)
  have pool : P = B ::ₘ A ::ₘ D ::ₘ W := by rw [eF, eG, eW]
  let Q := B ::ₘ A' ::ₘ D' ::ₘ W
  have cardQ : Q.card = P.card := by simp [Q, pool]
  have sameQ : Q.sum = P.sum := by
    simp only [Q, pool, A', D', eA, eD, eU, ← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]; ac_rfl
  have valid (X) (hx : X ∈ Q) : Legal c X := by
    simp only [Q, Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact lb
    · exact lA'
    · exact lD'
    · exact hbest.ok X (by rw [pool]; simp [hx])
  have cost_eq : cost s Q = cost s P := by
    simp only [Q, pool, cost, Multiset.map_cons, Multiset.sum_cons, loss]
    rcases hq_vs_r with hq2 | hq2 <;> omega
  have bq : Best c s Q := ⟨valid, fun Z cz sz gz => by
    rw [cost_eq]; exact hbest.best Z (cz.trans cardQ) (sz.trans sameQ) gz⟩
  have hex_le := w.min_ex Q B (by simp [Q]) bq cardQ sameQ bad rfl
  simp only [Q, pool, excess_cons, excessRow, units] at hex_le
  have hcapA := la.cap
  have hcapD := ld.cap
  have hA_ex : 1 ≤ A.sum - s - (c - weight A) := by unfold units at hover; omega
  have hD_zero : D.sum - s - (c - weight D) = 0 := by omega
  have hA'_le : A'.sum - s - (c - weight A') ≤ A.sum - s - (c - weight A) - 1 := by
    by_cases hmod : q % 2 = 0
    · have hrq : 2 * r = q := by dsimp [r]; rw [if_pos hmod]; omega
      have hrl : 2 ≤ r := by omega
      have hw_eq : weight A = weight A' + (r - 1) := by rw [wA, wA']; omega
      have hs_eq : A'.sum = A.sum := by rw [sA', sA]; omega
      have hu_ge : c - weight A + 1 ≤ c - weight A' := by omega
      rw [hs_eq]
      exact Nat.le_sub_one_of_lt (Nat.sub_lt_sub_left (by omega : c - weight A < A.sum - s) (by omega : c - weight A < c - weight A'))
    · have hrq : 2 * r = q + 1 := by dsimp [r]; rw [if_neg hmod]; omega
      have hw_eq : weight A = weight A' + r := by rw [wA, wA']; omega
      have hs_eq : A'.sum + 1 = A.sum := by rw [sA', sA]; omega
      have hu_ge : c - weight A ≤ c - weight A' := by omega
      have h1 : A'.sum - s = A.sum - s - 1 := by omega
      rw [h1, Nat.sub_right_comm]
      exact Nat.sub_le_sub_right (Nat.sub_le_sub_left hu_ge (A.sum - s)) 1
  have hD'_zero : D'.sum - s - (c - weight D') = 0 := by
    apply Nat.sub_eq_zero_of_le
    rw [sD', wD']
    by_cases hmod : q % 2 = 0
    · have hrq : 2 * r = q := by dsimp [r]; rw [if_pos hmod]; omega
      have hlb : r - 1 ≤ c - weight D := by rw [if_pos hmod] at huD_lb; exact huD_lb
      have hsum : 1 + 2 * r + U'.sum = s := by omega
      rw [hsum]; omega
    · have hrq : 2 * r = q + 1 := by dsimp [r]; rw [if_neg hmod]; omega
      have hlb : r + 1 ≤ c - weight D := by rw [if_neg hmod] at huD_lb; exact huD_lb
      have hsum : 1 + 2 * r + U'.sum = s + 1 := by omega
      have hw : 3 * r + weight U' + 1 + 1 = weight D + r := by omega
      rw [hsum, hw]; omega
  rw [hD_zero, hD'_zero] at hex_le
  have hcancel : ∀ x y z t : ℕ, x + (y + (0 + z)) ≤ x + (t + (0 + z)) → y ≤ t := by
    intro x y z t h; omega
  have hle := hcancel _ _ _ _ hex_le
  exact Nat.not_lt_of_ge hle (by omega)

/-- Given `X` with `X.sum < s`, `2 ≤ units c X`, and an item `≤ k - 1`, extract `T ≤ X`
with `1 ≤ T.sum ≤ k - 1` and `k + 1 - units c X ≤ weight T ≤ 2*k - 1` for Families 2 and 3. -/
lemma small_swap_bag {X : Bag} (leg : Legal c X) (k : ℕ) (hk5 : 5 ≤ k)
    (n_eq : s - b = 2 * k + 2 ∧ s = 2 * b + 3 ∨ s - b = 13 ∧ s = 2 * b ∧ k = 5)
    (cs : c + b = 2 * s) (bad : X.sum < s) (hu2 : 2 ≤ units c X)
    (has_small : ∃ x ∈ X, x ≤ k - 1) :
    ∃ T U, X = T + U ∧ Pos T ∧ 1 ≤ T.sum ∧ T.sum ≤ k - 1 ∧
      k + 1 ≤ weight T + units c X ∧ weight T ≤ 2 * k - 1 := by
  let u := units c X
  have wu : weight X + u = c := Nat.add_sub_of_le leg.cap
  have hX_sum_le : X.sum ≤ s - 1 := by omega
  have hX_card : X.card + X.sum + u = c := by unfold weight at wu; omega
  -- If u ≥ k - 1, any single item x ≤ k - 1 works.
  by_cases bigu : k - 1 ≤ u
  · obtain ⟨x, hx, hxk⟩ := has_small
    obtain ⟨U, eU⟩ := Multiset.exists_cons_of_mem hx
    have px := leg.pos x hx
    exact ⟨{x}, U, by simpa [Multiset.singleton_add] using eU,
      fun y hy => by simp at hy; omega, by simp; omega, by simp; omega,
      by simp [weight]; omega, by simp [weight]; omega⟩
  -- Now 2 ≤ u ≤ k - 2.
  let need := k + 1 - u
  have hneed_lb : 3 ≤ need := by dsimp [need]; omega
  have hneed_ub : need ≤ k - 1 := by dsimp [need]; omega
  -- Case A: 2*u ≤ k + 8 -> pairBag from 2*n1 + n2 ≥ 3*X.card - X.sum ≥ need.
  have hpair_case : 2 * X.count 1 + X.count 2 ≥ need →
      ∃ T U, X = T + U ∧ Pos T ∧ 1 ≤ T.sum ∧ T.sum ≤ k - 1 ∧
        k + 1 ≤ weight T + u ∧ weight T ≤ 2 * k - 1 := by
    intro hlin
    let n1 := X.count 1
    let n2 := X.count 2
    by_cases h1 : need ≤ n1
    · obtain ⟨U, eU⟩ := take_pair (a := need) (d := 0) h1 (Nat.zero_le _)
      exact ⟨pairBag need 0, U, eU, pairBag_pos _ _,
        by rw [pairBag_sum]; omega, by rw [pairBag_sum]; omega,
        by rw [pairBag_weight]; omega, by rw [pairBag_weight]; omega⟩
    · let a1 := n1
      let d1 := min n2 ((k - 1 - n1) / 2)
      have h1d : 1 ≤ a1 + 2 * d1 := by dsimp [a1, d1]; omega
      have hkd : a1 + 2 * d1 ≤ k - 1 := by dsimp [a1, d1]; omega
      have hwd : need ≤ 2 * a1 + 3 * d1 := by dsimp [a1, d1]; omega
      obtain ⟨U, eU⟩ := take_pair (a := a1) (d := d1) le_rfl (min_le_left _ _)
      exact ⟨pairBag a1 d1, U, eU, pairBag_pos _ _,
        by rw [pairBag_sum]; omega, by rw [pairBag_sum]; omega,
        by rw [pairBag_weight]; omega, by rw [pairBag_weight]; omega⟩
  have c12 := count_one_two_lb leg.pos
  by_cases hu_small : 2 * u ≤ k + 8
  · apply hpair_case
    rcases n_eq with ⟨hn, hs⟩ | ⟨hn, hs, hk⟩
    · have hsb : s = 2 * k + 2 + b := (Nat.sub_eq_iff_eq_add (by omega)).mp hn
      omega
    · subst k
      have hsb : s = 13 + b := (Nat.sub_eq_iff_eq_add (by omega)).mp hn
      omega
  -- Case B: k + 9 ≤ 2*u and u ≤ k - 2 (only possible for Family 2, since k = 5 gives k+9=14 > 2*3=6).
  have hfam2 : s = b + (2 * k + 2) ∧ s = 2 * b + 3 := by
    rcases n_eq with ⟨hn, hs⟩ | ⟨_, _, hk⟩
    · exact ⟨by omega, hs⟩
    · subst k; omega
  clear n_eq
  -- Greedy induction on `need - weight T` starting from T = 0.
  suffices hgrow : ∀ gap (T U : Bag), X = T + U → Pos T → T.sum ≤ k - 1 →
      need - weight T = gap →
      ∃ T' U', X = T' + U' ∧ Pos T' ∧ 1 ≤ T'.sum ∧ T'.sum ≤ k - 1 ∧
        need ≤ weight T' by
    obtain ⟨T', U', e, pT, ts1, tsk, wt⟩ := hgrow need 0 X (by simp) (by intro x hx; simp at hx) (by simp) (by simp [weight])
    exact ⟨T', U', e, pT, ts1, tsk, by dsimp [need] at wt; omega, by unfold weight; have := pT.le; omega⟩
  intro gap
  induction gap using Nat.strong_induction_on with
  | h gap ih =>
    intro T U e pT tsk hgap
    by_cases done : need ≤ weight T
    · have ts1 : 1 ≤ T.sum := by
        by_contra! z
        have hts0 : T.sum = 0 := by omega
        have := pT.le
        unfold weight at done; omega
      exact ⟨T, U, e, pT, ts1, tsk, done⟩
    have hw_lt : weight T < need := by omega
    by_cases ex : ∃ y ∈ U, T.sum + y ≤ k - 1
    · obtain ⟨y, hy, hsum_y⟩ := ex
      obtain ⟨U1, eU1⟩ := Multiset.exists_cons_of_mem hy
      have py := leg.pos y (by rw [e, eU1]; simp)
      have hnew_w : weight (y ::ₘ T) = weight T + y + 1 := weight_cons _ _
      have hlt : need - weight (y ::ₘ T) < gap := by
        rw [← hgap, hnew_w]
        exact Nat.sub_lt_sub_left hw_lt (by omega)
      exact ih (need - weight (y ::ₘ T)) hlt (y ::ₘ T) U1
        (by rw [e, eU1, Multiset.cons_add, Multiset.add_cons])
        (pos_cons.mpr ⟨py, pT⟩) (by rw [Multiset.sum_cons]; omega) rfl
    · push Not at ex
      by_cases hT0 : T = 0
      · subst T
        obtain ⟨x, hx, hxk⟩ := has_small
        rw [zero_add] at e; subst U
        have := ex x hx; simp at this; omega
      have hT_card_pos : 1 ≤ T.card := by
        by_contra! z; exact hT0 (Multiset.card_eq_zero.mp (by omega))
      have hT_le := pT.le
      have hT_w : T.sum + T.card < k + 1 - u := by
        unfold weight at hw_lt; exact hw_lt
      have hu_le_k : u ≤ k := by omega
      have hsub_eq : k + 1 - u = (k - u) + 1 := by
        have := Nat.succ_sub hu_le_k
        simpa [Nat.succ_eq_add_one] using this
      rw [hsub_eq] at hT_w
      have hT_le_ku : T.sum + T.card ≤ k - u := Nat.le_of_lt_succ hT_w
      have hT_sum_le : T.sum ≤ k - u - 1 :=
        Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hT_card_pos) hT_le_ku)
      have hT_card_le : 2 * T.card ≤ k - u := by unfold weight at hw_lt; omega
      have hU_ge : ∀ y ∈ U, u + 1 ≤ y := fun y hy => by have := ex y hy; omega
      have hU_sum := card_cost hU_ge
      have hX_split_s : X.sum = T.sum + U.sum := by rw [e, Multiset.sum_add]
      have hX_split_c : X.card = T.card + U.card := by rw [e, Multiset.card_add]
      have hU_card_lb : 2 * U.card ≥ 3 * k + 6 - u := by omega
      have hprod : (u + 1) * (3 * k + 6 - u) ≤ 2 * U.sum := by
        have := Nat.mul_le_mul_left (u + 1) hU_card_lb
        linarith
      -- Concave quadratic in u ∈ [(k+9)/2, k-2]: (u+1)(3k+6-u) > 8k ≥ 2*X.sum ≥ 2*U.sum.
      have hquad_pos : 8 * k < (u + 1) * (3 * k + 6 - u) := by
        have hlo : k + 9 ≤ 2 * u := by omega
        have hhi : u ≤ k - 2 := by omega
        have hz : (0 : ℤ) ≤ (2 * (u : ℤ) - (k : ℤ) - 9) * ((k : ℤ) - 2 - (u : ℤ)) :=
          mul_nonneg (by omega) (by omega)
        have hcast : ((8 * k : ℕ) : ℤ) < (((u + 1) * (3 * k + 6 - u) : ℕ) : ℤ) := by
          push_cast [show u ≤ 3 * k + 6 by omega]
          nlinarith
        exact_mod_cast hcast
      omega

/-- Kill Families 2 (`A = 5 × {k}, c = 3n - 3, n = 2k + 2`) and 3 (`A = 6 × {5}, c = 3n, n = 13, k = 5`). -/
lemma kill_family23 (w : WorstRaw c s P B) (cs : c + b = 2 * s) (hk5 : 5 ≤ k)
    (n_eq : s - b = 2 * k + 2 ∧ s = 2 * b + 3 ∨ s - b = 13 ∧ s = 2 * b ∧ k = 5)
    (width : Fits k P)
    (many : 2 ≤ units c B) (ha : A ∈ P) (hA_rep : ∃ r, 5 ≤ r ∧ A = Multiset.replicate r k)
    (hAs : A.sum = s + k - 1) (huA : units c A = k - 2)
    (yk : P.sum.count k ≤ P.sum.count 1) : False := by
  have hbest := w.worst.best
  have bad := w.worst.bad
  have lb := hbest.ok _ w.worst.mem
  have la := hbest.ok _ ha
  obtain ⟨r, hr5, hAeq⟩ := hA_rep
  have hkA : k ∈ A := by rw [hAeq]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  have hA1 : A.count 1 = 0 := by rw [hAeq, Multiset.count_replicate]; simp; omega
  have hAk : 5 ≤ A.count k := by rw [hAeq, Multiset.count_replicate_self]; exact hr5
  have ab : A ≠ B := by intro e; rw [e] at hAs; omega
  have swap_with_A : ∀ (X : Bag) (hX : X ∈ P) (hneA : X ≠ A) (T U : Bag),
      X = T + U → Pos T → 1 ≤ T.sum → T.sum ≤ k - 1 →
      k + 1 ≤ weight T + units c X → weight T ≤ 2 * k - 1 →
      Legal c (T + (A.erase k)) ∧ Legal c (k ::ₘ U) ∧
      (T + (A.erase k)).sum ≥ s ∧ (k ::ₘ U).sum = X.sum + (k - T.sum) := by
    intro X hX _ T U eX pT ts1 tsk wT1 wT2
    obtain ⟨V, eV⟩ := Multiset.exists_cons_of_mem hkA
    have hV : A.erase k = V := by rw [eV, Multiset.erase_cons_head]
    have lx := hbest.ok _ hX
    have pV : Pos V := (pos_cons.mp (eV ▸ la.pos : Pos (k ::ₘ V))).2
    have pU : Pos U := (pos_add.mp (eX ▸ lx.pos : Pos (T + U))).2
    have wV : weight A = weight V + k + 1 := by rw [eV, weight_cons]
    have wX : weight X = weight T + weight U := by rw [eX, weight_add]
    have sA : A.sum = k + V.sum := by rw [eV, Multiset.sum_cons]
    have sX : X.sum = T.sum + U.sum := by rw [eX, Multiset.sum_add]
    unfold units at huA wT1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hV]; exact ⟨pos_add.mpr ⟨pT, pV⟩, by rw [weight_add]; have := la.cap; omega⟩
    · exact ⟨pos_cons.mpr ⟨by omega, pU⟩, by rw [weight_cons]; have := lx.cap; omega⟩
    · rw [hV, Multiset.sum_add]; omega
    · rw [Multiset.sum_cons]; omega
  -- Case 1: B has an item ≤ k - 1 -> direct swap between B and A drops cost.
  by_cases b_small : ∃ x ∈ B, x ≤ k - 1
  · obtain ⟨T, U, eB, pT, ts1, tsk, wT1, wT2⟩ :=
      small_swap_bag lb k hk5 n_eq cs bad many b_small
    obtain ⟨lA', lB', hsA', hsB'⟩ := swap_with_A B w.worst.mem ab.symm T U eB pT ts1 tsk wT1 wT2
    obtain ⟨V, eV⟩ := Multiset.exists_cons_of_mem hkA
    have hV : A.erase k = V := by rw [eV, Multiset.erase_cons_head]
    obtain ⟨F, eF⟩ := Multiset.exists_cons_of_mem w.worst.mem
    obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem (show A ∈ F by
      rw [eF, Multiset.mem_cons] at ha; exact ha.resolve_left ab)
    have pool : P = B ::ₘ A ::ₘ W := by rw [eF, eW]
    let Q := (k ::ₘ U) ::ₘ (T + A.erase k) ::ₘ W
    have same : Q.sum = P.sum := by
      dsimp only [Q]
      rw [hV]
      simp only [pool, eB, eV, ← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]; ac_rfl
    have valid (Z) (hz : Z ∈ Q) : Legal c Z := by
      simp only [Q, Multiset.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact lB'
      · exact lA'
      · exact hbest.ok Z (by rw [pool]; simp [hz])
    have best := hbest.best Q (by simp [Q, pool]) same valid
    simp only [Q, pool, cost, Multiset.map_cons, Multiset.sum_cons, loss] at best hAs bad hsA' hsB'
    omega
  -- Case 2: all items of B equal k (since width k), so B.count 1 = 0 and uB ≥ 2k - 1 (or ≥ 9).
  push Not at b_small
  have hB1 : B.count 1 = 0 := by
    by_contra hne
    have := b_small 1 (Multiset.count_pos.mp (by omega)); omega
  have hB_ge : ∀ x ∈ B, k ≤ x := fun x hx => by have := b_small x hx; omega
  have hB_sum_ge : k * B.card ≤ B.sum := card_cost hB_ge
  have huB_big : 2 * k - 1 ≤ units c B ∨ (k = 5 ∧ 9 ≤ units c B) := by
    have := lb.cap
    unfold units weight at this ⊢
    rcases n_eq with ⟨hn, hs⟩ | ⟨hn, hs, hk⟩
    · left
      have hc4 : B.card ≤ 4 := by
        by_contra! h5
        have := Nat.mul_le_mul_left k h5; omega
      omega
    · right; subst k
      have hc5 : B.card ≤ 5 := by
        by_contra! h6
        have := Nat.mul_le_mul_left 5 h6; omega
      exact ⟨rfl, by omega⟩
  have huB2 : 2 ≤ units c B := by omega
  -- Pick D ∈ P with D.count k < D.count 1.
  obtain ⟨D, hd, hd_gt⟩ := count_one_gt_of_total (by omega : 2 ≤ k) yk ha hA1 (by omega)
  have dA : D ≠ A := by intro e; rw [e] at hd_gt; omega
  have dB : D ≠ B := by intro e; rw [e] at hd_gt; omega
  have ld := hbest.ok _ hd
  obtain ⟨D0, eD⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp (by omega : 0 < D.count 1))
  have pD0 : Pos D0 := (pos_cons.mp (eD ▸ ld.pos : Pos (1 ::ₘ D0))).2
  -- Subcase 2a: D.sum > s -> move {1} from D to B.
  by_cases dgt : s < D.sum
  · let B' := 1 ::ₘ B
    have wD : weight D = weight D0 + 1 + 1 := by rw [eD, weight_cons]
    have wB' : weight B' = weight B + 1 + 1 := weight_cons _ _
    have lB' : Legal c B' := ⟨pos_cons.mpr ⟨by omega, lb.pos⟩, by unfold units at huB2; have := lb.cap; omega⟩
    have lD0 : Legal c D0 := ⟨pD0, by have := ld.cap; omega⟩
    obtain ⟨F, eF⟩ := Multiset.exists_cons_of_mem w.worst.mem
    obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem (show D ∈ F by
      rw [eF, Multiset.mem_cons] at hd; exact hd.resolve_left dB)
    have pool : P = B ::ₘ D ::ₘ W := by rw [eF, eW]
    let Q := B' ::ₘ D0 ::ₘ W
    have same : Q.sum = P.sum := by
      simp only [Q, pool, B', eD, ← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]; ac_rfl
    have valid (Z) (hz : Z ∈ Q) : Legal c Z := by
      simp only [Q, Multiset.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact lB'
      · exact lD0
      · exact hbest.ok Z (by rw [pool]; simp [hz])
    have best := hbest.best Q (by simp [Q, pool]) same valid
    simp only [Q, pool, cost, Multiset.map_cons, Multiset.sum_cons, B', eD, loss] at best dgt bad
    omega
  -- Subcase 2b: D.sum ≤ s -> move {1} from D to B, making D0 bad with units c D0 ≥ 2 and an item ≤ k - 1.
  have hD0_bad : D0.sum < s := by rw [eD, Multiset.sum_cons] at dgt; omega
  have wD : weight D = weight D0 + 1 + 1 := by rw [eD, weight_cons]
  have lD0 : Legal c D0 := ⟨pD0, by have := ld.cap; omega⟩
  have huD0 : 2 ≤ units c D0 := by unfold units; have := ld.cap; omega
  have hD0_small : ∃ x ∈ D0, x ≤ k - 1 := by
    by_cases two1 : 2 ≤ D.count 1
    · have : 1 ≤ D0.count 1 := by rw [eD, Multiset.count_cons_self] at two1; omega
      exact ⟨1, Multiset.count_pos.mp this, by omega⟩
    · have hDk0 : D.count k = 0 := by omega
      have hD0_nz : 1 ≤ D0.card := by
        by_contra! z
        have hD0_e : D0 = 0 := Multiset.card_eq_zero.mp (by omega)
        have hD_sum1 : D.sum < s := by
          rw [eD, hD0_e, Multiset.sum_cons, Multiset.sum_zero]
          rcases n_eq with ⟨hn, hs⟩ | ⟨hn, hs, hk⟩ <;> omega
        have hB_nz : 1 ≤ B.card := by
          by_contra! bz
          have hB0 : B = 0 := Multiset.card_eq_zero.mp (by omega)
          obtain ⟨V, eV⟩ := Multiset.exists_cons_of_mem hkA
          have pV : Pos V := (pos_cons.mp (eV ▸ la.pos : Pos (k ::ₘ V))).2
          have lB' : Legal c {k} := ⟨fun x hx => by simp at hx; omega, by
            have := la.cap; rw [eV, weight_cons] at this; simp [weight]; omega⟩
          have lV : Legal c V := ⟨pV, by have := la.cap; rw [eV, weight_cons] at this; omega⟩
          obtain ⟨F, eF⟩ := Multiset.exists_cons_of_mem w.worst.mem
          obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem (show A ∈ F by
            rw [eF, Multiset.mem_cons] at ha; exact ha.resolve_left ab)
          have pool : P = B ::ₘ A ::ₘ W := by rw [eF, eW]
          let Q := ({k} : Bag) ::ₘ V ::ₘ W
          have same : Q.sum = P.sum := by
            simp only [Q, pool, hB0, eV, ← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]; ac_rfl
          have valid (Z) (hz : Z ∈ Q) : Legal c Z := by
            simp only [Q, Multiset.mem_cons] at hz
            rcases hz with rfl | rfl | hz
            · exact lB'
            · exact lV
            · exact hbest.ok Z (by rw [pool]; simp [hz])
          have best := hbest.best Q (by simp [Q, pool]) same valid
          simp only [Q, pool, cost, Multiset.map_cons, Multiset.sum_cons, hB0, eV, loss, Multiset.sum_zero, Multiset.sum_singleton] at best hAs
          omega
        have hm := w.worst.max P hbest rfl rfl D hd hD_sum1
        unfold units at hm
        rw [eD, hD0_e, weight_cons] at hm
        have := Nat.mul_le_mul_left k hB_nz
        unfold weight at hm; simp at hm; omega
      by_contra! all_big
      obtain ⟨x, T0, eT0, _⟩ := min_item hD0_nz
      have hx : x ∈ D0 := by rw [eT0]; simp
      have hxk : x ≤ k := inside width hd x (by rw [eD]; simp [hx])
      have hge := all_big x hx
      have hxe : x = k := by omega
      subst x
      have hc := Multiset.count_pos.mpr hx
      rw [eD, Multiset.count_cons_of_ne (by omega)] at hDk0; omega
  obtain ⟨T, U, eD0, pT, ts1, tsk, wT1, wT2⟩ :=
    small_swap_bag lD0 k hk5 n_eq cs hD0_bad huD0 hD0_small
  obtain ⟨V, eV⟩ := Multiset.exists_cons_of_mem hkA
  have pV : Pos V := (pos_cons.mp (eV ▸ la.pos : Pos (k ::ₘ V))).2
  have pU : Pos U := (pos_add.mp (eD0 ▸ pD0 : Pos (T + U))).2
  have wV : weight A = weight V + k + 1 := by rw [eV, weight_cons]
  have wD0 : weight D0 = weight T + weight U := by rw [eD0, weight_add]
  let B' := 1 ::ₘ B
  let A' := T + V
  let D' := k ::ₘ U
  unfold units at huB2 huA wT1
  have sD0 : D.sum = 1 + D0.sum := by rw [eD, Multiset.sum_cons]
  have sD0_eq : D0.sum = T.sum + U.sum := by rw [eD0, Multiset.sum_add]
  have sA_eq : A.sum = k + V.sum := by rw [eV, Multiset.sum_cons]
  have lB' : Legal c B' := ⟨pos_cons.mpr ⟨by omega, lb.pos⟩, by rw [weight_cons]; have := lb.cap; omega⟩
  have lA' : Legal c A' := ⟨pos_add.mpr ⟨pT, pV⟩, by rw [weight_add]; have := la.cap; omega⟩
  have lD' : Legal c D' := ⟨pos_cons.mpr ⟨by omega, pU⟩, by rw [weight_cons]; have := lD0.cap; omega⟩
  obtain ⟨F, eF⟩ := Multiset.exists_cons_of_mem w.worst.mem
  obtain ⟨G, eG⟩ := Multiset.exists_cons_of_mem (show A ∈ F by
    rw [eF, Multiset.mem_cons] at ha; exact ha.resolve_left ab)
  obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem (show D ∈ G by
    rw [eF, eG, Multiset.mem_cons, Multiset.mem_cons] at hd
    exact (hd.resolve_left dB).resolve_left dA)
  have pool : P = B ::ₘ A ::ₘ D ::ₘ W := by rw [eF, eG, eW]
  let Q := B' ::ₘ A' ::ₘ D' ::ₘ W
  have same : Q.sum = P.sum := by
    simp only [Q, pool, B', A', D', eD, eD0, eV, ← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]; ac_rfl
  have valid (Z) (hz : Z ∈ Q) : Legal c Z := by
    simp only [Q, Multiset.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | hz
    · exact lB'
    · exact lA'
    · exact lD'
    · exact hbest.ok Z (by rw [pool]; simp [hz])
  have best := hbest.best Q (by simp [Q, pool]) same valid
  simp only [Q, pool, cost, Multiset.map_cons, Multiset.sum_cons, B', A', D', loss, Multiset.sum_add] at best
  omega

/-- At `c ∈ {3n-1, 3n}` with `2K ≤ n`, `tight_of_ready` still holds whenever either `3 ≤ units c B`
or `1 ≤ B.count 1` (failing only when `units c B = 2` and `B.count 1 = 0`). -/
lemma exchange_tight_full (cs : c + b = 2 * s) (margin : 2 * b ≤ s)
    (kn : 2 * k + 2 + b ≤ s) (hn12 : 12 + b ≤ s)
    (width : Fits k P) (h : Best c s P) (hb : B ∈ P) (bad : B.sum < s)
    (many : 2 ≤ units c B) (not_exc : 3 ≤ units c B ∨ 1 ≤ B.count 1) :
    ∀ A ∈ P, Tight s A := by
  intro A ha p D eA
  subst A
  by_contra! big
  have legB := h.ok _ hb
  have legA := h.ok _ ha
  have ⟨pp, pD⟩ := pos_cons.mp legA.pos
  have pk : p ≤ k := inside width ha p (by simp)
  have hcapA := legA.cap
  rw [weight_cons] at hcapA
  let u := units c B
  have wu : weight B + u = c := Nat.add_sub_of_le legB.cap
  have hB_card : B.card + B.sum + u = c := by unfold weight at wu; omega
  have hQ_ex : ∃ Q R : Bag, B = Q + R ∧ Q.sum < p ∧ p + 1 ≤ weight Q + u ∧ weight Q ≤ p + 1 := by
    by_cases small_p : p + 1 ≤ u
    · exact ⟨0, B, by simp, by simp; omega, by simp [weight]; omega, by simp [weight]⟩
    let need := p + 1 - u
    have hneed_pos : 1 ≤ need := by dsimp [need]; omega
    have hB_le : B.sum ≤ s - 1 := by omega
    have c12 := count_one_two_lb legB.pos
    let n1 := B.count 1
    let n2 := B.count 2
    by_cases pair_ok : need ≤ 2 * n1 + n2
    · by_cases p2 : p = 2
      · have h1 : 1 ≤ n1 := by rcases not_exc with h3 | h1 <;> omega
        obtain ⟨R, eR⟩ := take_pair (a := 1) (d := 0) h1 (Nat.zero_le _)
        exact ⟨pairBag 1 0, R, eR, by rw [pairBag_sum]; omega,
          by rw [pairBag_weight]; omega, by rw [pairBag_weight]; omega⟩
      by_cases fit1 : need ≤ n1
      · let a0 := min need ((p + 1) / 2)
        obtain ⟨R, eR⟩ := take_pair (B := B) (a := a0) (d := 0) (by dsimp [a0]; omega) (Nat.zero_le _)
        exact ⟨pairBag a0 0, R, eR,
          by rw [pairBag_sum]; dsimp [a0]; omega,
          by rw [pairBag_weight]; dsimp [a0]; omega,
          by rw [pairBag_weight]; dsimp [a0]; omega⟩
      · by_cases p1 : p = 1
        · omega
        -- p ≥ 3, n1 < need ≤ p - 1. Take a1 = min n1 (need/2 + 1) ... wait: maximize wQ with a1+2*d1 ≤ p-1 and 2*a1+3*d1 ≤ p+1!
        let a1 := min n1 ((p - 1) / 2)
        let d_cap := min ((p - 1 - a1) / 2) ((p + 1 - 2 * a1) / 3)
        let d1 := min n2 d_cap
        by_cases hit : need ≤ 2 * a1 + 3 * d1
        · obtain ⟨R, eR⟩ := take_pair (a := a1) (d := d1) (min_le_left _ _) (min_le_left _ _)
          exact ⟨pairBag a1 d1, R, eR,
            by rw [pairBag_sum]; dsimp [a1, d1, d_cap]; omega,
            by rw [pairBag_weight]; omega,
            by rw [pairBag_weight]; dsimp [a1, d1, d_cap]; omega⟩
        · -- If d1 < d_cap, then d1 = n2 and since n1 ≥ a1 we try bumping a1 up to n1.
          by_cases n1_big : (p - 1) / 2 < n1
          · let a2 := min n1 ((p + 1) / 2)
            obtain ⟨R, eR⟩ := take_pair (a := a2) (d := 0) (min_le_left _ _) (Nat.zero_le _)
            exact ⟨pairBag a2 0, R, eR,
              by rw [pairBag_sum]; dsimp [a2]; omega,
              by rw [pairBag_weight]; dsimp [a2]; omega,
              by rw [pairBag_weight]; dsimp [a2]; omega⟩
          · -- n1 ≤ (p-1)/2, so a1 = n1, d1 = d_cap < n2 => 2*n1 + 3*d_cap ≥ p - 1 ≥ need!
            have : need ≤ 2 * a1 + 3 * d1 := by
              dsimp [a1, d1, d_cap]
              rw [min_eq_left (by omega)]
              by_cases hdn : n2 ≤ min ((p - 1 - n1) / 2) ((p + 1 - 2 * n1) / 3)
              · rw [min_eq_left hdn]; omega
              · rw [min_eq_right (by omega)]; omega
            exact absurd this hit
    · -- Now 2*n1 + n2 < need = p + 1 - u, which forces u huge! Use greedy subbag induction.
      suffices hgrow : ∀ gap (T R : Bag), B = T + R → Pos T → weight T ≤ p + 1 →
          T.sum < p → need - weight T = gap →
          ∃ Q R', B = Q + R' ∧ Q.sum < p ∧ need ≤ weight Q ∧ weight Q ≤ p + 1 by
        obtain ⟨Q, R', e, sq, w1, w2⟩ := hgrow need 0 B (by simp) (by intro x hx; simp at hx)
          (by simp [weight]) (by simp; omega) (by simp [weight])
        exact ⟨Q, R', e, sq, by dsimp [need] at w1; omega, w2⟩
      intro gap
      induction gap using Nat.strong_induction_on with
      | h gap ih =>
        intro T R e pT wT sT hgap
        by_cases done : need ≤ weight T
        · exact ⟨T, R, e, sT, done, wT⟩
        have hw_lt : weight T < need := by omega
        by_cases hT0 : T = 0
        · by_cases ex : ∃ y ∈ R, y < p
          · obtain ⟨y, hy, hyp⟩ := ex
            obtain ⟨R1, eR1⟩ := Multiset.exists_cons_of_mem hy
            have py := legB.pos y (by rw [e, eR1]; simp)
            have hlt : need - weight {y} < gap := by
              rw [hT0] at hgap; simp [weight] at hgap ⊢; omega
            exact ih (need - weight {y}) hlt {y} R1
              (by rw [e, eR1, hT0]; simp [Multiset.singleton_add])
              (fun x hx => by simp at hx; omega)
              (by simp [weight]; omega) (by simp; omega) rfl
          · push Not at ex
            have hR_ge : p * B.card ≤ B.sum := by
              rw [hT0, zero_add] at e; subst R; exact card_cost ex
            have hn_eq : s = (s - b) + b := by omega
            have hbc : B.card + B.sum + u = 2 * s - b := by omega
            have h2u : 2 * u + p ≥ (s - b) + 4 := by omega
            have hup : u ≤ p := by omega
            by_cases hp2 : p = 2
            · subst p
              have h1 : 1 ≤ n1 := by rcases not_exc with h3 | h1 <;> omega
              rw [hT0, zero_add] at e; subst R
              have := ex 1 (Multiset.count_pos.mp h1); omega
            · have hz : (0 : ℤ) ≤ ((p : ℤ) - 3) * (((s - b) : ℤ) - 2 - (p : ℤ)) :=
                mul_nonneg (by omega) (by omega)
              have hc : (s : ℤ) ≤ ((p * B.card : ℕ) : ℤ) := by
                push_cast
                have h2uZ : 2 * (u : ℤ) + (p : ℤ) ≥ ((s - b : ℕ) : ℤ) + 4 := by exact_mod_cast h2u
                have hbcZ : (B.card : ℤ) + (B.sum : ℤ) + (u : ℤ) = 2 * (s : ℤ) - (b : ℤ) := by omega
                have hupZ : (u : ℤ) ≤ (p : ℤ) := by exact_mod_cast hup
                have hsbZ : (s : ℤ) = ((s - b : ℕ) : ℤ) + (b : ℤ) := by exact_mod_cast hn_eq
                have hBsumZ : (B.sum : ℤ) ≤ (s : ℤ) - 1 := by omega
                have hmbZ : 2 * (b : ℤ) ≤ (s : ℤ) := by omega
                have hknZ : 2 * (p : ℤ) + 2 ≤ ((s - b : ℕ) : ℤ) := by omega
                have hhnZ : 12 ≤ ((s - b : ℕ) : ℤ) := by omega
                nlinarith only [hz, h2uZ, hbcZ, hupZ, hsbZ, hBsumZ, hmbZ, hknZ, hhnZ]
              have : s ≤ p * B.card := by exact_mod_cast hc
              omega
        · by_cases ex : ∃ y ∈ R, y + weight T ≤ p
          · obtain ⟨y, hy, hyp⟩ := ex
            obtain ⟨R1, eR1⟩ := Multiset.exists_cons_of_mem hy
            have py := legB.pos y (by rw [e, eR1]; simp)
            have hT_card : 1 ≤ T.card := by
              by_contra! z; exact hT0 (Multiset.card_eq_zero.mp (by omega))
            have hnew_w : weight (y ::ₘ T) = weight T + y + 1 := weight_cons _ _
            exact ih (need - weight (y ::ₘ T)) (by omega) (y ::ₘ T) R1
              (by rw [e, eR1, Multiset.cons_add, Multiset.add_cons])
              (pos_cons.mpr ⟨py, pT⟩) (by omega)
              (by rw [Multiset.sum_cons]; unfold weight at hyp; omega) rfl
          · push Not at ex
            have hR_ge : (u + 1) * R.card ≤ R.sum :=
              card_cost (fun y hy => by have := ex y hy; omega)
            have hT_le := pT.le
            have hsplit_s : B.sum = T.sum + R.sum := by rw [e, Multiset.sum_add]
            have hsplit_c : B.card = T.card + R.card := by rw [e, Multiset.card_add]
            have hR_lb : 2 * (s - b) + 2 - p - u ≤ 2 * R.card := by
              unfold weight at hw_lt; omega
            have hquad : 2 * s < (u + 1) * (2 * (s - b) + 2 - p - u) := by
              have h2u : 2 * u + p ≥ (s - b) + 4 := by omega
              have hup : u ≤ p := by omega
              have hkn' : 2 * p + 2 ≤ s - b := by omega
              have hz : (0 : ℤ) ≤ (2 * (u : ℤ) + (p : ℤ) - ((s - b : ℕ) : ℤ) - 4) * ((p : ℤ) - (u : ℤ)) :=
                mul_nonneg (by omega) (by omega)
              have hcast : ((2 * s : ℕ) : ℤ) < (((u + 1) * (2 * (s - b) + 2 - p - u) : ℕ) : ℤ) := by
                push_cast [show p ≤ 2 * (s - b) + 2 by omega, show u ≤ 2 * (s - b) + 2 - p by omega]
                have h2uZ : 2 * (u : ℤ) + (p : ℤ) ≥ ((s - b : ℕ) : ℤ) + 4 := by exact_mod_cast h2u
                have hupZ : (u : ℤ) ≤ (p : ℤ) := by exact_mod_cast hup
                have hknZ : 2 * (p : ℤ) + 2 ≤ ((s - b : ℕ) : ℤ) := by exact_mod_cast hkn'
                have hsbZ : (s : ℤ) ≤ 2 * ((s - b : ℕ) : ℤ) := by omega
                have hhnZ : 12 ≤ ((s - b : ℕ) : ℤ) := by omega
                nlinarith only [hz, h2uZ, hupZ, hknZ, hsbZ, hhnZ]
              exact_mod_cast hcast
            have hmul := Nat.mul_le_mul_left (u + 1) hR_lb
            have h2R : (u + 1) * (2 * R.card) ≤ 2 * R.sum := by linarith
            omega
  obtain ⟨Q, R, eB, sq, w1, w2⟩ := hQ_ex
  have pQ : Pos Q := (pos_add.mp (eB ▸ legB.pos : Pos (Q + R))).1
  have pR : Pos R := (pos_add.mp (eB ▸ legB.pos : Pos (Q + R))).2
  have wB : weight B = weight Q + weight R := by rw [eB, weight_add]
  have lB' : Legal c (p ::ₘ R) := ⟨pos_cons.mpr ⟨pp, pR⟩, by rw [weight_cons]; omega⟩
  have lA' : Legal c (Q + D) := ⟨pos_add.mpr ⟨pQ, pD⟩, by rw [weight_add]; omega⟩
  have neq : p ::ₘ D ≠ B := by intro eu; rw [← eu, Multiset.sum_cons] at bad; omega
  obtain ⟨F, eF⟩ := Multiset.exists_cons_of_mem hb
  obtain ⟨G, eG⟩ := Multiset.exists_cons_of_mem (show p ::ₘ D ∈ F by
    rw [eF, Multiset.mem_cons] at ha; exact ha.resolve_left neq)
  have pool : P = B ::ₘ (p ::ₘ D) ::ₘ G := by rw [eF, eG]
  let P' := (p ::ₘ R) ::ₘ (Q + D) ::ₘ G
  have same : P'.sum = P.sum := by
    simp only [P', pool, eB, ← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]; ac_rfl
  have valid (X) (hx : X ∈ P') : Legal c X := by
    simp only [P', Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact lB'
    · exact lA'
    · exact h.ok X (by rw [pool]; simp [hx])
  have best := h.best P' (by simp [P', pool]) same valid
  simp only [P', pool, cost, Multiset.map_cons, Multiset.sum_cons, eB, Multiset.sum_add, loss] at best bad big sq
  omega

/-- Kill Case C (`c ∈ {3n-1, 3n}`, `units c B = 2`, `B.count 1 = 0`, `A` over-average). -/
lemma kill_caseC (w : WorstRaw c s P B) (cs : c + b = 2 * s) (margin : 2 * b ≤ s)
    (ds : s ≤ 2 * b + 1) (kn : 2 * k + 2 + b ≤ s) (hk5 : 5 ≤ k) (hn12 : 12 + b ≤ s)
    (width : Fits k P) (ha : A ∈ P) (hover : s + units c A < A.sum)
    (huB2 : units c B = 2) (hB1 : B.count 1 = 0)
    (y23 : P.sum.count 2 ≤ P.sum.count 1) : False := by
  have hbest := w.worst.best
  have bad := w.worst.bad
  have lb := hbest.ok _ w.worst.mem
  have la := hbest.ok _ ha
  have ab : A ≠ B := by intro e; rw [e] at hover; omega
  have hB_ge2 : ∀ x ∈ B, 2 ≤ x := fun x hx => by
    have := lb.pos x hx
    have : x ≠ 1 := by intro e; subst x; have := Multiset.count_pos.mpr hx; omega
    omega
  have hB2_sum := card_cost hB_ge2
  have hB_cap := lb.cap
  have hB_sum : B.sum = s - 1 := by unfold units weight at huB2 hB_cap; omega
  have hB_aux : ∀ X : Bag, (∀ x ∈ X, 2 ≤ x) → 3 * X.card ≤ X.sum + X.count 2 := by
    intro X hX
    induction X using Multiset.induction_on with
    | empty => simp
    | cons x X ih =>
      have hx := hX x (by simp)
      have hih := ih (fun y hy => hX y (by simp [hy]))
      rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]; split_ifs <;> omega
  have hB_cnt2 : s - b - 3 ≤ B.count 2 := by
    have := hB_aux B hB_ge2; unfold units weight at huB2; omega
  -- If 1 ∈ A, move {1} from A to B directly!
  by_cases a1 : 1 ∈ A
  · obtain ⟨V, eA⟩ := Multiset.exists_cons_of_mem a1
    have pV : Pos V := (pos_cons.mp (eA ▸ la.pos : Pos (1 ::ₘ V))).2
    have wA : weight A = weight V + 1 + 1 := by rw [eA, weight_cons]
    let B' := 1 ::ₘ B
    have lB' : Legal c B' := ⟨pos_cons.mpr ⟨by omega, lb.pos⟩, by rw [weight_cons]; unfold units at huB2; omega⟩
    have lV : Legal c V := ⟨pV, by have := la.cap; omega⟩
    obtain ⟨F, eF⟩ := Multiset.exists_cons_of_mem w.worst.mem
    obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem (show A ∈ F by
      rw [eF, Multiset.mem_cons] at ha; exact ha.resolve_left ab)
    have pool : P = B ::ₘ A ::ₘ W := by rw [eF, eW]
    let Q := B' ::ₘ V ::ₘ W
    have same : Q.sum = P.sum := by
      simp only [Q, pool, B', eA, ← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]; ac_rfl
    have valid (X) (hx : X ∈ Q) : Legal c X := by
      simp only [Q, Multiset.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact lB'
      · exact lV
      · exact hbest.ok X (by rw [pool]; simp [hx])
    have best := hbest.best Q (by simp [Q, pool]) same valid
    simp only [Q, pool, cost, Multiset.map_cons, Multiset.sum_cons, B', eA, loss] at best hover bad
    omega
  -- Now A.count 1 = 0
  have hA1 : A.count 1 = 0 := by
    by_contra hne; exact a1 (Multiset.count_pos.mp (by omega))
  -- If A.count 2 ≥ k / 2 + 2, reuse kill_family1!
  by_cases a2_big : k / 2 + 2 ≤ A.count 2
  · exact kill_family1 w cs margin kn hn12 (by omega) width (by omega) ha hover hA1 a2_big y23
  -- If A.sum = s + 1, then uA = 0 and A.count 2 ≥ n - 4 ≥ k/2 + 2, contradiction!
  have hA_ge2 : ∀ x ∈ A, 2 ≤ x := fun x hx => by
    have := la.pos x hx
    have : x ≠ 1 := by intro e; subst x; exact a1 hx
    omega
  have hA_cap := la.cap
  have hA_δ : s + 2 ≤ A.sum := by
    by_contra! h1
    have := hB_aux A hA_ge2
    unfold units weight at hover hA_cap; omega
  let δ := A.sum - s
  -- Pick q ∈ A with q ≥ 3 (must exist since A.sum = s + δ ≥ 2n + 1 and A.card ≤ n - 2).
  have exq : ∃ q ∈ A, 3 ≤ q := by
    by_contra! all2
    have : A.sum ≤ 2 * A.card := by
      have aux : ∀ X : Bag, (∀ x ∈ X, x ≤ 2) → X.sum ≤ 2 * X.card := by
        intro X hX; induction X using Multiset.induction_on with
        | empty => simp
        | cons x X ih =>
          have := hX x (by simp); have := ih (fun y hy => hX y (by simp [hy]))
          rw [Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]; omega
      exact aux A (fun x hx => by have := all2 x hx; omega)
    unfold weight at hA_cap; omega
  have swap_q : ∀ q ∈ A, 3 ≤ q → q - 2 * ((q + 1) / 3) ≤ δ → False := by
    intro q hqA hq3 hgap
    let t := (q + 1) / 3
    have hqk : q ≤ k := inside width ha q hqA
    have ht_fit : t ≤ B.count 2 := by dsimp [t]; omega
    have hw_win : 3 * t ≤ q + 1 ∧ q ≤ 3 * t + 1 := by dsimp [t]; omega
    have hsq_pos : 1 ≤ q - 2 * t := by dsimp [t]; omega
    obtain ⟨U, eB⟩ := take_rep ht_fit
    obtain ⟨V, eA⟩ := Multiset.exists_cons_of_mem hqA
    let B' := q ::ₘ U
    let A' := Multiset.replicate t 2 + V
    have hrc : (Multiset.replicate t 2).card = t := by simp
    have hrs : (Multiset.replicate t 2).sum = 2 * t := by simp [mul_comm]
    have hrw : weight (Multiset.replicate t 2) = 3 * t := by unfold weight; rw [hrs, hrc]; omega
    have hrp : Pos (Multiset.replicate t 2) := fun x hx => by rw [Multiset.mem_replicate] at hx; omega
    have wB : weight B = 3 * t + weight U := by rw [eB, weight_add, hrw]
    have wA : weight A = weight V + q + 1 := by rw [eA, weight_cons]
    have pU : Pos U := (pos_add.mp (eB ▸ lb.pos : Pos (Multiset.replicate t 2 + U))).2
    have pV : Pos V := (pos_cons.mp (eA ▸ la.pos : Pos (q ::ₘ V))).2
    have lB' : Legal c B' := ⟨pos_cons.mpr ⟨by omega, pU⟩, by rw [weight_cons]; unfold units at huB2; omega⟩
    have lA' : Legal c A' := ⟨pos_add.mpr ⟨hrp, pV⟩, by rw [weight_add, hrw]; omega⟩
    obtain ⟨F, eF⟩ := Multiset.exists_cons_of_mem w.worst.mem
    obtain ⟨W, eW⟩ := Multiset.exists_cons_of_mem (show A ∈ F by
      rw [eF, Multiset.mem_cons] at ha; exact ha.resolve_left ab)
    have pool : P = B ::ₘ A ::ₘ W := by rw [eF, eW]
    let Q := B' ::ₘ A' ::ₘ W
    have same : Q.sum = P.sum := by
      simp only [Q, pool, B', A', eB, eA, ← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]; ac_rfl
    have valid (X) (hx : X ∈ Q) : Legal c X := by
      simp only [Q, Multiset.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact lB'
      · exact lA'
      · exact hbest.ok X (by rw [pool]; simp [hx])
    have hB_eq : B.sum = 2 * t + U.sum := by rw [eB, Multiset.sum_add, hrs]
    have hB'_eq : B'.sum = q + U.sum := Multiset.sum_cons _ _
    have hA_eq : A.sum = q + V.sum := by rw [eA, Multiset.sum_cons]
    have hA'_eq : A'.sum = 2 * t + V.sum := by dsimp [A']; rw [Multiset.sum_add, hrs]
    have best := hbest.best Q (by simp [Q, pool]) same valid
    simp only [Q, pool, cost, Multiset.map_cons, Multiset.sum_cons, loss] at best
    omega
  by_cases small_q : ∃ q ∈ A, 3 ≤ q ∧ q ≤ 6
  · obtain ⟨q, hqA, hq3, hq6⟩ := small_q
    exact swap_q q hqA hq3 (by dsimp [δ]; omega)
  · push Not at small_q
    obtain ⟨q, hqA, hq3⟩ := exq
    have hq7 : 7 ≤ q := small_q q hqA hq3
    have hqk : q ≤ k := inside width ha q hqA
    have hA_lb : 7 * A.card ≤ A.sum + 5 * A.count 2 := by
      have aux : ∀ X : Bag, (∀ x ∈ X, x = 2 ∨ 7 ≤ x) → 7 * X.card ≤ X.sum + 5 * X.count 2 := by
        intro X hX; induction X using Multiset.induction_on with
        | empty => simp
        | cons x X ih =>
          have hx := hX x (by simp)
          have hih := ih (fun y hy => hX y (by simp [hy]))
          rw [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons]
          split_ifs <;> rcases hx with rfl | hx <;> omega
      exact aux A (fun x hx => by
        have := hA_ge2 x hx
        by_cases h2 : x = 2
        · left; exact h2
        · right; exact small_q x hx (by omega))
    have hgap : q - 2 * ((q + 1) / 3) ≤ δ := by
      have hAc : A.card + δ + units c A = s - b := by unfold units weight at hA_cap ⊢; omega
      have hqk_lb : 7 ≤ k := by omega
      have hsb_16 : 16 + b ≤ s := by omega
      have ha2_ub : 2 * A.count 2 ≤ k + 2 := by omega
      have hδ_le : units c A + 1 ≤ δ := by dsimp [δ]; omega
      have hδ6 : s - b + 6 ≤ 6 * δ := by omega
      omega
    exact swap_q q hqA hq3 hgap

lemma no_regular_full (pc : 1 ≤ b) (cs : c + b = 2 * s) (margin : 2 * b ≤ s)
    (kn : 2 * k + 2 + b ≤ s) (hk5 : 5 ≤ k) (hn12 : 12 + b ≤ s)
    (width : Fits k P) (w : WorstRaw c s P B)
    (avg : (6 * s - 2 * b) * P.card ≤ charge raw P.sum)
    (y23 : P.sum.count 2 ≤ P.sum.count 1)
    (yk : P.sum.count k ≤ P.sum.count 1)
    (many : 2 ≤ units c B) : False := by
  have hbest := w.worst.best
  have cheap : charge raw B < 6 * s - 2 * b := by
    have := (hbest.ok _ w.worst.mem).cap
    have := w.worst.bad
    rw [raw_total]; unfold weight at *; omega
  obtain ⟨A, ha, over⟩ := average avg w.worst.mem cheap
  by_cases exc : s ≤ 2 * b + 1 ∧ units c B = 2 ∧ B.count 1 = 0
  · exact kill_caseC w cs margin exc.1 kn hk5 hn12 width ha
      ((raw_eq_excess cs (hbest.ok _ ha)).mp over) exc.2.1 exc.2.2 y23
  have tight : Tight s A := by
    by_cases hlt : 2 * b + 2 ≤ s
    · have n : c - (c - s) = s := by omega
      have step := tight_of_ready (c := c) (n := c - s) (B := B) (P := P)
        (by rwa [n]) w.worst.mem (by have := w.worst.bad; rwa [n]) (by omega)
        (.inl ⟨by omega, many⟩) A ha
      rwa [n] at step
    · have not_exc : 3 ≤ units c B ∨ 1 ≤ B.count 1 := by omega
      exact exchange_tight_full cs margin kn hn12 width hbest w.worst.mem w.worst.bad many not_exc A ha
  rcases raw_cap_cases (hbest.ok _ ha).pos (by have := (hbest.ok _ ha).cap; omega)
      tight cs kn margin hk5 hn12 (inside width ha) over with
    ⟨ds, huA, hAs, hAc, hall, hcnt2⟩ | ⟨hs, hn, hrep⟩ | ⟨hs, hn, hk, hrep⟩
  · have hA1 : A.count 1 = 0 := by
      by_contra hne; have := hall 1 (Multiset.count_pos.mp (by omega)); omega
    exact kill_family1 w cs margin kn hn12 ds width many ha
      (by omega) hA1 (by omega) y23
  · have hAs : A.sum = s + k - 1 := by rw [hrep]; simp; omega
    have huA : units c A = k - 2 := by rw [hrep]; unfold units weight; simp; omega
    exact kill_family23 w cs hk5 (.inl ⟨hn, hs⟩) width many ha ⟨5, le_rfl, hrep⟩ hAs huA yk
  · subst k
    have hAs : A.sum = s + 5 - 1 := by rw [hrep]; simp; omega
    have huA : units c A = 5 - 2 := by rw [hrep]; unfold units weight; simp; omega
    exact kill_family23 w cs hk5 (.inr ⟨hn, hs, rfl⟩) width many ha ⟨6, by omega, hrep⟩ hAs huA yk

lemma exchange_donor_tie (h : Worst c s P B) (cs : c + b = 2 * s) (few : units c B ≤ 1)
    (don : p ::ₘ R ∈ P) (pp : 2 ≤ p) (budget : b ≤ surplus R)
    (split : B = T + U) (pt : Pos T)
    (wB : p + 1 ≤ weight T + units c B)
    (wD : units c B + weight T < p + 1 + units c (p ::ₘ R))
    (_lt : T.sum < p) (dlt : R.sum + T.sum < s) (dge : B.sum ≤ R.sum + T.sum)
    (dsum : s ≤ p + R.sum) : False := by
  have pb := h.best.ok _ h.mem
  have pd := h.best.ok _ don
  have cap := pb.cap
  have lim := pd.cap
  have po := pb.pos
  rw [split, pos_add] at po
  let B' := p ::ₘ U
  let D' := T + R
  have w : weight B = weight T + weight U := by rw [split, weight_add]
  have d : weight D' = weight T + weight R := weight_add _ _
  have w' : weight B' = weight U + p + 1 := weight_cons _ _
  unfold units at wB wD
  rw [weight_cons] at lim wD
  have lp : Legal c B' := ⟨pos_cons.mpr ⟨by omega, po.2⟩, by omega⟩
  have ld : Legal c D' := ⟨pos_add.mpr ⟨pt, (pos_cons.mp pd.pos).2⟩, by omega⟩
  have bd := not_same h cs few don pp budget
  obtain ⟨F, ef⟩ := Multiset.exists_cons_of_mem h.mem
  obtain ⟨W, ew⟩ := Multiset.exists_cons_of_mem (show p ::ₘ R ∈ F by
    rw [ef, Multiset.mem_cons] at don; exact don.resolve_left bd.symm)
  have pool : P = B ::ₘ (p ::ₘ R) ::ₘ W := by rw [ef, ew]
  let Q := B' ::ₘ D' ::ₘ W
  have card : Q.card = P.card := by simp [Q, pool]
  have same : Q.sum = P.sum := by
    simp only [Q, pool, B', D', split, ← Multiset.singleton_add, Multiset.sum_add, Multiset.sum_singleton]; ac_rfl
  have valid (X) (hx : X ∈ Q) : Legal c X := by
    simp only [Q, Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact lp
    · exact ld
    · exact h.best.ok X (by rw [pool]; simp [hx])
  have smB : B.sum = T.sum + U.sum := by rw [split, Multiset.sum_add]
  have smD : D'.sum = T.sum + R.sum := Multiset.sum_add _ _
  have smB' : B'.sum = p + U.sum := Multiset.sum_cons _ _
  have bad := h.bad
  have cost_le : cost s Q ≤ cost s P := by
    have left : cost s P = loss s B + loss s (p ::ₘ R) + cost s W := by
      simp [cost, pool, add_assoc]
    have right : cost s Q = loss s B' + loss s D' + cost s W := by
      simp [cost, Q, add_assoc]
    unfold loss at left right
    rw [Multiset.sum_cons (a := p) (s := R)] at left
    omega
  have bq : Best c s Q := ⟨valid, fun Z cz sz gz =>
    cost_le.trans (h.best.best Z (cz.trans card) (sz.trans same) gz)⟩
  have max := h.max Q bq card same D' (by simp [Q]) (by omega)
  unfold units at max
  omega

lemma rigid_full (h : Worst c s P B) (margin : 2 * b ≤ s) (kn : 2 * k + 2 + b ≤ s)
    (cs : c + b = 2 * s) (few : units c B ≤ 1) (don : p ::ₘ R ∈ P)
    (pp : 2 ≤ p) (pk : p ≤ k) (budget : b ≤ surplus R) :
    units c B = 0 ∧ units c (p ::ₘ R) = 0 ∧ p % 2 = 0 ∧ s ≤ R.sum + p / 2 ∧
      (p = 2 ∨ B.count 2 = 0) := by
  let u := units c B
  let t := units c (p ::ₘ R)
  let n1 := B.count 1
  let n2 := B.count 2
  have lb := h.best.ok _ h.mem
  have ld := h.best.ok _ don
  have bad := h.bad
  have wb : weight B + u = c := Nat.add_sub_of_le lb.cap
  have wd : weight R + p + 1 + t = c := by
    have := ld.cap; rw [← weight_cons]; exact Nat.add_sub_of_le this
  have pr := (pos_cons.mp ld.pos).2.le
  have rs : 2 * s ≤ 2 * R.sum + p + 1 + t := by
    unfold surplus at budget; unfold weight at wd; omega
  have c1 := count_one_lb lb.pos
  have c12 := count_one_two_lb lb.pos
  have hn1 : 1 ≤ n1 := by unfold weight at wb; change 1 ≤ B.count 1; omega
  have hn1_u0 : u = 0 → 3 ≤ n1 := by intro hu; unfold weight at wb; change 3 ≤ B.count 1; omega
  have h12 : 2 * p + 6 ≤ 2 * n1 + n2 + 3 * u := by
    unfold weight at wb; change 2 * p + 6 ≤ 2 * B.count 1 + B.count 2 + 3 * u; omega
  have kill_strict (a d : ℕ) (ha : a ≤ n1) (hd : d ≤ n2)
      (wB : p + 1 ≤ 2 * a + 3 * d + u) (wD : 2 * a + 3 * d ≤ p + 1 + t)
      (lt : a + 2 * d < p) (sav : s ≤ R.sum + (a + 2 * d)) : False := by
    obtain ⟨U, sp⟩ := take_pair ha hd
    exact exchange_strict h cs few don pp budget sp (pairBag_pos a d)
      (by rwa [pairBag_weight]) (by rwa [pairBag_weight])
      (by rwa [pairBag_sum]) (by rwa [pairBag_sum])
  have kill_tie (a d : ℕ) (ha : a ≤ n1) (hd : d ≤ n2)
      (wB : p + 2 ≤ 2 * a + 3 * d) (wD : 2 * a + 3 * d ≤ p + 1 + t)
      (eqs : a + 2 * d = p) : False := by
    obtain ⟨U, sp⟩ := take_pair ha hd
    exact exchange_tie h cs few don pp budget sp (pairBag_pos a d)
      (by rwa [pairBag_weight]) (by rwa [pairBag_weight])
      (by rwa [pairBag_sum])
  have kill_donor (a d : ℕ) (ha : a ≤ n1) (hd : d ≤ n2)
      (wB : p + 1 ≤ 2 * a + 3 * d + u) (wD : u + (2 * a + 3 * d) < p + 1 + t)
      (lt : a + 2 * d < p) (dlt : R.sum + (a + 2 * d) < s)
      (dge : B.sum ≤ R.sum + (a + 2 * d)) (dsum : s ≤ p + R.sum) : False := by
    obtain ⟨U, sp⟩ := take_pair ha hd
    exact exchange_donor_tie h cs few don pp budget sp (pairBag_pos a d)
      (by rwa [pairBag_weight]) (by rwa [pairBag_weight])
      (by rwa [pairBag_sum]) (by rwa [pairBag_sum]) (by rwa [pairBag_sum]) dsum
  -- Case 1: t + 1 ≥ p
  by_cases bigt : p ≤ t + 1
  · by_cases fit1 : p ≤ n1
    · exact (kill_tie p 0 fit1 (Nat.zero_le _) (by omega) (by omega) (by omega)).elim
    by_cases p2 : p = 2
    · -- Only possible with n1 = 1, u = 1, B.sum = s - 1, t ≥ 1.
      have hu1 : u = 1 := by
        by_contra h0; have := hn1_u0 (by omega); omega
      have hBsum : B.sum = s - 1 := by unfold weight at wb; omega
      have hDsum : s ≤ p + R.sum := by
        by_contra! hdl
        have hm := h.max P h.best rfl rfl (p ::ₘ R) don (by rw [Multiset.sum_cons]; omega)
        change t ≤ u at hm
        omega
      by_cases sav : s ≤ R.sum + 1
      · exact (kill_strict 1 0 hn1 (Nat.zero_le _) (by omega) (by omega) (by omega) sav).elim
      · exact (kill_donor 1 0 hn1 (Nat.zero_le _) (by omega) (by omega) (by omega) (by omega) (by omega) hDsum).elim
    · let d := (p - n1 + 1) / 2
      let a := p - 2 * d
      exact (kill_tie a d (by dsimp [a, d]; omega) (by dsimp [d]; omega)
        (by dsimp [a, d]; omega) (by dsimp [a, d]; omega) (by dsimp [a, d]; omega)).elim
  -- Now t + 1 < p
  let w := p + 1 + t
  -- Case 2: w ≤ 2 * n1
  by_cases plenty : w ≤ 2 * n1
  · by_cases rigid : u = 0 ∧ t = 0 ∧ p % 2 = 0
    · obtain ⟨hu, ht, hev⟩ := rigid
      refine ⟨hu, ht, hev, by omega, ?_⟩
      by_contra! both
      have hp4 : 4 ≤ p := by omega
      have hn2 : 1 ≤ n2 := by omega
      exact kill_strict (p / 2 - 1) 1 (by omega) hn2 (by omega) (by omega) (by omega) (by omega)
    · let a := w / 2
      exact (kill_strict a 0 (by dsimp [a]; omega) (Nat.zero_le _)
        (by dsimp [a, w]; omega) (by dsimp [a, w]; omega)
        (by dsimp [a, w]; omega) (by dsimp [a, w]; omega)).elim
  -- Case 3: 2 * n1 < w and t + 1 < p
  let q := (w - 2 * n1) / 3
  let r := (w - 2 * n1) % 3
  have hr : r < 3 := Nat.mod_lt _ (by omega)
  let a0 := if r ≤ n1 then n1 - r else 0
  let d0 := if r ≤ n1 then q + r else q + 1
  have hwd0 : w ≤ 2 * a0 + 3 * d0 + u ∧ 2 * a0 + 3 * d0 ≤ w := by
    dsimp [a0, d0, q, r]
    split_ifs with h
    · omega
    · have : n1 = 1 ∧ r = 2 := by omega
      have hu1 : u = 1 := by
        by_contra h0; have := hn1_u0 (by omega); omega
      omega
  have h3d0 : 3 * d0 ≤ w - 2 * n1 + 4 := by dsimp [d0, q, r]; split_ifs <;> omega
  have ha0 : a0 ≤ n1 := by dsimp [a0]; split_ifs <;> omega
  have hd0 : d0 ≤ n2 := by
    by_cases h1 : r ≤ n1
    · dsimp [d0]; rw [if_pos h1]; omega
    · dsimp [d0]; rw [if_neg h1]
      have : n1 = 1 ∧ r = 2 := by omega
      have hu1 : u = 1 := by
        by_contra h0; have := hn1_u0 (by omega); omega
      omega
  by_cases room : w + d0 < 2 * p
  · have hsT : a0 + 2 * d0 < p := by omega
    have hsav : s ≤ R.sum + (a0 + 2 * d0) := by omega
    exact (kill_strict a0 d0 ha0 hd0 (by omega) (by omega) hsT hsav).elim
  -- Subcase 3b: 2*p ≤ w + d0
  have hlarge : 2 * p + 2 * n1 ≤ 4 * t + 8 := by omega
  let sT := w / 2
  by_cases sm : sT ≤ n1
  · exact (kill_strict n1 0 le_rfl (Nat.zero_le _)
      (by omega) (by omega) (by omega) (by omega)).elim
  · let d := (sT - n1 + 1) / 2
    let a := sT - 2 * d
    have hd_bound : 4 * d ≤ p + t - 2 * n1 + 3 := by dsimp [d, sT, w]; omega
    have hdt : d + 1 ≤ t + u := by
      by_cases hu0 : u = 0
      · have := hn1_u0 hu0; omega
      · omega
    exact (kill_strict a d (by dsimp [a, d]; omega) (by dsimp [d, sT, w]; omega)
      (by dsimp [a, d, sT, w]; omega) (by dsimp [a, d, sT, w]; omega)
      (by dsimp [a, d, sT, w]; omega) (by dsimp [a, d, sT, w]; omega)).elim

lemma three_full (h : Worst c s P B) (margin : 2 * b ≤ s) (kn : 2 * k + 2 + b ≤ s)
    (cs : c + b = 2 * s) (z : units c B = 0) (don : p ::ₘ R ∈ P)
    (pp : 2 ≤ p) (pk : p ≤ k) (budget : b ≤ surplus R)
    (partner : ∃ q ∈ R, p ≤ q) (ha : A ∈ P) (aa : 2 ≤ units c A) : False := by
  obtain ⟨_, tz, even, save, extra⟩ := rigid_full h margin kn cs (by omega) don pp pk budget
  have bd := not_same h cs (by omega) don pp budget
  have ab : A ≠ B := by intro e; rw [e] at aa; omega
  have ad : A ≠ p ::ₘ R := by intro e; rw [e] at aa; omega
  have ld := h.best.ok _ don
  have la := h.best.ok _ ha
  have lb := h.best.ok _ h.mem
  have limit := ld.cap
  rw [weight_cons] at limit
  obtain ⟨q, hq, pq⟩ := partner
  obtain ⟨U, eu⟩ := Multiset.exists_cons_of_mem hq
  have rwgt : weight R = weight U + q + 1 := by rw [eu, weight_cons]
  let j := p / 2
  have ej : p = 2 * j := by unfold j; omega
  have c1 := count_one_lb lb.pos
  have c12 := count_one_two_lb lb.pos
  have wb : weight B = c := by unfold units at z; have := lb.cap; omega
  have bad := h.bad
  have enough : j + 1 ≤ B.count 1 := by
    rcases extra with rfl | z2
    · unfold weight at wb; omega
    · unfold weight at wb; omega
  obtain ⟨T, et⟩ := take_twos enough
  let B' := p ::ₘ T
  let D' := twos j + R
  let A' := 1 ::ₘ A
  have wb' : weight B = 2 * (j + 1) + weight T := by rw [et, weight_add, twos_weight]
  have wB : weight B' = weight T + p + 1 := weight_cons _ _
  have wD : weight D' = 2 * j + weight R := by unfold D'; rw [weight_add, twos_weight]
  have wA : weight A' = weight A + 1 + 1 := weight_cons _ _
  have sb : B.sum = j + 1 + T.sum := by rw [et, Multiset.sum_add, twos_sum]
  have sB : B'.sum = p + T.sum := Multiset.sum_cons _ _
  have sD : D'.sum = j + R.sum := by unfold D'; rw [Multiset.sum_add, twos_sum]
  have sA : A'.sum = 1 + A.sum := Multiset.sum_cons _ _
  have posT : Pos T := (pos_add.mp (et ▸ lb.pos : Pos (twos (j + 1) + T))).2
  have posR := (pos_cons.mp ld.pos).2
  have cb := lb.cap
  unfold units at z aa
  have lB : Legal c B' := ⟨pos_cons.mpr ⟨by omega, posT⟩, by omega⟩
  have lD : Legal c D' := ⟨pos_add.mpr ⟨twos_pos _, posR⟩, by omega⟩
  have lA : Legal c A' := ⟨pos_cons.mpr ⟨le_rfl, la.pos⟩, by omega⟩
  obtain ⟨F, ef⟩ := Multiset.exists_cons_of_mem h.mem
  obtain ⟨G, eg⟩ := Multiset.exists_cons_of_mem (show p ::ₘ R ∈ F by
    rw [ef, Multiset.mem_cons] at don; exact don.resolve_left bd.symm)
  obtain ⟨W, ew⟩ := Multiset.exists_cons_of_mem (show A ∈ G by
    rw [ef, eg, Multiset.mem_cons, Multiset.mem_cons] at ha
    exact (ha.resolve_left ab).resolve_left ad)
  have pool : P = B ::ₘ (p ::ₘ R) ::ₘ A ::ₘ W := by rw [ef, eg, ew]
  let Q := B' ::ₘ D' ::ₘ A' ::ₘ W
  have card : Q.card = P.card := by simp [Q, pool]
  have same : Q.sum = P.sum := by
    have e : twos (j + 1) = 1 ::ₘ twos j := Multiset.replicate_succ _ _
    simp only [Q, pool, Multiset.sum_cons, B', D', A', et, e]
    simp only [← Multiset.singleton_add]; ac_rfl
  have valid (X) (hx : X ∈ Q) : Legal c X := by
    simp only [Q, Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact lB
    · exact lD
    · exact lA
    · exact h.best.ok X (by rw [pool]; simp [hx])
  have best := h.best.best Q card same valid
  have left : cost s P = loss s B + loss s (p ::ₘ R) + loss s A + cost s W := by
    simp [cost, pool, add_assoc]
  have right : cost s Q = loss s B' + loss s D' + loss s A' + cost s W := by
    simp [cost, Q, add_assoc]
  change s ≤ R.sum + j at save
  have eq : cost s Q = cost s P ∧ B'.sum < s := by
    unfold loss at left right
    have e : (p ::ₘ R).sum = p + R.sum := Multiset.sum_cons _ _
    omega
  have bq : Best c s Q := ⟨valid, fun X cx sx good => by
    rw [eq.1]; exact h.best.best X (cx.trans card) (sx.trans same) good⟩
  have high := h.max Q bq card same B' (by simp [Q]) eq.2
  unfold units at high
  omega

lemma unit_needs_two_full (margin : 2 * b ≤ s) (kn : 2 * k + 2 + b ≤ s)
    (cs : c + b = 2 * s) (leg : Legal c A) (one : units c A = 1)
    (poorA : ¬ Rich b A) (width : ∀ i ∈ A, i ≤ k) : 1 ≤ A.count 1 := by
  by_contra! few
  have po := leg.pos
  have all (i) (hi : i ∈ A) : 2 ≤ i := by
    have := po i hi
    have bad : i ≠ 1 := by
      intro e; subst i; have := Multiset.count_pos.mpr hi; omega
    omega
  unfold units at one
  have nz : 1 ≤ A.card := by
    by_contra! bad
    rw [Multiset.card_eq_zero.mp (show A.card = 0 by omega)] at one
    simp [weight] at one; omega
  obtain ⟨p, R, e, lo⟩ := min_item nz
  have pp := all p (by rw [e]; simp)
  have pk := width p (by rw [e]; simp)
  have r (i) (hi : i ∈ R) : p ≤ i := lo i (by rw [e]; simp [hi])
  rw [e, weight_cons] at one
  by_cases er : R = 0
  · rw [er] at one
    simp only [weight, Multiset.sum_zero, Multiset.card_zero] at one; omega
  · have enough : 1 ≤ R.card := by
      by_contra! bad; exact er (Multiset.card_eq_zero.mp (by omega))
    obtain ⟨q, T, u, _⟩ := min_item enough
    have qm : q ∈ R := by rw [u]; simp
    have pq := r q qm
    have le := card_cost r
    have le2 := Nat.mul_le_mul_right R.card (show (if p = 2 then 2 else 3) ≤ p by split_ifs <;> omega)
    apply (poorA ⟨p, R, e, pp, ?_, q, qm, pq⟩).elim
    unfold surplus; unfold weight at one
    split_ifs at le2 <;> omega

lemma source_full (h : Worst c s P B) (margin : 2 * b ≤ s) (kn : 2 * k + 2 + b ≤ s)
    (cs : c + b = 2 * s) (z : units c B = 0)
    (width : Fits k P) (empty : ∀ A ∈ P, Rich b A → units c A = 0)
    (tw : P.sum.count 1 ≤ amount c P) : ∃ A ∈ P, 2 ≤ units c A := by
  by_contra! small
  have all (X : Pool) (sub : ∀ A ∈ X, A ∈ P) : amount c X ≤ X.sum.count 1 := by
    induction X using Multiset.induction_on with
    | empty => simp [amount]
    | cons A X ih =>
      have ha := sub A (by simp)
      have le : units c A ≤ A.count 1 := by
        have := small A ha
        by_cases u : units c A = 1
        · rw [u]
          apply unit_needs_two_full margin kn cs (h.best.ok _ ha) u _ (inside width ha)
          intro rich; have := empty A ha rich; omega
        · omega
      have := ih (fun Y hy => sub Y (by simp [hy]))
      have e : amount c (A ::ₘ X) = units c A + amount c X := by simp [amount]
      rw [e, Multiset.sum_cons, Multiset.count_add]; omega
  obtain ⟨X, e⟩ := Multiset.exists_cons_of_mem h.mem
  have := all X fun Y hy => by rw [e]; simp [hy]
  have lb := h.best.ok _ h.mem
  have c1 := count_one_lb lb.pos
  have wb : weight B = c := by unfold units at z; have := lb.cap; omega
  have bad := h.bad
  have ht : 1 ≤ B.count 1 := by unfold weight at wb; omega
  have ex : amount c P = units c B + amount c X := by simp [amount, e]
  rw [ex, e, Multiset.sum_cons, Multiset.count_add] at tw
  omega

theorem repair (pb : 1 ≤ b) (margin : 2 * b ≤ s) (kn : 2 * k + 2 + b ≤ s)
    (hk5 : 5 ≤ k) (hn12 : 12 + b ≤ s) (cs : c + b = 2 * s)
    (width : Fits k P) (h : Best c s P)
    (avg : (6 * s - 2 * b) * P.card ≤ charge raw P.sum)
    (price : s * P.card ≤ charge index P.sum)
    (tw : P.sum.count 1 ≤ amount c P)
    (y23 : P.sum.count 2 ≤ P.sum.count 1)
    (yk : P.sum.count k ≤ P.sum.count 1) : ∀ B ∈ P, s ≤ B.sum := by
  intro B hb
  by_contra! bad
  obtain ⟨Q0, C0, card0, cover0, w0⟩ := worst_exists h hb bad
  obtain ⟨Q, C, card1, cover1, wr⟩ := worst_raw_exists w0
  have card : Q.card = P.card := card1.trans card0
  have cover : Q.sum = P.sum := cover1.trans cover0
  have w := wr.worst
  have wq : Fits k Q := by unfold Fits; rw [cover]; exact width
  have few : units c C ≤ 1 := by
    by_contra! many
    exact no_regular_full pb cs margin kn hk5 hn12 wq wr
      (by rw [card, cover]; exact avg)
      (by rw [cover]; exact y23)
      (by rw [cover]; exact yk)
      many
  obtain ⟨D, hd, hdon⟩ := rich pb (by omega) (by omega) wq w.best w.mem (poor_bad w cs few)
    (by rw [card, cover]; exact price)
  have tzero (D) (v : D ∈ Q) (richD : Rich b D) : units c D = 0 := by
    obtain ⟨p, R, rfl, pp, u, _⟩ := richD
    exact (rigid_full w margin kn cs few v pp (inside wq v p (by simp)) u).2.1
  obtain ⟨p, R, e, pp, u, part⟩ := hdon
  subst D
  have pk := inside wq hd p (by simp)
  have z := (rigid_full w margin kn cs few hd pp pk u).1
  have h1 := total_units h
  have h2 := total_units w.best
  rw [cover, card] at h2
  obtain ⟨A, ha, aa⟩ := source_full w margin kn cs z wq tzero (by rw [cover]; omega)
  exact three_full w margin kn cs z hd pp pk u part ha aa
end Savings.FullThree
