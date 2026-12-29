import Mathlib

/-!
Unconditional proof of Denewade 2.27 for all `m ≤ 3` (all `n ≥ 2`, `K ≥ 1`, `c ≥ K`,
and arbitrary nonincreasing count vectors `y_0 ≥ ⋯ ≥ y_K ≥ 0`).
Via `Φ`-preserving 1-step unraveling on `E(B) = ∑ (B i).sum ^ 2`:
- `m = 1` is immediate.
- `m = 2` follows from the 5-line downward-induction lemma `no_gap_step`.
- `m = 3` reduces to `(c - 1, c, c + 1)`, where two-step `Φ`-preserving swaps force
  a unique triple `(u, u+1, u+2)` with `y_{u+1} = y_{u+2} = 1`, collapsing the remaining
  entries to `0` and giving `c = u + 1 < u + 2 ≤ K`, contradicting `K ≤ c`.
Liuning Peng with Antigravity.
-/

open Finset
namespace SmallBlocks

abbrev Bag := Multiset ℕ

def countMultiset (K : ℕ) (y : ℕ → ℕ) : Bag :=
  ∑ v ∈ range (K + 1), Multiset.replicate (y v) v

def IsBlock (n K c : ℕ) (B : Bag) : Prop :=
  B.card = n ∧ (∀ x ∈ B, x ≤ K) ∧ B.sum = c

lemma count_countMultiset {K v : ℕ} {y : ℕ → ℕ} :
    (countMultiset K y).count v = if v ≤ K then y v else 0 := by
  unfold countMultiset
  induction K with
  | zero =>
    simp [Multiset.count_replicate]
    by_cases h : v = 0 <;> simp [h, eq_comm]
  | succ K ih =>
    rw [sum_range_succ, Multiset.count_add, ih, Multiset.count_replicate]
    by_cases h1 : v ≤ K
    · have h2 : v ≤ K + 1 := by omega
      have h3 : K + 1 ≠ v := by omega
      simp [h1, h2, h3]
    · by_cases h2 : v = K + 1
      · subst h2; simp
      · have h3 : ¬ v ≤ K + 1 := by omega
        have h4 : K + 1 ≠ v := by omega
        simp [h1, h3, h4]

lemma mem_countMultiset_le {K v : ℕ} {y : ℕ → ℕ} (hv : v ∈ countMultiset K y) : v ≤ K := by
  have hc := Multiset.count_pos.mpr hv
  rw [count_countMultiset] at hc
  split at hc <;> omega

lemma count_mono_of_le {Y : Bag} {K : ℕ}
    (hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v)
    (hbound : ∀ x ∈ Y, x ≤ K) :
    ∀ u v, u ≤ v → v ∈ Y → u ∈ Y := by
  intro u v huv hv
  induction v, huv using Nat.le_induction with
  | base => exact hv
  | succ v _ ih =>
    have hle : v + 1 ≤ K := hbound (v + 1) hv
    have hc : 0 < Y.count (v + 1) := Multiset.count_pos.mpr hv
    have hprev : 0 < Y.count v := lt_of_lt_of_le hc (hmono v (by omega))
    exact ih (Multiset.count_pos.mp hprev)

lemma sum_le_mul_card {B : Bag} {M : ℕ} (h : ∀ x ∈ B, x ≤ M) : B.sum ≤ M * B.card := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    omega

lemma mul_card_le_sum {B : Bag} {M : ℕ} (h : ∀ x ∈ B, M ≤ x) : M * B.card ≤ B.sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    omega

lemma sum_lt_mul_card {B : Bag} {M : ℕ} (h : ∀ x ∈ B, x ≤ M)
    (hlt : ∃ x ∈ B, x < M) : B.sum < M * B.card := by
  obtain ⟨x, hx, hxm⟩ := hlt
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hr := sum_le_mul_card (fun y hy => h y (Multiset.mem_cons_of_mem hy))
  simp only [Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]
  omega

lemma card_countMultiset (K : ℕ) (y : ℕ → ℕ) :
    (countMultiset K y).card = ∑ v ∈ range (K + 1), y v := by
  unfold countMultiset
  induction K with
  | zero => simp
  | succ K ih =>
    conv_lhs => rw [sum_range_succ]
    conv_rhs => rw [sum_range_succ]
    rw [Multiset.card_add, ih, Multiset.card_replicate]

lemma sum_countMultiset (K : ℕ) (y : ℕ → ℕ) :
    (countMultiset K y).sum = ∑ v ∈ range (K + 1), v * y v := by
  unfold countMultiset
  induction K with
  | zero => simp
  | succ K ih =>
    conv_lhs => rw [sum_range_succ]
    conv_rhs => rw [sum_range_succ]
    rw [Multiset.sum_add, ih, Multiset.sum_replicate, smul_eq_mul, mul_comm]

lemma deal {m n : ℕ} (s : Bag) (hc : s.card = n * m) :
    ∃ B : Fin m → Bag, (∀ i, (B i).card = n) ∧ ∑ i, B i = s := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.mul_zero, Multiset.card_eq_zero] at hc
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [hc]⟩
  | succ m ih =>
    rw [Nat.mul_succ] at hc
    let a : Bag := s.toList.take n
    let b : Bag := s.toList.drop n
    have hab : a + b = s := by
      simp [a, b]
    have ha : a.card = n := by simp [a, hc]
    have hb : b.card = n * m := by
      rw [← hab, Multiset.card_add, ha] at hc; omega
    obtain ⟨B, hB, eB⟩ := ih b hb
    refine ⟨Fin.cons a B, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa
      | succ i => simpa using hB i
    · rw [Fin.sum_univ_succ]; simpa [eB] using hab

lemma swap_pair {X Z : Bag} {v : ℕ} (hv : v ∈ X) (hw : v + 1 ∈ Z) :
    ∃ X' Z' : Bag,
      X' = (v + 1) ::ₘ X.erase v ∧
      Z' = v ::ₘ Z.erase (v + 1) ∧
      X'.card = X.card ∧ Z'.card = Z.card ∧
      X'.sum = X.sum + 1 ∧ Z'.sum + 1 = Z.sum ∧
      X' + Z' = X + Z := by
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hv
  obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hw
  refine ⟨(v + 1) ::ₘ R, v ::ₘ T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR, Multiset.erase_cons_head]
  · rw [hT, Multiset.erase_cons_head]
  · rw [hR]; simp
  · rw [hT]; simp
  · rw [hR]; simp; omega
  · rw [hT]; simp; omega
  · rw [hR, hT, Multiset.cons_add, Multiset.add_cons, Multiset.cons_add, Multiset.add_cons]
    exact (Multiset.cons_swap v (v + 1) (R + T)).symm

/-- Core 5-line downward-induction lemma: if `H` beats `L` and no `v+1 ∈ H, v ∈ L`
crosses between the two families, then no element of `L` lies strictly below an element of `H`. -/
lemma no_gap_step {Y H L : Bag} {K : ℕ}
    (hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v)
    (hbound : ∀ x ∈ Y, x ≤ K)
    (hcover : ∀ x, x ∈ Y → x ∈ H ∨ x ∈ L)
    (hsubH : ∀ x, x ∈ H → x ∈ Y)
    (hno : ∀ v, v + 1 ∈ H → v ∉ L)
    {v : ℕ} (hv : v ∈ H) :
    ∀ u, u < v → u ∉ L := by
  intro u huv
  have hv_pos : ∀ w, w ≤ v → w ∈ H := by
    intro w hwv
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hwv
    induction d generalizing w with
    | zero =>
      have : w = v := by omega
      subst this; exact hv
    | succ d ih =>
      have hsucc : w + 1 ∈ H := ih (w + 1) (by omega) (by omega)
      have hY : w ∈ Y := count_mono_of_le hmono hbound w (w + 1) (by omega) (hsubH _ hsucc)
      rcases hcover w hY with hH | hL
      · exact hH
      · exact (hno w hsucc hL).elim
  intro huL
  exact hno u (hv_pos (u + 1) (by omega)) huL

lemma min_energy_two {n K c : ℕ} (Y : Bag)
    (hcard : Y.card = n * 2) (hsum : Y.sum = c * 2)
    (hbound : ∀ x ∈ Y, x ≤ K)
    (hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v) :
    ∃ A B : Bag, A.card = n ∧ B.card = n ∧ A.sum = c ∧ B.sum = c ∧ A + B = Y := by
  classical
  let P (e : ℕ) := ∃ A B : Bag, A.card = n ∧ B.card = n ∧ A + B = Y ∧ A.sum ^ 2 + B.sum ^ 2 = e
  have ex : ∃ e, P e := by
    obtain ⟨F, hF, eF⟩ := deal Y hcard
    refine ⟨_, F 0, F 1, hF 0, hF 1, ?_, rfl⟩
    simpa [Fin.sum_univ_two] using eF
  obtain ⟨A, B, hAc, hBc, hAB, hE⟩ := Nat.find_spec ex
  have best : ∀ A' B' : Bag, A'.card = n → B'.card = n → A' + B' = Y →
      A.sum ^ 2 + B.sum ^ 2 ≤ A'.sum ^ 2 + B'.sum ^ 2 := by
    intro A' B' h1 h2 h3
    rw [hE]
    exact Nat.find_min' ex ⟨A', B', h1, h2, h3, rfl⟩
  have hABsum : A.sum + B.sum = 2 * c := by
    have := congrArg Multiset.sum hAB
    rw [Multiset.sum_add, hsum] at this; omega
  have no_dec : ∀ X Z : Bag, X.card = n → Z.card = n → X + Z = Y →
      X.sum ^ 2 + Z.sum ^ 2 = A.sum ^ 2 + B.sum ^ 2 →
      X.sum + 2 ≤ Z.sum → ∀ v, v ∈ X → v + 1 ∉ Z := by
    intro X Z hXc hZc hXZ hXE hgap v hv hw
    obtain ⟨X', Z', _, _, h1, h2, hs1, hs2, htot⟩ := swap_pair hv hw
    have hb := best X' Z' (h1.trans hXc) (h2.trans hZc) (htot.trans hXZ)
    rw [← hXE] at hb
    have hZ' : Z.sum = Z'.sum + 1 := by omega
    rw [hs1, hZ'] at hb
    nlinarith
  have solve_eq : ∀ X Z : Bag, X.card = n → Z.card = n → X + Z = Y →
      X.sum ^ 2 + Z.sum ^ 2 = A.sum ^ 2 + B.sum ^ 2 → X.sum ≤ Z.sum → X.sum = c := by
    intro X Z hXc hZc hXZ hXE hle
    have hsumXZ : X.sum + Z.sum = 2 * c := by
      have := congrArg Multiset.sum hXZ
      rw [Multiset.sum_add, hsum] at this; omega
    by_contra hne
    have hgap : X.sum + 2 ≤ Z.sum := by omega
    have hno := no_dec X Z hXc hZc hXZ hXE hgap
    by_cases hz : Z.card = 0
    · have : Z = 0 := Multiset.card_eq_zero.mp hz
      subst this; simp at hgap
    obtain ⟨v, hv⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Z.card)
    have hge : ∀ w ∈ X, v ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by rw [← hXZ, Multiset.mem_add] at hx; exact hx.symm)
        (fun x hx => by rw [← hXZ, Multiset.mem_add]; exact Or.inr hx)
        (fun t ht hx => hno t hx ht) hv w hwv hw
    have hlo := mul_card_le_sum hge
    -- Actually take v = max Z!
    have hneZ : Z.toFinset.Nonempty := by
      exact ⟨v, Multiset.mem_toFinset.mpr hv⟩
    let vm := Z.toFinset.max' hneZ
    have hvm : vm ∈ Z := Multiset.mem_toFinset.mp (Finset.max'_mem _ hneZ)
    have hZle : ∀ x ∈ Z, x ≤ vm := fun x hx => Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)
    have hXge : ∀ w ∈ X, vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by rw [← hXZ, Multiset.mem_add] at hx; exact hx.symm)
        (fun x hx => by rw [← hXZ, Multiset.mem_add]; exact Or.inr hx)
        (fun t ht hx => hno t hx ht) hvm w hwv hw
    have h1 := sum_le_mul_card hZle
    have h2 := mul_card_le_sum hXge
    rw [hZc] at h1; rw [hXc] at h2
    omega
  rcases le_total A.sum B.sum with h | h
  · have hA := solve_eq A B hAc hBc hAB rfl h
    exact ⟨A, B, hAc, hBc, hA, by omega, hAB⟩
  · have hB := solve_eq B A hBc hAc (add_comm B A ▸ hAB) (by omega) h
    exact ⟨B, A, hBc, hAc, hB, by omega, add_comm B A ▸ hAB⟩

lemma max_mem_of_card_pos {B : Bag} (h : 0 < B.card) :
    ∃ M ∈ B, ∀ x ∈ B, x ≤ M := by
  classical
  obtain ⟨v, hv⟩ := Multiset.card_pos_iff_exists_mem.mp h
  have hne : B.toFinset.Nonempty := ⟨v, Multiset.mem_toFinset.mpr hv⟩
  refine ⟨B.toFinset.max' hne, Multiset.mem_toFinset.mp (Finset.max'_mem _ hne), ?_⟩
  intro x hx
  exact Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)

private lemma sq_triple_lt {c : ℕ} (hc : 1 ≤ c) :
    c ^ 2 + c ^ 2 + c ^ 2 < (c - 1) ^ 2 + c ^ 2 + (c + 1) ^ 2 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0) with ⟨c', rfl⟩
  have hsub : c' + 1 - 1 = c' := by omega
  rw [hsub]
  nlinarith

/-- `m = 3` core contradiction: no minimal-energy triple `(S, M, A)` can have sums `(c-1, c, c+1)`. -/
lemma no_triple_spread {n K c : ℕ} (hn : 2 ≤ n) (hcK : K ≤ c) (Y : Bag)
    (hbound : ∀ x ∈ Y, x ≤ K)
    (hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v)
    (best : ∀ X Y' Z : Bag, X.card = n → Y'.card = n → Z.card = n → X + Y' + Z = Y →
      (c - 1) ^ 2 + c ^ 2 + (c + 1) ^ 2 ≤ X.sum ^ 2 + Y'.sum ^ 2 + Z.sum ^ 2)
    (S M A : Bag) (hSc : S.card = n) (hMc : M.card = n) (hAc : A.card = n)
    (hSs : S.sum + 1 = c) (hMs : M.sum = c) (hAs : A.sum = c + 1)
    (hTot : S + M + A = Y) : False := by
  have hcp : 1 ≤ c := by omega
  have hno_step : ∀ X Y' Z : Bag, X.card = n → Y'.card = n → Z.card = n →
      X + Y' + Z = Y → X.sum + 1 = c → Y'.sum = c → Z.sum = c + 1 →
      ∀ v, v + 1 ∈ Z → v ∉ X := by
    intro X Y' Z hXc hYc hZc hXYZ hXs hYs hZs v hv hw
    obtain ⟨X', Z', _, _, h1, h2, hs1, hs2, htot⟩ := swap_pair hw hv
    have hb := best X' Y' Z' (h1.trans hXc) hYc (h2.trans hZc) (by
      calc X' + Y' + Z' = (X' + Z') + Y' := by ac_rfl
        _ = (X + Z) + Y' := by rw [htot]
        _ = X + Y' + Z := by ac_rfl
        _ = Y := hXYZ)
    have hX's : X'.sum = c := by omega
    have hZ's : Z'.sum = c := by omega
    rw [hX's, hYs, hZ's] at hb
    exact absurd hb (not_le_of_gt (sq_triple_lt hcp))
  -- Step 1: A → S forbidden.
  have hAS : ∀ v, v + 1 ∈ A → v ∉ S := hno_step S M A hSc hMc hAc hTot hSs hMs hAs
  -- Step 2: M → S exists (else downward induction from max(M ∪ A) puts S above M ∪ A).
  have hMS_ex : ∃ u, u ∈ S ∧ u + 1 ∈ M := by
    by_contra! hall
    have hno : ∀ v, v + 1 ∈ M + A → v ∉ S := by
      intro v hv
      rw [Multiset.mem_add] at hv
      rcases hv with hM | hA
      · exact fun hS => hall v hS hM
      · exact hAS v hA
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := M + A) (by simp [hMc, hAc]; omega)
    have hSge : ∀ w ∈ S, vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hTot, add_assoc, Multiset.mem_add] at hx
          exact hx.symm)
        (fun x hx => by rw [← hTot, add_assoc, Multiset.mem_add]; exact Or.inr hx)
        hno hvm w hwv hw
    have h1 := mul_card_le_sum hSge
    rw [hSc] at h1
    rw [Multiset.mem_add] at hvm
    rcases hvm with hM | hA
    · have h2 := sum_le_mul_card (B := M) (fun x hx => hmax x (Multiset.mem_add.mpr (Or.inl hx)))
      rw [hMc] at h2; omega
    · have h2 := sum_le_mul_card (B := A) (fun x hx => hmax x (Multiset.mem_add.mpr (Or.inr hx)))
      rw [hAc] at h2; omega
  -- Step 3: A → M exists (else downward induction from max A puts S ∪ M above A).
  have hAM_ex : ∃ v, v ∈ M ∧ v + 1 ∈ A := by
    by_contra! hall
    have hno : ∀ v, v + 1 ∈ A → v ∉ S + M := by
      intro v hv hSM
      rw [Multiset.mem_add] at hSM
      rcases hSM with hS | hM
      · exact hAS v hv hS
      · exact hall v hM hv
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := A) (by omega)
    have hMge : ∀ w ∈ M, vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hTot, add_comm (S + M) A, Multiset.mem_add] at hx
          exact hx)
        (fun x hx => by rw [← hTot, Multiset.mem_add]; exact Or.inr hx)
        hno hvm w hwv (Multiset.mem_add.mpr (Or.inr hw))
    have h1 := sum_le_mul_card hmax
    have h2 := mul_card_le_sum hMge
    rw [hAc] at h1; rw [hMc] at h2; omega
  obtain ⟨u, huS, hu1M⟩ := hMS_ex
  obtain ⟨v, hvM, hv1A⟩ := hAM_ex
  -- Step 4: Swap M → S at (u, u+1): forbids A → M'.
  obtain ⟨S1, M1, eS1, eM1, hS1c, hM1c, hS1s, hM1s, hSM1⟩ := swap_pair huS hu1M
  have hAM1 : ∀ w, w + 1 ∈ A → w ∉ M1 :=
    hno_step M1 S1 A (hM1c.trans hMc) (hS1c.trans hSc) hAc
      (by calc M1 + S1 + A = (S1 + M1) + A := by ac_rfl
            _ = (S + M) + A := by rw [hSM1]
            _ = Y := hTot)
      (by omega) (by omega) hAs
  -- Therefore v = u + 1, so u + 2 ∈ A.
  have hvu1 : v = u + 1 := by
    by_contra hne
    have hvM1 : v ∈ M1 := by
      rw [eM1, Multiset.mem_cons]
      right
      exact (Multiset.mem_erase_of_ne hne).mpr hvM
    exact hAM1 v hv1A hvM1
  subst hvu1
  have hu2A : u + 2 ∈ A := hv1A
  have hAM_forb : ∀ w, w + 1 ∈ A → w ∈ M → w = u + 1 := by
    intro w hwA hwM
    by_contra hne
    have hwM1 : w ∈ M1 := by
      rw [eM1, Multiset.mem_cons]; right
      exact (Multiset.mem_erase_of_ne hne).mpr hwM
    exact hAM1 w hwA hwM1
  have hu1_notA : u + 1 ∉ A := fun h => hAM1 u h (by rw [eM1]; simp)
  have hu1_notS : u + 1 ∉ S := hAS (u + 1) hu2A
  have hu1_M_one : M.count (u + 1) = 1 := by
    have hpos : 1 ≤ M.count (u + 1) := Multiset.count_pos.mpr hu1M
    by_contra hne
    have hge2 : 2 ≤ M.count (u + 1) := by omega
    have hmem : u + 1 ∈ M1 := by
      rw [eM1, Multiset.mem_cons]; right
      apply Multiset.count_pos.mp
      rw [Multiset.count_erase_self]; omega
    exact hAM1 (u + 1) hu2A hmem
  have hy_u1 : Y.count (u + 1) = 1 := by
    rw [← hTot, Multiset.count_add, Multiset.count_add,
      Multiset.count_eq_zero.mpr hu1_notS, hu1_M_one, Multiset.count_eq_zero.mpr hu1_notA]
  have hy_ge_one : ∀ w, u + 1 ≤ w → Y.count w ≤ 1 := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base => omega
    | succ w _ ih =>
      by_cases hwK : w < K
      · exact (hmono w hwK).trans ih
      · have hnot : w + 1 ∉ Y := fun hm => by have := hbound _ hm; omega
        rw [Multiset.count_eq_zero.mpr hnot]; omega
  -- Step 5: Swap A → S1 at (u+1, u+2): gives S2 (c+1), M1 (c-1), A1 (c); forbids S2 → M1.
  have hu1S1 : u + 1 ∈ S1 := by rw [eS1]; simp
  obtain ⟨S2, A1, eS2, _, hS2c, hA1c, hS2s, hA1s, hSA2⟩ := swap_pair hu1S1 hu2A
  have hS2M1 : ∀ w, w + 1 ∈ S2 → w ∉ M1 :=
    hno_step M1 A1 S2 (hM1c.trans hMc) (hA1c.trans hAc) (hS2c.trans (hS1c.trans hSc))
      (by calc M1 + A1 + S2 = (S2 + A1) + M1 := by ac_rfl
            _ = (S1 + A) + M1 := by rw [hSA2]
            _ = (S1 + M1) + A := by ac_rfl
            _ = (S + M) + A := by rw [hSM1]
            _ = Y := hTot)
      (by omega) (by omega) (by omega)
  -- Hence w ∈ M ∧ w + 1 ∈ S → w + 1 = u.
  have hSM_forb : ∀ w, w + 1 ∈ S → w ∈ M → w + 1 = u := by
    intro w hwS hwM
    by_contra hne
    have hwS2 : w + 1 ∈ S2 := by
      rw [eS2, Multiset.mem_cons]; right
      have hne1 : w + 1 ≠ u + 1 := fun h => hu1_notS (h ▸ hwS)
      exact (Multiset.mem_erase_of_ne hne1).mpr (by
        rw [eS1, Multiset.mem_cons]; right
        exact (Multiset.mem_erase_of_ne hne).mpr hwS)
    have hnw : w ≠ u + 1 := fun h => by
      have h2S : u + 2 ∈ S := by rwa [show u + 2 = w + 1 by omega]
      have hc := hy_ge_one (u + 2) (by omega)
      rw [← hTot, Multiset.count_add, Multiset.count_add] at hc
      have h1 := Multiset.count_pos.mpr h2S
      have h2 := Multiset.count_pos.mpr hu2A
      omega
    have hwM1 : w ∈ M1 := by
      rw [eM1, Multiset.mem_cons]; right
      exact (Multiset.mem_erase_of_ne hnw).mpr hwM
    exact hS2M1 w hwS2 hwM1
  -- Step 6: Swap A → M at (u+1, u+2): gives M2 (c+1), A2 (c), S (c-1); forbids M2 → S.
  obtain ⟨M2, A2, eM2, eA2, hM2c, hA2c, hM2s, hA2s, hMA2⟩ := swap_pair hu1M hu2A
  have hM2S : ∀ w, w + 1 ∈ M2 → w ∉ S :=
    hno_step S A2 M2 hSc (hA2c.trans hAc) (hM2c.trans hMc)
      (by calc S + A2 + M2 = S + (M2 + A2) := by ac_rfl
            _ = S + (M + A) := by rw [hMA2]
            _ = S + M + A := by ac_rfl
            _ = Y := hTot)
      hSs (by omega) (by omega)
  have hMS_forb : ∀ w, w + 1 ∈ M → w ∈ S → w = u := by
    intro w hwM hwS
    by_contra hne
    have hnw : w + 1 ≠ u + 1 := by omega
    have hwM2 : w + 1 ∈ M2 := by
      rw [eM2, Multiset.mem_cons]; right
      exact (Multiset.mem_erase_of_ne hnw).mpr hwM
    exact hM2S w hwM2 hwS
  -- Step 7: Swap A2 → S at (u, u+1): gives M2 (c+1), A3 (c-1), S3 (c); forbids M2 → A3.
  have hu1A2 : u + 1 ∈ A2 := by rw [eA2]; simp
  obtain ⟨S3, A3, _, eA3, hS3c, hA3c, hS3s, hA3s, hSA3⟩ := swap_pair huS hu1A2
  have hM2A3 : ∀ w, w + 1 ∈ M2 → w ∉ A3 :=
    hno_step A3 S3 M2 (hA3c.trans (hA2c.trans hAc)) (hS3c.trans hSc) (hM2c.trans hMc)
      (by calc A3 + S3 + M2 = (S3 + A3) + M2 := by ac_rfl
            _ = (S + A2) + M2 := by rw [hSA3]
            _ = S + (M2 + A2) := by ac_rfl
            _ = S + (M + A) := by rw [hMA2]
            _ = S + M + A := by ac_rfl
            _ = Y := hTot)
      (by omega) (by omega) (by omega)
  have hMA_forb : ∀ w, w + 1 ∈ M → w ∈ A → w = u ∨ w = u + 2 := by
    intro w hwM hwA
    by_contra hne
    push Not at hne
    have hw1 : w ≠ u + 1 := fun h => hu1_notA (h ▸ hwA)
    have hwM2 : w + 1 ∈ M2 := by
      rw [eM2, Multiset.mem_cons]; right
      exact (Multiset.mem_erase_of_ne (by omega)).mpr hwM
    have hwA3 : w ∈ A3 := by
      rw [eA3, Multiset.mem_cons]; right
      exact (Multiset.mem_erase_of_ne hw1).mpr (by
        rw [eA2, Multiset.mem_cons]; right
        exact (Multiset.mem_erase_of_ne hne.2).mpr hwA)
    exact hM2A3 w hwM2 hwA3
  -- Step 8: Decompose S = u ::ₘ S0, M = (u+1) ::ₘ M0, A = (u+2) ::ₘ A0.
  clear! S1 M1 S2 A1 M2 A2 S3 A3
  obtain ⟨S0, hS0_def⟩ : ∃ S0, S0 = S.erase u := ⟨_, rfl⟩
  obtain ⟨M0, hM0_def⟩ : ∃ M0, M0 = M.erase (u + 1) := ⟨_, rfl⟩
  obtain ⟨A0, hA0_def⟩ : ∃ A0, A0 = A.erase (u + 2) := ⟨_, rfl⟩
  have eS : S = u ::ₘ S0 := by rw [hS0_def]; exact (Multiset.cons_erase huS).symm
  have eM : M = (u + 1) ::ₘ M0 := by rw [hM0_def]; exact (Multiset.cons_erase hu1M).symm
  have eA : A = (u + 2) ::ₘ A0 := by rw [hA0_def]; exact (Multiset.cons_erase hu2A).symm
  have hS0c : S0.card = n - 1 := by have := congrArg Multiset.card eS; rw [Multiset.card_cons] at this; omega
  have hM0c : M0.card = n - 1 := by have := congrArg Multiset.card eM; rw [Multiset.card_cons] at this; omega
  have hA0c : A0.card = n - 1 := by have := congrArg Multiset.card eA; rw [Multiset.card_cons] at this; omega
  have hS0s : S0.sum = c - 1 - u := by have := congrArg Multiset.sum eS; rw [Multiset.sum_cons] at this; omega
  have hM0s : M0.sum = c - 1 - u := by have := congrArg Multiset.sum eM; rw [Multiset.sum_cons] at this; omega
  have hA0s : A0.sum = c - 1 - u := by have := congrArg Multiset.sum eA; rw [Multiset.sum_cons] at this; omega
  have hmemS0 : ∀ x ∈ S0, x ∈ S := fun x hx => Multiset.mem_of_mem_erase (hS0_def ▸ hx)
  have hmemM0 : ∀ x ∈ M0, x ∈ M := fun x hx => Multiset.mem_of_mem_erase (hM0_def ▸ hx)
  have hmemA0 : ∀ x ∈ A0, x ∈ A := fun x hx => Multiset.mem_of_mem_erase (hA0_def ▸ hx)
  have hno_mid : ∀ x, x ∈ S0 + M0 + A0 → x ≠ u + 1 ∧ x ≠ u + 2 := by
    intro x hx
    constructor
    · rintro rfl
      simp only [Multiset.mem_add] at hx
      rcases hx with (h | h) | h
      · exact hu1_notS (hmemS0 _ h)
      · have hc := Multiset.count_pos.mpr h
        rw [hM0_def, Multiset.count_erase_self, hu1_M_one] at hc; omega
      · exact hu1_notA (hmemA0 _ h)
    · rintro rfl
      have hc := hy_ge_one (u + 2) (by omega)
      rw [← hTot, eS, eM, eA] at hc
      simp only [Multiset.count_add, Multiset.count_cons, ite_true] at hc
      simp only [Multiset.mem_add] at hx
      rcases hx with (h | h) | h
      · have := Multiset.count_pos.mpr h; omega
      · have := Multiset.count_pos.mpr h; omega
      · have := Multiset.count_pos.mpr h; omega
  have hdisj_hi : ∀ x, u + 3 ≤ x → (x ∈ S0 → x ∉ M0 ∧ x ∉ A0) ∧ (x ∈ M0 → x ∉ A0) := by
    intro x hx
    have hc := hy_ge_one x (by omega)
    rw [← hTot, eS, eM, eA] at hc
    simp only [Multiset.count_add, Multiset.count_cons] at hc
    refine ⟨fun hS => ⟨fun hM => ?_, fun hA => ?_⟩, fun hM hA => ?_⟩
    · have := Multiset.count_pos.mpr hS; have := Multiset.count_pos.mpr hM; omega
    · have := Multiset.count_pos.mpr hS; have := Multiset.count_pos.mpr hA; omega
    · have := Multiset.count_pos.mpr hM; have := Multiset.count_pos.mpr hA; omega
  -- Helper: any x ∈ Y lies in S ∪ M ∪ A.
  have hY_cov : ∀ x, x ∈ Y → x ≤ u ∨ u + 3 ≤ x → x ∈ S ∨ x ∈ M ∨ x ∈ A := by
    intro x hx _
    rw [← hTot] at hx
    simp only [Multiset.mem_add] at hx
    rcases hx with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  -- Downward closure for A0 on [0, u]: v+1 ∈ A0, v+1 ≤ u ⇒ v ∈ A0, v ∉ S, v ∉ M.
  have hA0_down : ∀ v, v + 1 ≤ u → v + 1 ∈ A0 → v ∈ A0 ∧ v ∉ S ∧ v ∉ M := by
    intro v hvu hv
    have hvA : v + 1 ∈ A := hmemA0 _ hv
    have hnotS : v ∉ S := hAS v hvA
    have hnotM : v ∉ M := fun hM => by
      have := hAM_forb v hvA hM; omega
    have hvY : v ∈ Y := count_mono_of_le hmono hbound v (v + 1) (by omega)
      (by rw [← hTot]; simp [hvA])
    rcases hY_cov v hvY (Or.inl (by omega)) with h | h | h
    · exact (hnotS h).elim
    · exact (hnotM h).elim
    · exact ⟨by rw [hA0_def]; exact (Multiset.mem_erase_of_ne (by omega)).mpr h, hnotS, hnotM⟩
  -- Downward closure for M0 on [0, u]: v+1 ∈ M0, v+1 ≤ u ⇒ v ∈ M0, v ∉ S, v ∉ A.
  have hM0_down : ∀ v, v + 1 ≤ u → v + 1 ∈ M0 → v ∈ M0 ∧ v ∉ S ∧ v ∉ A := by
    intro v hvu hv
    have hvM : v + 1 ∈ M := hmemM0 _ hv
    have hnotS : v ∉ S := fun hS => by
      have := hMS_forb v hvM hS; omega
    have hnotA : v ∉ A := fun hA => by
      have := hMA_forb v hvM hA; omega
    have hvY : v ∈ Y := count_mono_of_le hmono hbound v (v + 1) (by omega)
      (by rw [← hTot]; simp [hvM])
    rcases hY_cov v hvY (Or.inl (by omega)) with h | h | h
    · exact (hnotS h).elim
    · exact ⟨by rw [hM0_def]; exact (Multiset.mem_erase_of_ne (by omega)).mpr h, hnotS, hnotA⟩
    · exact (hnotA h).elim
  -- Helper: exact membership of [0, u] in A0 ∪ M0 ∪ S0.
  have hzero_of_A0_lo : ∀ v ≤ u, v ∈ A0 → (∀ w < v, w ∈ A0 ∧ w ∉ S ∧ w ∉ M) := by
    intro v hvu hv w hwv
    have hwv' : w + 1 ≤ v := by omega
    clear hwv
    induction v, hwv' using Nat.le_induction with
    | base => exact hA0_down w (by omega) hv
    | succ v _ ih =>
      have ⟨hvA, _, _⟩ := hA0_down v (by omega) hv
      exact ih (by omega) hvA
  have hzero_of_M0_lo : ∀ v ≤ u, v ∈ M0 → (∀ w < v, w ∈ M0 ∧ w ∉ S ∧ w ∉ A) := by
    intro v hvu hv w hwv
    have hwv' : w + 1 ≤ v := by omega
    clear hwv
    induction v, hwv' using Nat.le_induction with
    | base => exact hM0_down w (by omega) hv
    | succ v _ ih =>
      have ⟨hvM, _, _⟩ := hM0_down v (by omega) hv
      exact ih (by omega) hvM
  -- Downward closure on [u+3, K]: v+1 ∈ M0, u+3 ≤ v ⇒ v ∈ M0 (and v ∉ S0, A0).
  have hM0_hi_down : ∀ v, u + 3 ≤ v → v + 1 ∈ M0 → v ∈ M0 := by
    intro v hv hm
    have hvM : v + 1 ∈ M := hmemM0 _ hm
    have hnotS : v ∉ S := fun hS => by have := hMS_forb v hvM hS; omega
    have hnotA : v ∉ A := fun hA => by have := hMA_forb v hvM hA; omega
    have hvY : v ∈ Y := count_mono_of_le hmono hbound v (v + 1) (by omega)
      (by rw [← hTot]; simp [hvM])
    rcases hY_cov v hvY (Or.inr hv) with h | h | h
    · exact (hnotS h).elim
    · rw [hM0_def]; exact (Multiset.mem_erase_of_ne (by omega)).mpr h
    · exact (hnotA h).elim
  -- No element of M0 in [u+3, K] when u+3 ∈ A0.
  have hno_M0_hi_of_u3A : u + 3 ∈ A0 → ∀ x ∈ M0, x ≤ u := by
    intro hu3A x hx
    by_contra! hxu
    have hx3 : u + 3 ≤ x := by
      have hm := hno_mid x (by simp [hx]); omega
    clear hxu
    induction x, hx3 using Nat.le_induction with
    | base => exact (hdisj_hi (u + 3) le_rfl).2 hx hu3A
    | succ x hxx ih => exact ih (hM0_hi_down x hxx hx)
  -- Case split on whether A0 contains any element ≤ u.
  by_cases hA_lo : ∃ v ∈ A0, v ≤ u
  · -- Subcase 1: A0 has an element ≤ u, so 0 ∈ A0.
    obtain ⟨v0, hv0A, hv0u⟩ := hA_lo
    have h0A : 0 ∈ A0 := by
      rcases Nat.eq_zero_or_pos v0 with rfl | hpos
      · exact hv0A
      · exact (hzero_of_A0_lo v0 hv0u hv0A 0 hpos).1
    -- Subcase 1a: A0 has an element ≥ u + 3.
    by_cases hA_hi : ∃ v ∈ A0, u + 3 ≤ v
    · obtain ⟨v1, hv1A, hv1_ge⟩ := hA_hi
      -- Downward induction from v1 gives u + 3 ∈ A0 (since M0, S0 cannot block A0: A → S, A → M!).
      have hA0_hi_down : ∀ w, u + 3 ≤ w → w + 1 ∈ A0 → w ∈ A0 := by
        intro w hw hm
        have hwA : w + 1 ∈ A := hmemA0 _ hm
        have hnotS : w ∉ S := hAS w hwA
        have hnotM : w ∉ M := fun hM => by have := hAM_forb w hwA hM; omega
        have hwY : w ∈ Y := count_mono_of_le hmono hbound w (w + 1) (by omega)
          (by rw [← hTot]; simp [hwA])
        rcases hY_cov w hwY (Or.inr hw) with h | h | h
        · exact (hnotS h).elim
        · exact (hnotM h).elim
        · rw [hA0_def]; exact (Multiset.mem_erase_of_ne (by omega)).mpr h
      have hA0_hi_to_u3 : ∀ v, u + 3 ≤ v → v ∈ A0 → u + 3 ∈ A0 := by
        intro v hv
        induction v, hv using Nat.le_induction with
        | base => exact id
        | succ v hvg ih => exact fun h => ih (hA0_hi_down v hvg h)
      have hu3A : u + 3 ∈ A0 := hA0_hi_to_u3 v1 hv1_ge hv1A
      have hM_le : ∀ x ∈ M0, x ≤ u := hno_M0_hi_of_u3A hu3A
      -- Every element of M0 must be 0 (else 0 ∉ A, contradicting h0A).
      have hM_zero : ∀ x ∈ M0, x = 0 := by
        intro x hx
        by_contra hne
        have hpos : 0 < x := Nat.pos_of_ne_zero hne
        exact (hzero_of_M0_lo x (hM_le x hx) hx 0 hpos).2.2 (hmemA0 0 h0A)
      have hM0_sum0 : M0.sum = 0 := by
        have := sum_le_mul_card (B := M0) (M := 0) (fun x hx => by simp [hM_zero x hx])
        simp at this; exact this
      have hA0_pos : 0 < A0.sum := by
        have := Multiset.le_sum_of_mem hu3A; omega
      omega
    · -- Subcase 1b: A0 ⊆ [0, u].
      push Not at hA_hi
      have hA0_le_u : ∀ x ∈ A0, x ≤ u := by
        intro x hx
        have hnm := hno_mid x (by simp [hx])
        have hlt := hA_hi x hx
        omega
      obtain ⟨a, haA, ha_max⟩ := max_mem_of_card_pos (B := A0) (by omega)
      have hau : a ≤ u := hA0_le_u a haA
      rcases Nat.eq_zero_or_pos a with ha0 | hapos
      · -- a = 0 ⇒ A0.sum = 0 ⇒ S0.sum = M0.sum = 0 ⇒ S = {0^(n-1), u}, M = {0^(n-1), u+1}, A = {0^(n-1), u+2}.
        have hA0_sum0 : A0.sum = 0 := by
          have := sum_le_mul_card (B := A0) (M := 0) (fun x hx => by have := ha_max x hx; omega)
          simp at this; exact this
        have hS0_zero : ∀ x ∈ S0, x = 0 := fun x hx => by
          have := Multiset.le_sum_of_mem hx; omega
        have hM0_zero : ∀ x ∈ M0, x = 0 := fun x hx => by
          have := Multiset.le_sum_of_mem hx; omega
        have hA0_zero : ∀ x ∈ A0, x = 0 := fun x hx => by
          have := ha_max x hx; omega
        have hu2K : u + 2 ≤ K := hbound (u + 2) (by rw [← hTot]; simp [hu2A])
        have hcu : c = u + 1 := by omega
        omega
      · -- a ≥ 1 ⇒ 0 ∈ A0, max A0 = a, all of S0 ≥ a ⇒ A0.sum < (n-1)*a ≤ S0.sum, contradiction!
        have hS_ge_a : ∀ x ∈ S0, a ≤ x := by
          intro x hx
          by_contra! hxa
          exact (hzero_of_A0_lo a hau haA x hxa).2.1 (hmemS0 x hx)
        have h1 := sum_lt_mul_card ha_max ⟨0, h0A, hapos⟩
        have h2 := mul_card_le_sum hS_ge_a
        rw [hA0c] at h1; rw [hS0c] at h2; omega
  · -- Subcase 2: A0 has NO element ≤ u, so A0 ⊆ [u+3, K].
    push Not at hA_lo
    have hA0_ge3 : ∀ x ∈ A0, u + 3 ≤ x := by
      intro x hx
      have hgt := hA_lo x hx
      have hnm := hno_mid x (by simp [hx])
      omega
    obtain ⟨v1, hv1A⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < A0.card)
    have hA0_hi_down : ∀ w, u + 3 ≤ w → w + 1 ∈ A0 → w ∈ A0 := by
      intro w hw hm
      have hwA : w + 1 ∈ A := hmemA0 _ hm
      have hnotS : w ∉ S := hAS w hwA
      have hnotM : w ∉ M := fun hM => by have := hAM_forb w hwA hM; omega
      have hwY : w ∈ Y := count_mono_of_le hmono hbound w (w + 1) (by omega)
        (by rw [← hTot]; simp [hwA])
      rcases hY_cov w hwY (Or.inr hw) with h | h | h
      · exact (hnotS h).elim
      · exact (hnotM h).elim
      · rw [hA0_def]; exact (Multiset.mem_erase_of_ne (by omega)).mpr h
    have hA0_hi_to_u3 : ∀ v, u + 3 ≤ v → v ∈ A0 → u + 3 ∈ A0 := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => exact id
      | succ v hvg ih => exact fun h => ih (hA0_hi_down v hvg h)
    have hu3A : u + 3 ∈ A0 := hA0_hi_to_u3 v1 (hA0_ge3 v1 hv1A) hv1A
    have hM_le : ∀ x ∈ M0, x ≤ u := hno_M0_hi_of_u3A hu3A
    have h1 := sum_le_mul_card hM_le
    have h2 := mul_card_le_sum hA0_ge3
    rw [hM0c] at h1; rw [hA0c] at h2
    have hnl : 1 ≤ n - 1 := by omega
    nlinarith

private lemma sq_swap_lt {a b : ℕ} (h : a + 2 ≤ b + 1) :
    (a + 1) ^ 2 + b ^ 2 < a ^ 2 + (b + 1) ^ 2 := by
  nlinarith

theorem blocks_three :
    ∀ n K c : ℕ, 2 ≤ n → 1 ≤ K → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * 3 →
      ∑ v ∈ range (K + 1), v * y v = c * 3 →
      ∃ B : Fin 3 → Bag, (∀ i, IsBlock n K c (B i)) ∧
        ∑ i, B i = countMultiset K y := by
  intro n K c hn _ hcK y hy mass wt
  obtain ⟨Y, hYeq⟩ : ∃ Y, Y = countMultiset K y := ⟨_, rfl⟩
  rw [← hYeq]
  have hYcard : Y.card = n * 3 := by rw [hYeq, card_countMultiset, mass]
  have hYsum : Y.sum = c * 3 := by rw [hYeq, sum_countMultiset, wt]
  have hbound : ∀ x ∈ Y, x ≤ K := fun x hx => mem_countMultiset_le (hYeq ▸ hx)
  have hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v := by
    intro v hv
    rw [hYeq, count_countMultiset, count_countMultiset, if_pos (by omega), if_pos (by omega)]
    exact hy v hv
  classical
  let P (e : ℕ) := ∃ S M A : Bag, S.card = n ∧ M.card = n ∧ A.card = n ∧
    S + M + A = Y ∧ S.sum ^ 2 + M.sum ^ 2 + A.sum ^ 2 = e
  have ex : ∃ e, P e := by
    obtain ⟨F, hF, eF⟩ := deal Y hYcard
    refine ⟨_, F 0, F 1, F 2, hF 0, hF 1, hF 2, ?_, rfl⟩
    simpa [Fin.sum_univ_three, add_assoc] using eF
  obtain ⟨S, M, A, hSc, hMc, hAc, hTot, hE⟩ := Nat.find_spec ex
  have best : ∀ X Y' Z : Bag, X.card = n → Y'.card = n → Z.card = n → X + Y' + Z = Y →
      S.sum ^ 2 + M.sum ^ 2 + A.sum ^ 2 ≤ X.sum ^ 2 + Y'.sum ^ 2 + Z.sum ^ 2 := by
    intro X Y' Z h1 h2 h3 h4
    rw [hE]
    exact Nat.find_min' ex ⟨X, Y', Z, h1, h2, h3, h4, rfl⟩
  -- Sort (S, M, A) by sum into (B0, B1, B2) with B0.sum ≤ B1.sum ≤ B2.sum.
  have hsort : ∃ B0 B1 B2 : Bag, B0.card = n ∧ B1.card = n ∧ B2.card = n ∧
      B0 + B1 + B2 = Y ∧ B0.sum ≤ B1.sum ∧ B1.sum ≤ B2.sum ∧
      B0.sum ^ 2 + B1.sum ^ 2 + B2.sum ^ 2 = S.sum ^ 2 + M.sum ^ 2 + A.sum ^ 2 := by
    rcases le_total S.sum M.sum with hSM | hMS
    · rcases le_total M.sum A.sum with hMA | hAM
      · exact ⟨S, M, A, hSc, hMc, hAc, hTot, hSM, hMA, rfl⟩
      · rcases le_total S.sum A.sum with hSA | hAS
        · exact ⟨S, A, M, hSc, hAc, hMc, by rw [← hTot]; ac_rfl, hSA, hAM, by ring⟩
        · exact ⟨A, S, M, hAc, hSc, hMc, by rw [← hTot]; ac_rfl, hAS, hSM, by ring⟩
    · rcases le_total S.sum A.sum with hSA | hAS
      · exact ⟨M, S, A, hMc, hSc, hAc, by rw [← hTot]; ac_rfl, hMS, hSA, by ring⟩
      · rcases le_total M.sum A.sum with hMA | hAM
        · exact ⟨M, A, S, hMc, hAc, hSc, by rw [← hTot]; ac_rfl, hMA, hAS, by ring⟩
        · exact ⟨A, M, S, hAc, hMc, hSc, by rw [← hTot]; ac_rfl, hAM, hMS, by ring⟩
  obtain ⟨B0, B1, B2, h0c, h1c, h2c, hBtot, h01, h12, hBE⟩ := hsort
  have hBbest : ∀ X Y' Z : Bag, X.card = n → Y'.card = n → Z.card = n → X + Y' + Z = Y →
      B0.sum ^ 2 + B1.sum ^ 2 + B2.sum ^ 2 ≤ X.sum ^ 2 + Y'.sum ^ 2 + Z.sum ^ 2 := by
    intro X Y' Z h1 h2 h3 h4; rw [hBE]; exact best X Y' Z h1 h2 h3 h4
  have hBsum : B0.sum + B1.sum + B2.sum = 3 * c := by
    have := congrArg Multiset.sum hBtot
    rw [Multiset.sum_add, Multiset.sum_add, hYsum] at this; omega
  -- Gap ≥ 2 in (B0, B1, B2) is killed immediately by no_gap_step.
  have no_gap_21 : B1.sum + 2 ≤ B2.sum → False := by
    intro hgap
    have hno : ∀ v, v + 1 ∈ B2 → v ∉ B0 + B1 := by
      intro v hv hw
      rw [Multiset.mem_add] at hw
      rcases hw with hw0 | hw1
      · obtain ⟨B0', B2', _, _, c0, c2, s0, s2, ht⟩ := swap_pair hw0 hv
        have hb := hBbest B0' B1 B2' (c0.trans h0c) h1c (c2.trans h2c)
          (by calc B0' + B1 + B2' = (B0' + B2') + B1 := by ac_rfl
                _ = (B0 + B2) + B1 := by rw [ht]
                _ = B0 + B1 + B2 := by ac_rfl
                _ = Y := hBtot)
        have h2s : B2.sum = B2'.sum + 1 := by omega
        rw [s0, h2s] at hb
        have hlt := sq_swap_lt (a := B0.sum) (b := B2'.sum) (by omega)
        linarith
      · obtain ⟨B1', B2', _, _, c1, c2, s1, s2, ht⟩ := swap_pair hw1 hv
        have hb := hBbest B0 B1' B2' h0c (c1.trans h1c) (c2.trans h2c)
          (by calc B0 + B1' + B2' = B0 + (B1' + B2') := by ac_rfl
                _ = B0 + (B1 + B2) := by rw [ht]
                _ = B0 + B1 + B2 := by ac_rfl
                _ = Y := hBtot)
        have h2s : B2.sum = B2'.sum + 1 := by omega
        rw [s1, h2s] at hb
        have hlt := sq_swap_lt (a := B1.sum) (b := B2'.sum) (by omega)
        linarith
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := B2) (by omega)
    have hge : ∀ w ∈ B1, vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hBtot, add_comm (B0 + B1) B2, Multiset.mem_add] at hx
          exact hx)
        (fun x hx => by rw [← hBtot, Multiset.mem_add]; exact Or.inr hx)
        hno hvm w hwv (Multiset.mem_add.mpr (Or.inr hw))
    have h1 := sum_le_mul_card hmax
    have h2 := mul_card_le_sum hge
    rw [h2c] at h1; rw [h1c] at h2; omega
  have no_gap_10 : B0.sum + 2 ≤ B1.sum → False := by
    intro hgap
    have hno : ∀ v, v + 1 ∈ B1 + B2 → v ∉ B0 := by
      intro v hv hw0
      rw [Multiset.mem_add] at hv
      rcases hv with hv1 | hv2
      · obtain ⟨B0', B1', _, _, c0, c1, s0, s1, ht⟩ := swap_pair hw0 hv1
        have hb := hBbest B0' B1' B2 (c0.trans h0c) (c1.trans h1c) h2c
          (by rw [ht, hBtot])
        have h1s : B1.sum = B1'.sum + 1 := by omega
        rw [s0, h1s] at hb
        have hlt := sq_swap_lt (a := B0.sum) (b := B1'.sum) (by omega)
        linarith
      · obtain ⟨B0', B2', _, _, c0, c2, s0, s2, ht⟩ := swap_pair hw0 hv2
        have hb := hBbest B0' B1 B2' (c0.trans h0c) h1c (c2.trans h2c)
          (by calc B0' + B1 + B2' = (B0' + B2') + B1 := by ac_rfl
                _ = (B0 + B2) + B1 := by rw [ht]
                _ = B0 + B1 + B2 := by ac_rfl
                _ = Y := hBtot)
        have h2s : B2.sum = B2'.sum + 1 := by omega
        rw [s0, h2s] at hb
        have hlt := sq_swap_lt (a := B0.sum) (b := B2'.sum) (by omega)
        linarith
    obtain ⟨vm, hvm, hmax⟩ := max_mem_of_card_pos (B := B1 + B2) (by simp [h1c, h2c]; omega)
    have hge : ∀ w ∈ B0, vm ≤ w := by
      intro w hw
      by_contra! hwv
      exact no_gap_step hmono hbound
        (fun x hx => by
          rw [← hBtot, add_assoc, Multiset.mem_add] at hx
          exact hx.symm)
        (fun x hx => by rw [← hBtot, add_assoc, Multiset.mem_add]; exact Or.inr hx)
        hno hvm w hwv hw
    have h1 := mul_card_le_sum hge
    rw [h0c] at h1
    rw [Multiset.mem_add] at hvm
    rcases hvm with h1m | h2m
    · have h2 := sum_le_mul_card (B := B1) (fun x hx => hmax x (Multiset.mem_add.mpr (Or.inl hx)))
      rw [h1c] at h2; omega
    · have h2 := sum_le_mul_card (B := B2) (fun x hx => hmax x (Multiset.mem_add.mpr (Or.inr hx)))
      rw [h2c] at h2; omega
  have hg1 : B1.sum ≤ B0.sum + 1 := by by_contra h; exact no_gap_10 (by omega)
  have hg2 : B2.sum ≤ B1.sum + 1 := by by_contra h; exact no_gap_21 (by omega)
  by_cases heq : B0.sum = c ∧ B1.sum = c ∧ B2.sum = c
  · refine ⟨![B0, B1, B2], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨h0c, fun x hx => hbound x (by rw [← hBtot, add_assoc, Multiset.mem_add]; exact Or.inl (by simpa using hx)), heq.1⟩
      · exact ⟨h1c, fun x hx => hbound x (by rw [← hBtot, Multiset.mem_add]; exact Or.inl (Multiset.mem_add.mpr (Or.inr (by simpa using hx)))), heq.2.1⟩
      · exact ⟨h2c, fun x hx => hbound x (by rw [← hBtot, Multiset.mem_add]; exact Or.inr (by simpa using hx)), heq.2.2⟩
    · simpa [Fin.sum_univ_three, add_assoc] using hBtot
  · have hsp : B0.sum + 1 = c ∧ B1.sum = c ∧ B2.sum = c + 1 := by omega
    have hbb : ∀ X Y' Z : Bag, X.card = n → Y'.card = n → Z.card = n → X + Y' + Z = Y →
        (c - 1) ^ 2 + c ^ 2 + (c + 1) ^ 2 ≤ X.sum ^ 2 + Y'.sum ^ 2 + Z.sum ^ 2 := by
      intro X Y' Z h1 h2 h3 h4
      have := hBbest X Y' Z h1 h2 h3 h4
      have hb0 : B0.sum = c - 1 := by omega
      rwa [hb0, hsp.2.1, hsp.2.2] at this
    exact (no_triple_spread hn hcK Y hbound hmono hbb B0 B1 B2 h0c h1c h2c hsp.1 hsp.2.1 hsp.2.2 hBtot).elim

theorem blocks_one :
    ∀ n K c : ℕ, 1 ≤ n → 1 ≤ K → K ≤ c →
    ∀ y : ℕ → ℕ, ∑ v ∈ range (K + 1), y v = n * 1 → ∑ v ∈ range (K + 1), v * y v = c * 1 →
      ∃ B : Fin 1 → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i = countMultiset K y := by
  intro n K c _ _ _ y mass wt
  refine ⟨fun _ => countMultiset K y, ?_, by simp⟩
  intro _
  exact ⟨by rw [card_countMultiset]; omega, fun x hx => mem_countMultiset_le hx,
    by rw [sum_countMultiset]; omega⟩

theorem blocks_two :
    ∀ n K c : ℕ, 2 ≤ n → 1 ≤ K → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * 2 → ∑ v ∈ range (K + 1), v * y v = c * 2 →
      ∃ B : Fin 2 → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i = countMultiset K y := by
  intro n K c _ _ _ y hy mass wt
  let Y := countMultiset K y
  have hbound : ∀ x ∈ Y, x ≤ K := fun x hx => mem_countMultiset_le hx
  have hmono : ∀ v < K, Y.count (v + 1) ≤ Y.count v := by
    intro v hv
    rw [count_countMultiset, count_countMultiset, if_pos (by omega), if_pos (by omega)]
    exact hy v hv
  obtain ⟨A, B, hAc, hBc, hAs, hBs, hAB⟩ := min_energy_two Y
    (by rw [card_countMultiset, mass]) (by rw [sum_countMultiset, wt]) hbound hmono
  refine ⟨![A, B], ?_, by simpa [Fin.sum_univ_two] using hAB⟩
  intro i
  fin_cases i
  · exact ⟨hAc, fun x hx => hbound x (by rw [← hAB, Multiset.mem_add]; exact Or.inl (by simpa using hx)), hAs⟩
  · exact ⟨hBc, fun x hx => hbound x (by rw [← hAB, Multiset.mem_add]; exact Or.inr (by simpa using hx)), hBs⟩

theorem blocks_le_three :
    ∀ n K m c : ℕ, 2 ≤ n → 1 ≤ K → 1 ≤ m → m ≤ 3 → K ≤ c →
    ∀ y : ℕ → ℕ, (∀ v, v < K → y (v + 1) ≤ y v) →
      ∑ v ∈ range (K + 1), y v = n * m → ∑ v ∈ range (K + 1), v * y v = c * m →
      ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i = countMultiset K y := by
  intro n K m c hn hK hm hm3 hcK y hy mass wt
  interval_cases m
  · exact blocks_one n K c (by omega) hK hcK y mass wt
  · exact blocks_two n K c hn hK hcK y hy mass wt
  · exact blocks_three n K c hn hK hcK y hy mass wt

end SmallBlocks
