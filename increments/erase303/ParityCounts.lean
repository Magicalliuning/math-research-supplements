import SharpLength
/-!
# Odd-length term count and start-parity lower bounds on OEIS A303462

Formalizes item 3 of @Ho2ru's A303462 board note 2663053 from `FrequencyBounds.lean` and
`SharpLength.lean`:
* `oddLenCount N`: number of odd-length terms among `p < N`,
* `startParityCount N par`: number of terms `p < N` with `cut p % 2 = par.val`.

Main theorems (zero `sorry`, explicit constants):
* `term_count_le_odd_and_zeros`: for all `N r : ℕ`,
  `N ≤ 13 * 10 ^ r * oddLenCount N + 10 ^ (2 * r) + Z N r`.
* `odd_length_lower_bound`: for all `N ≥ 10 ^ 280`,
  `N ≤ 26 * 10 ^ 92 * (log₁₀ N + 2) * (log₁₀ (log₁₀ N + 2) + 2) ^ 27 * oddLenCount N`.
* `odd_length_start_parity_balanced`: the odd-length terms with even and odd start parity
  differ in count by at most 1 (in fact `e0 = e1` when `cut N` is even, `e0 = e1 + 1` when odd).
* `start_parity_lower_bound`: both start parities `0` and `1` occur at least
  `oddLenCount N / 2` times among `p < N`, hence `≫ N / (log N · (log log N)^27)`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

def oddLenCount (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun p => (W p).length % 2 = 1).card

def startParityCount (N : ℕ) (par : Fin 2) : ℕ :=
  ((Finset.range N).filter fun p => cut p % 2 = par.val).card

/-! ## Exact alternation of start parities of odd-length terms -/

theorem odd_length_start_parity_balanced (N : ℕ) :
    let e0 := ((Finset.range N).filter fun p => (W p).length % 2 = 1 ∧ cut p % 2 = 0).card
    let e1 := ((Finset.range N).filter fun p => (W p).length % 2 = 1 ∧ cut p % 2 = 1).card
    (cut N % 2 = 0 → e0 = e1) ∧ (cut N % 2 = 1 → e0 = e1 + 1) := by
  induction N with
  | zero => simp [cut0]
  | succ k ih =>
    simp only [Finset.range_add_one, Finset.filter_insert]
    have hadd := add k
    by_cases hodd : (W k).length % 2 = 1
    · by_cases hpar : cut k % 2 = 0
      · have h1 := ih.1 hpar
        rw [if_pos ⟨hodd, hpar⟩, if_neg (by omega),
          Finset.card_insert_of_notMem (by simp)]
        exact ⟨fun h => by omega, fun _ => by omega⟩
      · have hpar1 : cut k % 2 = 1 := by omega
        have h1 := ih.2 hpar1
        rw [if_neg (by omega), if_pos ⟨hodd, hpar1⟩,
          Finset.card_insert_of_notMem (by simp)]
        exact ⟨fun _ => by omega, fun h => by omega⟩
    · have h0 : ¬((W k).length % 2 = 1 ∧ cut k % 2 = 0) := fun h => hodd h.1
      have h1 : ¬((W k).length % 2 = 1 ∧ cut k % 2 = 1) := fun h => hodd h.1
      rw [if_neg h0, if_neg h1]
      exact ⟨fun h => ih.1 (by omega), fun h => ih.2 (by omega)⟩

theorem odd_len_div_two_le_start_parity (N : ℕ) (par : Fin 2) :
    oddLenCount N / 2 ≤ startParityCount N par := by
  let S0 := (Finset.range N).filter fun p => (W p).length % 2 = 1 ∧ cut p % 2 = 0
  let S1 := (Finset.range N).filter fun p => (W p).length % 2 = 1 ∧ cut p % 2 = 1
  have hsum : oddLenCount N = S0.card + S1.card := by
    unfold oddLenCount
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.range N).filter fun p => (W p).length % 2 = 1)
      (p := fun p => cut p % 2 = 0)
    have h0 : ((Finset.range N).filter fun p => (W p).length % 2 = 1).filter
        (fun p => cut p % 2 = 0) = S0 := by ext p; simp [S0, and_assoc]
    have h1 : ((Finset.range N).filter fun p => (W p).length % 2 = 1).filter
        (fun p => ¬cut p % 2 = 0) = S1 := by
      ext p; simp only [S1, Finset.mem_filter]; constructor
      · intro ⟨⟨hr, ho⟩, hn⟩; exact ⟨hr, ho, by omega⟩
      · intro ⟨hr, ho, h1⟩; exact ⟨⟨hr, ho⟩, by omega⟩
    rw [h0, h1] at this
    exact this.symm
  have hbal := odd_length_start_parity_balanced N
  dsimp only at hbal
  have hle : oddLenCount N / 2 ≤ (if par = 0 then S0 else S1).card := by
    by_cases hcp : cut N % 2 = 0
    · have h01 : S0.card = S1.card := hbal.1 hcp
      cases par using Fin.cases with
      | zero => simp; omega
      | succ j => simp; omega
    · have h01 : S0.card = S1.card + 1 := hbal.2 (by omega)
      cases par using Fin.cases with
      | zero => simp; omega
      | succ j => simp; omega
  have hsub : (if par = 0 then S0 else S1).card ≤ startParityCount N par := by
    unfold startParityCount
    apply Finset.card_le_card
    cases par using Fin.cases with
    | zero => intro p hp; simp only [Finset.mem_filter, S0, ↓reduceIte] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
    | succ j =>
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      intro p hp
      change p ∈ S1 at hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp'.1, hp'.2.2⟩
  exact hle.trans hsub

/-! ## Charging even-length terms to odd-length terms -/

/-- Helper: lower bound on `chargedOf N` for any well-formed odd-length signature with `par = 0`
(supports `r' = 1`, where `f' = 0` and `10 ^ 0 = 1`). -/
private theorem charged_card_ge_par0 {N p r' : ℕ} (hpN : p < N)
    (hr'_odd : r' % 2 = 1) (hr'_lt : r' < (W p).length) (hpar : cut p % 2 = 0)
    (s : ShortSig) (hs : s = (r', (0 : Fin 2),
      (List.range r').map fun j => if j % 2 = 0 then (W p).getD j 0 else 0)) :
    10 ^ (r' / 2) ≤ (chargedOf N s).card := by
  let f' := r' / 2
  let assign (g : Fin f' → Fin 10) (j : ℕ) : ℕ :=
    if j % 2 = 0 then (W p).getD j 0
    else if h : j / 2 < f' then (g ⟨j / 2, h⟩).val
    else 0
  have ex (g : Fin f' → Fin 10) : ∃ i ∈ chargedOf N s,
      ∀ q : Fin f', (W i).getD (2 * q.val + 1) 0 = (g q).val := by
    have hsup : Supports 0 (assign g) := by
      constructor
      · intro j; unfold assign; split
        · exact word_bound _ _
        split
        · exact Fin.isLt _
        · decide
      · intro _; simp only [assign, Nat.zero_mod, ↓reduceIte]; exact lead (step p).1.1
    obtain ⟨x, hx, lx, wx⟩ := large_word (assign g) hsup (r' - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r')] at lx wx
    have hfits : Fits (stream p) x := by
      apply compatible (lx.trans_lt hr'_lt)
      · rw [lx]; intro j hj he
        rw [wx j hj]; dsimp only [assign]; rw [if_pos (by omega)]
      · rw [lx]; intro he; omega
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hx hfits (shorter (lx.trans_lt hr'_lt)))
    have ip : i < p := by rwa [terms_length] at hi
    have aw : W i = word x := by
      have eq := terms_getD_eq_a (n := i + 1) (N := p) (by omega) (by omega)
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
      rw [W, ← eq]
    refine ⟨i, ?_, ?_⟩
    · subst hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ip.trans hpN), by rw [aw, lx], ?_⟩
      intro j hj he
      dsimp only at hj he ⊢
      have hj0 : j % 2 = 0 := by simpa using he
      rw [aw, wx j hj]; dsimp only [assign]
      rw [if_pos hj0]
      conv_rhs =>
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hj),
          List.getElem_map, List.getElem_range, if_pos hj0]
    · intro q
      have hql : 2 * q.val + 1 < r' := by have := q.isLt; dsimp [f'] at *; omega
      have hd : (2 * q.val + 1) / 2 = q.val := by omega
      rw [aw, wx _ hql]; dsimp only [assign]; rw [if_neg (by omega)]
      simp only [hd, dif_pos q.isLt]
  let pick (g : Fin f' → Fin 10) : ℕ := Classical.choose (ex g)
  have hspec (g) := Classical.choose_spec (ex g)
  have hcard : (Finset.univ : Finset (Fin f' → Fin 10)).card ≤ (chargedOf N s).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro g _; exact (hspec g).1
    · intro g₁ _ g₂ _ heq
      have h1 := (hspec g₁).2
      have h2 := (hspec g₂).2
      dsimp only [pick] at heq
      rw [heq] at h1
      funext q; apply Fin.ext; exact (h1 q).symm.trans (h2 q)
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hcard

/-- Helper: lower bound on `chargedOf N` for any legal odd-length guarded truncation at `par = 1`. -/
private theorem charged_card_ge_par1 {N p s_idx : ℕ} (hpN : p < N)
    (hlt : 2 * s_idx + 1 < (W p).length) (hpar : cut p % 2 = 1)
    (hguard : (W p).getD (2 * s_idx + 1) 0 ≠ 0)
    (sig : ShortSig) (hsig : sig = (2 * s_idx + 1, (1 : Fin 2),
      (List.range (2 * s_idx + 1)).map fun j => if j % 2 = 1 then (W p).getD j 0 else 0)) :
    9 * 10 ^ s_idx ≤ (chargedOf N sig).card := by
  let assign (d : Fin 9) (g : Fin s_idx → Fin 10) (j : ℕ) : ℕ :=
    if j % 2 = 1 then (W p).getD j 0
    else if j = 0 then d.val + 1
    else if h : j / 2 - 1 < s_idx then (g ⟨j / 2 - 1, h⟩).val
    else 0
  have ex (z : Fin 9 × (Fin s_idx → Fin 10)) : ∃ i ∈ chargedOf N sig,
      (W i).getD 0 0 = z.1.val + 1 ∧
      ∀ q : Fin s_idx, (W i).getD (2 * (q.val + 1)) 0 = (z.2 q).val := by
    have hsup : Supports 0 (assign z.1 z.2) := by
      constructor
      · intro j; unfold assign; split
        · exact word_bound _ _
        split
        · omega
        split
        · exact Fin.isLt _
        · decide
      · intro _; simp [assign]
    obtain ⟨x, hx, lx, wx⟩ := large_word (assign z.1 z.2) hsup (2 * s_idx)
    have hfits : Fits (stream p) x := by
      apply compatible (lx.trans_lt hlt)
      · rw [lx]; intro j hj he
        rw [wx j hj]; dsimp only [assign]; rw [if_pos (by omega)]
      · rw [lx]; intro _; exact hguard
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (earlier hx hfits (shorter (lx.trans_lt hlt)))
    have ip : i < p := by rwa [terms_length] at hi
    have aw : W i = word x := by
      have eq := terms_getD_eq_a (n := i + 1) (N := p) (by omega) (by omega)
      rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he] at eq
      rw [W, ← eq]
    refine ⟨i, ?_, ?_, ?_⟩
    · subst hsig
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ip.trans hpN), by rw [aw, lx], ?_⟩
      intro j hj he
      dsimp only at hj he ⊢
      have hj1 : j % 2 = 1 := by change (1 + j) % 2 = 0 at he; omega
      rw [aw, wx j hj]; dsimp only [assign]
      rw [if_pos hj1]
      conv_rhs =>
        rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hj),
          List.getElem_map, List.getElem_range, if_pos hj1]
    · rw [aw, wx 0 (by omega)]; dsimp only [assign]; simp
    · intro q
      have hql : 2 * (q.val + 1) < 2 * s_idx + 1 := by have := q.isLt; omega
      have hd : 2 * (q.val + 1) / 2 - 1 = q.val := by omega
      rw [aw, wx _ hql]; dsimp only [assign]; rw [if_neg (by omega), if_neg (by omega)]
      simp only [hd, dif_pos q.isLt]
  let pick (z : Fin 9 × (Fin s_idx → Fin 10)) : ℕ := Classical.choose (ex z)
  have hspec (z) := Classical.choose_spec (ex z)
  have hcard : (Finset.univ : Finset (Fin 9 × (Fin s_idx → Fin 10))).card ≤
      (chargedOf N sig).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro z _; exact (hspec z).1
    · intro z₁ _ z₂ _ heq
      have h1 := hspec z₁; have h2 := hspec z₂
      dsimp only [pick] at heq
      rw [heq] at h1
      apply Prod.ext
      · apply Fin.ext; have := h1.2.1.symm.trans h2.2.1; omega
      · funext q; apply Fin.ext; exact (h1.2.2 q).symm.trans (h2.2.2 q)
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using hcard

private theorem sum_charged_odd_le (N : ℕ) (sigs : Finset ShortSig) (par : Fin 2)
    (hodd : ∀ s ∈ sigs, s.1 % 2 = 1)
    (hpar : ∀ s ∈ sigs, s.2.1 = par)
    (hwf : ∀ s ∈ sigs, s.2.2.length = s.1 ∧
      ∀ j < s.1, (s.2.1.val + j) % 2 ≠ 0 → s.2.2.getD j 0 = 0) :
    ∑ s ∈ sigs, (chargedOf N s).card ≤ oddLenCount N := by
  have hpw : (sigs : Set ShortSig).PairwiseDisjoint (chargedOf N) := by
    intro s₁ hs₁ s₂ hs₂ hne
    change Disjoint (chargedOf N s₁) (chargedOf N s₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have e1 := eq_sigAtPar_of_mem_charged (hwf s₁ hs₁) hi₁
    have e2 := eq_sigAtPar_of_mem_charged (hwf s₂ hs₂) hi₂
    rw [hpar s₁ hs₁] at e1; rw [hpar s₂ hs₂] at e2
    exact hne (e1.trans e2.symm)
  rw [← Finset.card_biUnion hpw]
  unfold oddLenCount
  apply Finset.card_le_card
  intro i hi
  obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.mp hi
  have hm := Finset.mem_filter.mp his
  exact Finset.mem_filter.mpr ⟨hm.1, by rw [hm.2.1]; exact hodd s hs⟩

private theorem sum_pow_ten_succ_le (r : ℕ) :
    ∑ h ∈ Finset.range r, 10 ^ (h + 1) ≤ 2 * 10 ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- Core inequality from @Ho2ru note 2663053 item 3: for all `N r : ℕ`,
`N ≤ 13 * 10 ^ r * oddLenCount N + 10 ^ (2 * r) + Z N r`. -/
theorem term_count_le_odd_and_zeros (N r : ℕ) :
    N ≤ 13 * 10 ^ r * oddLenCount N + 10 ^ (2 * r) + Z N r := by
  let S_odd := (Finset.range N).filter fun p => (W p).length % 2 = 1
  let S_ee := (Finset.range N).filter fun p => (W p).length % 2 = 0 ∧ cut p % 2 = 0
  let S_eo := (Finset.range N).filter fun p => (W p).length % 2 = 0 ∧ cut p % 2 = 1
  have hcov : Finset.range N ⊆ S_odd ∪ S_ee ∪ S_eo := by
    intro p hp
    by_cases ho : (W p).length % 2 = 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, ho⟩))
    · by_cases hpar : cut p % 2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, by omega, hpar⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega, by omega⟩)
  have hN_le : N ≤ S_odd.card + S_ee.card + S_eo.card := by
    calc
      N = (Finset.range N).card := by simp
      _ ≤ (S_odd ∪ S_ee ∪ S_eo).card := Finset.card_le_card hcov
      _ ≤ (S_odd ∪ S_ee).card + S_eo.card := Finset.card_union_le _ _
      _ ≤ S_odd.card + S_ee.card + S_eo.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  -- Part (b): S_ee.card ≤ 10 * oddLenCount N.
  have hSee_bd : S_ee.card ≤ 10 * oddLenCount N := by
    let sigEE (p : ℕ) : ShortSig :=
      ((W p).length - 1, (0 : Fin 2),
        (List.range ((W p).length - 1)).map fun j => if j % 2 = 0 then (W p).getD j 0 else 0)
    let sigs := S_ee.image sigEE
    let fib (s : ShortSig) := S_ee.filter fun p => sigEE p = s
    have hpart : S_ee.card ≤ ∑ s ∈ sigs, (fib s).card := by
      have hsub : S_ee ⊆ sigs.biUnion fib := fun p hp =>
        Finset.mem_biUnion.mpr ⟨sigEE p, Finset.mem_image_of_mem _ hp,
          Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hfib (s : ShortSig) (hs : s ∈ sigs) : (fib s).card ≤ 10 * (chargedOf N s).card := by
      obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hs
      have hm₀ := Finset.mem_filter.mp hp₀
      have hlen_pos : 2 ≤ (W p₀).length := by
        have : 1 ≤ (W p₀).length := headsize (step p₀).1.1
        omega
      have hr'_odd : ((W p₀).length - 1) % 2 = 1 := by omega
      have hch := charged_card_ge_par0 (Finset.mem_range.mp hm₀.1) hr'_odd
        (by omega : (W p₀).length - 1 < (W p₀).length) hm₀.2.2 (sigEE p₀) rfl
      let f := (W p₀).length / 2
      have hcard : (fib (sigEE p₀)).card ≤
          (Finset.univ : Finset (Fin f → Fin 10)).card := by
        apply Finset.card_le_card_of_injOn
          (fun p => fun q : Fin f => ⟨(W p).getD (2 * q.val + 1) 0, word_bound _ _⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := Finset.mem_filter.mp hp₁
          have h2 := Finset.mem_filter.mp hp₂
          have h1m := Finset.mem_filter.mp h1.1
          have h2m := Finset.mem_filter.mp h2.1
          have hl1 : (W p₁).length - 1 = (W p₀).length - 1 := congrArg Prod.fst h1.2
          have hl2 : (W p₂).length - 1 = (W p₀).length - 1 := congrArg Prod.fst h2.2
          have hlen1 : (W p₁).length = (W p₀).length := by omega
          have hlen2 : (W p₂).length = (W p₀).length := by omega
          apply same_word_index
          apply List.ext_getElem (hlen1.trans hlen2.symm)
          intro j hj1 hj2
          rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2]
          by_cases he : j % 2 = 0
          · have hjr : j < (W p₀).length - 1 := by omega
            have e1 : (sigEE p₁).2.2.getD j 0 = (sigEE p₀).2.2.getD j 0 := by rw [h1.2]
            have e2 : (sigEE p₂).2.2.getD j 0 = (sigEE p₀).2.2.getD j 0 := by rw [h2.2]
            have g1 : (sigEE p₁).2.2.getD j 0 = (W p₁).getD j 0 := by
              unfold sigEE; dsimp only
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
                List.getElem_range, if_pos he]
            have g2 : (sigEE p₂).2.2.getD j 0 = (W p₂).getD j 0 := by
              unfold sigEE; dsimp only
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
                List.getElem_range, if_pos he]
            exact g1.symm.trans (e1.trans (e2.symm.trans g2))
          · let q : Fin f := ⟨j / 2, by dsimp [f]; omega⟩
            have eq := congrArg Fin.val (congrFun heq q)
            change (W p₁).getD (2 * (j / 2) + 1) 0 = (W p₂).getD (2 * (j / 2) + 1) 0 at eq
            rwa [show 2 * (j / 2) + 1 = j by omega] at eq
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
      have hf_eq : f = ((W p₀).length - 1) / 2 + 1 := by dsimp [f]; omega
      rw [hf_eq, pow_succ'] at hcard
      exact hcard.trans (Nat.mul_le_mul_left 10 hch)
    have hsum := sum_charged_odd_le N sigs 0
      (fun s hs => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
        have := (Finset.mem_filter.mp hp).2.1
        have : 1 ≤ (W p).length := headsize (step p).1.1
        dsimp [sigEE]; omega)
      (fun s hs => by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs; rfl)
      (fun s hs => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs
        refine ⟨by simp [sigEE], fun j hj hn => ?_⟩
        dsimp only [sigEE] at hj hn ⊢
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range,
          if_neg (by change ¬(0 + j) % 2 = 0 at hn; omega)])
    calc
      S_ee.card ≤ ∑ s ∈ sigs, (fib s).card := hpart
      _ ≤ ∑ s ∈ sigs, 10 * (chargedOf N s).card := Finset.sum_le_sum hfib
      _ = 10 * ∑ s ∈ sigs, (chargedOf N s).card := (Finset.mul_sum _ _ _).symm
      _ ≤ 10 * oddLenCount N := Nat.mul_le_mul_left 10 hsum
  -- Part (c): split S_eo into small (< 2r), trailing-zeros (≥ r forced zeros), and last-nonzero (h < r).
  have hSeo_bd : S_eo.card ≤ 2 * 10 ^ r * oddLenCount N + 10 ^ (2 * r) + Z N r := by
    let S_small := S_eo.filter fun p => (W p).length < 2 * r
    let S_zeros := S_eo.filter fun p => 2 * r ≤ (W p).length ∧
      ∀ q < r, (W p).getD ((W p).length - 2 * r + 2 * q + 1) 0 = 0
    let S_h (h : ℕ) := S_eo.filter fun p => 2 * r ≤ (W p).length ∧
      (W p).getD ((W p).length - 2 * (h + 1) + 1) 0 ≠ 0 ∧
      ∀ q < h, (W p).getD ((W p).length - 2 * (h - q) + 1) 0 = 0
    have hcov_eo : S_eo ⊆ S_small ∪ S_zeros ∪ (Finset.range r).biUnion S_h := by
      intro p hp
      by_cases hsm : (W p).length < 2 * r
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hsm⟩))
      push Not at hsm
      by_cases haz : ∀ q < r, (W p).getD ((W p).length - 2 * r + 2 * q + 1) 0 = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, hsm, haz⟩))
      push Not at haz
      have hex_nz : ∃ h < r, (W p).getD ((W p).length - 2 * (h + 1) + 1) 0 ≠ 0 := by
        obtain ⟨q, hq, hnz⟩ := haz
        refine ⟨r - 1 - q, by omega, ?_⟩
        convert hnz using 2
        omega
      let h := Nat.find hex_nz
      have hspec := Nat.find_spec hex_nz
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h, Finset.mem_range.mpr hspec.1,
        Finset.mem_filter.mpr ⟨hp, hsm, hspec.2, ?_⟩⟩)
      intro q hq
      by_contra hnz
      have hlt : h - 1 - q < h := by omega
      have hmin := Nat.find_min hex_nz hlt
      apply hmin
      refine ⟨by omega, ?_⟩
      convert hnz using 2
      omega
    -- (c2) S_small.card ≤ 10 ^ (2 * r).
    have hsmall_bd : S_small.card ≤ 10 ^ (2 * r) := by
      have hcard : S_small.card ≤ (Finset.range (10 ^ (2 * r))).card := by
        apply Finset.card_le_card_of_injOn (fun p => a (p + 1))
        · intro p hp
          have hlt := (Finset.mem_filter.mp hp).2
          have h1 : a (p + 1) < 10 ^ (W p).length := by
            simpa [W, word, List.length_reverse] using
              Nat.lt_base_pow_length_digits (b := 10) (m := a (p + 1)) (by decide)
          exact Finset.mem_range.mpr (h1.trans_le (Nat.pow_le_pow_right (by decide) hlt.le))
        · intro p₁ _ p₂ _ heq
          apply same_word_index
          simp only [W, heq]
      simpa using hcard
    -- (c1) S_zeros.card ≤ Z N r.
    have hzeros_bd : S_zeros.card ≤ Z N r := by
      by_cases hr0 : r = 0
      · subst hr0
        have : Z N 0 = cut N := by unfold Z internalCount; simp
        rw [this]
        have : S_zeros.card ≤ N := (Finset.card_le_card (Finset.filter_subset _ _)).trans
          ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
        exact this.trans (longer_tape N)
      rw [Z_eq_streamCount_zero]
      unfold streamCount
      rw [if_neg hr0]
      apply Finset.card_le_card_of_injOn
        (fun p => (cut p + ((W p).length - 2 * r) + 1) / 2)
      · intro p hp
        have hmf := Finset.mem_filter.mp hp
        have hme := Finset.mem_filter.mp hmf.1
        have hpN : p < N := Finset.mem_range.mp hme.1
        have hev : (W p).length % 2 = 0 := hme.2.1
        have hpar : cut p % 2 = 1 := hme.2.2
        have hge : 2 * r ≤ (W p).length := hmf.2.1
        have hcut_le : cut (p + 1) ≤ cut N := mono.monotone hpN
        rw [add] at hcut_le
        let y := (cut p + ((W p).length - 2 * r) + 1) / 2
        have h2y : 2 * y = cut p + ((W p).length - 2 * r) + 1 := by dsimp [y]; omega
        dsimp only
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
        intro q
        have hq := q.isLt
        rw [← copied (y + q.val),
          show 2 * (y + q.val) = cut p + ((W p).length - 2 * r + 2 * q.val + 1) by omega,
          digit p _ (by omega)]
        exact hmf.2.2 q.val hq
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1f := Finset.mem_filter.mp hp₁
        have h2f := Finset.mem_filter.mp hp₂
        have h1e := (Finset.mem_filter.mp h1f.1).2
        have h2e := (Finset.mem_filter.mp h2f.1).2
        have h1g := h1f.2.1; have h2g := h2f.2.1
        dsimp only at heq
        have hsum : cut p₁ + (W p₁).length - 2 * r + 1 = cut p₂ + (W p₂).length - 2 * r + 1 := by
          omega
        have hcut_eq : cut (p₁ + 1) = cut (p₂ + 1) := by rw [add, add]; omega
        exact Nat.succ.inj (mono.injective hcut_eq)
    -- (c3) For each h < r, (S_h h).card ≤ 10 ^ (h + 1) * oddLenCount N.
    have hSh_bd (h : ℕ) (hh : h < r) : (S_h h).card ≤ 10 ^ (h + 1) * oddLenCount N := by
      let sigH (p : ℕ) : ShortSig :=
        let rl := (W p).length - 2 * h - 1
        (rl, (1 : Fin 2), (List.range rl).map fun j => if j % 2 = 1 then (W p).getD j 0 else 0)
      let sigs := (S_h h).image sigH
      let fib (s : ShortSig) := (S_h h).filter fun p => sigH p = s
      have hpart : (S_h h).card ≤ ∑ s ∈ sigs, (fib s).card := by
        have hsub : S_h h ⊆ sigs.biUnion fib := fun p hp =>
          Finset.mem_biUnion.mpr ⟨sigH p, Finset.mem_image_of_mem _ hp,
            Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hfib (s : ShortSig) (hs : s ∈ sigs) :
          (fib s).card ≤ 10 ^ (h + 1) * (chargedOf N s).card := by
        obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hs
        have h0f := Finset.mem_filter.mp hp₀
        have h0e := Finset.mem_filter.mp h0f.1
        have h0_ge : 2 * r ≤ (W p₀).length := h0f.2.1
        have h0_ev : (W p₀).length % 2 = 0 := h0e.2.1
        have h0_par : cut p₀ % 2 = 1 := h0e.2.2
        have h0_nz : (W p₀).getD ((W p₀).length - 2 * (h + 1) + 1) 0 ≠ 0 := h0f.2.2.1
        -- Wait: we only need h < r (which holds inside the sum over range r).
        by_cases hbig : 2 * (h + 1) ≤ (W p₀).length
        · let s_idx := (W p₀).length / 2 - h - 1
          have hrl_eq : (W p₀).length - 2 * h - 1 = 2 * s_idx + 1 := by dsimp [s_idx]; omega
          have hguard_eq : (W p₀).length - 2 * (h + 1) + 1 = 2 * s_idx + 1 := by
            dsimp [s_idx]; omega
          have hch := charged_card_ge_par1 (Finset.mem_range.mp h0e.1)
            (by omega : 2 * s_idx + 1 < (W p₀).length) h0_par
            (by rwa [← hguard_eq]) (sigH p₀)
            (by simp only [sigH, hrl_eq])
          let m := (W p₀).length / 2
          have hm_eq : m = s_idx + h + 1 := by dsimp [m, s_idx]; omega
          have hcard : (fib (sigH p₀)).card ≤
              (Finset.univ : Finset (Fin 9 × (Fin m → Fin 10))).card := by
            apply Finset.card_le_card_of_injOn
              (fun p =>
                (⟨(W p).getD (2 * s_idx + 1) 0 - 1, by
                  have := word_bound (a (p + 1)) (2 * s_idx + 1); change (W p).getD _ 0 < 10 at this; omega⟩,
                 fun q : Fin m => ⟨(W p).getD (2 * q.val) 0, word_bound _ _⟩))
            · intro _ _; exact Finset.mem_univ _
            · intro p₁ hp₁ p₂ hp₂ heq
              have h1 := Finset.mem_filter.mp hp₁
              have h2 := Finset.mem_filter.mp hp₂
              have h1f := Finset.mem_filter.mp h1.1
              have h2f := Finset.mem_filter.mp h2.1
              have h1e := Finset.mem_filter.mp h1f.1
              have h2e := Finset.mem_filter.mp h2f.1
              have hl1 : (W p₁).length - 2 * h - 1 = (W p₀).length - 2 * h - 1 :=
                congrArg Prod.fst h1.2
              have hl2 : (W p₂).length - 2 * h - 1 = (W p₀).length - 2 * h - 1 :=
                congrArg Prod.fst h2.2
              have hlen1 : (W p₁).length = 2 * m := by
                have := h1e.2.1; have := h1f.2.1; dsimp [m]; omega
              have hlen2 : (W p₂).length = 2 * m := by
                have := h2e.2.1; have := h2f.2.1; dsimp [m]; omega
              have hd_eq : (W p₁).getD (2 * s_idx + 1) 0 - 1 =
                  (W p₂).getD (2 * s_idx + 1) 0 - 1 :=
                congrArg Fin.val (Prod.mk.inj heq).1
              have hnz1 : (W p₁).getD (2 * s_idx + 1) 0 ≠ 0 := by
                have := h1f.2.2.1; rwa [show (W p₁).length - 2 * (h + 1) + 1 = 2 * s_idx + 1 by omega] at this
              have hnz2 : (W p₂).getD (2 * s_idx + 1) 0 ≠ 0 := by
                have := h2f.2.2.1; rwa [show (W p₂).length - 2 * (h + 1) + 1 = 2 * s_idx + 1 by omega] at this
              have hg_eq : (W p₁).getD (2 * s_idx + 1) 0 = (W p₂).getD (2 * s_idx + 1) 0 := by omega
              apply same_word_index
              apply List.ext_getElem (hlen1.trans hlen2.symm)
              intro j hj1 hj2
              rw [← List.getD_eq_getElem _ 0 hj1, ← List.getD_eq_getElem _ 0 hj2]
              by_cases hje : j % 2 = 0
              · let q : Fin m := ⟨j / 2, by omega⟩
                have eq := congrArg Fin.val (congrFun (Prod.mk.inj heq).2 q)
                change (W p₁).getD (2 * (j / 2)) 0 = (W p₂).getD (2 * (j / 2)) 0 at eq
                rwa [show 2 * (j / 2) = j by omega] at eq
              · by_cases hlt_s : j < 2 * s_idx + 1
                · have e1 : (sigH p₁).2.2.getD j 0 = (sigH p₀).2.2.getD j 0 := by rw [h1.2]
                  have e2 : (sigH p₂).2.2.getD j 0 = (sigH p₀).2.2.getD j 0 := by rw [h2.2]
                  have g1 : (sigH p₁).2.2.getD j 0 = (W p₁).getD j 0 := by
                    unfold sigH; dsimp only
                    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
                      List.getElem_range, if_pos (by omega)]
                  have g2 : (sigH p₂).2.2.getD j 0 = (W p₂).getD j 0 := by
                    unfold sigH; dsimp only
                    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
                      List.getElem_range, if_pos (by omega)]
                  exact g1.symm.trans (e1.trans (e2.symm.trans g2))
                · by_cases heq_s : j = 2 * s_idx + 1
                  · subst heq_s; exact hg_eq
                  · let q := (j - (2 * s_idx + 3)) / 2
                    have hql : q < h := by dsimp [q]; omega
                    have hidx1 : (W p₁).length - 2 * (h - q) + 1 = j := by dsimp [q]; omega
                    have hidx2 : (W p₂).length - 2 * (h - q) + 1 = j := by dsimp [q]; omega
                    have z1 := h1f.2.2.2 q hql; rw [hidx1] at z1
                    have z2 := h2f.2.2.2 q hql; rw [hidx2] at z2
                    exact z1.trans z2.symm
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at hcard
          have hpow_eq : 9 * 10 ^ m = 10 ^ (h + 1) * (9 * 10 ^ s_idx) := by
            rw [hm_eq, show s_idx + h + 1 = s_idx + (h + 1) by omega, pow_add]; ring
          rw [hpow_eq] at hcard
          exact hcard.trans (Nat.mul_le_mul_left _ hch)
        · -- Never happens when `h < r` since `2 * r ≤ (W p₀).length`.
          omega
      have hsum := sum_charged_odd_le N sigs 1
        (fun s hs => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
          have hpf := Finset.mem_filter.mp hp
          have hev := (Finset.mem_filter.mp hpf.1).2.1
          have hge := hpf.2.1
          by_cases hle : 2 * h + 1 ≤ (W p).length
          · dsimp [sigH]; omega
          · omega)
        (fun s hs => by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs; rfl)
        (fun s hs => by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs
          refine ⟨by simp [sigH], fun j hj hn => ?_⟩
          dsimp only [sigH] at hj hn ⊢
          rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range,
            if_neg (by change ¬(1 + j) % 2 = 0 at hn; omega)])
      calc
        (S_h h).card ≤ ∑ s ∈ sigs, (fib s).card := hpart
        _ ≤ ∑ s ∈ sigs, 10 ^ (h + 1) * (chargedOf N s).card := Finset.sum_le_sum hfib
        _ = 10 ^ (h + 1) * ∑ s ∈ sigs, (chargedOf N s).card := (Finset.mul_sum _ _ _).symm
        _ ≤ 10 ^ (h + 1) * oddLenCount N := Nat.mul_le_mul_left _ hsum
    have hsum_h : ((Finset.range r).biUnion S_h).card ≤ 2 * 10 ^ r * oddLenCount N := by
      calc
        ((Finset.range r).biUnion S_h).card
          ≤ ∑ h ∈ Finset.range r, (S_h h).card := Finset.card_biUnion_le
        _ ≤ ∑ h ∈ Finset.range r, 10 ^ (h + 1) * oddLenCount N :=
            Finset.sum_le_sum fun h hh => hSh_bd h (Finset.mem_range.mp hh)
        _ = (∑ h ∈ Finset.range r, 10 ^ (h + 1)) * oddLenCount N := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * 10 ^ r * oddLenCount N := Nat.mul_le_mul_right _ (sum_pow_ten_succ_le r)
    calc
      S_eo.card ≤ (S_small ∪ S_zeros ∪ (Finset.range r).biUnion S_h).card :=
        Finset.card_le_card hcov_eo
      _ ≤ (S_small ∪ S_zeros).card + ((Finset.range r).biUnion S_h).card := Finset.card_union_le _ _
      _ ≤ S_small.card + S_zeros.card + ((Finset.range r).biUnion S_h).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 10 ^ (2 * r) + Z N r + 2 * 10 ^ r * oddLenCount N :=
          Nat.add_le_add (Nat.add_le_add hsmall_bd hzeros_bd) hsum_h
      _ = 2 * 10 ^ r * oddLenCount N + 10 ^ (2 * r) + Z N r := by ring
  have h1r : 1 ≤ 10 ^ r := Nat.one_le_pow _ _ (by decide)
  have hodd_eq : oddLenCount N = S_odd.card := rfl
  rw [hodd_eq] at hSee_bd hSeo_bd
  change N ≤ 13 * 10 ^ r * S_odd.card + 10 ^ (2 * r) + Z N r
  nlinarith

/-! ## Quantitative lower bound `J_N ≫ N / (log N · (log log N)^27)` -/

set_option exponentiation.threshold 512 in
private theorem two_r_pow_le_quarter {N : ℕ} (hN : 10 ^ 280 ≤ N) :
    let L := Nat.log 10 N + 2
    let LL := Nat.log 10 L + 2
    let r := Nat.log 10 L + 27 * Nat.log 10 LL + 92
    4 * 10 ^ (2 * r) ≤ N := by
  intro L LL r
  -- For `N ≥ 10^280`, `L ≤ 10 * log10 N` and `r ≤ log10 N / 2 - 1`.
  have hlogN : 280 ≤ Nat.log 10 N := by
    have := Nat.le_log_of_pow_le (b := 10) (x := 280) (by decide) hN
    exact this
  -- Prove elementary bound: `2 * (Nat.log 10 L + 27 * Nat.log 10 LL + 92) + 1 ≤ Nat.log 10 N`.
  have hlog_bd (m : ℕ) (hm : 280 ≤ m) :
      2 * (Nat.log 10 (m + 2) + 27 * Nat.log 10 (Nat.log 10 (m + 2) + 2) + 92) + 1 ≤ m := by
    have hpow_lt : ∀ k : ℕ, 10 * k + 2 < 10 ^ (k + 1) := by
      intro k; induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    have hlog_div10 : ∀ x : ℕ, x ≠ 0 → Nat.log 10 x ≤ x / 10 := by
      intro x hx
      have hlt : x < 10 ^ (x / 10 + 1) := by
        have := hpow_lt (x / 10)
        have := Nat.div_add_mod x 10
        have := Nat.mod_lt x (by decide : 0 < 10)
        omega
      have := Nat.log_lt_of_lt_pow hx hlt
      omega
    by_cases hsmall : m < 998
    · have hL : Nat.log 10 (m + 2) ≤ 2 := by
        have := Nat.log_lt_of_lt_pow (by omega) (by omega : m + 2 < 10 ^ 3); omega
      have hLL : Nat.log 10 (Nat.log 10 (m + 2) + 2) = 0 := by
        have := Nat.log_lt_of_lt_pow (by omega) (by omega : Nat.log 10 (m + 2) + 2 < 10 ^ 1); omega
      omega
    · have h1 := hlog_div10 (m + 2) (by omega)
      have h2 := hlog_div10 (Nat.log 10 (m + 2) + 2) (by omega)
      omega
  have hr_bd : 2 * r + 1 ≤ Nat.log 10 N := hlog_bd (Nat.log 10 N) hlogN
  calc
    4 * 10 ^ (2 * r) ≤ 10 * 10 ^ (2 * r) := by omega
    _ = 10 ^ (2 * r + 1) := (pow_succ' _ _).symm
    _ ≤ 10 ^ Nat.log 10 N := Nat.pow_le_pow_right (by decide) hr_bd
    _ ≤ N := Nat.pow_log_le_self 10 (by omega)

/-- Explicit quantitative lower bound on odd-length terms for all `N ≥ 10 ^ 280`:
`N ≤ 26 * 10 ^ 92 * (log₁₀ N + 2) * (log₁₀ (log₁₀ N + 2) + 2) ^ 27 * oddLenCount N`. -/
theorem odd_length_lower_bound {N : ℕ} (hN : 10 ^ 280 ≤ N) :
    N ≤ 26 * 10 ^ 92 * (Nat.log 10 N + 2) *
      (Nat.log 10 (Nat.log 10 N + 2) + 2) ^ 27 * oddLenCount N := by
  let L := Nat.log 10 N + 2
  let LL := Nat.log 10 L + 2
  let r := Nat.log 10 L + 27 * Nat.log 10 LL + 92
  have hL_ge : 2 ≤ L := by dsimp [L]; omega
  have hLL_ge : 2 ≤ LL := by dsimp [LL]; omega
  have hlogL_le : Nat.log 10 L ≤ L := Nat.log_le_self 10 L
  have hlogLL_le : Nat.log 10 LL ≤ LL := Nat.log_le_self 10 LL
  have hlogL_le_LL : Nat.log 10 L ≤ LL := by dsimp [LL]; omega
  have h10L : L ≤ 10 * 10 ^ Nat.log 10 L := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) L
    rw [pow_succ'] at this; exact this.le
  have h10LL : LL ≤ 10 * 10 ^ Nat.log 10 LL := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 10) LL
    rw [pow_succ'] at this; exact this.le
  have hr1 : r + 1 ≤ 100 * LL := by dsimp [r]; omega
  have hcut : cut N ≤ 3 * L * N := by
    calc
      cut N ≤ N * (2 * Nat.log 10 N + 5) := cut_le_two_log10 N
      _ = (2 * Nat.log 10 N + 5) * N := mul_comm _ _
      _ ≤ (3 * L) * N := Nat.mul_le_mul_right N (by dsimp [L]; omega)
  have hZ : 4 * Z N r ≤ N := by
    have hzb := zero_run_bound N r
    have hfac : 4 * 108000000 * (r + 1) ^ 27 * (3 * L) ≤ 10 ^ r := by
      calc
        4 * 108000000 * (r + 1) ^ 27 * (3 * L)
          ≤ 4 * 108000000 * (100 * LL) ^ 27 * (3 * L) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr1 27))
        _ ≤ 4 * 108000000 * (1000 * 10 ^ Nat.log 10 LL) ^ 27 * (30 * 10 ^ Nat.log 10 L) :=
            Nat.mul_le_mul
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 100 * LL ≤ 1000 * 10 ^ Nat.log 10 LL) 27))
              (by omega : 3 * L ≤ 30 * 10 ^ Nat.log 10 L)
        _ = (12960000000 * 10 ^ 81) * 10 ^ (Nat.log 10 L + 27 * Nat.log 10 LL) := by
            rw [mul_pow, ← pow_mul, pow_add, pow_mul]; ring
        _ ≤ 10 ^ 92 * 10 ^ (Nat.log 10 L + 27 * Nat.log 10 LL) := by
            apply Nat.mul_le_mul_right; norm_num
        _ = 10 ^ r := by rw [← pow_add]; dsimp only [r]; congr 1; omega
    have hmul : 4 * Z N r * 10 ^ r ≤ N * 10 ^ r := by
      calc
        4 * Z N r * 10 ^ r = 4 * (Z N r * 10 ^ r) := by ring
        _ ≤ 4 * (108000000 * (r + 1) ^ 27 * cut N) := Nat.mul_le_mul_left 4 hzb
        _ ≤ 4 * (108000000 * (r + 1) ^ 27 * (3 * L * N)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hcut)
        _ = (4 * 108000000 * (r + 1) ^ 27 * (3 * L)) * N := by ring
        _ ≤ 10 ^ r * N := Nat.mul_le_mul_right N hfac
        _ = N * 10 ^ r := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have h2r : 4 * 10 ^ (2 * r) ≤ N := two_r_pow_le_quarter hN
  have hcore := term_count_le_odd_and_zeros N r
  have hhalf : N ≤ 26 * 10 ^ r * oddLenCount N := by
    have h2l : 26 * 10 ^ r * oddLenCount N = 2 * (13 * 10 ^ r * oddLenCount N) := by ring
    omega
  have h10r : 10 ^ r ≤ 10 ^ 92 * L * LL ^ 27 := by
    calc
      10 ^ r = 10 ^ 92 * 10 ^ Nat.log 10 L * (10 ^ Nat.log 10 LL) ^ 27 := by
        dsimp only [r]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 10 ^ 92 * L * LL ^ 27 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 10 (by omega)))
          (Nat.pow_le_pow_left (Nat.pow_log_le_self 10 (by omega)) 27)
  calc
    N ≤ 26 * 10 ^ r * oddLenCount N := hhalf
    _ ≤ 26 * (10 ^ 92 * L * LL ^ 27) * oddLenCount N :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 26 h10r)
    _ = 26 * 10 ^ 92 * L * LL ^ 27 * oddLenCount N := by ring

/-- Both start parities `0` and `1` occur at least `≫ N / (log N · (log log N)^27)` times. -/
theorem start_parity_lower_bound (par : Fin 2) {N : ℕ} (hN : 10 ^ 280 ≤ N) :
    N ≤ 52 * 10 ^ 92 * (Nat.log 10 N + 2) *
      (Nat.log 10 (Nat.log 10 N + 2) + 2) ^ 27 * (startParityCount N par + 1) := by
  have hodd := odd_length_lower_bound hN
  have hbal := odd_len_div_two_le_start_parity N par
  have h2 : oddLenCount N ≤ 2 * (startParityCount N par + 1) := by omega
  calc
    N ≤ 26 * 10 ^ 92 * (Nat.log 10 N + 2) *
          (Nat.log 10 (Nat.log 10 N + 2) + 2) ^ 27 * oddLenCount N := hodd
    _ ≤ 26 * 10 ^ 92 * (Nat.log 10 N + 2) *
          (Nat.log 10 (Nat.log 10 N + 2) + 2) ^ 27 * (2 * (startParityCount N par + 1)) :=
        Nat.mul_le_mul_left _ h2
    _ = 52 * 10 ^ 92 * (Nat.log 10 N + 2) *
          (Nat.log 10 (Nat.log 10 N + 2) + 2) ^ 27 * (startParityCount N par + 1) := by ring

end
end Suffix303
#print axioms Suffix303.odd_length_start_parity_balanced
#print axioms Suffix303.odd_len_div_two_le_start_parity
#print axioms Suffix303.term_count_le_odd_and_zeros
#print axioms Suffix303.odd_length_lower_bound
#print axioms Suffix303.start_parity_lower_bound
