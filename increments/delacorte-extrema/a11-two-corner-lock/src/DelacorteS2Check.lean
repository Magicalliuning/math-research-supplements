import DelacorteS2Core
/-!
# Soundness Theorems for Parametric Stage-1/Stage-2 Checker (`DelacorteS2Any`)

Liuning Peng (`@Magicalliuning`), AI-assisted. Apache-2.0.

Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
Works for arbitrary side length `n ≥ 1` (odd or even).
-/

namespace DelacorteS2Any

/-! ## `BandAny.grant` Helper and Soundness -/

def grant1Go (n i s : Nat) : List Nat → List (List Int) → List (List Int) → Int
  | k :: ks, rx :: rxs, ry :: rys =>
    if k == i then nthD rx (s / n) 0 + nthD ry (s % n) 0 else grant1Go n i s ks rxs rys
  | _, _, _ => 0

theorem BandAny_grant_b1_eq (n d : Nat) (rate bX bY : Int) (free frozen : List Nat)
    (rX rY pX pY : List (List Int)) (mX mY : Int) (i s : Nat) :
    (BandAny.b1 d rate bX bY free frozen rX rY pX pY mX mY).grant n i s =
    grant1Go n i s free rX rY := by
  unfold BandAny.grant
  dsimp only
  induction free generalizing rX rY with
  | nil => rfl
  | cons k ks ih =>
    cases rX with
    | nil => rfl
    | cons rx rxs =>
      cases rY with
      | nil => rfl
      | cons ry rys =>
        unfold BandAny.grant.go grant1Go
        split
        · rfl
        · exact ih rxs rys

theorem grant1Go_nonneg {n i s : Nat} {free : List Nat} {rX rY : List (List Int)}
    (hx : ∀ j y, 0 ≤ nthD (nthD rX j []) y 0)
    (hy : ∀ j y, 0 ≤ nthD (nthD rY j []) y 0) :
    0 ≤ grant1Go n i s free rX rY := by
  induction free generalizing rX rY with
  | nil => exact Int.le_refl 0
  | cons k ks ih =>
    cases rX with
    | nil => exact Int.le_refl 0
    | cons rx rxs =>
      cases rY with
      | nil => exact Int.le_refl 0
      | cons ry rys =>
        simp only [grant1Go]
        split
        · have h1 := hx 0 (s / n)
          have h2 := hy 0 (s % n)
          simp only [nthD] at h1 h2
          omega
        · exact ih (fun j y => hx (j + 1) y) (fun j y => hy (j + 1) y)

theorem sumFN_grant1Go (n : Nat) (q : Nat → Nat) (free : List Nat) (rX rY : List (List Int))
    (hnd : free.Nodup) (hflt : ∀ i, i ∈ free → i < n * n)
    (hrxL : rX.length = free.length) (hryL : rY.length = free.length) :
    sumFN (fun i => grant1Go n i (q i) free rX rY) (List.range (n * n)) =
      sumAxisRows rX (free.map (fun i => q i / n)) +
      sumAxisRows rY (free.map (fun i => q i % n)) := by
  have hmem_zero : ∀ i, i ∉ free → grant1Go n i (q i) free rX rY = 0 := by
    intro i hi
    clear hnd hflt hrxL hryL
    induction free generalizing rX rY with
    | nil => rfl
    | cons k ks ih =>
      cases rX with
      | nil => rfl
      | cons rx rxs =>
        cases rY with
        | nil => rfl
        | cons ry rys =>
          have hne : k ≠ i := fun heq => hi (heq ▸ List.Mem.head _)
          simp only [grant1Go, beq_false_of_ne hne]
          exact ih rxs rys (fun h => hi (List.Mem.tail _ h))
  have hsub_eq : sumFN (fun i => grant1Go n i (q i) free rX rY) (List.range (n * n)) =
      sumFN (fun i => grant1Go n i (q i) free rX rY) free := by
    have hsplit : ∀ (xs : List Nat),
        sumFN (fun i => grant1Go n i (q i) free rX rY) xs =
        sumFN (fun i => grant1Go n i (q i) free rX rY) (xs.filter (fun i => free.contains i)) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as ih =>
        simp only [List.filter_cons]
        cases hcb : free.contains a with
        | true => simp [sumFN, ih]
        | false =>
          have hna : a ∉ free := fun hm => by
            have := (contains_eq_true_iff free a).mpr hm
            rw [hcb] at this; cases this
          simp only [sumFN, hmem_zero a hna, Int.zero_add, ih, Bool.false_eq_true, ↓reduceIte]
    rw [hsplit (List.range (n * n))]
    apply sumFN_eq_of_nodup_same (List.Pairwise.filter _ List.nodup_range) hnd
    intro a
    simp only [List.mem_filter, List.mem_range, contains_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨hflt a h, h⟩⟩
  rw [hsub_eq]
  clear hsub_eq hmem_zero
  induction free generalizing rX rY with
  | nil =>
    cases rX with
    | nil => (cases rY with | nil => rfl | cons _ _ => cases hryL)
    | cons _ _ => cases hrxL
  | cons k ks ih =>
    cases rX with
    | nil => cases hrxL
    | cons rx rxs =>
      cases rY with
      | nil => cases hryL
      | cons ry rys =>
        have hk_not : k ∉ ks := (List.nodup_cons.mp hnd).1
        have hnd_ks : ks.Nodup := (List.nodup_cons.mp hnd).2
        simp only [sumFN, grant1Go, beq_self_eq_true, ↓reduceIte, List.map_cons, sumAxisRows]
        have htail : sumFN (fun i => if k == i then nthD rx (q i / n) 0 + nthD ry (q i % n) 0
            else grant1Go n i (q i) ks rxs rys) ks =
          sumFN (fun i => grant1Go n i (q i) ks rxs rys) ks := by
          apply sumFN_congr
          intro i hi
          have hne : k ≠ i := fun heq => hk_not (heq ▸ hi)
          simp [beq_false_of_ne hne]
        rw [htail, ih rxs rys hnd_ks (fun x hx => hflt x (List.Mem.tail _ hx))
          (by simp at hrxL; exact hrxL) (by simp at hryL; exact hryL)]
        omega

theorem BandAny_grant_nonneg {n : Nat} {phiL : List Int} {pins : List (Nat × Nat)}
    {domL : List (List Nat)} {scale : Int} {band : BandAny}
    (hv : band.verify n phiL pins domL scale = true) (i s : Nat) :
    0 ≤ band.grant n i s := by
  cases band with
  | b0 d rate Z0 Z1 frozen => exact Int.le_refl 0
  | b1 d rate bX bY free frozen rX rY pX pY mX mY =>
    rw [BandAny_grant_b1_eq]
    simp only [BandAny.verify, Bool.and_eq_true] at hv
    exact grant1Go_nonneg (checkAxis_rows_nonneg hv.1.2) (checkAxis_rows_nonneg hv.2)
  | b2 d rate Z0 Z1 margin a b frozen rA rB =>
    simp only [BandAny.verify, Bool.and_eq_true] at hv
    simp only [BandAny.grant]
    have h1 := lookupInt_nonneg hv.1.1.1.1.2 s
    have h2 := lookupInt_nonneg hv.1.1.1.2 s
    split <;> split <;> omega
  | b3 d rate Z0 Z1 margin a b c frozen rA rB rC potAB =>
    simp only [BandAny.verify, Bool.and_eq_true] at hv
    simp only [BandAny.grant]
    have h1 := lookupInt_nonneg hv.1.1.1.1.1.1.1.1.1.2 s
    have h2 := lookupInt_nonneg hv.1.1.1.1.1.1.1.1.2 s
    have h3 := lookupInt_nonneg hv.1.1.1.1.1.1.1.2 s
    split <;> split <;> split <;> omega

theorem BandAny_verify_sound {n : Nat} (hn : 1 ≤ n) {phiL : List Int} {pins : List (Nat × Nat)}
    {domL : List (List Nat)} {scale : Int} {band : BandAny}
    (hv : band.verify n phiL pins domL scale = true)
    (q : BijN n) (ob : ObeysPins pins q.f)
    (hdom : ∀ i, i < n * n → q.f i ∈ nthD domL i []) :
    band.d ≤ n * n / 2 ∧
    sumFN (fun i => band.grant n i (q.f i)) (List.range (n * n)) ≤
      band.margin + scale * penaltyN n phiL q.f band.d := by
  have hn0 : 0 < n := by omega
  cases band with
  | b0 d rate Z0 Z1 frozen =>
    simp only [BandAny.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hZ0⟩, hZ1⟩
    obtain ⟨hmany, hdHalf, _, _, _, _, hgrpSum⟩ := checkGroup_sound hgrp
    have hfx : sumFN (fun i => coord n (q.f i / n)) (groupList n d) = Z0 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord n (s / n)) =
          sumFN (fun i => coord n (q.f i / n)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord n (s / n)) hpin
      rw [hgrpSum, sumFN, Int.zero_add, ← hfz, hZ0]
    have hfy : sumFN (fun i => coord n (q.f i % n)) (groupList n d) = Z1 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord n (s % n)) =
          sumFN (fun i => coord n (q.f i % n)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord n (s % n)) hpin
      rw [hgrpSum, sumFN, Int.zero_add, ← hfz, hZ1]
    refine ⟨hdHalf, ?_⟩
    simp only [BandAny.grant, sumFN_zero, BandAny.margin, BandAny.d, penaltyN, if_pos hmany, hfx, hfy]
    rw [hrate, Int.neg_mul, Int.mul_assoc]; omega
  | b1 d rate bX bY free frozen rX rY pX pY mX mY =>
    simp only [BandAny.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hbX⟩, hbY⟩, hrxL⟩, hryL⟩, haxX⟩, haxY⟩
    obtain ⟨hmany, hdHalf, hnd, _, hflt, _, hgrpSum⟩ := checkGroup_sound hgrp
    have hsumG : sumFN (fun i => (BandAny.b1 d rate bX bY free frozen rX rY pX pY mX mY).grant n i (q.f i))
        (List.range (n * n)) =
        sumAxisRows rX (free.map (fun i => q.f i / n)) +
        sumAxisRows rY (free.map (fun i => q.f i % n)) := by
      rw [sumFN_congr (fun i _ => BandAny_grant_b1_eq n d rate bX bY free frozen rX rY pX pY mX mY i (q.f i))]
      exact sumFN_grant1Go n q.f free rX rY hnd hflt hrxL hryL
    have hxB := checkAxis_bound hn haxX (free.map (fun i => q.f i / n)) (by simp [hrxL])
      (fun c hc => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
        exact div_lt_of_lt_mul hn0 (q.flt i (hflt i hi)))
    have hyB := checkAxis_bound hn haxY (free.map (fun i => q.f i % n)) (by simp [hryL])
      (fun c hc => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
        exact Nat.mod_lt (q.f i) hn0)
    have hsumX : sumFN (fun i => coord n (q.f i / n)) (groupList n d) =
        bX + 2 * (sumListNat (free.map (fun i => q.f i / n)) : Int) := by
      have hfz : frozenSumCoord pins frozen (fun s => coord n (s / n)) =
          sumFN (fun i => coord n (q.f i / n)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord n (s / n)) hpin
      rw [hgrpSum, sumCoord_free_eq, ← hfz, hbX]; omega
    have hsumY : sumFN (fun i => coord n (q.f i % n)) (groupList n d) =
        bY + 2 * (sumListNat (free.map (fun i => q.f i % n)) : Int) := by
      have hfz : frozenSumCoord pins frozen (fun s => coord n (s % n)) =
          sumFN (fun i => coord n (q.f i % n)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord n (s % n)) hpin
      rw [hgrpSum, sumCoord_free_eq, ← hfz, hbY]; omega
    refine ⟨hdHalf, ?_⟩
    rw [hsumG]
    simp only [BandAny.margin, BandAny.d, penaltyN, if_pos hmany, hsumX, hsumY]
    rw [hrate] at hxB hyB
    have hdist : scale * (nthD phiL d 0 * ((bX + 2 * (sumListNat (free.map (fun i => q.f i / n)) : Int)) *
          (bX + 2 * (sumListNat (free.map (fun i => q.f i / n)) : Int)) +
          (bY + 2 * (sumListNat (free.map (fun i => q.f i % n)) : Int)) *
          (bY + 2 * (sumListNat (free.map (fun i => q.f i % n)) : Int)))) =
        scale * nthD phiL d 0 * ((bX + 2 * (sumListNat (free.map (fun i => q.f i / n)) : Int)) *
          (bX + 2 * (sumListNat (free.map (fun i => q.f i / n)) : Int))) +
        scale * nthD phiL d 0 * ((bY + 2 * (sumListNat (free.map (fun i => q.f i % n)) : Int)) *
          (bY + 2 * (sumListNat (free.map (fun i => q.f i % n)) : Int))) := by
      rw [Int.mul_add (nthD phiL d 0), Int.mul_add scale, ← Int.mul_assoc scale, ← Int.mul_assoc scale]
    rw [hdist]
    omega
  | b2 d rate Z0 Z1 margin a b frozen rA rB =>
    simp only [BandAny.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hZ0⟩, hZ1⟩, _⟩, _⟩, hcovA⟩, hcovB⟩, hp2⟩
    obtain ⟨hmany, hdHalf, hnd, _, hflt, _, hgrpSum⟩ := checkGroup_sound hgrp
    have ha_lt : a < n * n := hflt a (List.Mem.head _)
    have hb_lt : b < n * n := hflt b (List.Mem.tail _ (List.Mem.head _))
    have hab : a ≠ b := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.Mem.head _)
    have hqne : q.f a ≠ q.f b := fun heq => hab (by
      have := congrArg q.inv heq; rwa [q.li a ha_lt, q.li b hb_lt] at this)
    have hAs := checkDomCovers_sound hcovA (hdom a ha_lt)
    have hBt := checkDomCovers_sound hcovB (hdom b hb_lt)
    have hle := checkPairs2_sound hp2 hqne hAs hBt
    have hsumX : sumFN (fun i => coord n (q.f i / n)) (groupList n d) =
        2 * ((q.f a / n + q.f b / n : Nat) : Int) - 2 * ((n : Int) - 1) + Z0 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord n (s / n)) =
          sumFN (fun i => coord n (q.f i / n)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord n (s / n)) hpin
      rw [hgrpSum, ← hfz, hZ0]
      simp only [sumFN, coord, Int.natCast_add]; omega
    have hsumY : sumFN (fun i => coord n (q.f i % n)) (groupList n d) =
        2 * ((q.f a % n + q.f b % n : Nat) : Int) - 2 * ((n : Int) - 1) + Z1 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord n (s % n)) =
          sumFN (fun i => coord n (q.f i % n)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord n (s % n)) hpin
      rw [hgrpSum, ← hfz, hZ1]
      simp only [sumFN, coord, Int.natCast_add]; omega
    refine ⟨hdHalf, ?_⟩
    simp only [BandAny.grant, sumFN_add, sumFN_ite_eq a ha_lt, sumFN_ite_eq b hb_lt,
      BandAny.margin, BandAny.d, penaltyN, if_pos hmany, hsumX, hsumY]
    rw [hrate, Int.mul_assoc] at hle
    omega
  | b3 d rate Z0 Z1 margin a b c frozen rA rB rC potAB =>
    simp only [BandAny.verify, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hZ0⟩, hZ1⟩, _⟩, _⟩, _⟩, hcovA⟩, hcovB⟩, hcovC⟩, hpL⟩, hrowL⟩, h3ab⟩, h3c⟩
    obtain ⟨hmany, hdHalf, hnd, _, hflt, _, hgrpSum⟩ := checkGroup_sound hgrp
    have ha_lt : a < n * n := hflt a (List.Mem.head _)
    have hb_lt : b < n * n := hflt b (List.Mem.tail _ (List.Mem.head _))
    have hc_lt : c < n * n := hflt c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hab : a ≠ b := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.Mem.head _)
    have hqne : q.f a ≠ q.f b := fun heq => hab (by
      have := congrArg q.inv heq; rwa [q.li a ha_lt, q.li b hb_lt] at this)
    have hAs := checkDomCovers_sound hcovA (hdom a ha_lt)
    have hBt := checkDomCovers_sound hcovB (hdom b hb_lt)
    have hCu := checkDomCovers_sound hcovC (hdom c hc_lt)
    unfold check3AB at h3ab
    have h3ab1 := all_mem h3ab (find_lookupInt_mem rA (q.f a) hAs)
    dsimp only at h3ab1
    have hpair_mem := all_mem h3ab1 (find_lookupInt_mem rB (q.f b) hBt)
    have hneb : (q.f a == q.f b) = false := beq_false_of_ne hqne
    dsimp only at hpair_mem
    rw [hneb] at hpair_mem
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpair_mem
    let px := q.f a / n + q.f b / n
    let py := q.f a % n + q.f b % n
    have hqa_div : q.f a / n < n := div_lt_of_lt_mul hn0 (q.flt a ha_lt)
    have hqb_div : q.f b / n < n := div_lt_of_lt_mul hn0 (q.flt b hb_lt)
    have hqa_mod : q.f a % n < n := Nat.mod_lt (q.f a) hn0
    have hqb_mod : q.f b % n < n := Nat.mod_lt (q.f b) hn0
    have hpx_lt : px < potAB.length := by omega
    have hrow_b : ((nthD potAB px []).length == 2 * n - 1) = true :=
      all_mem (p := fun row => row.length == 2 * n - 1) hrowL (mem_nthD potAB px [] hpx_lt)
    have hrow_len : (nthD potAB px []).length = 2 * n - 1 := beq_iff_eq.mp hrow_b
    have hpy_lt : py < (nthD potAB px []).length := by rw [hrow_len]; omega
    have hpu := check3Rows_sound h3c hpx_lt hpy_lt hpair_mem.1 hCu
    simp only [Nat.zero_add] at hpu
    have hsumX : sumFN (fun i => coord n (q.f i / n)) (groupList n d) =
        2 * ((px + q.f c / n : Nat) : Int) - 3 * ((n : Int) - 1) + Z0 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord n (s / n)) =
          sumFN (fun i => coord n (q.f i / n)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord n (s / n)) hpin
      rw [hgrpSum, ← hfz, hZ0]
      simp only [sumFN, coord, px, Int.natCast_add]; omega
    have hsumY : sumFN (fun i => coord n (q.f i % n)) (groupList n d) =
        2 * ((py + q.f c % n : Nat) : Int) - 3 * ((n : Int) - 1) + Z1 := by
      have hfz : frozenSumCoord pins frozen (fun s => coord n (s % n)) =
          sumFN (fun i => coord n (q.f i % n)) frozen :=
        frozenSumCoord_eq ob frozen (fun s => coord n (s % n)) hpin
      rw [hgrpSum, ← hfz, hZ1]
      simp only [sumFN, coord, py, Int.natCast_add]; omega
    refine ⟨hdHalf, ?_⟩
    simp only [BandAny.grant, sumFN_add, sumFN_ite_eq a ha_lt, sumFN_ite_eq b hb_lt,
      sumFN_ite_eq c hc_lt, BandAny.margin, BandAny.d, penaltyN, if_pos hmany, hsumX, hsumY]
    rw [hrate, Int.mul_assoc] at hpu
    dsimp only [px, py] at hpu hpair_mem ⊢
    omega

/-! ## Parametric Stage-1 Reduced-Cost Domain Pruning Checker (`checkS1`) -/

structure Band1 where
  d : Nat
  rate : Int
  bX : Int
  bY : Int
  free : List Nat
  frozen : List Nat
  rX : List (List Int)
  rY : List (List Int)
  pX : List (List Int)
  pY : List (List Int)
  mX : Int
  mY : Int

def emptyBand1 : Band1 := ⟨0,0,0,0,[],[],[],[],[],[],0,0⟩

def Band1.grantAt (n : Nat) (b : Band1) (j s : Nat) : Int :=
  nthD (nthD b.rX j []) (s / n) 0 + nthD (nthD b.rY j []) (s % n) 0

def Band1.sumGrants (n : Nat) (b : Band1) (q : Nat → Nat) : Int :=
  sumFN (fun j => b.grantAt n j (q (nthD b.free j 0))) (List.range b.free.length)

def Band1.verify (n : Nat) (phiL : List Int) (b : Band1) (pins : List (Nat × Nat)) (scale : Int) : Bool :=
  (b.rate == scale * nthD phiL b.d 0) &&
  checkGroup n b.d b.free b.frozen &&
  allPinned pins b.frozen &&
  (b.bX == frozenSumCoord pins b.frozen (fun s => coord n (s / n)) - (b.free.length : Int) * ((n : Int) - 1)) &&
  (b.bY == frozenSumCoord pins b.frozen (fun s => coord n (s % n)) - (b.free.length : Int) * ((n : Int) - 1)) &&
  (b.rX.length == b.free.length) && (b.rY.length == b.free.length) &&
  checkAxis n b.mX b.rate b.bX b.rX b.pX && checkAxis n b.mY b.rate b.bY b.rY b.pY

theorem Band1_verify_sound {n : Nat} (hn : 1 ≤ n) {phiL : List Int} {b : Band1}
    {pins : List (Nat × Nat)} {scale : Int}
    (hv : b.verify n phiL pins scale = true) (q : BijN n) (ob : ObeysPins pins q.f) :
    b.d ≤ n * n / 2 ∧
    b.free.Nodup ∧
    (∀ i, i ∈ b.free → i < n * n) ∧
    (∀ j s, 0 ≤ b.grantAt n j s) ∧
    b.sumGrants n q.f ≤ b.mX + b.mY + scale * penaltyN n phiL q.f b.d := by
  have hn0 : 0 < n := by omega
  simp only [Band1.verify, Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hrate, hgrp⟩, hpin⟩, hbX⟩, hbY⟩, hrxL⟩, hryL⟩, haxX⟩, haxY⟩
  obtain ⟨hmany, hdHalf, hnd, _, hflt, _, hgrpSum⟩ := checkGroup_sound hgrp
  have hgnn : ∀ j s, 0 ≤ b.grantAt n j s := by
    intro j s
    unfold Band1.grantAt
    have h1 := checkAxis_rows_nonneg haxX j (s / n)
    have h2 := checkAxis_rows_nonneg haxY j (s % n)
    omega
  have hsumG : b.sumGrants n q.f =
      sumAxisRows b.rX (b.free.map (fun i => q.f i / n)) +
      sumAxisRows b.rY (b.free.map (fun i => q.f i % n)) := by
    unfold Band1.sumGrants Band1.grantAt
    rw [sumFN_add, ← sumAxisRows_eq_range b.rX b.free (fun i => q.f i / n) hrxL,
        ← sumAxisRows_eq_range b.rY b.free (fun i => q.f i % n) hryL]
  have hxB := checkAxis_bound hn haxX (b.free.map (fun i => q.f i / n)) (by simp [hrxL])
    (fun c hc => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      exact div_lt_of_lt_mul hn0 (q.flt i (hflt i hi)))
  have hyB := checkAxis_bound hn haxY (b.free.map (fun i => q.f i % n)) (by simp [hryL])
    (fun c hc => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      exact Nat.mod_lt (q.f i) hn0)
  have hsumX : sumFN (fun i => coord n (q.f i / n)) (groupList n b.d) =
      b.bX + 2 * (sumListNat (b.free.map (fun i => q.f i / n)) : Int) := by
    have hfz : frozenSumCoord pins b.frozen (fun s => coord n (s / n)) =
        sumFN (fun i => coord n (q.f i / n)) b.frozen :=
      frozenSumCoord_eq ob b.frozen (fun s => coord n (s / n)) hpin
    rw [hgrpSum, sumCoord_free_eq, ← hfz, hbX]; omega
  have hsumY : sumFN (fun i => coord n (q.f i % n)) (groupList n b.d) =
      b.bY + 2 * (sumListNat (b.free.map (fun i => q.f i % n)) : Int) := by
    have hfz : frozenSumCoord pins b.frozen (fun s => coord n (s % n)) =
        sumFN (fun i => coord n (q.f i % n)) b.frozen :=
      frozenSumCoord_eq ob b.frozen (fun s => coord n (s % n)) hpin
    rw [hgrpSum, sumCoord_free_eq, ← hfz, hbY]; omega
  refine ⟨hdHalf, hnd, hflt, hgnn, ?_⟩
  rw [hsumG]
  simp only [penaltyN, if_pos hmany, hsumX, hsumY]
  rw [hrate] at hxB hyB
  have hdist : scale * (nthD phiL b.d 0 * ((b.bX + 2 * (sumListNat (b.free.map (fun i => q.f i / n)) : Int)) *
        (b.bX + 2 * (sumListNat (b.free.map (fun i => q.f i / n)) : Int)) +
        (b.bY + 2 * (sumListNat (b.free.map (fun i => q.f i % n)) : Int)) *
        (b.bY + 2 * (sumListNat (b.free.map (fun i => q.f i % n)) : Int)))) =
      scale * nthD phiL b.d 0 * ((b.bX + 2 * (sumListNat (b.free.map (fun i => q.f i / n)) : Int)) *
        (b.bX + 2 * (sumListNat (b.free.map (fun i => q.f i / n)) : Int))) +
      scale * nthD phiL b.d 0 * ((b.bY + 2 * (sumListNat (b.free.map (fun i => q.f i % n)) : Int)) *
        (b.bY + 2 * (sumListNat (b.free.map (fun i => q.f i % n)) : Int))) := by
    rw [Int.mul_add (nthD phiL b.d 0), Int.mul_add scale, ← Int.mul_assoc scale, ← Int.mul_assoc scale]
  rw [hdist]
  omega

def addVec : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: addVec xs ys
  | [], ys => ys
  | xs, [] => xs

theorem nthD_addVec (xs ys : List Int) (k : Nat) :
    nthD (addVec xs ys) k 0 = nthD xs k 0 + nthD ys k 0 := by
  induction xs generalizing ys k with
  | nil => cases k <;> simp [addVec, nthD]
  | cons a as ih =>
    cases ys with
    | nil => cases k <;> simp [addVec, nthD]
    | cons b bs =>
      cases k with
      | zero => rfl
      | succ m => exact ih bs m

def menuFeeXY (bands : List Band1) : List (Nat × Nat) → List Int × List Int
  | [] => ([], [])
  | (bid, slot) :: rest =>
    let b := nthD bands bid emptyBand1
    let (rx, ry) := menuFeeXY bands rest
    (addVec (nthD b.rX slot []) rx, addVec (nthD b.rY slot []) ry)

def menuFeeAt (n : Nat) (bands : List Band1) : List (Nat × Nat) → Nat → Int
  | [], _ => 0
  | (bid, slot) :: rest, s =>
    let b := nthD bands bid emptyBand1
    b.grantAt n slot s + menuFeeAt n bands rest s

theorem menuFeeXY_eq (n : Nat) (bands : List Band1) (menu : List (Nat × Nat)) (s : Nat) :
    nthD (menuFeeXY bands menu).1 (s / n) 0 + nthD (menuFeeXY bands menu).2 (s % n) 0 =
    menuFeeAt n bands menu s := by
  induction menu with
  | nil => simp [menuFeeXY, menuFeeAt, nthD]
  | cons p rest ih =>
    cases p with
    | mk bid slot =>
      simp only [menuFeeXY, menuFeeAt, Band1.grantAt, nthD_addVec]
      omega

def checkS1Cols (n : Nat) (scale w row gap : Int) (forbMask domMask : Nat)
    (fx fy : List Int) (s : Nat) : List Int → List Bool → Bool
  | [], [] => true
  | c :: cs, fr :: frs =>
    let ok := if !fr || forbMask.testBit s then true else
      let sl := row + c + (nthD fx (s / n) 0 + nthD fy (s % n) 0) - scale * (w * radCell n s)
      decide (0 ≤ sl) && (decide (gap < sl) || domMask.testBit s)
    ok && checkS1Cols n scale w row gap forbMask domMask fx fy (s + 1) cs frs
  | _, _ => false

theorem checkS1Cols_sound {n : Nat} {scale w row gap : Int} {forbMask domMask s0 : Nat}
    {fx fy cols : List Int} {frees : List Bool}
    (h : checkS1Cols n scale w row gap forbMask domMask fx fy s0 cols frees = true)
    {k : Nat} (hk : k < cols.length)
    (hfr : nthD frees k false = true)
    (hfb : forbMask.testBit (s0 + k) = false) :
    let sl := row + nthD cols k 0 + (nthD fx ((s0 + k) / n) 0 + nthD fy ((s0 + k) % n) 0) -
              scale * (w * radCell n (s0 + k))
    0 ≤ sl ∧ (sl ≤ gap → domMask.testBit (s0 + k) = true) := by
  induction cols generalizing s0 frees k with
  | nil => cases hk
  | cons c cs ih =>
    cases frees with
    | nil => simp [checkS1Cols] at h
    | cons fr frs =>
      simp only [checkS1Cols, Bool.and_eq_true] at h
      cases k with
      | zero =>
        simp only [Nat.add_zero, nthD] at hfr hfb ⊢
        have h1 := h.1
        rw [hfr, hfb] at h1
        simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
        exact ⟨h1.1, fun hle => by
          rcases h1.2 with hgt | htb
          · omega
          · exact htb⟩
      | succ m =>
        have heq : s0 + 1 + m = s0 + (m + 1) := by omega
        have hm := ih h.2 (Nat.lt_of_succ_lt_succ hk) hfr (by rwa [heq])
        rwa [heq] at hm

def freeSeats (n : Nat) (pins : List (Nat × Nat)) : List Bool :=
  (List.range (n * n)).map (fun s => !pins.any (fun p => p.2 == s))

theorem freeSeats_sound {n : Nat} {pins : List (Nat × Nat)} {q : BijN n}
    (ob : ObeysPins pins q.f) (hpins : ∀ p, p ∈ pins → p.1 < n * n)
    {i : Nat} (hi : i < n * n) (hnone : lookupPin pins i = none) :
    nthD (freeSeats n pins) (q.f i) false = true := by
  have hlt : q.f i < n * n := q.flt i hi
  have hnot_any : pins.any (fun p => p.2 == q.f i) = false := by
    cases ha : pins.any (fun p => p.2 == q.f i) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp ha
      have hpeq : p.2 = q.f i := beq_iff_eq.mp hpe
      have hqp : q.f p.1 = q.f i := (ob p hp).trans hpeq
      have hp1 : p.1 = i := by
        have := congrArg q.inv hqp
        rwa [q.li p.1 (hpins p hp), q.li i hi] at this
      have hlp : ∀ (ps : List (Nat × Nat)), p ∈ ps → p.1 = i → (lookupPin ps i).isSome = true := by
        intro ps hmem hpi
        induction ps with
        | nil => cases hmem
        | cons x xs ih =>
          cases x with
          | mk k v =>
            simp only [lookupPin]
            by_cases hk : k = i
            · simp [hk]
            · simp only [beq_false_of_ne hk]
              cases hmem with
              | head => exact absurd hpi hk
              | tail _ ht => exact ih ht
      have hs := hlp pins hp hp1
      rw [hnone] at hs; cases hs
  have hnth_map : ∀ (m s : Nat) (g : Nat → Bool), s < m → nthD ((List.range m).map g) s false = g s := by
    intro m s g hsm
    induction m generalizing s g with
    | zero => cases hsm
    | succ m ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      cases s with
      | zero => rfl
      | succ k => exact ih k (fun x => g (x + 1)) (Nat.lt_of_succ_lt_succ hsm)
  unfold freeSeats
  rw [hnth_map (n * n) (q.f i) _ hlt, hnot_any]
  rfl

def checkS1Menus (n : Nat) (bands : List Band1) (i : Nat) : List (List (Nat × Nat)) → Bool
  | [] => true
  | m :: ms =>
    isNodupB (m.map Prod.fst) &&
    m.all (fun p =>
      decide (p.1 < bands.length) &&
      decide (p.2 < (nthD bands p.1 emptyBand1).free.length) &&
      (nthD (nthD bands p.1 emptyBand1).free p.2 (n * n + 1) == i)) &&
    checkS1Menus n bands (i + 1) ms

theorem checkS1Menus_sound {n : Nat} {bands : List Band1} {i0 : Nat}
    {menus : List (List (Nat × Nat))}
    (h : checkS1Menus n bands i0 menus = true) {k : Nat} (hk : k < menus.length) :
    ((nthD menus k []).map Prod.fst).Nodup ∧
    ∀ p, p ∈ nthD menus k [] →
      p.1 < bands.length ∧
      p.2 < (nthD bands p.1 emptyBand1).free.length ∧
      nthD (nthD bands p.1 emptyBand1).free p.2 (n * n + 1) = i0 + k := by
  induction menus generalizing i0 k with
  | nil => cases hk
  | cons m ms ih =>
    simp only [checkS1Menus, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [nthD]
      refine ⟨isNodupB_sound h.1.1, fun p hp => ?_⟩
      cases p with
      | mk bid slot =>
        have hm := all_mem h.1.2 hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
        rw [Nat.add_zero]
        exact ⟨hm.1.1, hm.1.2, hm.2⟩
    | succ j =>
      have hj := ih h.2 (Nat.lt_of_succ_lt_succ hk)
      have heq : i0 + 1 + j = i0 + (j + 1) := by omega
      simpa only [nthD, heq] using hj

def checkS1Rows (n : Nat) (pins : List (Nat × Nat)) (scale gap : Int) (bands : List Band1)
    (cols : List Int) (frees : List Bool) (i : Nat) :
    List Int → List Int → List Nat → List Nat → List (List (Nat × Nat)) → Bool
  | [], [], [], [], [] => true
  | w :: ws, row :: rows, forbM :: forbMs, domM :: domMs, m :: ms =>
    let (fx, fy) := menuFeeXY bands m
    let ok := match lookupPin pins i with
      | some sp =>
        let sl := row + nthD cols sp 0 + (nthD fx (sp / n) 0 + nthD fy (sp % n) 0) -
          scale * (w * radCell n sp)
        decide (0 ≤ sl) && (decide (gap < sl) || domM.testBit sp)
      | none =>
        checkS1Cols n scale w row gap forbM domM fx fy 0 cols frees
    ok && checkS1Rows n pins scale gap bands cols frees (i + 1) ws rows forbMs domMs ms
  | _, _, _, _, _ => false

theorem menuFeeAt_le_sumBands {n : Nat} {bands : List Band1} {m : List (Nat × Nat)} {i s : Nat}
    (hv : ∀ b, b ∈ bands → (∀ j t, 0 ≤ b.grantAt n j t) ∧ b.free.Nodup)
    (hnd : (m.map Prod.fst).Nodup)
    (hmem : ∀ p, p ∈ m → p.1 < bands.length ∧
      p.2 < (nthD bands p.1 emptyBand1).free.length ∧
      nthD (nthD bands p.1 emptyBand1).free p.2 (n * n + 1) = i) :
    menuFeeAt n bands m s ≤
      sumFN (fun bid =>
        let b := nthD bands bid emptyBand1
        sumFN (fun j => if nthD b.free j 0 == i then b.grantAt n j s else 0) (List.range b.free.length))
        (List.range bands.length) := by
  let g (bid : Nat) : Int :=
    let b := nthD bands bid emptyBand1
    sumFN (fun j => if nthD b.free j 0 == i then b.grantAt n j s else 0) (List.range b.free.length)
  have hgnn : ∀ bid, bid ∈ List.range bands.length → 0 ≤ g bid := by
    intro bid hbid
    have hbv := (hv (nthD bands bid emptyBand1) (mem_nthD bands bid emptyBand1 (List.mem_range.mp hbid))).1
    apply sumFN_nonneg
    intro j _
    split
    · exact hbv j s
    · exact Int.le_refl 0
  have heq : menuFeeAt n bands m s = sumFN g (m.map Prod.fst) := by
    induction m with
    | nil => rfl
    | cons p rest ih =>
      cases p with
      | mk bid slot =>
        have hp := hmem (bid, slot) (List.Mem.head _)
        have hbv := hv (nthD bands bid emptyBand1) (mem_nthD bands bid emptyBand1 hp.1)
        have hfree_eq : nthD (nthD bands bid emptyBand1).free slot 0 = i := by
          have : ∀ (xs : List Nat) (k : Nat), k < xs.length → nthD xs k 0 = nthD xs k (n * n + 1) := by
            intro xs k hk; induction xs generalizing k with
            | nil => cases hk
            | cons _ _ ihx => cases k with | zero => rfl | succ r => exact ihx r (Nat.lt_of_succ_lt_succ hk)
          rw [this _ slot hp.2.1]; exact hp.2.2
        have hsingle : g bid = (nthD bands bid emptyBand1).grantAt n slot s := by
          unfold g
          have hnod := hbv.2
          have huniq : ∀ j, j ∈ List.range (nthD bands bid emptyBand1).free.length →
              (nthD (nthD bands bid emptyBand1).free j 0 == i) = (j == slot) := by
            intro j hj
            have hjl := List.mem_range.mp hj
            by_cases hjs : j = slot
            · subst hjs; simp [hfree_eq]
            · have hne : nthD (nthD bands bid emptyBand1).free j 0 ≠ nthD (nthD bands bid emptyBand1).free slot 0 := by
                have hnd_inj : ∀ (xs : List Nat), xs.Nodup → ∀ a b, a < xs.length → b < xs.length →
                    nthD xs a 0 = nthD xs b 0 → a = b := by
                  intro xs hnd'
                  induction xs with
                  | nil => intro _ _ ha; cases ha
                  | cons x xs ihx =>
                    intro a b ha hb heq'
                    have hxa := List.nodup_cons.mp hnd'
                    cases a with
                    | zero =>
                      cases b with
                      | zero => rfl
                      | succ b' =>
                        simp only [nthD] at heq'
                        exact absurd (heq' ▸ mem_nthD xs b' 0 (Nat.lt_of_succ_lt_succ hb)) hxa.1
                    | succ a' =>
                      cases b with
                      | zero =>
                        simp only [nthD] at heq'
                        exact absurd (heq'.symm ▸ mem_nthD xs a' 0 (Nat.lt_of_succ_lt_succ ha)) hxa.1
                      | succ b' =>
                        exact congrArg Nat.succ (ihx hxa.2 a' b' (Nat.lt_of_succ_lt_succ ha)
                          (Nat.lt_of_succ_lt_succ hb) heq')
                intro heq'; exact hjs (hnd_inj _ hnod j slot hjl hp.2.1 heq')
              rw [hfree_eq] at hne
              simp [beq_false_of_ne hne, beq_false_of_ne hjs]
          rw [sumFN_congr (fun j hj => by rw [huniq j hj])]
          exact sumFN_ite_eq slot hp.2.1 (fun j => (nthD bands bid emptyBand1).grantAt n j s)
        simp only [menuFeeAt, List.map_cons, sumFN, ← hsingle]
        rw [ih (List.nodup_cons.mp hnd).2 (fun x hx => hmem x (List.Mem.tail _ hx))]
  rw [heq]
  exact sumFN_sublist_le hnd (fun bid hbid => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hbid
    exact List.mem_range.mpr (hmem p hp).1) hgnn

theorem checkS1Rows_sound {n : Nat} {pins : List (Nat × Nat)} {scale gap : Int}
    {bands : List Band1} {cols : List Int} {frees : List Bool} {i0 : Nat}
    {ws rows : List Int} {forbMs domMs : List Nat} {menus : List (List (Nat × Nat))}
    (h : checkS1Rows n pins scale gap bands cols frees i0 ws rows forbMs domMs menus = true)
    (q : BijN n) (ob : ObeysPins pins q.f)
    (hcolsL : cols.length = n * n)
    (hfreeOk : ∀ k, k < ws.length → lookupPin pins (i0 + k) = none → nthD frees (q.f (i0 + k)) false = true)
    (hi0 : i0 + ws.length ≤ n * n)
    (hfb_at : ∀ k, k < ws.length → (nthD forbMs k 0).testBit (q.f (i0 + k)) = false)
    {k : Nat} (hk : k < ws.length) :
    let sl := nthD rows k 0 + nthD cols (q.f (i0 + k)) 0 +
              menuFeeAt n bands (nthD menus k []) (q.f (i0 + k)) -
              scale * (nthD ws k 0 * radCell n (q.f (i0 + k)))
    0 ≤ sl ∧ (sl ≤ gap → (nthD domMs k 0).testBit (q.f (i0 + k)) = true) := by
  induction ws generalizing i0 rows forbMs domMs menus k with
  | nil => cases hk
  | cons w ws ih =>
    cases rows with | nil => simp [checkS1Rows] at h | cons row rows =>
    cases forbMs with | nil => simp [checkS1Rows] at h | cons forbM forbMs =>
    cases domMs with | nil => simp [checkS1Rows] at h | cons domM domMs =>
    cases menus with | nil => simp [checkS1Rows] at h | cons m menus =>
    simp only [checkS1Rows, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [Nat.add_zero, nthD]
      have hfee := menuFeeXY_eq n bands m (q.f i0)
      cases hlp : lookupPin pins i0 with
      | some sp =>
        have hqi := lookupPin_sound ob hlp
        have h1 := h.1
        simp only [hlp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
        rw [hqi] at hfee ⊢
        rw [← hfee]
        exact ⟨h1.1, fun hle => h1.2.elim (fun hgt => by omega) (fun htb => htb)⟩
      | none =>
        have h1 := h.1
        simp only [hlp] at h1
        have hqi_lt : q.f i0 < cols.length := by rw [hcolsL]; exact q.flt i0 (by simp at hi0; omega)
        have hfr : nthD frees (q.f i0) false = true :=
          hfreeOk 0 (Nat.succ_pos _) (by simpa [Nat.add_zero] using hlp)
        have hfb : forbM.testBit (q.f i0) = false := by
          simpa [Nat.add_zero, nthD] using hfb_at 0 (Nat.succ_pos _)
        have hcs := checkS1Cols_sound h1 hqi_lt hfr (by simpa [Nat.zero_add] using hfb)
        simp only [Nat.zero_add] at hcs
        rw [← hfee]
        exact hcs
    | succ j =>
      have hj_lt : j < ws.length := Nat.lt_of_succ_lt_succ hk
      have hih := ih h.2
        (fun k' hk' hlp' => by
          have heq : i0 + 1 + k' = i0 + (k' + 1) := by omega
          rw [heq]
          exact hfreeOk (k' + 1) (Nat.succ_lt_succ hk') (by rwa [← heq]))
        (by simp at hi0; omega)
        (fun k' hk' => by
          have heq : i0 + 1 + k' = i0 + (k' + 1) := by omega
          simpa [nthD, heq] using hfb_at (k' + 1) (Nat.succ_lt_succ hk'))
        hj_lt
      have heq : i0 + 1 + j = i0 + (j + 1) := by omega
      simpa only [nthD, heq] using hih

def checkS1 (n : Nat) (phiL wL : List Int) (pins : List (Nat × Nat)) (scale gap : Int)
    (rows cols : List Int) (forbMs domMs : List Nat) (bands : List Band1)
    (menus : List (List (Nat × Nat))) : Bool :=
  decide (1 ≤ n) &&
  decide (0 < scale) &&
  phiL.all (fun x => decide (0 ≤ x)) &&
  (wL.length == n * n) &&
  (rows.length == n * n) && (cols.length == n * n) &&
  (forbMs.length == n * n) && (domMs.length == n * n) && (menus.length == n * n) &&
  pins.all (fun p => decide (p.1 < n * n)) &&
  isNodupB (bands.map (·.d)) &&
  bands.all (fun b => b.verify n phiL pins scale) &&
  checkS1Menus n bands 0 menus &&
  checkS1Rows n pins scale gap bands cols (freeSeats n pins) 0 wL rows forbMs domMs menus

theorem checkS1_sound {n : Nat} {phiL wL : List Int} {pins : List (Nat × Nat)} {scale gap : Int}
    {rows cols : List Int} {forbMs domMs : List Nat} {bands : List Band1}
    {menus : List (List (Nat × Nat))}
    (h : checkS1 n phiL wL pins scale gap rows cols forbMs domMs bands menus = true)
    (q : BijN n) (ob : ObeysPins pins q.f) (hforb : AvoidsForb forbMs q.f) :
    scale * scoreLHS n phiL wL q.f ≤ sumI rows + sumI cols + sumElem (fun b => b.mX + b.mY) bands ∧
    (∀ i, i < n * n →
      sumI rows + sumI cols + sumElem (fun b => b.mX + b.mY) bands - gap ≤ scale * scoreLHS n phiL wL q.f →
      (nthD domMs i 0).testBit (q.f i) = true) := by
  simp only [checkS1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hpos⟩, hphiNN⟩, hwL⟩, hrowsL⟩, hcolsL⟩, hforbL⟩, _⟩, hmenuL⟩, hpinsLt⟩, hndD⟩, hbV⟩, hmn⟩, hs1r⟩
  have hpins_lt : ∀ p, p ∈ pins → p.1 < n * n := fun p hp =>
    of_decide_eq_true (all_mem (p := fun x : Nat × Nat => decide (x.1 < n * n)) hpinsLt hp)
  have hbv_info : ∀ b, b ∈ bands →
      b.d ≤ n * n / 2 ∧ b.free.Nodup ∧ (∀ i, i ∈ b.free → i < n * n) ∧
      (∀ j s, 0 ≤ b.grantAt n j s) ∧
      b.sumGrants n q.f ≤ b.mX + b.mY + scale * penaltyN n phiL q.f b.d :=
    fun b hb => Band1_verify_sound hn (all_mem (p := fun b : Band1 => b.verify n phiL pins scale) hbV hb) q ob
  let sl (i : Nat) : Int :=
    nthD rows i 0 + nthD cols (q.f i) 0 + menuFeeAt n bands (nthD menus i []) (q.f i) -
    scale * (nthD wL i 0 * radCell n (q.f i))
  have hsl_prop : ∀ i, i < n * n → 0 ≤ sl i ∧ (sl i ≤ gap → (nthD domMs i 0).testBit (q.f i) = true) := by
    intro i hi
    have h1 := checkS1Rows_sound hs1r q ob hcolsL
      (fun k hk hnone => freeSeats_sound ob hpins_lt (by omega) (by simpa [Nat.zero_add] using hnone))
      (by omega)
      (fun k _ => by simpa [Nat.zero_add] using hforb k)
      (k := i) (by omega)
    simpa [sl, Nat.zero_add] using h1
  have hfee_le : ∀ i, i < n * n →
      menuFeeAt n bands (nthD menus i []) (q.f i) ≤
      sumFN (fun bid =>
        let b := nthD bands bid emptyBand1
        sumFN (fun j => if nthD b.free j 0 == i then b.grantAt n j (q.f i) else 0) (List.range b.free.length))
        (List.range bands.length) := by
    intro i hi
    have hm := checkS1Menus_sound hmn (k := i) (by omega)
    simp only [Nat.zero_add] at hm
    exact menuFeeAt_le_sumBands
      (fun b hb => ⟨(hbv_info b hb).2.2.2.1, (hbv_info b hb).2.1⟩) hm.1 hm.2
  have hsum_sl_eq : sumFN sl (List.range (n * n)) +
      sumFN (fun i => scale * (nthD wL i 0 * radCell n (q.f i))) (List.range (n * n)) =
      sumI rows + sumI cols +
      sumFN (fun i => menuFeeAt n bands (nthD menus i []) (q.f i)) (List.range (n * n)) := by
    have hadd : sumFN sl (List.range (n * n)) +
        sumFN (fun i => scale * (nthD wL i 0 * radCell n (q.f i))) (List.range (n * n)) =
        sumFN (fun i => nthD rows i 0 + nthD cols (q.f i) 0 +
          menuFeeAt n bands (nthD menus i []) (q.f i)) (List.range (n * n)) := by
      rw [← sumFN_add]
      apply sumFN_congr; intro i _; simp only [sl]; omega
    rw [hadd, sumFN_add, sumFN_add]
    have hr : sumFN (fun i => nthD rows i 0) (List.range (n * n)) = sumI rows := by
      rw [sumI_eq_sumFN, hrowsL]
    have hc : sumFN (fun i => nthD cols (q.f i) 0) (List.range (n * n)) = sumI cols := by
      rw [sumFN_bij (f := fun s => nthD cols s 0) q.flt q.li, sumI_eq_sumFN, hcolsL]
    rw [hr, hc]
  have hfee_sum_le : sumFN (fun i => menuFeeAt n bands (nthD menus i []) (q.f i)) (List.range (n * n)) ≤
      sumFN (fun bid => (nthD bands bid emptyBand1).sumGrants n q.f) (List.range bands.length) := by
    have h1 := sumFN_le_sumFN (xs := List.range (n * n))
      (f := fun i => menuFeeAt n bands (nthD menus i []) (q.f i))
      (g := fun i => sumFN (fun bid =>
        let b := nthD bands bid emptyBand1
        sumFN (fun j => if nthD b.free j 0 == i then b.grantAt n j (q.f i) else 0) (List.range b.free.length))
        (List.range bands.length))
      (fun i hi => hfee_le i (List.mem_range.mp hi))
    rw [sumFN_swap] at h1
    refine Int.le_trans h1 ?_
    apply sumFN_le_sumFN
    intro bid hbid
    let b := nthD bands bid emptyBand1
    have hb_mem : b ∈ bands := mem_nthD bands bid emptyBand1 (List.mem_range.mp hbid)
    have hflt := (hbv_info b hb_mem).2.2.1
    rw [sumFN_swap]
    unfold Band1.sumGrants
    apply sumFN_le_sumFN
    intro j hj
    have hjl := List.mem_range.mp hj
    have hk_lt : nthD b.free j 0 < n * n := hflt _ (mem_nthD b.free j 0 hjl)
    have heq_ite : sumFN (fun i => if nthD b.free j 0 == i then b.grantAt n j (q.f i) else 0) (List.range (n * n)) =
        sumFN (fun i => if i == nthD b.free j 0 then b.grantAt n j (q.f i) else 0) (List.range (n * n)) := by
      apply sumFN_congr
      intro i _
      by_cases h' : i = nthD b.free j 0
      · subst h'; simp
      · simp [beq_false_of_ne (Ne.symm h'), beq_false_of_ne h']
    rw [heq_ite, sumFN_ite_eq (nthD b.free j 0) hk_lt]
    exact Int.le_refl _
  have hsumElem_eq : ∀ (bs : List Band1) (f : Band1 → Int),
      sumFN (fun bid => f (nthD bs bid emptyBand1)) (List.range bs.length) = sumElem f bs := by
    intro bs f
    induction bs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.length_cons, sumElem]
      rw [List.range_succ_eq_map, sumFN_cons]
      have hmap : ∀ (l : List Nat),
          sumFN (fun bid => f (nthD (a :: as) bid emptyBand1)) (l.map (· + 1)) =
          sumFN (fun bid => f (nthD as bid emptyBand1)) l := by
        intro l; induction l with | nil => rfl | cons _ _ ihk => simp [sumFN, nthD, ihk]
      rw [hmap, ih]; rfl
  have hbands_le : sumFN (fun bid => (nthD bands bid emptyBand1).sumGrants n q.f) (List.range bands.length) ≤
      sumElem (fun b => b.mX + b.mY) bands + scale * sumFN (penaltyN n phiL q.f) (List.range (n * n / 2 + 1)) := by
    have h1 := sumFN_le_sumFN (xs := List.range bands.length)
      (f := fun bid => (nthD bands bid emptyBand1).sumGrants n q.f)
      (g := fun bid => (nthD bands bid emptyBand1).mX + (nthD bands bid emptyBand1).mY +
        scale * penaltyN n phiL q.f (nthD bands bid emptyBand1).d)
      (fun bid hbid => (hbv_info _ (mem_nthD bands bid emptyBand1 (List.mem_range.mp hbid))).2.2.2.2)
    rw [sumFN_add, sumFN_mul_left, hsumElem_eq bands (fun b => b.mX + b.mY)] at h1
    have hmap_pen : sumFN (fun bid => penaltyN n phiL q.f (nthD bands bid emptyBand1).d) (List.range bands.length) =
        sumFN (penaltyN n phiL q.f) (bands.map (·.d)) := by
      have go : ∀ (bs : List Band1),
          sumFN (fun bid => penaltyN n phiL q.f (nthD bs bid emptyBand1).d) (List.range bs.length) =
          sumFN (penaltyN n phiL q.f) (bs.map (·.d)) := by
        intro bs; induction bs with
        | nil => rfl
        | cons a as ih =>
          simp only [List.length_cons, List.map_cons, sumFN]
          rw [List.range_succ_eq_map, sumFN_cons]
          have hm : ∀ (l : List Nat),
              sumFN (fun bid => penaltyN n phiL q.f (nthD (a :: as) bid emptyBand1).d) (l.map (· + 1)) =
              sumFN (fun bid => penaltyN n phiL q.f (nthD as bid emptyBand1).d) l := by
            intro l; induction l with | nil => rfl | cons _ _ ihk => simp [sumFN, nthD, ihk]
          rw [hm, ih]; rfl
      exact go bands
    rw [hmap_pen] at h1
    have hpen_sub : sumFN (penaltyN n phiL q.f) (bands.map (·.d)) ≤
        sumFN (penaltyN n phiL q.f) (List.range (n * n / 2 + 1)) := by
      apply sumFN_sublist_le (isNodupB_sound hndD)
      · intro d hd
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
        have hbd := (hbv_info b hb).1
        exact List.mem_range.mpr (by omega)
      · intro d _; exact penaltyN_nonneg hphiNN q.f d
    have hmul : scale * sumFN (penaltyN n phiL q.f) (bands.map (·.d)) ≤
        scale * sumFN (penaltyN n phiL q.f) (List.range (n * n / 2 + 1)) :=
      Int.mul_le_mul_of_nonneg_left hpen_sub (by omega)
    omega
  have hmain : sumFN sl (List.range (n * n)) + scale * scoreLHS n phiL wL q.f ≤
      sumI rows + sumI cols + sumElem (fun b => b.mX + b.mY) bands := by
    unfold scoreLHS
    rw [Int.mul_sub, ← sumFN_mul_left]
    omega
  have hsum_nn : 0 ≤ sumFN sl (List.range (n * n)) :=
    sumFN_nonneg (fun i hi => (hsl_prop i (List.mem_range.mp hi)).1)
  refine ⟨by omega, fun i hi hbig => ?_⟩
  have hsl_i_le : sl i ≤ sumFN sl (List.range (n * n)) := by
    have hsingle : sumFN sl [i] ≤ sumFN sl (List.range (n * n)) :=
      sumFN_sublist_le (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
        (fun x hx => by
          cases hx with
          | head => exact List.mem_range.mpr hi
          | tail _ ht => cases ht)
        (fun y hy => (hsl_prop y (List.mem_range.mp hy)).1)
    simp only [sumFN, Int.add_zero] at hsingle
    exact hsingle
  exact (hsl_prop i hi).2 (by omega)

/-! ## Domain Mask Verification (`domL` ↔ `domMs`) -/

def checkDomMasks : List (List Nat) → List Nat → Bool
  | [], [] => true
  | d :: ds, m :: ms => (maskOf d == m) && checkDomMasks ds ms
  | _, _ => false

theorem checkDomMasks_sound {domL : List (List Nat)} {domMs : List Nat}
    (h : checkDomMasks domL domMs = true) {i s : Nat} (hi : i < domL.length)
    (htb : (nthD domMs i 0).testBit s = true) :
    s ∈ nthD domL i [] := by
  induction domL generalizing domMs i with
  | nil => cases hi
  | cons d ds ih =>
    cases domMs with
    | nil => simp [checkDomMasks] at h
    | cons m ms =>
      simp only [checkDomMasks, Bool.and_eq_true, beq_iff_eq] at h
      cases i with
      | zero => exact mem_of_maskOf h.1 htb
      | succ k => exact ih h.2 (Nat.lt_of_succ_lt_succ hi) htb

/-! ## Parametric Stage-2 Checker (`checkS2` & `checkS1S2_kill`) -/

def checkS2DomRow (n : Nat) (scale w row : Int) (i : Nat) (cols : List Int)
    (bands : List BandAny) (menu : List Nat) (dom : List Nat) : Bool :=
  dom.all fun s =>
    let fee := sumElem (fun bid => (nthD bands bid (BandAny.b0 0 0 0 0 [])).grant n i s) menu
    decide (scale * (w * radCell n s) ≤ row + nthD cols s 0 + fee)

def checkS2Rows (n : Nat) (pins : List (Nat × Nat)) (scale : Int) (bands : List BandAny)
    (cols : List Int) (i : Nat) :
    List Int → List Int → List (List Nat) → List (List Nat) → Bool
  | [], [], [], [] => true
  | w :: ws, row :: rows, m :: ms, dom :: doms =>
    let ok := match lookupPin pins i with
      | some sp =>
        let fee := sumElem (fun bid => (nthD bands bid (BandAny.b0 0 0 0 0 [])).grant n i sp) m
        decide (scale * (w * radCell n sp) ≤ row + nthD cols sp 0 + fee)
      | none =>
        checkS2DomRow n scale w row i cols bands m dom
    ok && checkS2Rows n pins scale bands cols (i + 1) ws rows ms doms
  | _, _, _, _ => false

theorem checkS2Rows_sound {n : Nat} {pins : List (Nat × Nat)} {scale : Int} {bands : List BandAny}
    {cols : List Int} {i0 : Nat} {ws rows : List Int} {menus doms : List (List Nat)}
    (h : checkS2Rows n pins scale bands cols i0 ws rows menus doms = true)
    (q : BijN n) (ob : ObeysPins pins q.f)
    (hdom : ∀ k, k < doms.length → q.f (i0 + k) ∈ nthD doms k [])
    {k : Nat} (hk : k < ws.length) :
    scale * (nthD ws k 0 * radCell n (q.f (i0 + k))) ≤
      nthD rows k 0 + nthD cols (q.f (i0 + k)) 0 +
      sumElem (fun bid => (nthD bands bid (BandAny.b0 0 0 0 0 [])).grant n (i0 + k) (q.f (i0 + k)))
        (nthD menus k []) := by
  induction ws generalizing i0 rows menus doms k with
  | nil => cases hk
  | cons w ws ih =>
    cases rows with | nil => simp [checkS2Rows] at h | cons row rows =>
    cases menus with | nil => simp [checkS2Rows] at h | cons m menus =>
    cases doms with | nil => simp [checkS2Rows] at h | cons dom doms =>
    simp only [checkS2Rows, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp only [Nat.add_zero, nthD]
      cases hlp : lookupPin pins i0 with
      | some sp =>
        have hqi := lookupPin_sound ob hlp
        simp only [hlp, decide_eq_true_eq] at h
        rw [hqi]; exact h.1
      | none =>
        simp only [hlp] at h
        have hd : q.f i0 ∈ dom := by simpa [Nat.add_zero, nthD] using hdom 0 (Nat.succ_pos _)
        have hok := all_mem h.1 hd
        simpa [decide_eq_true_eq] using hok
    | succ j =>
      have hih := ih h.2 (fun k' hk' => by
        have heq : i0 + 1 + k' = i0 + (k' + 1) := by omega
        simpa [nthD, heq] using hdom (k' + 1) (Nat.succ_lt_succ hk')) (Nat.lt_of_succ_lt_succ hk)
      have heq : i0 + 1 + j = i0 + (j + 1) := by omega
      simpa only [nthD, heq] using hih

def checkS2 (n : Nat) (phiL wL : List Int) (pins : List (Nat × Nat)) (scale : Int)
    (rows cols : List Int) (domL : List (List Nat)) (bands : List BandAny)
    (menus : List (List Nat)) : Bool :=
  decide (1 ≤ n) &&
  decide (0 < scale) &&
  phiL.all (fun x => decide (0 ≤ x)) &&
  (wL.length == n * n) &&
  (rows.length == n * n) && (cols.length == n * n) &&
  (domL.length == n * n) && (menus.length == n * n) &&
  isNodupB (bands.map (·.d)) &&
  bands.all (fun b => b.verify n phiL pins domL scale) &&
  menus.all (fun m => isNodupB m && m.all (fun bid => decide (bid < bands.length))) &&
  checkS2Rows n pins scale bands cols 0 wL rows menus domL

theorem list_all_of_take_drop {α : Type} {p : α → Bool} (k : Nat) (l : List α)
    (h1 : (l.take k).all p = true) (h2 : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, h1, h2]; rfl

def checkS2NoBands (n : Nat) (phiL wL : List Int) (pins : List (Nat × Nat)) (scale : Int)
    (rows cols : List Int) (domL : List (List Nat)) (bands : List BandAny)
    (menus : List (List Nat)) : Bool :=
  decide (1 ≤ n) &&
  decide (0 < scale) &&
  phiL.all (fun x => decide (0 ≤ x)) &&
  (wL.length == n * n) &&
  (rows.length == n * n) && (cols.length == n * n) &&
  (domL.length == n * n) && (menus.length == n * n) &&
  isNodupB (bands.map (·.d)) &&
  menus.all (fun m => isNodupB m && m.all (fun bid => decide (bid < bands.length))) &&
  checkS2Rows n pins scale bands cols 0 wL rows menus domL

theorem checkS2_of_parts {n : Nat} {phiL wL : List Int} {pins : List (Nat × Nat)} {scale : Int}
    {rows cols : List Int} {domL : List (List Nat)} {bands : List BandAny} {menus : List (List Nat)}
    (hnb : checkS2NoBands n phiL wL pins scale rows cols domL bands menus = true)
    (hb : bands.all (fun b => b.verify n phiL pins domL scale) = true) :
    checkS2 n phiL wL pins scale rows cols domL bands menus = true := by
  unfold checkS2; unfold checkS2NoBands at hnb
  simp only [Bool.and_eq_true] at hnb ⊢
  rcases hnb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, hb⟩, h10⟩, h11⟩

theorem checkS2_sound {n : Nat} {phiL wL : List Int} {pins : List (Nat × Nat)} {scale : Int}
    {rows cols : List Int} {domL : List (List Nat)}
    {bands : List BandAny} {menus : List (List Nat)}
    (h : checkS2 n phiL wL pins scale rows cols domL bands menus = true)
    (q : BijN n) (ob : ObeysPins pins q.f)
    (hdom : ∀ i, i < n * n → q.f i ∈ nthD domL i []) :
    scale * scoreLHS n phiL wL q.f ≤ sumI rows + sumI cols + sumElem BandAny.margin bands := by
  simp only [checkS2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hpos⟩, hphiNN⟩, hwL⟩, hrowsL⟩, hcolsL⟩, hdomLL⟩, hmenuL⟩, hndD⟩, hbV⟩, hmV⟩, hs2r⟩
  let dflt : BandAny := BandAny.b0 0 0 0 0 []
  have hfee_le : ∀ i, i < n * n →
      sumElem (fun bid => (nthD bands bid dflt).grant n i (q.f i)) (nthD menus i []) ≤
      sumFN (fun bid => (nthD bands bid dflt).grant n i (q.f i)) (List.range bands.length) := by
    intro i hi
    rw [← sumFN_eq_sumElem]
    have hm := all_mem hmV (mem_nthD menus i [] (by omega))
    simp only [Bool.and_eq_true] at hm
    apply sumFN_sublist_le (isNodupB_sound hm.1)
    · intro bid hbid
      have hlt := all_mem hm.2 hbid
      exact List.mem_range.mpr (decide_eq_true_eq.mp hlt)
    · intro bid hbid
      exact BandAny_grant_nonneg (all_mem hbV (mem_nthD bands bid dflt (List.mem_range.mp hbid))) i (q.f i)
  have hrows : sumFN (fun i => scale * (nthD wL i 0 * radCell n (q.f i))) (List.range (n * n)) ≤
      sumFN (fun i => nthD rows i 0 + nthD cols (q.f i) 0 +
        sumFN (fun bid => (nthD bands bid dflt).grant n i (q.f i)) (List.range bands.length))
        (List.range (n * n)) := by
    apply sumFN_le_sumFN
    intro i hi
    have hil := List.mem_range.mp hi
    have h1 := checkS2Rows_sound hs2r q ob (fun k hk => by simp; exact hdom k (by omega))
      (k := i) (by omega)
    simp only [Nat.zero_add] at h1
    have h2 := hfee_le i hil
    dsimp only [dflt] at h2 ⊢
    omega
  have hr_eq : sumFN (fun i => nthD rows i 0) (List.range (n * n)) = sumI rows := by
    rw [sumI_eq_sumFN, hrowsL]
  have hc_bij : sumFN (fun i => nthD cols (q.f i) 0) (List.range (n * n)) = sumI cols := by
    rw [sumFN_bij (f := fun s => nthD cols s 0) q.flt q.li, sumI_eq_sumFN, hcolsL]
  rw [sumFN_mul_left, sumFN_add, sumFN_add, hr_eq, hc_bij, sumFN_swap] at hrows
  have hbands_le : sumFN (fun bid => sumFN (fun i => (nthD bands bid dflt).grant n i (q.f i)) (List.range (n * n)))
      (List.range bands.length) ≤
      sumElem BandAny.margin bands + scale * sumFN (penaltyN n phiL q.f) (List.range (n * n / 2 + 1)) := by
    have h1 := sumFN_le_sumFN (xs := List.range bands.length)
      (f := fun bid => sumFN (fun i => (nthD bands bid dflt).grant n i (q.f i)) (List.range (n * n)))
      (g := fun bid => (nthD bands bid dflt).margin + scale * penaltyN n phiL q.f (nthD bands bid dflt).d)
      (fun bid hbid => (BandAny_verify_sound hn (all_mem hbV (mem_nthD bands bid dflt (List.mem_range.mp hbid))) q ob hdom).2)
    have hsumElem_eq : ∀ (bs : List BandAny) (f : BandAny → Int),
        sumFN (fun bid => f (nthD bs bid dflt)) (List.range bs.length) = sumElem f bs := by
      intro bs f; induction bs with
      | nil => rfl
      | cons a as ih =>
        simp only [List.length_cons, sumElem]
        rw [List.range_succ_eq_map, sumFN_cons]
        have hm : ∀ (l : List Nat),
            sumFN (fun bid => f (nthD (a :: as) bid dflt)) (l.map (· + 1)) =
            sumFN (fun bid => f (nthD as bid dflt)) l := by
          intro l; induction l with | nil => rfl | cons _ _ ihk => simp [sumFN, nthD, ihk]
        rw [hm, ih]; rfl
    rw [sumFN_add, sumFN_mul_left, hsumElem_eq bands BandAny.margin] at h1
    have hmap_pen : sumFN (fun bid => penaltyN n phiL q.f (nthD bands bid dflt).d) (List.range bands.length) =
        sumFN (penaltyN n phiL q.f) (bands.map (·.d)) := by
      have go : ∀ (bs : List BandAny),
          sumFN (fun bid => penaltyN n phiL q.f (nthD bs bid dflt).d) (List.range bs.length) =
          sumFN (penaltyN n phiL q.f) (bs.map (·.d)) := by
        intro bs; induction bs with
        | nil => rfl
        | cons a as ih =>
          simp only [List.length_cons, List.map_cons, sumFN]
          rw [List.range_succ_eq_map, sumFN_cons]
          have hm : ∀ (l : List Nat),
              sumFN (fun bid => penaltyN n phiL q.f (nthD (a :: as) bid dflt).d) (l.map (· + 1)) =
              sumFN (fun bid => penaltyN n phiL q.f (nthD as bid dflt).d) l := by
            intro l; induction l with | nil => rfl | cons _ _ ihk => simp [sumFN, nthD, ihk]
          rw [hm, ih]; rfl
      exact go bands
    rw [hmap_pen] at h1
    have hpen_sub : sumFN (penaltyN n phiL q.f) (bands.map (·.d)) ≤
        sumFN (penaltyN n phiL q.f) (List.range (n * n / 2 + 1)) := by
      apply sumFN_sublist_le (isNodupB_sound hndD)
      · intro d hd
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
        have hbd := (BandAny_verify_sound hn (all_mem hbV hb) q ob hdom).1
        exact List.mem_range.mpr (by omega)
      · intro d _; exact penaltyN_nonneg hphiNN q.f d
    have hmul : scale * sumFN (penaltyN n phiL q.f) (bands.map (·.d)) ≤
        scale * sumFN (penaltyN n phiL q.f) (List.range (n * n / 2 + 1)) :=
      Int.mul_le_mul_of_nonneg_left hpen_sub (by omega)
    omega
  unfold scoreLHS
  rw [Int.mul_sub]
  omega

/-- Combined two-stage kill theorem: if Stage-1 prunes domains to `domL` whenever
    `scoreLHS ≥ 4 * (target + 1)` and Stage-2 caps `scoreLHS < 4 * (target + 1)` on `domL`,
    then every valid bijection obeying `pins` and avoiding `forbMs` has `scoreLHS < 4 * (target + 1)`. -/
theorem checkS1S2_kill {n : Nat} {phiL wL : List Int} {pins : List (Nat × Nat)} {target : Int}
    {sc1 gap1 : Int} {r1 c1 : List Int} {forbMs domMs : List Nat}
    {b1 : List Band1} {m1 : List (List (Nat × Nat))}
    {sc2 : Int} {r2 c2 : List Int} {domL : List (List Nat)}
    {b2 : List BandAny} {m2 : List (List Nat)}
    (hs1 : checkS1 n phiL wL pins sc1 gap1 r1 c1 forbMs domMs b1 m1 = true)
    (hdm : checkDomMasks domL domMs = true)
    (hdomL : domL.length = n * n)
    (hgap : sumI r1 + sumI c1 + sumElem (fun b => b.mX + b.mY) b1 - gap1 ≤ sc1 * (4 * (target + 1)))
    (hs2 : checkS2 n phiL wL pins sc2 r2 c2 domL b2 m2 = true)
    (htot : sumI r2 + sumI c2 + sumElem BandAny.margin b2 < sc2 * (4 * (target + 1)))
    (hsc1 : 0 < sc1) (hsc2 : 0 < sc2)
    (q : BijN n) (ob : ObeysPins pins q.f) (hforb : AvoidsForb forbMs q.f) :
    scoreLHS n phiL wL q.f < 4 * (target + 1) := by
  by_cases hlt : scoreLHS n phiL wL q.f < 4 * (target + 1)
  · exact hlt
  · exfalso
    have hge : 4 * (target + 1) ≤ scoreLHS n phiL wL q.f := by omega
    have hsc1_ge : sc1 * (4 * (target + 1)) ≤ sc1 * scoreLHS n phiL wL q.f :=
      Int.mul_le_mul_of_nonneg_left hge (by omega)
    have hpr := (checkS1_sound hs1 q ob hforb).2
    have hdom : ∀ i, i < n * n → q.f i ∈ nthD domL i [] := fun i hi =>
      checkDomMasks_sound hdm (by omega) (hpr i hi (by omega))
    have h2 := checkS2_sound hs2 q ob hdom
    have hsc2_ge : sc2 * (4 * (target + 1)) ≤ sc2 * scoreLHS n phiL wL q.f :=
      Int.mul_le_mul_of_nonneg_left hge (by omega)
    omega

end DelacorteS2Any
