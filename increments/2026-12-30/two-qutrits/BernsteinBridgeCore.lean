import BernsteinCore
import BernsteinSoundness
import BernsteinPoly
import SixForms

/-! Complete mathematical bridge connecting the pure-kernel Bernstein certificates
(`BernsteinCore`, `BernsteinSoundness`, `BernsteinPoly`) to `SixForms.forms69`
and `ConditionalBlocks.NormCertHyp`.

Main theorem: `cert_implies_norm_bound`, which turns any certified 7-section
Bernstein grid cover (`coversGrid lo hi cells = true` + `SectionOK` on all 7
sections matching `BernsteinPoly.sectionEntriesPoly kNum`) into the unconditional
Frobenius norm bound `5400 * frobSq C ≤ 54 * kNum * (C.trace.re)^2` for every
`ConditionalAt ![1, v, w] C` with `0 ≤ w ≤ v ≤ 1` and `lo/100 ≤ v^2 + w^2 ≤ hi/100`. -/

noncomputable section
open Matrix
open scoped ComplexConjugate BigOperators Real

namespace Qutrit.BernsteinBridge
open Qutrit Qutrit.Wick Qutrit.Fourth Qutrit.Six Qutrit.BernsteinCore Qutrit.BernsteinSoundness
  Qutrit.BernsteinPoly

/-! ### 1. Degree checker & Grid coverage (`coversGrid` → cell + `(t, u) ∈ [0, 1]²`) -/

def entriesDegOK (nx ny : Nat) (entries : Entries) : Bool :=
  entries.all fun e => e.all fun p =>
    Nat.ble p.1 nx && p.2.all fun q => Nat.ble q.1 ny

theorem entriesDegOK_sound {nx ny : Nat} {entries : Entries}
    (h : entriesDegOK nx ny entries = true) :
    ∀ e ∈ entries, ∀ p ∈ e, p.1 ≤ nx ∧ ∀ q ∈ p.2, q.1 ≤ ny := by
  intro e he p hp
  simp only [entriesDegOK, List.all_eq_true] at h
  have hp' := h e he p hp
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hp'
  exact ⟨hp'.1, fun q hq => hp'.2 q hq⟩

def coversGrid (lo hi : Nat) (cs : List (Nat × Nat × Nat)) : Bool :=
  checkForRange 64 fun i =>
    checkForRange 64 fun j =>
      if Nat.ble j i &&
         Nat.ble (Nat.mul lo 4096)
           (Nat.mul 100 (Nat.add (Nat.mul (Nat.add i 1) (Nat.add i 1))
                                 (Nat.mul (Nat.add j 1) (Nat.add j 1)))) &&
         Nat.ble (Nat.mul 100 (Nat.add (Nat.mul i i) (Nat.mul j j)))
           (Nat.mul hi 4096) then
        cs.any fun (a, c, h) =>
          Nat.ble a i && Nat.blt i (Nat.add a h) &&
          Nat.ble c j && Nat.blt j (Nat.add c h)
      else true

def isValidCorner (r : List S) : Bool :=
  match r with
  | S.p 10000000 :: rest => Nat.beq rest.length 69 && rest.all S.isNonPos
  | _ => false

theorem isValidCorner_spec {r : List S} (h : isValidCorner r = true) :
    (nthS r 0).toInt = 10000000 ∧ ∀ m : Nat, 1 ≤ m → m < 70 → (nthS r m).toInt ≤ 0 := by
  cases r with
  | nil => simp [isValidCorner] at h
  | cons a rest =>
    cases a with
    | m _ => simp [isValidCorner] at h
    | p n =>
      unfold isValidCorner at h
      by_cases hn : n = 10000000
      · subst hn
        simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h
        refine ⟨rfl, fun m hm1 hm70 => ?_⟩
        cases m with
        | zero => omega
        | succ m' =>
          have hm'_lt : m' < rest.length := by omega
          have hget : nthS (S.p 10000000 :: rest) (m' + 1) = rest[m'] := by
            have hgo : ∀ (k : Nat) (xs : List S) (hk : k < xs.length), nthS xs k = xs[k] := by
              intro k; induction k with
              | zero => intro xs hk; cases xs with | nil => simp at hk | cons _ _ => rfl
              | succ k ih => intro xs hk; cases xs with | nil => simp at hk | cons _ _ => exact ih _ (by simpa using hk)
            exact hgo (m' + 1) (S.p 10000000 :: rest) (by simpa using hm'_lt)
          rw [hget]
          have hnp := h.2 rest[m'] (List.getElem_mem hm'_lt)
          cases hx : rest[m'] with
          | p k =>
            rw [hx] at hnp
            cases k with
            | zero => decide
            | succ _ => simp [S.isNonPos] at hnp
          | m k => cases k with | zero => decide | succ n => exact Int.le_of_lt (Int.negSucc_lt_zero n)
      · exfalso
        split at h
        · rename_i _ heq; cases heq; exact absurd rfl hn
        · cases h

theorem rInterp_valid {r00 r01 r10 r11 : List S}
    (h00 : isValidCorner r00 = true) (h01 : isValidCorner r01 = true)
    (h10 : isValidCorner r10 = true) (h11 : isValidCorner r11 = true)
    {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    rInterp r00 r01 r10 r11 t u 0 = 10000000 ∧
    ∀ m : Nat, 1 ≤ m → m < 70 → rInterp r00 r01 r10 r11 t u m ≤ 0 := by
  obtain ⟨a00, b00⟩ := isValidCorner_spec h00
  obtain ⟨a01, b01⟩ := isValidCorner_spec h01
  obtain ⟨a10, b10⟩ := isValidCorner_spec h10
  obtain ⟨a11, b11⟩ := isValidCorner_spec h11
  constructor
  · unfold rInterp
    rw [a00, a01, a10, a11]
    push_cast; ring
  · intro m hm1 hm70
    unfold rInterp
    have c00 : ((nthS r00 m).toInt : ℝ) ≤ 0 := by exact_mod_cast b00 m hm1 hm70
    have c01 : ((nthS r01 m).toInt : ℝ) ≤ 0 := by exact_mod_cast b01 m hm1 hm70
    have c10 : ((nthS r10 m).toInt : ℝ) ≤ 0 := by exact_mod_cast b10 m hm1 hm70
    have c11 : ((nthS r11 m).toInt : ℝ) ≤ 0 := by exact_mod_cast b11 m hm1 hm70
    have w00 : 0 ≤ (1 - t) * (1 - u) := mul_nonneg (by linarith) (by linarith)
    have w01 : 0 ≤ (1 - t) * u := mul_nonneg (by linarith) hu0
    have w10 : 0 ≤ t * (1 - u) := mul_nonneg ht0 (by linarith)
    have w11 : 0 ≤ t * u := mul_nonneg ht0 hu0
    nlinarith only [c00, c01, c10, c11, w00, w01, w10, w11]

theorem checkForRange_spec {n : Nat} {f : Nat → Bool}
    (h : checkForRange n f = true) {i : Nat} (hi : i < n) : f i = true :=
  checkForRange_sound n f h i hi

theorem coversGrid_sound {lo hi : Nat} {cs : List (Nat × Nat × Nat)}
    (hcov : coversGrid lo hi cs = true)
    {v w : ℝ} (hw0 : 0 ≤ w) (hwv : w ≤ v) (hv1 : v ≤ 1)
    (hlo : (lo : ℝ) / 100 ≤ v ^ 2 + w ^ 2)
    (hhi : v ^ 2 + w ^ 2 ≤ (hi : ℝ) / 100) :
    ∃ cell ∈ cs, ∃ t u : ℝ,
      0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 ∧
      v = ((cell.1 : ℝ) + (cell.2.2 : ℝ) * t) / 64 ∧
      w = ((cell.2.1 : ℝ) + (cell.2.2 : ℝ) * u) / 64 := by
  let i : Nat := min (Nat.floor (64 * v)) 63
  let j : Nat := min (Nat.floor (64 * w)) 63
  have hi_lt : i < 64 := by dsimp [i]; omega
  have hj_lt : j < 64 := by dsimp [j]; omega
  have hji : j ≤ i := by
    dsimp [i, j]
    exact min_le_min_right 63 (Nat.floor_mono (by linarith))
  have hi_bounds : (i : ℝ) ≤ 64 * v ∧ 64 * v ≤ (i : ℝ) + 1 := by
    dsimp [i]
    by_cases h63 : Nat.floor (64 * v) ≤ 63
    · rw [min_eq_left h63]
      exact ⟨Nat.floor_le (by linarith), (Nat.lt_floor_add_one (64 * v)).le⟩
    · rw [min_eq_right (by omega)]
      have h64 : 64 ≤ Nat.floor (64 * v) := by omega
      have h64r : (64 : ℝ) ≤ 64 * v := by
        have := Nat.floor_le (show (0 : ℝ) ≤ 64 * v by linarith)
        have hcast : (64 : ℝ) ≤ (Nat.floor (64 * v) : ℝ) := by exact_mod_cast h64
        linarith
      constructor <;> norm_num <;> linarith
  have hj_bounds : (j : ℝ) ≤ 64 * w ∧ 64 * w ≤ (j : ℝ) + 1 := by
    dsimp [j]
    by_cases h63 : Nat.floor (64 * w) ≤ 63
    · rw [min_eq_left h63]
      exact ⟨Nat.floor_le (by linarith), (Nat.lt_floor_add_one (64 * w)).le⟩
    · rw [min_eq_right (by omega)]
      have h64 : 64 ≤ Nat.floor (64 * w) := by omega
      have h64r : (64 : ℝ) ≤ 64 * w := by
        have := Nat.floor_le (show (0 : ℝ) ≤ 64 * w by linarith)
        have hcast : (64 : ℝ) ≤ (Nat.floor (64 * w) : ℝ) := by exact_mod_cast h64
        linarith
      constructor <;> norm_num <;> linarith
  have hlo_nat : lo * 4096 ≤ 100 * ((i + 1) * (i + 1) + (j + 1) * (j + 1)) := by
    have hreal : ((lo * 4096 : Nat) : ℝ) ≤ ((100 * ((i + 1) * (i + 1) + (j + 1) * (j + 1)) : Nat) : ℝ) := by
      push_cast
      have h1 : (64 * v) ^ 2 ≤ ((i : ℝ) + 1) ^ 2 := by nlinarith [hi_bounds.2]
      have h2 : (64 * w) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith [hj_bounds.2]
      nlinarith
    exact_mod_cast hreal
  have hhi_nat : 100 * (i * i + j * j) ≤ hi * 4096 := by
    have hreal : ((100 * (i * i + j * j) : Nat) : ℝ) ≤ ((hi * 4096 : Nat) : ℝ) := by
      push_cast
      have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have h1 : (i : ℝ) ^ 2 ≤ (64 * v) ^ 2 := by nlinarith [hi_bounds.1]
      have h2 : (j : ℝ) ^ 2 ≤ (64 * w) ^ 2 := by nlinarith [hj_bounds.1]
      nlinarith
    exact_mod_cast hreal
  have hcond : (Nat.ble j i &&
      Nat.ble (Nat.mul lo 4096)
        (Nat.mul 100 (Nat.add (Nat.mul (Nat.add i 1) (Nat.add i 1))
                              (Nat.mul (Nat.add j 1) (Nat.add j 1)))) &&
      Nat.ble (Nat.mul 100 (Nat.add (Nat.mul i i) (Nat.mul j j)))
        (Nat.mul hi 4096)) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨⟨hji, hlo_nat⟩, hhi_nat⟩
  have hcell_any := checkForRange_spec (checkForRange_spec hcov hi_lt) hj_lt
  rw [if_pos hcond] at hcell_any
  rw [List.any_eq_true] at hcell_any
  obtain ⟨⟨a, c, h⟩, hmem, hbox⟩ := hcell_any
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_eq] at hbox
  obtain ⟨⟨⟨hai, hiah⟩, hcj⟩, hjch⟩ := hbox
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  let t : ℝ := (64 * v - (a : ℝ)) / (h : ℝ)
  let u : ℝ := (64 * w - (c : ℝ)) / (h : ℝ)
  have hai_r : (a : ℝ) ≤ (i : ℝ) := by exact_mod_cast hai
  have hiah_r : (i : ℝ) + 1 ≤ (a : ℝ) + (h : ℝ) := by exact_mod_cast (show i + 1 ≤ a + h by omega)
  have hcj_r : (c : ℝ) ≤ (j : ℝ) := by exact_mod_cast hcj
  have hjch_r : (j : ℝ) + 1 ≤ (c : ℝ) + (h : ℝ) := by exact_mod_cast (show j + 1 ≤ c + h by omega)
  refine ⟨(a, c, h), hmem, t, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (by linarith [hi_bounds.1]) hh_pos.le
  · rw [div_le_one hh_pos]; linarith [hi_bounds.2]
  · exact div_nonneg (by linarith [hj_bounds.1]) hh_pos.le
  · rw [div_le_one hh_pos]; linarith [hj_bounds.2]
  · dsimp only [t]; field_simp [hh_pos.ne']; ring
  · dsimp only [u]; field_simp [hh_pos.ne']; ring

/-! ### 2. Polynomial evaluation homomorphisms (`BernsteinPoly` ↔ `evalEntriesReal`) -/

def evalPoly2 (v w : ℝ) (p : Poly2) : ℝ :=
  (p.map fun t => (t.2 : ℝ) * v ^ t.1.1 * w ^ t.1.2).sum

theorem evalPoly2_pZero (v w : ℝ) : evalPoly2 v w pZero = 0 := rfl

theorem evalPoly2_pOne (v w : ℝ) : evalPoly2 v w pOne = 1 := by
  simp [evalPoly2, pOne]

theorem evalPoly2_pV (v w : ℝ) : evalPoly2 v w pV = v := by
  simp [evalPoly2, pV]

theorem evalPoly2_pW (v w : ℝ) : evalPoly2 v w pW = w := by
  simp [evalPoly2, pW]

theorem evalPoly2_pS (v w : ℝ) (k : Nat) :
    evalPoly2 v w (pS k) = if k = 0 then 1 else if k = 1 then v else w := by
  cases k with
  | zero => simp [pS, evalPoly2_pOne]
  | succ k' =>
    cases k' with
    | zero => simp [pS, evalPoly2_pV]
    | succ _ => simp [pS, evalPoly2_pW]

private theorem lexLt_eq_of_false {a b : Nat × Nat}
    (h1 : lexLt a b = false) (h2 : lexLt b a = false) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [lexLt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne] at h1 h2
  have h11 : a1 = b1 := by omega
  subst h11
  have h22 : a2 = b2 := by
    rcases h1.2 with h | h
    · exact absurd rfl h
    · rcases h2.2 with h' | h'
      · exact absurd rfl h'
      · omega
  subst h22; rfl

theorem evalPoly2_pInsertTerm (v w : ℝ) (e : Nat × Nat) (c : Int) (q : Poly2) :
    evalPoly2 v w (pInsertTerm e c q) = (c : ℝ) * v ^ e.1 * w ^ e.2 + evalPoly2 v w q := by
  induction q with
  | nil =>
    unfold pInsertTerm
    by_cases hc : c = 0
    · subst hc; simp [evalPoly2]
    · have hbeq : (c == 0) = false := beq_false_of_ne hc
      simp [hbeq, evalPoly2]
  | cons hd tl ih =>
    rcases hd with ⟨e2, c2⟩
    unfold pInsertTerm
    cases h1 : lexLt e e2 with
    | true =>
      by_cases hc : c = 0
      · subst hc; simp [evalPoly2]
      · have hbeq : (c == 0) = false := beq_false_of_ne hc
        simp [hbeq, evalPoly2]
    | false =>
      cases h2 : lexLt e2 e with
      | true =>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, evalPoly2, List.map_cons, List.sum_cons] at ih ⊢
        linarith
      | false =>
        have heq : e = e2 := lexLt_eq_of_false h1 h2
        subst heq
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : c + c2 = 0
        · have hbeq : (c + c2 == 0) = true := beq_iff_eq.mpr hs
          simp only [hbeq, ↓reduceIte, evalPoly2, List.map_cons, List.sum_cons]
          have hsr : (c : ℝ) + (c2 : ℝ) = 0 := by exact_mod_cast hs
          linear_combination -(v ^ e.1 * w ^ e.2) * hsr
        · have hbeq : (c + c2 == 0) = false := beq_false_of_ne hs
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalPoly2, List.map_cons, List.sum_cons]
          push_cast; ring

theorem evalPoly2_pAdd (v w : ℝ) (p q : Poly2) :
    evalPoly2 v w (pAdd p q) = evalPoly2 v w p + evalPoly2 v w q := by
  unfold pAdd
  induction p generalizing q with
  | nil => simp [evalPoly2]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    rw [List.foldl_cons, ih, evalPoly2_pInsertTerm]
    simp only [evalPoly2, List.map_cons, List.sum_cons]
    ring

theorem evalPoly2_pNeg (v w : ℝ) (p : Poly2) :
    evalPoly2 v w (pNeg p) = -evalPoly2 v w p := by
  unfold pNeg evalPoly2
  induction p with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_neg] at ih ⊢
    linarith

theorem evalPoly2_pSub (v w : ℝ) (p q : Poly2) :
    evalPoly2 v w (pSub p q) = evalPoly2 v w p - evalPoly2 v w q := by
  rw [pSub, evalPoly2_pAdd, evalPoly2_pNeg]; ring

theorem evalPoly2_pScale (v w : ℝ) (k : Int) (p : Poly2) :
    evalPoly2 v w (pScale k p) = (k : ℝ) * evalPoly2 v w p := by
  unfold pScale
  by_cases hk : k = 0
  · subst hk; simp [evalPoly2]
  · have hbeq : (k == 0) = false := beq_false_of_ne hk
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalPoly2]
    induction p with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_mul] at ih ⊢
      linear_combination ih

theorem evalPoly2_pMulTerm (v w : ℝ) (e : Nat × Nat) (c : Int) (q : Poly2) :
    evalPoly2 v w (pMulTerm e c q) = ((c : ℝ) * v ^ e.1 * w ^ e.2) * evalPoly2 v w q := by
  unfold pMulTerm
  by_cases hc : c = 0
  · subst hc; simp [evalPoly2]
  · have hbeq : (c == 0) = false := beq_false_of_ne hc
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalPoly2]
    induction q with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_mul, pow_add] at ih ⊢
      linear_combination ih

theorem evalPoly2_pMul (v w : ℝ) (p q : Poly2) :
    evalPoly2 v w (pMul p q) = evalPoly2 v w p * evalPoly2 v w q := by
  unfold pMul
  have hgo : ∀ (acc : Poly2) (l : Poly2),
      evalPoly2 v w (l.foldl (fun a (e, c) => pAdd a (pMulTerm e c q)) acc) =
      evalPoly2 v w acc + evalPoly2 v w l * evalPoly2 v w q := by
    intro acc l
    induction l generalizing acc with
    | nil => simp [evalPoly2]
    | cons hd tl ih =>
      rcases hd with ⟨e, c⟩
      rw [List.foldl_cons, ih, evalPoly2_pAdd, evalPoly2_pMulTerm]
      simp only [evalPoly2, List.map_cons, List.sum_cons]
      ring
  simpa [evalPoly2] using hgo [] p

theorem evalPoly2_pSq (v w : ℝ) (p : Poly2) :
    evalPoly2 v w (pSq p) = (evalPoly2 v w p) ^ 2 := by
  rw [pSq, evalPoly2_pMul, sq]

theorem evalPoly2_pSum (v w : ℝ) (ps : List Poly2) :
    evalPoly2 v w (pSum ps) = (ps.map (evalPoly2 v w)).sum := by
  unfold pSum
  have hgo : ∀ (acc : Poly2) (l : List Poly2),
      evalPoly2 v w (l.foldl pAdd acc) = evalPoly2 v w acc + (l.map (evalPoly2 v w)).sum := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons hd tl ih => simp only [List.foldl_cons, ih, evalPoly2_pAdd, List.map_cons, List.sum_cons]; ring
  simpa [evalPoly2] using hgo [] ps

theorem intToS_toInt (z : Int) : (intToS z).toInt = z := by
  cases z with
  | ofNat n => rfl
  | negSucc n => rfl

def evalEntryReal (r : Nat → ℝ) (v w : ℝ) (e : List (Nat × List (Nat × List (Nat × S)))) : ℝ :=
  (e.map fun p =>
    v ^ p.1 * (p.2.map fun q =>
      w ^ q.1 * (q.2.map fun c => r c.1 * (c.2.toInt : ℝ)).sum).sum).sum

theorem evalEntriesReal_eq_map (r : Nat → ℝ) (v w : ℝ) (es : Entries) :
    evalEntriesReal r v w es = es.map (evalEntryReal r v w) := rfl

private theorem evalEntryReal_insertEntryJ (r : Nat → ℝ) (w : ℝ) (j h : Nat) (c : S)
    (js : List (Nat × List (Nat × S))) :
    ((insertEntryJ j h c js).map fun q =>
      w ^ q.1 * (q.2.map fun x => r x.1 * (x.2.toInt : ℝ)).sum).sum =
    (js.map fun q =>
      w ^ q.1 * (q.2.map fun x => r x.1 * (x.2.toInt : ℝ)).sum).sum +
      w ^ j * (r h * (c.toInt : ℝ)) := by
  induction js with
  | nil => simp [insertEntryJ]
  | cons hd tl ih =>
    rcases hd with ⟨j', hs⟩
    unfold insertEntryJ
    by_cases hlt1 : j < j'
    · simp only [hlt1, ↓reduceIte, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]; ring
    · rw [if_neg hlt1]
      by_cases hlt2 : j' < j
      · simp only [hlt2, ↓reduceIte, List.map_cons, List.sum_cons, ih]; ring
      · rw [if_neg hlt2]
        have heq : j = j' := by omega
        subst heq
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
          List.map_nil, List.sum_nil, add_zero]
        ring

theorem evalEntryReal_insertEntryTerm (r : Nat → ℝ) (v w : ℝ) (i j h : Nat) (c : S)
    (e : List (Nat × List (Nat × List (Nat × S)))) :
    evalEntryReal r v w (insertEntryTerm i j h c e) =
      evalEntryReal r v w e + v ^ i * w ^ j * (r h * (c.toInt : ℝ)) := by
  induction e with
  | nil => simp [insertEntryTerm, evalEntryReal]; ring
  | cons hd tl ih =>
    rcases hd with ⟨i', js⟩
    unfold insertEntryTerm
    by_cases hlt1 : i < i'
    · simp only [hlt1, ↓reduceIte, evalEntryReal, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil, add_zero]; ring
    · rw [if_neg hlt1]
      by_cases hlt2 : i' < i
      · simp only [hlt2, ↓reduceIte, evalEntryReal, List.map_cons, List.sum_cons] at ih ⊢
        linarith
      · rw [if_neg hlt2]
        have heq : i = i' := by omega
        subst heq
        simp only [evalEntryReal, List.map_cons, List.sum_cons, evalEntryReal_insertEntryJ]
        ring

private theorem evalEntryReal_polysToEntryGo (r : Nat → ℝ) (v w : ℝ) :
    ∀ (h : Nat) (acc : List (Nat × List (Nat × List (Nat × S)))) (ps : List Poly2),
      evalEntryReal r v w (polysToEntryGo h acc ps) =
        evalEntryReal r v w acc +
          ((List.range ps.length).map fun k => r (h + k) * evalPoly2 v w (ps.getD k [])).sum
  | _, acc, [] => by simp [polysToEntryGo]
  | h, acc, p :: rest => by
    unfold polysToEntryGo
    have hfold : ∀ (a : List (Nat × List (Nat × List (Nat × S)))) (q : Poly2),
        evalEntryReal r v w (q.foldl (fun a' ((i, j), c) =>
          if c == 0 then a' else insertEntryTerm i j h (intToS c) a') a) =
        evalEntryReal r v w a + r h * evalPoly2 v w q := by
      intro a q
      induction q generalizing a with
      | nil => simp [evalPoly2]
      | cons hd tl ih =>
        rcases hd with ⟨⟨i, j⟩, c⟩
        simp only [List.foldl_cons, ih]
        by_cases hc : c = 0
        · subst hc; simp [evalPoly2]
        · have hbeq : (c == 0) = false := beq_false_of_ne hc
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalEntryReal_insertEntryTerm,
            intToS_toInt, evalPoly2, List.map_cons, List.sum_cons]
          ring
    rw [evalEntryReal_polysToEntryGo r v w (h + 1) _ rest, hfold]
    have hrange : ((List.range (rest.length + 1)).map fun k =>
        r (h + k) * evalPoly2 v w ((p :: rest).getD k [])).sum =
        r h * evalPoly2 v w p +
          ((List.range rest.length).map fun k => r (h + 1 + k) * evalPoly2 v w (rest.getD k [])).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp only [Nat.add_zero, List.getD, List.getElem?_cons_zero, Option.getD_some]
      · congr 1
        refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_def, List.getD, List.getElem?_cons_succ]
        rw [show h + (k + 1) = h + 1 + k by omega]
    simp only [List.length_cons]
    rw [hrange]; ring

theorem evalEntryReal_polysToEntry (r : Nat → ℝ) (v w : ℝ) (ps : List Poly2) :
    evalEntryReal r v w (polysToEntry ps) =
      ((List.range ps.length).map fun k => r k * evalPoly2 v w (ps.getD k [])).sum := by
  simpa [polysToEntry, evalEntryReal] using evalEntryReal_polysToEntryGo r v w 0 [] ps

/-! ### 3. Index conversion `Fin 9 ↔ T × T`, `swapConj`, `conjMat`, `diagConj`, and `RealQuadForm` -/

def ttOfNat (n : Nat) : T × T := (⟨n / 3 % 3, by omega⟩, ⟨n % 3, by omega⟩)

def natOfTT (p : T × T) : Nat := 3 * p.1.val + p.2.val

theorem natOfTT_lt (p : T × T) : natOfTT p < 9 := by
  rcases p with ⟨a, b⟩; dsimp [natOfTT]; omega

theorem ttOfNat_natOfTT (p : T × T) : ttOfNat (natOfTT p) = p := by
  rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

theorem natOfTT_ttOfNat {n : Nat} (hn : n < 9) : natOfTT (ttOfNat n) = n := by
  interval_cases n <;> rfl

theorem ttOfNat_flipIdx {n : Nat} (hn : n < 9) :
    ttOfNat (flipIdx n) = ((ttOfNat n).2, (ttOfNat n).1) := by
  interval_cases n <;> rfl

/-- Swap Alice & Bob and conjugate (i.e. transpose of swap: `swapConj C (a,b) (c,d) = conj (C (b,a) (d,c))`). -/
def swapConj (C : Big) : Big := Matrix.of fun p q => conj (C (p.2, p.1) (q.2, q.1))

def conjMat (C : Big) : Big := Matrix.of fun p q => conj (C p q)

def diagConj (θ : T → ℝ) (C : Big) : Big :=
  Matrix.of fun p q =>
    Complex.exp (Complex.I * ((θ p.1 - θ p.2 - θ q.1 + θ q.2 : ℝ) : ℂ)) * C p q

theorem swapConj_conditionalAt {s : T → ℝ} {C : Big} (hC : ConditionalAt s C) :
    ConditionalAt s (swapConj C) := by
  refine ⟨?_, ?_, ?_⟩
  · ext p q
    simp only [swapConj, conjTranspose_apply, of_apply, Complex.star_def, starRingEnd_self_apply]
    have := congrArg conj (hC.1.apply (p.2, p.1) (q.2, q.1))
    simpa [conjTranspose_apply, Complex.star_def] using this
  · ext ⟨a, b⟩
    have h0 := congrArg conj (congrFun hC.2.1 (b, a))
    simp only [mulVec, dotProduct, swapConj, of_apply, schmidtVec, map_sum, map_mul, map_zero,
      Pi.zero_apply, Fintype.sum_prod_type] at h0 ⊢
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_).trans h0
    by_cases hcd : c = d
    · subst hcd; simp only [↓reduceIte, Complex.conj_ofReal]
    · have hdc : d ≠ c := Ne.symm hcd
      simp [hcd, hdc]
  · intro x y horth
    let x' : Wick.C := fun i => conj (y i)
    let y' : Wick.C := fun i => conj (x i)
    have horth' : star (ket x' y') ⬝ᵥ schmidtVec s = 0 := by
      have h0 := congrArg conj horth
      simp only [dotProduct, ket, schmidtVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        map_zero, starRingEnd_self_apply, Fintype.sum_prod_type, x', y'] at h0 ⊢
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_).trans h0
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, Complex.conj_ofReal]; ring
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]
    have hpos := hC.2.2 x' y' horth'
    have heq : (star (ket x y) ⬝ᵥ (swapConj C *ᵥ ket x y)).re =
        (star (ket x' y') ⬝ᵥ (C *ᵥ ket x' y')).re := by
      rw [← Complex.conj_re (star (ket x' y') ⬝ᵥ (C *ᵥ ket x' y'))]
      congr 1
      simp only [dotProduct, mulVec, ket, swapConj, of_apply, Pi.star_apply, Complex.star_def,
        map_sum, map_mul, starRingEnd_self_apply, Fintype.sum_prod_type, x', y']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rwa [heq]

theorem swapConj_trace_re (C : Big) : (swapConj C).trace.re = C.trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, swapConj, of_apply, Fintype.sum_prod_type,
    Complex.re_sum, Complex.conj_re]
  exact Finset.sum_comm

theorem swapConj_frobSq (C : Big) : frobSq (swapConj C) = frobSq C := by
  simp only [frobSq_eq_sum, swapConj, of_apply, Complex.normSq_conj, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem conjMat_herm {C : Big} (hC : C.IsHermitian) : (conjMat C).IsHermitian := by
  ext p q
  simp only [conjMat, conjTranspose_apply, of_apply, Complex.star_def, starRingEnd_self_apply]
  have := congrArg conj (hC.apply p q)
  simpa [conjTranspose_apply, Complex.star_def] using this

theorem diagConj_herm (θ : T → ℝ) {C : Big} (hC : C.IsHermitian) :
    (diagConj θ C).IsHermitian := by
  ext p q
  simp only [diagConj, conjTranspose_apply, of_apply, Complex.star_def, map_mul,
    ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
  have h1 := hC.apply p q
  simp only [conjTranspose_apply, Complex.star_def] at h1
  rw [h1]
  congr 2; push_cast; ring

theorem swapConj_conjMat (C : Big) : swapConj (conjMat C) = conjMat (swapConj C) := by
  ext p q; simp [swapConj, conjMat]

theorem swapConj_diagConj (θ : T → ℝ) (C : Big) :
    swapConj (diagConj θ C) = diagConj θ (swapConj C) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [swapConj, diagConj, of_apply, map_mul, ← Complex.exp_conj,
    Complex.conj_I, Complex.conj_ofReal]
  congr 2; push_cast; ring

/-! ### 4. Abstract `RealQuadForm` and the 70 quadratic forms matching `BernsteinPoly.formsPoly` -/

/-- A symmetric `ℝ`-bilinear form on `Big` defining a real quadratic form `Q X = B X X`. -/
structure RealQuadForm where
  B : Big → Big → ℝ
  symm : ∀ X Y, B X Y = B Y X
  add_left : ∀ X₁ X₂ Y, B (X₁ + X₂) Y = B X₁ Y + B X₂ Y
  smul_left : ∀ (c : ℝ) X Y, B ((c : ℂ) • X) Y = c * B X Y

namespace RealQuadForm

def eval (q : RealQuadForm) (X : Big) : ℝ := q.B X X

theorem add_right (q : RealQuadForm) (X Y₁ Y₂ : Big) :
    q.B X (Y₁ + Y₂) = q.B X Y₁ + q.B X Y₂ := by
  rw [q.symm, q.add_left, q.symm Y₁, q.symm Y₂]

theorem smul_right (q : RealQuadForm) (c : ℝ) (X Y : Big) :
    q.B X ((c : ℂ) • Y) = c * q.B X Y := by
  rw [q.symm, q.smul_left, q.symm]

theorem zero_left (q : RealQuadForm) (Y : Big) : q.B 0 Y = 0 := by
  have := q.smul_left 0 0 Y; simpa using this

theorem zero_right (q : RealQuadForm) (X : Big) : q.B X 0 = 0 := by
  rw [q.symm, q.zero_left]

theorem neg_left (q : RealQuadForm) (X Y : Big) : q.B (-X) Y = -q.B X Y := by
  have h := q.smul_left (-1) X Y
  simpa using h

theorem neg_right (q : RealQuadForm) (X Y : Big) : q.B X (-Y) = -q.B X Y := by
  rw [q.symm, q.neg_left, q.symm]

theorem polar (q : RealQuadForm) (X Y : Big) :
    q.eval (X + Y) - q.eval X - q.eval Y = 2 * q.B X Y := by
  simp only [eval, q.add_left, q.add_right, q.symm Y X]; ring

theorem sum_left {ι : Type} (s : Finset ι) (q : RealQuadForm) (f : ι → Big) (Y : Big) :
    q.B (∑ i ∈ s, f i) Y = ∑ i ∈ s, q.B (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q.zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, q.add_left, ih, Finset.sum_insert ha]

theorem sum_right {ι : Type} (s : Finset ι) (q : RealQuadForm) (X : Big) (f : ι → Big) :
    q.B X (∑ i ∈ s, f i) = ∑ i ∈ s, q.B X (f i) := by
  rw [q.symm, q.sum_left]; exact Finset.sum_congr rfl fun i _ => q.symm _ _

theorem eval_linear_comb {n : Nat} (q : RealQuadForm) (E : Fin n → Big) (x : Fin n → ℝ) :
    2 * q.eval (∑ i : Fin n, (x i : ℂ) • E i) =
      ∑ i : Fin n, ∑ j : Fin n,
        (if i = j then 2 * q.eval (E i) else q.eval (E i + E j) - q.eval (E i) - q.eval (E j)) *
          x i * x j := by
  simp only [eval, q.sum_left, q.sum_right, q.smul_left, q.smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp [eval]; ring
  · rw [if_neg hij]
    have hp := q.polar (E i) (E j)
    unfold RealQuadForm.eval at hp
    linear_combination -(x i * x j) * hp

theorem B_eq_of_eval_eq (q : RealQuadForm) (T : Big → Big)
    (hadd : ∀ X Y, T (X + Y) = T X + T Y)
    (heval : ∀ X, q.eval (T X) = q.eval X) (X Y : Big) :
    q.B (T X) (T Y) = q.B X Y := by
  have h := q.polar (T X) (T Y)
  rw [← hadd, heval, heval, heval, q.polar] at h
  linarith

def add (q₁ q₂ : RealQuadForm) : RealQuadForm where
  B X Y := q₁.B X Y + q₂.B X Y
  symm X Y := by rw [q₁.symm, q₂.symm]
  add_left X₁ X₂ Y := by rw [q₁.add_left, q₂.add_left]; ring
  smul_left c X Y := by rw [q₁.smul_left, q₂.smul_left]; ring

def sub (q₁ q₂ : RealQuadForm) : RealQuadForm where
  B X Y := q₁.B X Y - q₂.B X Y
  symm X Y := by rw [q₁.symm, q₂.symm]
  add_left X₁ X₂ Y := by rw [q₁.add_left, q₂.add_left]; ring
  smul_left c X Y := by rw [q₁.smul_left, q₂.smul_left]; ring

def scale (k : ℝ) (q : RealQuadForm) : RealQuadForm where
  B X Y := k * q.B X Y
  symm X Y := by rw [q.symm]
  add_left X₁ X₂ Y := by rw [q.add_left]; ring
  smul_left c X Y := by rw [q.smul_left]; ring

def ofLinProd (L₁ L₂ : Big → ℝ)
    (h1a : ∀ X Y, L₁ (X + Y) = L₁ X + L₁ Y) (h1s : ∀ (c : ℝ) X, L₁ ((c : ℂ) • X) = c * L₁ X)
    (h2a : ∀ X Y, L₂ (X + Y) = L₂ X + L₂ Y) (h2s : ∀ (c : ℝ) X, L₂ ((c : ℂ) • X) = c * L₂ X) :
    RealQuadForm where
  B X Y := (L₁ X * L₂ Y + L₁ Y * L₂ X) / 2
  symm X Y := by ring
  add_left X₁ X₂ Y := by rw [h1a, h2a]; ring
  smul_left c X Y := by rw [h1s, h2s]; ring

def ofComplexLinNormSq (L : Big → ℂ)
    (ha : ∀ X Y, L (X + Y) = L X + L Y) (hs : ∀ (c : ℝ) X, L ((c : ℂ) • X) = (c : ℂ) * L X) :
    RealQuadForm where
  B X Y := (L X * conj (L Y)).re
  symm X Y := by
    rw [← Complex.conj_re (L Y * conj (L X))]
    congr 1; simp [mul_comm]
  add_left X₁ X₂ Y := by rw [ha, add_mul, Complex.add_re]
  smul_left c X Y := by
    rw [hs, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring

def compSwapConj (q : RealQuadForm) : RealQuadForm where
  B X Y := q.B (swapConj X) (swapConj Y)
  symm X Y := q.symm _ _
  add_left X₁ X₂ Y := by
    have h : swapConj (X₁ + X₂) = swapConj X₁ + swapConj X₂ := by
      ext p q; simp [swapConj]
    rw [h, q.add_left]
  smul_left c X Y := by
    have h : swapConj ((c : ℂ) • X) = (c : ℂ) • swapConj X := by
      ext p q; simp [swapConj, Complex.conj_ofReal]
    rw [h, q.smul_left]

def finSum {n : Nat} (f : Fin n → RealQuadForm) : RealQuadForm where
  B X Y := ∑ i : Fin n, (f i).B X Y
  symm X Y := Finset.sum_congr rfl fun i _ => (f i).symm X Y
  add_left X₁ X₂ Y := by
    simp_rw [fun i => (f i).add_left X₁ X₂ Y, Finset.sum_add_distrib]
  smul_left c X Y := by
    simp_rw [fun i => (f i).smul_left c X Y, ← Finset.mul_sum]

end RealQuadForm

/-! ### Explicit `RealQuadForm` construction for all 70 forms in `BernsteinPoly.formsPoly` -/

private def traceReQF : RealQuadForm :=
  RealQuadForm.ofLinProd
    (fun X => X.trace.re) (fun X => X.trace.re)
    (fun X Y => by simp [Matrix.trace_add])
    (fun c X => by simp [Matrix.trace_smul])
    (fun X Y => by simp [Matrix.trace_add])
    (fun c X => by simp [Matrix.trace_smul])

private def frobSqQF : RealQuadForm where
  B X Y := ∑ p : T × T, ∑ q : T × T, (X p q * conj (Y p q)).re
  symm X Y := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [← Complex.conj_re (Y p q * conj (X p q))]; congr 1; simp [mul_comm]
  add_left X₁ X₂ Y := by
    simp only [Matrix.add_apply, add_mul, Complex.add_re, Finset.sum_add_distrib]
  smul_left c X Y := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Finset.mul_sum]

private theorem frobSqQF_eval (C : Big) : frobSqQF.eval C = frobSq C := by
  simp only [RealQuadForm.eval, frobSqQF, frobSq_eq_sum, Complex.mul_conj, Complex.ofReal_re]

private def cofactorTerm (s : T → ℝ) (r : T → ℝ) (X Y : Big)
    (p q : Equiv.Perm T) (a b c d : T) : ℂ :=
  if same (a, b, q 0) (c, d, p 0) then
    ((Equiv.Perm.sign p : ℤ) : ℂ) * ((Equiv.Perm.sign q : ℤ) : ℂ) *
      ((s (p 0) * s (q 0) * r a * r b * r (q 0) : ℝ) : ℂ) *
      ((X (a, q 1) (c, p 1) * Y (b, q 2) (d, p 2) +
        Y (a, q 1) (c, p 1) * X (b, q 2) (d, p 2)) / 2)
  else 0

private theorem sumPerm6_congr {f g : Equiv.Perm T → Equiv.Perm T → T → T → T → T → ℂ}
    (h : ∀ p q a b c d, f p q a b c d = g p q a b c d) :
    (∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T, ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T, f p q a b c d) =
    (∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T, ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T, g p q a b c d) :=
  Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
  Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => h p q a b c d

private theorem sumPerm6_add (f g : Equiv.Perm T → Equiv.Perm T → T → T → T → T → ℂ) :
    (∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T, ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T, (f p q a b c d + g p q a b c d)) =
    (∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T, ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T, f p q a b c d) +
    (∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T, ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T, g p q a b c d) := by
  simp only [Finset.sum_add_distrib]

private theorem sumPerm6_mul (k : ℂ) (f : Equiv.Perm T → Equiv.Perm T → T → T → T → T → ℂ) :
    (∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T, ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T, k * f p q a b c d) =
    k * (∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T, ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T, f p q a b c d) := by
  simp only [← Finset.mul_sum]

private def cofactorQF (s : T → ℝ) (r : T → ℝ) : RealQuadForm where
  B X Y :=
    (∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T, ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T,
      cofactorTerm s r X Y p q a b c d).re
  symm X Y := by
    have ht (p q : Equiv.Perm T) (a b c d : T) :
        cofactorTerm s r X Y p q a b c d = cofactorTerm s r Y X p q a b c d := by
      unfold cofactorTerm; split_ifs <;> ring
    exact congrArg Complex.re (sumPerm6_congr ht)
  add_left X₁ X₂ Y := by
    have ht (p q : Equiv.Perm T) (a b c d : T) :
        cofactorTerm s r (X₁ + X₂) Y p q a b c d =
        cofactorTerm s r X₁ Y p q a b c d + cofactorTerm s r X₂ Y p q a b c d := by
      unfold cofactorTerm; split_ifs
      · simp only [Matrix.add_apply]; ring
      · ring
    rw [sumPerm6_congr ht, sumPerm6_add, Complex.add_re]
  smul_left k X Y := by
    have ht (p q : Equiv.Perm T) (a b c d : T) :
        cofactorTerm s r ((k : ℂ) • X) Y p q a b c d =
        (k : ℂ) * cofactorTerm s r X Y p q a b c d := by
      unfold cofactorTerm; split_ifs
      · simp only [Matrix.smul_apply, smul_eq_mul]; ring
      · ring
    rw [sumPerm6_congr ht, sumPerm6_mul, Complex.re_ofReal_mul]

private theorem sumPerm6_conj (f : Equiv.Perm T → Equiv.Perm T → T → T → T → T → ℂ) :
    conj (∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T, ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T, f p q a b c d) =
    ∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T, ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T, conj (f p q a b c d) := by
  simp only [map_sum]

private theorem cofactorQF_eval (s : T → ℝ) (C : Big) {r : T → ℝ} (hr : ∀ i : T, 0 ≤ r i) :
    (cofactorQF s r).eval C = cofactorForm s C r := by
  rw [lem_forms_cofactor_expansion s C hr]
  unfold RealQuadForm.eval cofactorQF
  dsimp only
  exact congrArg Complex.re (sumPerm6_congr fun p q a b c d => by unfold cofactorTerm; split_ifs <;> ring)

private theorem pairH_add (s : T → ℝ) (k : T) (X Y : Big) :
    pairH s (X + Y) k = pairH s X k + pairH s Y k := by
  simp [pairH, Matrix.mul_add, Matrix.add_mul]

private theorem pairH_smul (s : T → ℝ) (k : T) (c : ℝ) (X : Big) :
    pairH s ((c : ℂ) • X) k = (c : ℂ) • pairH s X k := by
  simp [pairH, Matrix.mul_smul, Matrix.smul_mul]

private def pairHQF (s : T → ℝ) (k : T) : RealQuadForm :=
  let trH : RealQuadForm :=
    RealQuadForm.ofLinProd
      (fun X => (pairH s X k).trace.re) (fun X => (pairH s X k).trace.re)
      (fun X Y => by rw [pairH_add, Matrix.trace_add, Complex.add_re])
      (fun c X => by rw [pairH_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul])
      (fun X Y => by rw [pairH_add, Matrix.trace_add, Complex.add_re])
      (fun c X => by rw [pairH_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul])
  let frobH : RealQuadForm := {
    B := fun X Y => ∑ p : T, ∑ q : T, (pairH s X k p q * conj (pairH s Y k p q)).re
    symm := fun X Y => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [← Complex.conj_re (pairH s Y k p q * conj (pairH s X k p q))]; congr 1; simp [mul_comm]
    add_left := fun X₁ X₂ Y => by
      simp only [pairH_add, Matrix.add_apply, add_mul, Complex.add_re, Finset.sum_add_distrib]
    smul_left := fun c X Y => by
      simp only [pairH_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Finset.mul_sum]
  }
  let diagDiff : RealQuadForm :=
    RealQuadForm.ofLinProd
      (fun X => (pairH s X k 0 0).re - (pairH s X k 1 1).re)
      (fun X => (pairH s X k 0 0).re - (pairH s X k 1 1).re)
      (fun X Y => by rw [pairH_add]; simp; ring)
      (fun c X => by rw [pairH_smul]; simp only [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]; ring)
      (fun X Y => by rw [pairH_add]; simp; ring)
      (fun c X => by rw [pairH_smul]; simp only [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]; ring)
  let offDiff : RealQuadForm :=
    RealQuadForm.ofComplexLinNormSq
      (fun X => pairH s X k 0 2 - conj (pairH s X k 1 2))
      (fun X Y => by rw [pairH_add]; simp; ring)
      (fun c X => by rw [pairH_smul]; simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]; ring)
  let lamH : RealQuadForm := RealQuadForm.add (RealQuadForm.scale (1 / 2) diagDiff) offDiff
  RealQuadForm.sub
    (RealQuadForm.sub (RealQuadForm.scale 18700 trH) (RealQuadForm.scale 5400 frobH))
    (RealQuadForm.scale 12150 lamH)

private theorem pairHQF_eval (s : T → ℝ) (C : Big) (k : T) :
    (pairHQF s k).eval C = 5400 * pairHForm s C k := by
  simp only [pairHQF, RealQuadForm.eval, RealQuadForm.sub, RealQuadForm.add, RealQuadForm.scale,
    RealQuadForm.ofLinProd, RealQuadForm.ofComplexLinNormSq, pairHForm, pairLam, frobSq_eq_sum,
    Complex.mul_conj, Complex.ofReal_re]
  ring

private def pairMinorQF (k : T) : RealQuadForm :=
  let i := pairI k; let j := pairJ k
  let diagProd := RealQuadForm.ofLinProd
    (fun X => (X (i, k) (i, k)).re) (fun X => (X (j, k) (j, k)).re)
    (fun X Y => by simp) (fun c X => by simp)
    (fun X Y => by simp) (fun c X => by simp)
  let offSq := RealQuadForm.ofComplexLinNormSq
    (fun X => X (i, k) (j, k))
    (fun X Y => by simp) (fun c X => by simp)
  RealQuadForm.scale 5400 (RealQuadForm.sub diagProd offSq)

private theorem pairMinorQF_eval (C : Big) (k : T) :
    (pairMinorQF k).eval C = 5400 * pairMinor C k := by
  simp only [pairMinorQF, RealQuadForm.eval, RealQuadForm.scale, RealQuadForm.sub,
    RealQuadForm.ofLinProd, RealQuadForm.ofComplexLinNormSq, pairMinor, Complex.mul_conj,
    Complex.ofReal_re]
  ring

private theorem linPair_add (s : T → ℝ) (q : Fin 9) (X Y : Big) :
    (linPair s (X + Y) q).1 = (linPair s X q).1 + (linPair s Y q).1 ∧
    (linPair s (X + Y) q).2 = (linPair s X q).2 + (linPair s Y q).2 := by
  have hG (k : T) : pairG0 s (X + Y) k = pairG0 s X k + pairG0 s Y k := by
    simp [pairG0, Matrix.add_mulVec, dotProduct_add]
  have hU (k : T) : pairU0 (X + Y) k = pairU0 X k + pairU0 Y k := by simp [pairU0]
  have hV (k : T) : pairV0 (X + Y) k = pairV0 X k + pairV0 Y k := by simp [pairV0]
  have hL (k : T) : pairL s (X + Y) k = pairL s X k + pairL s Y k := by
    simp only [pairL, hG, hU, hV]; ring
  fin_cases q <;> (dsimp only [linPair]; constructor <;> simp only [hU, hV, hG, hL] <;> ring)

private theorem linPair_smul (s : T → ℝ) (q : Fin 9) (c : ℝ) (X : Big) :
    (linPair s ((c : ℂ) • X) q).1 = c * (linPair s X q).1 ∧
    (linPair s ((c : ℂ) • X) q).2 = c * (linPair s X q).2 := by
  have hG (k : T) : pairG0 s ((c : ℂ) • X) k = c * pairG0 s X k := by
    simp [pairG0, Matrix.smul_mulVec, dotProduct_smul]
  have hU (k : T) : pairU0 ((c : ℂ) • X) k = c * pairU0 X k := by simp [pairU0]
  have hV (k : T) : pairV0 ((c : ℂ) • X) k = c * pairV0 X k := by simp [pairV0]
  have hL (k : T) : pairL s ((c : ℂ) • X) k = c * pairL s X k := by
    simp only [pairL, hG, hU, hV]; ring
  fin_cases q <;> (dsimp only [linPair]; constructor <;> simp only [hU, hV, hG, hL] <;> ring)

/-- Exact index list of the 51 linear-product forms (`19..69`) in `BernsteinPoly.formsPoly`:
`(i, j, isAB)` where `isAB = false` means `a_i a_j` and `isAB = true` means `a_i b_j`. -/
def linProdSpecs : List (Fin 9 × Fin 9 × Bool) :=
  (listRange 9).flatMap fun i =>
    (listRange (9 - i)).flatMap fun d =>
      let j := i + d
      let fi : Fin 9 := ⟨i % 9, by omega⟩
      let fj : Fin 9 := ⟨j % 9, by omega⟩
      if i % 3 == 0 && j % 3 == 0 then
        [(fi, fj, false), (fi, fj, true)]
      else [(fi, fj, false)]

theorem linProdSpecs_length : linProdSpecs.length = 51 := by decide

/-- All 70 real quadratic forms in exact `BernsteinPoly.formsPoly` index order (`0..69`). -/
def form70QF (kNum : Int) (s : T → ℝ) (m : Fin 70) : RealQuadForm :=
  if h0 : m.val = 0 then
    RealQuadForm.sub
      (RealQuadForm.scale (54 * (kNum : ℝ)) traceReQF)
      (RealQuadForm.scale 5400 frobSqQF)
  else if h1 : m.val < 13 then
    RealQuadForm.scale 5400 (cofactorQF s (fun i => (Six.radii12 ⟨m.val - 1, by omega⟩ i : ℝ)))
  else if h2 : m.val < 19 then
    let q := m.val - 13
    let k : T := ⟨q / 2, by omega⟩
    if q % 2 = 0 then pairHQF s k else pairMinorQF k
  else
    let spec := linProdSpecs.getD (m.val - 19) (0, 0, false)
    let L1 := fun X => (linPair s X spec.1).1
    let L2 := fun X => if spec.2.2 then (linPair s X spec.2.1).2 else (linPair s X spec.2.1).1
    RealQuadForm.scale 5400
      (RealQuadForm.ofLinProd L1 L2
        (fun X Y => (linPair_add s spec.1 X Y).1)
        (fun c X => (linPair_smul s spec.1 c X).1)
        (fun X Y => by dsimp only [L2]; split_ifs <;> [exact (linPair_add s spec.2.1 X Y).2; exact (linPair_add s spec.2.1 X Y).1])
        (fun c X => by dsimp only [L2]; split_ifs <;> [exact (linPair_smul s spec.2.1 c X).2; exact (linPair_smul s spec.2.1 c X).1]))

theorem form70QF_zero_eval (kNum : Int) (s : T → ℝ) (C : Big) :
    (form70QF kNum s 0).eval C = 54 * (kNum : ℝ) * (C.trace.re) ^ 2 - 5400 * frobSq C := by
  have hf : frobSqQF.B C C = frobSq C := frobSqQF_eval C
  simp only [form70QF, Fin.val_zero, ↓reduceDIte, RealQuadForm.eval, RealQuadForm.sub,
    RealQuadForm.scale, traceReQF, RealQuadForm.ofLinProd, hf]
  ring

theorem form70QF_nonneg_of_pos (kNum : Int) {s : T → ℝ} {C : Big}
    (hc : ConditionalAt s C) (hs : ∀ i : T, 0 ≤ s i) (hs1 : ∀ i : T, s i ≤ 1)
    {m : Fin 70} (hm : 1 ≤ m.val) :
    0 ≤ (form70QF kNum s m).eval C := by
  have hprod_le : ∀ k : T, s (pairI k) * s (pairJ k) ≤ 1 := fun k => by
    have := mul_le_mul (hs1 (pairI k)) (hs1 (pairJ k)) (hs (pairJ k)) zero_le_one
    linarith
  have hlin_nn (q : Fin 9) : 0 ≤ (linPair s C q).1 ∧ 0 ≤ (linPair s C q).2 := by
    fin_cases q
    · exact ⟨pairU0_nonneg hc 0, pairV0_nonneg hc 0⟩
    · exact ⟨pairGUV_nonneg hc hs 0 (hprod_le 0), pairGUV_nonneg hc hs 0 (hprod_le 0)⟩
    · exact ⟨pairL_nonneg hc hs 0, pairL_nonneg hc hs 0⟩
    · exact ⟨pairU0_nonneg hc 1, pairV0_nonneg hc 1⟩
    · exact ⟨pairGUV_nonneg hc hs 1 (hprod_le 1), pairGUV_nonneg hc hs 1 (hprod_le 1)⟩
    · exact ⟨pairL_nonneg hc hs 1, pairL_nonneg hc hs 1⟩
    · exact ⟨pairU0_nonneg hc 2, pairV0_nonneg hc 2⟩
    · exact ⟨pairGUV_nonneg hc hs 2 (hprod_le 2), pairGUV_nonneg hc hs 2 (hprod_le 2)⟩
    · exact ⟨pairL_nonneg hc hs 2, pairL_nonneg hc hs 2⟩
  unfold form70QF
  rw [dif_neg (by omega : m.val ≠ 0)]
  by_cases h1 : m.val < 13
  · rw [dif_pos h1]
    change 0 ≤ 5400 * (cofactorQF s _).eval C
    rw [cofactorQF_eval s C (fun i => Nat.cast_nonneg _)]
    exact mul_nonneg (by norm_num) (lem_forms_cofactor hc)
  · rw [dif_neg h1]
    by_cases h2 : m.val < 19
    · rw [dif_pos h2]; dsimp only
      split_ifs
      · rw [pairHQF_eval]; exact mul_nonneg (by norm_num) (lem_forms_H_bound hc hs _)
      · rw [pairMinorQF_eval]; exact mul_nonneg (by norm_num) (pairMinor_nonneg hc _)
    · rw [dif_neg h2]; dsimp only
      let sp := linProdSpecs.getD (m.val - 19) (0, 0, false)
      simp only [RealQuadForm.eval, RealQuadForm.scale, RealQuadForm.ofLinProd]
      change 0 ≤ 5400 * (((linPair s C sp.1).1 * (if sp.2.2 then (linPair s C sp.2.1).2 else (linPair s C sp.2.1).1) +
        (linPair s C sp.1).1 * (if sp.2.2 then (linPair s C sp.2.1).2 else (linPair s C sp.2.1).1)) / 2)
      split_ifs
      · have h1' := (hlin_nn sp.1).1; have h2' := (hlin_nn sp.2.1).2; nlinarith
      · have h1' := (hlin_nn sp.1).1; have h2' := (hlin_nn sp.2.1).1; nlinarith

/-- The combined real quadratic form `Φ_r(C) = ∑_{m < 70} r(m) * (f_m(C) + f_m(swapConj C))`. -/
def phiQF (kNum : Int) (s : T → ℝ) (r : Nat → ℝ) : RealQuadForm :=
  RealQuadForm.finSum fun m : Fin 70 =>
    RealQuadForm.scale (r m.val)
      (RealQuadForm.add (form70QF kNum s m) (RealQuadForm.compSwapConj (form70QF kNum s m)))

/-! ### 5. Exact evaluation: `BernsteinPoly.formsPoly` matches `form70QF.eval`! -/

/-- Convert a polynomial matrix `A : Mat9P` and sign `sign ∈ {+1, -1}` into a `9 × 9` complex
matrix: `A(v, w)` when `sign = 1`, and `I * A(v, w)` when `sign = -1`. -/
def matOfPoly (v w : ℝ) (sign : Int) (A : Mat9P) : Big :=
  Matrix.of fun p q =>
    let val : ℂ := (evalPoly2 v w (matGet A (natOfTT p) (natOfTT q)) : ℂ)
    if sign = 1 then val else Complex.I * val

/-- A polynomial matrix `A : Mat9P` is `sign`-symmetric if `A[j, i] = sign * A[i, j]` on `v, w`. -/
def MatPolySymm (v w : ℝ) (sign : Int) (A : Mat9P) : Prop :=
  ∀ i j : Nat, i < 9 → j < 9 →
    evalPoly2 v w (matGet A j i) = (sign : ℝ) * evalPoly2 v w (matGet A i j)

theorem matOfPoly_herm {v w : ℝ} {sign : Int} (hsign : sign = 1 ∨ sign = -1)
    {A : Mat9P} (hsym : MatPolySymm v w sign A) :
    (matOfPoly v w sign A).IsHermitian := by
  ext p q
  rcases hsign with rfl | rfl
  · simp only [matOfPoly, conjTranspose_apply, of_apply, ↓reduceIte, Complex.star_def,
      Complex.conj_ofReal]
    have h := hsym (natOfTT p) (natOfTT q) (natOfTT_lt p) (natOfTT_lt q)
    simp only [Int.cast_one, one_mul] at h
    exact_mod_cast h
  · simp only [matOfPoly, conjTranspose_apply, of_apply, show (-1 : Int) ≠ 1 by decide,
      ↓reduceIte, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have h := hsym (natOfTT p) (natOfTT q) (natOfTT_lt p) (natOfTT_lt q)
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at h
    rw [h]; push_cast; ring

private theorem listRange_getElem? (n k : Nat) (hk : k < n) :
    (listRange n)[k]? = some k := by
  unfold listRange
  have hgo : ∀ (m : Nat) (acc : List Nat) (k : Nat),
      (listRange.go m acc)[k]? = if k < m then some k else acc[k - m]? := by
    intro m; induction m with
    | zero => intro acc k; simp [listRange.go]
    | succ m ih =>
      intro acc k
      rw [listRange.go, ih (m :: acc) k]
      by_cases h1 : k < m
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1]
        by_cases h2 : k = m
        · subst h2; simp
        · rw [if_neg (by omega)]
          have hk' : k - m = (k - (m + 1)) + 1 := by omega
          rw [hk']; rfl
  rw [hgo n [] k, if_pos hk]

private theorem listRange_eq_range (n : Nat) : listRange n = List.range n := by
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < n
  · rw [listRange_getElem? n k hk, List.getElem?_range hk]
  · have hlen : (listRange n).length = n := by
      unfold listRange
      have hgo : ∀ m acc, (listRange.go m acc).length = m + acc.length := by
        intro m; induction m with
        | zero => intro acc; simp [listRange.go]
        | succ m ih => intro acc; rw [listRange.go, ih]; simp; omega
      simpa using hgo n []
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem matOfPoly_flipMatPoly (v w : ℝ) {sign : Int} (hsign : sign = 1 ∨ sign = -1)
    {A : Mat9P} (hsym : MatPolySymm v w sign A) :
    matOfPoly v w sign (flipMatPoly A) = swapConj (matOfPoly v w sign A) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  have hget : ∀ i j, i < 9 → j < 9 → matGet (flipMatPoly A) i j = matGet A (flipIdx j) (flipIdx i) := by
    intro i j hi hj
    simp only [matGet, flipMatPoly, List.getD, List.getElem?_map,
      listRange_getElem? 9 i hi, listRange_getElem? 9 j hj, Option.map_some, Option.getD_some]
  have hfi : flipIdx (natOfTT (a, b)) = natOfTT (b, a) := by
    fin_cases a <;> fin_cases b <;> rfl
  have hfj : flipIdx (natOfTT (c, d)) = natOfTT (d, c) := by
    fin_cases c <;> fin_cases d <;> rfl
  have hsym' := hsym (natOfTT (b, a)) (natOfTT (d, c)) (natOfTT_lt _) (natOfTT_lt _)
  rcases hsign with rfl | rfl
  · simp only [matOfPoly, swapConj, of_apply, ↓reduceIte, Complex.conj_ofReal,
      hget _ _ (natOfTT_lt _) (natOfTT_lt _), hfi, hfj, hsym', Int.cast_one, one_mul]
  · simp only [matOfPoly, swapConj, of_apply, show (-1 : Int) ≠ 1 by decide, ↓reduceIte,
      map_mul, Complex.conj_I, Complex.conj_ofReal,
      hget _ _ (natOfTT_lt _) (natOfTT_lt _), hfi, hfj, hsym', Int.cast_neg, Int.cast_one, neg_one_mul]
    push_cast; ring

private theorem sum_range_nine (f : Nat → ℝ) :
    ((listRange 9).map f).sum = ∑ p : T × T, f (natOfTT p) := by
  rw [listRange_eq_range]
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, Fintype.sum_prod_type, Fin.sum_univ_three,
    natOfTT]
  norm_num; ring

private theorem eval_pS_eq {v w : ℝ} {s : T → ℝ}
    (hs0 : s 0 = 1) (hs1 : s 1 = v) (hs2 : s 2 = w) (i : T) :
    evalPoly2 v w (pS i.val) = s i := by
  fin_cases i
  · simpa [hs0] using evalPoly2_pS v w 0
  · simpa [hs1] using evalPoly2_pS v w 1
  · simpa [hs2] using evalPoly2_pS v w 2

private theorem perms3_sum {α : Type} [AddCommMonoid α] (f : T → T → T → Int → α) :
    (perms3.map fun (a, b, c, sp) =>
      f ⟨a % 3, by omega⟩ ⟨b % 3, by omega⟩ ⟨c % 3, by omega⟩ sp).sum =
    ∑ p : Equiv.Perm T, f (p 0) (p 1) (p 2) (Equiv.Perm.sign p : Int) := by
  have hperm_sum : ∀ (g : T → T → T → Int → α),
      ∑ p : Equiv.Perm T, g (p 0) (p 1) (p 2) (Equiv.Perm.sign p : Int) =
      g 0 1 2 1 + g 0 2 1 (-1) + g 1 0 2 (-1) + g 1 2 0 1 + g 2 0 1 1 + g 2 1 0 (-1) := by
    intro g
    let p0 : Equiv.Perm T := 1
    let p1 : Equiv.Perm T := Equiv.swap 1 2
    let p2 : Equiv.Perm T := Equiv.swap 0 1
    let p3 : Equiv.Perm T := Equiv.swap 0 1 * Equiv.swap 1 2
    let p4 : Equiv.Perm T := Equiv.swap 1 2 * Equiv.swap 0 1
    let p5 : Equiv.Perm T := Equiv.swap 0 2
    have huniv : (Finset.univ : Finset (Equiv.Perm T)) = {p0, p1, p2, p3, p4, p5} := by
      ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have h0 := (p 0).isLt; have h1 := (p 1).isLt; have h2 := (p 2).isLt
      have h01 : p 0 ≠ p 1 := p.injective.ne (by decide)
      have h02 : p 0 ≠ p 2 := p.injective.ne (by decide)
      have h12 : p 1 ≠ p 2 := p.injective.ne (by decide)
      have hfn (q : Equiv.Perm T) (a : p 0 = q 0) (b : p 1 = q 1) (c : p 2 = q 2) : p = q := by
        ext x; fin_cases x
        · exact congrArg Fin.val a
        · exact congrArg Fin.val b
        · exact congrArg Fin.val c
      have hfin3 (x : T) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
      rcases hfin3 (p 0) with h0' | h0' | h0' <;>
        rcases hfin3 (p 1) with h1' | h1' | h1' <;>
        rcases hfin3 (p 2) with h2' | h2' | h2'
      all_goals
        first
        | exact False.elim (h01 (h0'.trans h1'.symm))
        | exact False.elim (h02 (h0'.trans h2'.symm))
        | exact False.elim (h12 (h1'.trans h2'.symm))
        | skip
      · left; exact hfn p0 h0' h1' h2'
      · right; left; exact hfn p1 h0' h1' h2'
      · right; right; left; exact hfn p2 h0' h1' h2'
      · right; right; right; left; exact hfn p3 h0' h1' h2'
      · right; right; right; right; left; exact hfn p4 h0' h1' h2'
      · right; right; right; right; right; exact hfn p5 h0' h1' h2'
    rw [huniv]
    have hnd : p0 ∉ ({p1, p2, p3, p4, p5} : Finset (Equiv.Perm T)) ∧
               p1 ∉ ({p2, p3, p4, p5} : Finset (Equiv.Perm T)) ∧
               p2 ∉ ({p3, p4, p5} : Finset (Equiv.Perm T)) ∧
               p3 ∉ ({p4, p5} : Finset (Equiv.Perm T)) ∧
               p4 ∉ ({p5} : Finset (Equiv.Perm T)) := by decide
    rw [Finset.sum_insert hnd.1, Finset.sum_insert hnd.2.1, Finset.sum_insert hnd.2.2.1,
      Finset.sum_insert hnd.2.2.2.1, Finset.sum_insert hnd.2.2.2.2, Finset.sum_singleton]
    have hs0 : (Equiv.Perm.sign p0 : Int) = 1 := by decide
    have hs1 : (Equiv.Perm.sign p1 : Int) = -1 := by decide
    have hs2 : (Equiv.Perm.sign p2 : Int) = -1 := by decide
    have hs3 : (Equiv.Perm.sign p3 : Int) = 1 := by decide
    have hs4 : (Equiv.Perm.sign p4 : Int) = 1 := by decide
    have hs5 : (Equiv.Perm.sign p5 : Int) = -1 := by decide
    rw [hs0, hs1, hs2, hs3, hs4, hs5]
    have hv : p0 0 = 0 ∧ p0 1 = 1 ∧ p0 2 = 2 ∧
              p1 0 = 0 ∧ p1 1 = 2 ∧ p1 2 = 1 ∧
              p2 0 = 1 ∧ p2 1 = 0 ∧ p2 2 = 2 ∧
              p3 0 = 1 ∧ p3 1 = 2 ∧ p3 2 = 0 ∧
              p4 0 = 2 ∧ p4 1 = 0 ∧ p4 2 = 1 ∧
              p5 0 = 2 ∧ p5 1 = 1 ∧ p5 2 = 0 := by decide
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    abel
  rw [hperm_sum f]
  simp only [perms3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  abel

set_option maxHeartbeats 800000 in
private theorem eval_cofactorCoeffs (v w : ℝ) {s : T → ℝ}
    (hs0 : s 0 = 1) (hs1 : s 1 = v) (hs2 : s 2 = w)
    {sign : Int} (hsign : sign = 1 ∨ sign = -1) (A : Mat9P) (r : Fin 12) :
    evalPoly2 v w ((sortedTriples.zip (cofactorCoeffs A sign)).foldl
      (fun acc ((i0, i1, i2), p) =>
        if p.isEmpty then acc
        else pAdd acc (pScale (5400 * rAt (BernsteinPoly.radii12.getD r.val (0,0,0)) i0 *
          rAt (BernsteinPoly.radii12.getD r.val (0,0,0)) i1 *
          rAt (BernsteinPoly.radii12.getD r.val (0,0,0)) i2) p)) []) =
      5400 * (cofactorQF s (fun i => (Six.radii12 r i : ℝ))).eval (matOfPoly v w sign A) := by
  let rv := BernsteinPoly.radii12.getD r.val (0, 0, 0)
  have hrv : ∀ i : T, (rAt rv i.val : ℝ) = (Six.radii12 r i : ℝ) := by
    intro i
    have hZ : rAt rv i.val = (Six.radii12 r i : Int) := by
      fin_cases r <;> fin_cases i <;> decide
    exact_mod_cast hZ
  let rProd (tidx : Nat) : ℝ :=
    let t := sortedTriples.getD tidx (0, 0, 0)
    (5400 * rAt rv t.1 * rAt rv t.2.1 * rAt rv t.2.2 : Int)
  -- Folding `sortedTriples.zip ccs` evaluates to `∑ tidx < 10, rProd tidx * evalPoly2 (ccs[tidx])`!
  have hzip_eval (ccs : List Poly2) (hclen : ccs.length = 10) :
      evalPoly2 v w ((sortedTriples.zip ccs).foldl
        (fun acc ((i0, i1, i2), p) =>
          if p.isEmpty then acc
          else pAdd acc (pScale (5400 * rAt rv i0 * rAt rv i1 * rAt rv i2) p)) []) =
      ∑ tidx : Fin 10, rProd tidx.val * evalPoly2 v w (ccs.getD tidx.val []) := by
    have hfold : ∀ (acc : Poly2) (pairs : List ((Nat × Nat × Nat) × Poly2)),
        evalPoly2 v w (pairs.foldl
          (fun a ((i0, i1, i2), p) =>
            if p.isEmpty then a
            else pAdd a (pScale (5400 * rAt rv i0 * rAt rv i1 * rAt rv i2) p)) acc) =
        evalPoly2 v w acc + (pairs.map fun ((i0, i1, i2), p) =>
          ((5400 * rAt rv i0 * rAt rv i1 * rAt rv i2 : Int) : ℝ) * evalPoly2 v w p).sum := by
      intro acc pairs
      induction pairs generalizing acc with
      | nil => simp
      | cons hd tl ih =>
        rcases hd with ⟨⟨i0, i1, i2⟩, p⟩
        simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        cases p with
        | nil => simp [evalPoly2]
        | cons _ _ =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, evalPoly2_pAdd,
            evalPoly2_pScale]; ring
    rw [hfold [] (sortedTriples.zip ccs)]
    simp only [evalPoly2, List.map_nil, List.sum_nil, zero_add]
    rcases ccs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | ⟨c8, _ | ⟨c9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hclen
    simp only [sortedTriples, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Fin.sum_univ_succ, Fin.sum_univ_zero, rProd, List.getD]
    dsimp only [Fin.val_zero, Fin.val_succ]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  -- Evaluating `∑ tidx < 10, rProd tidx * evalPoly2 (cofactorCoeffs[tidx])` by folding over `detTerms`!
  have hadd10 (xs : List Poly2) (hxs : xs.length = 10) (idx : Nat) (hidx : idx < 10) (p : Poly2) :
      (addAt10 xs idx p).length = 10 ∧
      ∑ t : Fin 10, rProd t.val * evalPoly2 v w ((addAt10 xs idx p).getD t.val []) =
        (∑ t : Fin 10, rProd t.val * evalPoly2 v w (xs.getD t.val [])) +
          rProd idx * evalPoly2 v w p := by
    have haux : ∀ (l : List Poly2) (k : Nat),
        (addAt10 l k p).length = l.length ∧
        ∀ j : Nat, (addAt10 l k p).getD j [] =
          if j = k ∧ j < l.length then pAdd (l.getD j []) p else l.getD j [] := by
      intro l; induction l with
      | nil => intro k; exact ⟨rfl, fun j => by simp [addAt10]⟩
      | cons a rest ih =>
        intro k; cases k with
        | zero =>
          refine ⟨rfl, fun j => ?_⟩
          cases j with
          | zero => simp [addAt10, List.getD]
          | succ j' => simp [addAt10, List.getD]
        | succ k' =>
          obtain ⟨hl, hget⟩ := ih k'
          refine ⟨by simp [addAt10, hl], fun j => ?_⟩
          cases j with
          | zero => simp [addAt10, List.getD]
          | succ j' =>
            simp only [addAt10, List.getD, List.getElem?_cons_succ, List.length_cons,
              Nat.succ_eq_add_one, Nat.add_right_cancel_iff, Nat.add_lt_add_iff_right]
            exact hget j'
    obtain ⟨hl, hget⟩ := haux xs idx
    refine ⟨by omega, ?_⟩
    have hrew : ∀ t : Fin 10,
        rProd t.val * evalPoly2 v w ((addAt10 xs idx p).getD t.val []) =
        rProd t.val * evalPoly2 v w (xs.getD t.val []) +
          if t.val = idx then rProd idx * evalPoly2 v w p else 0 := by
      intro t
      rw [hget t.val]
      by_cases ht : t.val = idx
      · rw [if_pos ⟨ht, by omega⟩, if_pos ht, evalPoly2_pAdd, ht]; ring
      · rw [if_neg (by omega), if_neg ht, add_zero]
    simp_rw [hrew, Finset.sum_add_distrib]
    congr 1
    have hmem : (⟨idx, hidx⟩ : Fin 10) ∈ (Finset.univ : Finset (Fin 10)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨idx, hidx⟩]
    · simp
    · intro b _ hne; rw [if_neg (fun h => hne (Fin.ext h))]
    · intro h; exact absurd hmem h
  have hfold_terms : ∀ (terms : List (Nat × Nat × Nat × Nat × Int × Nat × Nat × Nat))
      (acc : List Poly2), acc.length = 10 →
      (∀ t ∈ terms, t.2.2.2.2.2.2.2 < 10) →
      let res := terms.foldl (fun a (i, j, k, h, f, u, v', tidx) =>
        let cij := matGet A i j; let ckh := matGet A k h
        if cij.isEmpty || ckh.isEmpty then a
        else addAt10 a tidx (pMul (pScale (sign * f) (pMul (pS u) (pS v'))) (pMul cij ckh))) acc
      res.length = 10 ∧
      ∑ t : Fin 10, rProd t.val * evalPoly2 v w (res.getD t.val []) =
        (∑ t : Fin 10, rProd t.val * evalPoly2 v w (acc.getD t.val [])) +
        (terms.map fun (i, j, k, h, f, u, v', tidx) =>
          rProd tidx * ((sign : ℝ) * (f : ℝ) * evalPoly2 v w (pS u) * evalPoly2 v w (pS v') *
            evalPoly2 v w (matGet A i j) * evalPoly2 v w (matGet A k h))).sum := by
    intro terms
    induction terms with
    | nil => intro acc hacc _; exact ⟨hacc, by simp⟩
    | cons hd tl ih =>
      intro acc hacc hlt
      rcases hd with ⟨i, j, k, h, f, u, v', tidx⟩
      have htidx : tidx < 10 := hlt _ (List.mem_cons_self ..)
      have htl : ∀ t ∈ tl, t.2.2.2.2.2.2.2 < 10 := fun t ht => hlt t (List.mem_cons_of_mem _ ht)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hemp : (matGet A i j).isEmpty || (matGet A k h).isEmpty
      · rw [if_pos hemp]
        obtain ⟨h1, h2⟩ := ih acc hacc htl
        refine ⟨h1, ?_⟩
        rw [h2]
        have hzero : evalPoly2 v w (matGet A i j) * evalPoly2 v w (matGet A k h) = 0 := by
          simp only [Bool.or_eq_true, List.isEmpty_iff] at hemp
          rcases hemp with he | he <;> simp [he, evalPoly2]
        have : rProd tidx * ((sign : ℝ) * (f : ℝ) * evalPoly2 v w (pS u) * evalPoly2 v w (pS v') *
            evalPoly2 v w (matGet A i j) * evalPoly2 v w (matGet A k h)) = 0 := by
          rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, hzero]; ring
        linarith
      · rw [if_neg hemp]
        obtain ⟨hacc', hsum'⟩ := hadd10 acc hacc tidx htidx _
        obtain ⟨h1, h2⟩ := ih _ hacc' htl
        refine ⟨h1, ?_⟩
        rw [h2, hsum', evalPoly2_pMul, evalPoly2_pScale, evalPoly2_pMul, evalPoly2_pMul]
        push_cast; ring
  have hdet_lt : ∀ t ∈ detTerms, t.2.2.2.2.2.2.2 < 10 := by
    have hti : ∀ x : Nat × Nat × Nat, tripleIdx x < 10 := by
      rintro ⟨x1, x2, x3⟩; unfold tripleIdx; split <;> decide
    intro t ht; unfold detTerms at ht
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    split_ifs at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem; exact hti _
    · simp at hmem
  obtain ⟨hclen, hcsum⟩ := hfold_terms detTerms (List.replicate 10 []) (by simp) hdet_lt
  rw [hzip_eval (cofactorCoeffs A sign) hclen]
  change ∑ t : Fin 10, rProd t.val * evalPoly2 v w ((cofactorCoeffs A sign).getD t.val []) = _
  rw [cofactorCoeffs, hcsum]
  have hinit0 : ∑ t : Fin 10, rProd t.val * evalPoly2 v w ((List.replicate 10 []).getD t.val []) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    have : (List.replicate 10 ([] : Poly2)).getD t.val [] = [] := by
      rw [List.getD, List.getElem?_replicate, if_pos t.isLt]; rfl
    rw [this]; simp [evalPoly2]
  rw [hinit0, zero_add]
  -- Expand `(detTerms.map ...).sum` into nested sums over `perms3` and `T`!
  have hflatMap_sum {α β : Type} (l : List α) (g : α → List β) (F : β → ℝ) :
      ((l.flatMap g).map F).sum = (l.map fun x => ((g x).map F).sum).sum := by
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  have h012_sum (F : Nat → ℝ) :
      (([0, 1, 2] : List Nat).map F).sum = ∑ x : T, F x.val := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
  have hsame_iff (a b v' c d u : T) :
      sameTriple a.val b.val v'.val c.val d.val u.val = true ↔ same (a, b, v') (c, d, u) := by
    revert a b v' c d u; decide
  have hrProd_eq (a b v' : T) :
      rProd (tripleIdx (sortTriple a.val b.val v'.val)) =
        5400 * (Six.radii12 r a : ℝ) * (Six.radii12 r b : ℝ) * (Six.radii12 r v' : ℝ) := by
    have hmul : ∀ a' b' v'' : T,
        let t := sortedTriples.getD (tripleIdx (sortTriple a'.val b'.val v''.val)) (0, 0, 0)
        (rAt rv t.1 : ℝ) * (rAt rv t.2.1 : ℝ) * (rAt rv t.2.2 : ℝ) =
        (rAt rv a'.val : ℝ) * (rAt rv b'.val : ℝ) * (rAt rv v''.val : ℝ) := by
      have hst : ∀ a' b' v'' : T,
          sortedTriples.getD (tripleIdx (sortTriple a'.val b'.val v''.val)) (0, 0, 0) =
          sortTriple a'.val b'.val v''.val := by decide
      intro a' b' v''
      dsimp only
      rw [hst a' b' v'']
      fin_cases a' <;> fin_cases b' <;> fin_cases v'' <;>
        simp [sortTriple, mul_comm, mul_left_comm, mul_assoc]
    have h1 := hmul a b v'
    dsimp only [rProd]
    push_cast
    rw [mul_assoc (5400 : ℝ), mul_assoc (5400 : ℝ), h1, hrv a, hrv b, hrv v']
    ring
  unfold detTerms
  simp_rw [hflatMap_sum]
  have hinner_eval (u y z v' k h : T) (sp sq : Int) :
      (([0, 1, 2].map fun a =>
        ([0, 1, 2].map fun b =>
          ([0, 1, 2].map fun c =>
            ([0, 1, 2].map fun d =>
              ((if sameTriple a b v'.val c d u.val then
                  [(3 * a + k.val, 3 * c + y.val, 3 * b + h.val, 3 * d + z.val, sp * sq,
                    u.val, v'.val, tripleIdx (sortTriple a b v'.val))]
                else []).map fun (i, j, k', h', (f : Int), u', v'', tidx) =>
                rProd tidx * ((sign : ℝ) * (f : ℝ) * evalPoly2 v w (pS u') * evalPoly2 v w (pS v'') *
                  evalPoly2 v w (matGet A i j) * evalPoly2 v w (matGet A k' h'))).sum).sum).sum).sum).sum) =
      ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T,
        if same (a, b, v') (c, d, u) then
          (5400 * (((sp : ℝ) * (sq : ℝ)) * (s u * s v' *
            (Six.radii12 r a : ℝ) * (Six.radii12 r b : ℝ) * (Six.radii12 r v' : ℝ)) *
            ((matOfPoly v w sign A (a, k) (c, y) * matOfPoly v w sign A (b, h) (d, z)).re)))
        else 0 := by
    simp_rw [h012_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hs : same (a, b, v') (c, d, u)
    · have hst := (hsame_iff a b v' c d u).mpr hs
      rw [if_pos hst, if_pos hs]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hrProd_eq a b v', eval_pS_eq hs0 hs1 hs2 u, eval_pS_eq hs0 hs1 hs2 v']
      have hre_prod :
          (matOfPoly v w sign A (a, k) (c, y) * matOfPoly v w sign A (b, h) (d, z)).re =
          (sign : ℝ) * evalPoly2 v w (matGet A (3 * a.val + k.val) (3 * c.val + y.val)) *
            evalPoly2 v w (matGet A (3 * b.val + h.val) (3 * d.val + z.val)) := by
        rcases hsign with rfl | rfl
        · simp [matOfPoly, natOfTT]
        · simp only [matOfPoly, natOfTT, of_apply, show (-1 : Int) ≠ 1 by decide, ↓reduceIte]
          have hI : (Complex.I * (evalPoly2 v w (matGet A (3 * a.val + k.val) (3 * c.val + y.val)) : ℂ)) *
              (Complex.I * (evalPoly2 v w (matGet A (3 * b.val + h.val) (3 * d.val + z.val)) : ℂ)) =
              ((-(evalPoly2 v w (matGet A (3 * a.val + k.val) (3 * c.val + y.val)) *
                evalPoly2 v w (matGet A (3 * b.val + h.val) (3 * d.val + z.val))) : ℝ) : ℂ) := by
            push_cast
            linear_combination (evalPoly2 v w (matGet A (3 * a.val + k.val) (3 * c.val + y.val)) : ℂ) *
              (evalPoly2 v w (matGet A (3 * b.val + h.val) (3 * d.val + z.val)) : ℂ) * Complex.I_sq
          rw [hI, Complex.ofReal_re]; push_cast; ring
      rw [hre_prod]; push_cast; ring
    · have hsf : sameTriple a.val b.val v'.val c.val d.val u.val = false := by
        cases h' : sameTriple a.val b.val v'.val c.val d.val u.val with
        | false => rfl
        | true => exact absurd ((hsame_iff a b v' c d u).mp h') hs
      rw [if_neg (by simp [hsf]), if_neg hs]; rfl
  have houter := perms3_sum (fun u y z sp =>
    (perms3.map fun (v', k, h, sq) =>
      ([0, 1, 2].map fun a =>
        ([0, 1, 2].map fun b =>
          ([0, 1, 2].map fun c =>
            ([0, 1, 2].map fun d =>
              ((if sameTriple a b v' c d u.val then
                  [(3 * a + k, 3 * c + y.val, 3 * b + h, 3 * d + z.val, sp * sq,
                    u.val, v', tripleIdx (sortTriple a b v'))]
                else []).map fun (i, j, k', h', (f : Int), u', v'', tidx) =>
                rProd tidx * ((sign : ℝ) * (f : ℝ) * evalPoly2 v w (pS u') * evalPoly2 v w (pS v'') *
                  evalPoly2 v w (matGet A i j) * evalPoly2 v w (matGet A k' h'))).sum).sum).sum).sum).sum).sum)
  have hmap_perms_eq :
      (perms3.map fun (u, y, z, sp) =>
        (perms3.map fun (v', k, h, sq) =>
          ([0, 1, 2].map fun a =>
            ([0, 1, 2].map fun b =>
              ([0, 1, 2].map fun c =>
                ([0, 1, 2].map fun d =>
                  ((if sameTriple a b v' c d u then
                      [(3 * a + k, 3 * c + y, 3 * b + h, 3 * d + z, sp * sq,
                        u, v', tripleIdx (sortTriple a b v'))]
                    else []).map fun (i, j, k', h', (f : Int), u', v'', tidx) =>
                    rProd tidx * ((sign : ℝ) * (f : ℝ) * evalPoly2 v w (pS u') * evalPoly2 v w (pS v'') *
                      evalPoly2 v w (matGet A i j) * evalPoly2 v w (matGet A k' h'))).sum).sum).sum).sum).sum).sum).sum =
      ∑ p : Equiv.Perm T, ∑ q : Equiv.Perm T, ∑ a : T, ∑ b : T, ∑ c : T, ∑ d : T,
        if same (a, b, q 0) (c, d, p 0) then
          (5400 * ((((Equiv.Perm.sign p : Int) : ℝ) * ((Equiv.Perm.sign q : Int) : ℝ)) *
            (s (p 0) * s (q 0) *
              (Six.radii12 r a : ℝ) * (Six.radii12 r b : ℝ) * (Six.radii12 r (q 0) : ℝ)) *
            ((matOfPoly v w sign A (a, q 1) (c, p 1) * matOfPoly v w sign A (b, q 2) (d, p 2)).re)))
        else 0 := by
    have hp_lt : ∀ x ∈ perms3, x.1 < 3 ∧ x.2.1 < 3 ∧ x.2.2.1 < 3 := by decide
    let innerNat (u y z v' k h : Nat) (sp sq : Int) : ℝ :=
      ([0, 1, 2].map fun a =>
        ([0, 1, 2].map fun b =>
          ([0, 1, 2].map fun c =>
            ([0, 1, 2].map fun d =>
              ((if sameTriple a b v' c d u then
                  [(3 * a + k, 3 * c + y, 3 * b + h, 3 * d + z, sp * sq,
                    u, v', tripleIdx (sortTriple a b v'))]
                else []).map fun (i, j, k', h', (f : Int), u', v'', tidx) =>
                rProd tidx * ((sign : ℝ) * (f : ℝ) * evalPoly2 v w (pS u') * evalPoly2 v w (pS v'') *
                  evalPoly2 v w (matGet A i j) * evalPoly2 v w (matGet A k' h'))).sum).sum).sum).sum).sum
    change (perms3.map fun (u, y, z, sp) =>
        (perms3.map fun (v', k, h, sq) => innerNat u y z v' k h sp sq).sum).sum = _
    have h1 : (perms3.map fun (u, y, z, sp) =>
        (perms3.map fun (v', k, h, sq) => innerNat u y z v' k h sp sq).sum).sum =
        (perms3.map fun (u, y, z, sp) =>
        (perms3.map fun (v', k, h, sq) => innerNat (u % 3) (y % 3) (z % 3) (v' % 3) (k % 3) (h % 3) sp sq).sum).sum := by
      apply congrArg List.sum
      refine List.map_congr_left fun x hx => ?_
      rcases x with ⟨u, y, z, sp⟩
      dsimp only
      obtain ⟨hu, hy, hz⟩ := hp_lt _ hx
      apply congrArg List.sum
      refine List.map_congr_left fun x' hx' => ?_
      rcases x' with ⟨v', k, h, sq⟩
      dsimp only
      obtain ⟨hv', hk, hh⟩ := hp_lt _ hx'
      rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz,
        Nat.mod_eq_of_lt hv', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hh]
    rw [h1]
    have hstep1 : (perms3.map fun (u, y, z, sp) =>
        (perms3.map fun (v', k, h, sq) => innerNat (u % 3) (y % 3) (z % 3) (v' % 3) (k % 3) (h % 3) sp sq).sum).sum =
        ∑ p : Equiv.Perm T, (perms3.map fun (v', k, h, sq) =>
          innerNat (p 0).val (p 1).val (p 2).val (v' % 3) (k % 3) (h % 3) (Equiv.Perm.sign p : Int) sq).sum :=
      perms3_sum (fun u y z sp =>
        (perms3.map fun (v', k, h, sq) => innerNat u.val y.val z.val (v' % 3) (k % 3) (h % 3) sp sq).sum)
    rw [hstep1]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hstep2 : (perms3.map fun (v', k, h, sq) =>
        innerNat (p 0).val (p 1).val (p 2).val (v' % 3) (k % 3) (h % 3) (Equiv.Perm.sign p : Int) sq).sum =
        ∑ q : Equiv.Perm T, innerNat (p 0).val (p 1).val (p 2).val (q 0).val (q 1).val (q 2).val
          (Equiv.Perm.sign p : Int) (Equiv.Perm.sign q : Int) :=
      perms3_sum (fun v' k h sq =>
        innerNat (p 0).val (p 1).val (p 2).val v'.val k.val h.val (Equiv.Perm.sign p : Int) sq)
    rw [hstep2]
    refine Finset.sum_congr rfl fun q _ => hinner_eval (p 0) (p 1) (p 2) (q 0) (q 1) (q 2) _ _
  rw [hmap_perms_eq]
  unfold RealQuadForm.eval cofactorQF cofactorTerm
  dsimp only
  simp only [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases hs : same (a, b, q 0) (c, d, p 0)
  · rw [if_pos hs, if_pos hs]
    have hcoeff_real :
        (((Equiv.Perm.sign p : ℤ) : ℂ) * ((Equiv.Perm.sign q : ℤ) : ℂ) *
          ((s (p 0) * s (q 0) * (Six.radii12 r a : ℝ) * (Six.radii12 r b : ℝ) * (Six.radii12 r (q 0) : ℝ) : ℝ) : ℂ)) =
        (((((Equiv.Perm.sign p : ℤ) : ℝ) * ((Equiv.Perm.sign q : ℤ) : ℝ) *
          (s (p 0) * s (q 0) * (Six.radii12 r a : ℝ) * (Six.radii12 r b : ℝ) * (Six.radii12 r (q 0) : ℝ))) : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : (matOfPoly v w sign A (a, q 1) (c, p 1) * matOfPoly v w sign A (b, q 2) (d, p 2) +
        matOfPoly v w sign A (a, q 1) (c, p 1) * matOfPoly v w sign A (b, q 2) (d, p 2)) / 2 =
        matOfPoly v w sign A (a, q 1) (c, p 1) * matOfPoly v w sign A (b, q 2) (d, p 2) := by ring
    rw [h2, hcoeff_real, Complex.re_ofReal_mul]
  · rw [if_neg hs, if_neg hs, Complex.zero_re, mul_zero]

/-- Master polynomial-to-matrix evaluation identity: all 70 entries of `BernsteinPoly.formsPoly`
evaluate to `(form70QF kNum s m).eval (matOfPoly v w sign A)`! -/
theorem formsPoly_eval (kNum : Int) {v w : ℝ} (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    {s : T → ℝ} (hs0 : s 0 = 1) (hs1 : s 1 = v) (hs2 : s 2 = w)
    {sign : Int} (hsign : sign = 1 ∨ sign = -1)
    {A : Mat9P} (hsym : MatPolySymm v w sign A) :
    (formsPoly kNum A sign).length = 70 ∧
    ∀ m : Fin 70, evalPoly2 v w ((formsPoly kNum A sign).getD m.val []) =
      (form70QF kNum s m).eval (matOfPoly v w sign A) := by
  let C := matOfPoly v w sign A
  have hs_nn : ∀ i : T, 0 ≤ s i := by
    intro i; fin_cases i
    · change 0 ≤ s 0; rw [hs0]; norm_num
    · change 0 ≤ s 1; rw [hs1]; exact hv0
    · change 0 ≤ s 2; rw [hs2]; exact hw0
  have hdiag_skew : sign = -1 → ∀ i : Nat, i < 9 → evalPoly2 v w (matGet A i i) = 0 := by
    rintro rfl i hi
    have h := hsym i i hi hi
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at h
    linarith
  have hC_re (p q : T × T) :
      (C p q).re = if sign = 1 then evalPoly2 v w (matGet A (natOfTT p) (natOfTT q)) else 0 := by
    rcases hsign with rfl | rfl <;> simp [C, matOfPoly]
  have hC_normSq (p q : T × T) :
      Complex.normSq (C p q) = (evalPoly2 v w (matGet A (natOfTT p) (natOfTT q))) ^ 2 := by
    rcases hsign with rfl | rfl
    · simp [C, matOfPoly, Complex.normSq_ofReal, sq]
    · simp [C, matOfPoly, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal, sq]
  -- Evaluate the 3 pair results `(fH, fMin)` and `linear` entries!
  have hpair_eval (k : T) :
      let i := pairI k; let j := pairJ k
      let a := 3 * i.val + j.val; let b := 3 * j.val + i.val
      let rP := pScale 2 (pMul (pS i.val) (pS j.val))
      let d := [(4 * i.val, pS j.val), (4 * j.val, pNeg (pS i.val))]
      let G := pSum (d.flatMap fun (t, x) => d.map fun (u, y) => pMul (pMul x y) (matGet A t u))
      let X := pSum (d.map fun (t, x) => pMul (matGet A a t) x)
      let Y := pSum (d.map fun (t, x) => pMul (matGet A b t) x)
      let U := matGet A a a; let V := matGet A b b
      let trK := pAdd (pMul rP (pAdd U V)) G
      let r2 := pSq rP
      let hsK := pAdd (pMul r2 (pAdd (pAdd (pSq U) (pSq V)) (pScale 2 (pSq (matGet A a b)))))
                  (pAdd (pSq G) (pMul (pScale 2 rP) (pAdd (pSq X) (pSq Y))))
      let twiceLam := pAdd (pMul r2 (pSq (pSub U V)))
                           (pMul (pScale 2 rP) (pSq (pSub X (pScale sign Y))))
      let fH := pSub (pSub (pScale 18700 (pSq trK)) (pScale 5400 hsK)) (pScale 6075 twiceLam)
      let fMin := pScale 5400 (pSub (pMul (matGet A (3 * i.val + k.val) (3 * i.val + k.val))
                                           (matGet A (3 * j.val + k.val) (3 * j.val + k.val)))
                                    (pSq (matGet A (3 * i.val + k.val) (3 * j.val + k.val))))
      let GUV := pAdd (pAdd G U) V
      let Lf := pAdd G (pMul (pMul (pS i.val) (pS j.val)) (pAdd U V))
      evalPoly2 v w fH = (pairHQF s k).eval C ∧
      evalPoly2 v w fMin = (pairMinorQF k).eval C ∧
      evalPoly2 v w U = pairU0 C k ∧
      evalPoly2 v w V = pairV0 C k ∧
      evalPoly2 v w GUV = pairG0 s C k + pairU0 C k + pairV0 C k ∧
      evalPoly2 v w Lf = pairL s C k := by
    intro i j a b rP d G X Y U V trK r2 hsK twiceLam fH fMin GUV Lf
    have ha_eq : a = natOfTT (i, j) := rfl
    have hb_eq : b = natOfTT (j, i) := rfl
    have h4i : 4 * i.val = natOfTT (i, i) := by dsimp [natOfTT]; omega
    have h4j : 4 * j.val = natOfTT (j, j) := by dsimp [natOfTT]; omega
    have hik : 3 * i.val + k.val = natOfTT (i, k) := rfl
    have hjk : 3 * j.val + k.val = natOfTT (j, k) := rfl
    have hsi : evalPoly2 v w (pS i.val) = s i := eval_pS_eq hs0 hs1 hs2 i
    have hsj : evalPoly2 v w (pS j.val) = s j := eval_pS_eq hs0 hs1 hs2 j
    have hrP : evalPoly2 v w rP = 2 * s i * s j := by
      simp [rP, evalPoly2_pScale, evalPoly2_pMul, hsi, hsj]; ring
    have hrP_nn : 0 ≤ 2 * s i * s j := by
      have := hs_nn i; have := hs_nn j; positivity
    have hsr2 : (Real.sqrt (2 * s i * s j)) ^ 2 = 2 * s i * s j := Real.sq_sqrt hrP_nn
    have hsrC2 : ((Real.sqrt (2 * s i * s j) : ℝ) : ℂ) * ((Real.sqrt (2 * s i * s j) : ℝ) : ℂ) =
        ((2 * s i * s j : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, hsr2]
    have hU_eq : evalPoly2 v w U = pairU0 C k := by
      unfold pairU0; rw [hC_re]
      rcases hsign with rfl | rfl
      · simp [U, ha_eq, i, j]
      · simp only [show (-1 : Int) ≠ 1 by decide, ↓reduceIte]
        exact hdiag_skew rfl a (by rw [ha_eq]; exact natOfTT_lt _)
    have hV_eq : evalPoly2 v w V = pairV0 C k := by
      unfold pairV0; rw [hC_re]
      rcases hsign with rfl | rfl
      · simp [V, hb_eq, i, j]
      · simp only [show (-1 : Int) ≠ 1 by decide, ↓reduceIte]
        exact hdiag_skew rfl b (by rw [hb_eq]; exact natOfTT_lt _)
    have hG_poly : evalPoly2 v w G =
        s j ^ 2 * evalPoly2 v w (matGet A (4 * i.val) (4 * i.val)) -
        s i * s j * evalPoly2 v w (matGet A (4 * i.val) (4 * j.val)) -
        s i * s j * evalPoly2 v w (matGet A (4 * j.val) (4 * i.val)) +
        s i ^ 2 * evalPoly2 v w (matGet A (4 * j.val) (4 * j.val)) := by
      simp [G, d, evalPoly2_pSum, evalPoly2_pMul, evalPoly2_pNeg, hsi, hsj]; ring
    have hG_C : pairG0 s C k =
        (s j ^ 2 * (C (i, i) (i, i)).re -
         s i * s j * (C (i, i) (j, j)).re -
         s i * s j * (C (j, j) (i, i)).re +
         s i ^ 2 * (C (j, j) (j, j)).re) := by
      have hij : i ≠ j := (pair_distinct k).1
      unfold pairG0
      have hdot : star (pairD s k) ⬝ᵥ (C *ᵥ pairD s k) =
          (s j : ℂ) ^ 2 * C (i, i) (i, i) -
          (s i : ℂ) * (s j : ℂ) * C (i, i) (j, j) -
          (s i : ℂ) * (s j : ℂ) * C (j, j) (i, i) +
          (s i : ℂ) ^ 2 * C (j, j) (j, j) := by
        fin_cases k <;>
          (simp [pairD, pairI, pairJ, eij, dotProduct, mulVec, Fintype.sum_prod_type,
            Fin.sum_univ_three, Complex.star_def, i, j]; ring)
      rw [hdot]
      simp only [Complex.add_re, Complex.sub_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul]
    have hG_eq : evalPoly2 v w G = pairG0 s C k := by
      rw [hG_poly, hG_C, hC_re, hC_re, hC_re, hC_re, ← h4i, ← h4j]
      rcases hsign with rfl | rfl
      · simp
      · simp only [show (-1 : Int) ≠ 1 by decide, ↓reduceIte, mul_zero, sub_self, add_zero]
        have h1 := hdiag_skew rfl (4 * i.val) (by rw [h4i]; exact natOfTT_lt _)
        have h2 := hdiag_skew rfl (4 * j.val) (by rw [h4j]; exact natOfTT_lt _)
        have h3 := hsym (4 * i.val) (4 * j.val) (by rw [h4i]; exact natOfTT_lt _) (by rw [h4j]; exact natOfTT_lt _)
        simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at h3
        rw [h1, h2, h3]; ring
    -- Compute entries of `H := pairH s C k`!
    let H := pairH s C k
    have hH_entries :
        H 0 0 = ((2 * s i * s j : ℝ) : ℂ) * C (i, j) (i, j) ∧
        H 1 1 = ((2 * s i * s j : ℝ) : ℂ) * C (j, i) (j, i) ∧
        H 0 1 = ((2 * s i * s j : ℝ) : ℂ) * C (i, j) (j, i) ∧
        H 1 0 = ((2 * s i * s j : ℝ) : ℂ) * C (j, i) (i, j) ∧
        H 2 2 = star (pairD s k) ⬝ᵥ (C *ᵥ pairD s k) ∧
        H 0 2 = ((Real.sqrt (2 * s i * s j) : ℝ) : ℂ) *
          (C (i, j) (i, i) * (s j : ℂ) - C (i, j) (j, j) * (s i : ℂ)) ∧
        H 1 2 = ((Real.sqrt (2 * s i * s j) : ℝ) : ℂ) *
          (C (j, i) (i, i) * (s j : ℂ) - C (j, i) (j, j) * (s i : ℂ)) ∧
        H 2 0 = ((Real.sqrt (2 * s i * s j) : ℝ) : ℂ) *
          ((s j : ℂ) * C (i, i) (i, j) - (s i : ℂ) * C (j, j) (i, j)) ∧
        H 2 1 = ((Real.sqrt (2 * s i * s j) : ℝ) : ℂ) *
          ((s j : ℂ) * C (i, i) (j, i) - (s i : ℂ) * C (j, j) (j, i)) := by
      have hB : ∀ p q : T, H p q = ∑ x : T × T, ∑ y : T × T,
          conj (pairB s k x p) * C x y * pairB s k y q := by
        intro p q
        simp only [H, pairH, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hB]; fin_cases k <;>
          (have hsr' := hsrC2; simp [pairB, pairI, pairJ, eij, Fintype.sum_prod_type, Fin.sum_univ_three,
            Complex.conj_ofReal, i, j] at hsr' ⊢; linear_combination C _ _ * hsr')
      · rw [hB]; fin_cases k <;>
          (have hsr' := hsrC2; simp [pairB, pairI, pairJ, eij, Fintype.sum_prod_type, Fin.sum_univ_three,
            Complex.conj_ofReal, i, j] at hsr' ⊢; linear_combination C _ _ * hsr')
      · rw [hB]; fin_cases k <;>
          (have hsr' := hsrC2; simp [pairB, pairI, pairJ, eij, Fintype.sum_prod_type, Fin.sum_univ_three,
            Complex.conj_ofReal, i, j] at hsr' ⊢; linear_combination C _ _ * hsr')
      · rw [hB]; fin_cases k <;>
          (have hsr' := hsrC2; simp [pairB, pairI, pairJ, eij, Fintype.sum_prod_type, Fin.sum_univ_three,
            Complex.conj_ofReal, i, j] at hsr' ⊢; linear_combination C _ _ * hsr')
      · rw [hB]; simp only [pairB, of_apply, dotProduct, mulVec, Pi.star_apply, Complex.star_def,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      · rw [hB]; fin_cases k <;>
          (simp [pairB, pairD, pairI, pairJ, eij, Fintype.sum_prod_type, Fin.sum_univ_three,
            Complex.conj_ofReal, i, j]; ring)
      · rw [hB]; fin_cases k <;>
          (simp [pairB, pairD, pairI, pairJ, eij, Fintype.sum_prod_type, Fin.sum_univ_three,
            Complex.conj_ofReal, i, j]; ring)
      · rw [hB]; fin_cases k <;>
          (simp [pairB, pairD, pairI, pairJ, eij, Fintype.sum_prod_type, Fin.sum_univ_three,
            Complex.conj_ofReal, i, j]; ring)
      · rw [hB]; fin_cases k <;>
          (simp [pairB, pairD, pairI, pairJ, eij, Fintype.sum_prod_type, Fin.sum_univ_three,
            Complex.conj_ofReal, i, j]; ring)
    have hX_poly : evalPoly2 v w X =
        evalPoly2 v w (matGet A a (4 * i.val)) * s j -
        evalPoly2 v w (matGet A a (4 * j.val)) * s i := by
      simp [X, d, evalPoly2_pSum, evalPoly2_pMul, evalPoly2_pNeg, hsi, hsj]; ring
    have hY_poly : evalPoly2 v w Y =
        evalPoly2 v w (matGet A b (4 * i.val)) * s j -
        evalPoly2 v w (matGet A b (4 * j.val)) * s i := by
      simp [Y, d, evalPoly2_pSum, evalPoly2_pMul, evalPoly2_pNeg, hsi, hsj]; ring
    have hC_herm : C.IsHermitian := matOfPoly_herm hsign hsym
    have hH_herm : H.IsHermitian := by
      change ((pairB s k)ᴴ * C * pairB s k).IsHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hC_herm.eq, Matrix.mul_assoc]
    have htrH : evalPoly2 v w trK = H.trace.re := by
      simp only [trK, evalPoly2_pAdd, evalPoly2_pMul, hrP, hU_eq, hV_eq, hG_eq]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Complex.add_re,
        hH_entries.1, hH_entries.2.1, hH_entries.2.2.2.2.1, Complex.re_ofReal_mul,
        pairU0, pairV0, pairG0, i, j]
      ring
    have hH02_val : H 0 2 = ((Real.sqrt (2 * s i * s j) : ℝ) : ℂ) *
        (if sign = 1 then (evalPoly2 v w X : ℂ) else Complex.I * (evalPoly2 v w X : ℂ)) := by
      rw [hH_entries.2.2.2.2.2.1, hX_poly]
      rcases hsign with rfl | rfl <;>
        (simp only [C, matOfPoly, of_apply, ha_eq, h4i, h4j, ↓reduceIte, show (-1 : Int) ≠ 1 by decide];
         push_cast; ring)
    have hH12_val : H 1 2 = ((Real.sqrt (2 * s i * s j) : ℝ) : ℂ) *
        (if sign = 1 then (evalPoly2 v w Y : ℂ) else Complex.I * (evalPoly2 v w Y : ℂ)) := by
      rw [hH_entries.2.2.2.2.2.2.1, hY_poly]
      rcases hsign with rfl | rfl <;>
        (simp only [C, matOfPoly, of_apply, hb_eq, h4i, h4j, ↓reduceIte, show (-1 : Int) ≠ 1 by decide];
         push_cast; ring)
    have hH22_im0 : (H 2 2).im = 0 := by
      have := congrArg Complex.im (hH_herm.apply 2 2)
      simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
    have hH_normSq_01 : Complex.normSq (H 0 1) = (2 * s i * s j) ^ 2 * (evalPoly2 v w (matGet A a b)) ^ 2 := by
      rw [hH_entries.2.2.1, Complex.normSq_mul, Complex.normSq_ofReal, hC_normSq, ← ha_eq, ← hb_eq]; ring
    have hH_normSq_10 : Complex.normSq (H 1 0) = Complex.normSq (H 0 1) := by
      have := hH_herm.apply 1 0
      simp only [conjTranspose_apply, Complex.star_def] at this
      rw [← this, Complex.normSq_conj]
    have hH_normSq_02 : Complex.normSq (H 0 2) = (2 * s i * s j) * (evalPoly2 v w X) ^ 2 := by
      rw [hH02_val, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hsr2]
      rcases hsign with rfl | rfl
      · simp [Complex.normSq_ofReal, sq]
      · simp [Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal, sq]
    have hH_normSq_20 : Complex.normSq (H 2 0) = Complex.normSq (H 0 2) := by
      have := hH_herm.apply 2 0; simp only [conjTranspose_apply, Complex.star_def] at this
      rw [← this, Complex.normSq_conj]
    have hH_normSq_12 : Complex.normSq (H 1 2) = (2 * s i * s j) * (evalPoly2 v w Y) ^ 2 := by
      rw [hH12_val, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hsr2]
      rcases hsign with rfl | rfl
      · simp [Complex.normSq_ofReal, sq]
      · simp [Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal, sq]
    have hH_normSq_21 : Complex.normSq (H 2 1) = Complex.normSq (H 1 2) := by
      have := hH_herm.apply 2 1; simp only [conjTranspose_apply, Complex.star_def] at this
      rw [← this, Complex.normSq_conj]
    have hH_normSq_00 : Complex.normSq (H 0 0) = (2 * s i * s j) ^ 2 * (evalPoly2 v w U) ^ 2 := by
      rw [hH_entries.1, Complex.normSq_mul, Complex.normSq_ofReal, hC_normSq, ← ha_eq]; dsimp only [U]; ring
    have hH_normSq_11 : Complex.normSq (H 1 1) = (2 * s i * s j) ^ 2 * (evalPoly2 v w V) ^ 2 := by
      rw [hH_entries.2.1, Complex.normSq_mul, Complex.normSq_ofReal, hC_normSq, ← hb_eq]; dsimp only [V]; ring
    have hH_normSq_22 : Complex.normSq (H 2 2) = (evalPoly2 v w G) ^ 2 := by
      rw [Complex.normSq_apply, hH22_im0, mul_zero, add_zero, ← sq, hH_entries.2.2.2.2.1, hG_eq, pairG0]
    have hhsH : evalPoly2 v w hsK = frobSq H := by
      rw [frobSq_eq_sum]
      simp only [Fin.sum_univ_three, hH_normSq_00, hH_normSq_01, hH_normSq_02, hH_normSq_10,
        hH_normSq_11, hH_normSq_12, hH_normSq_20, hH_normSq_21, hH_normSq_22]
      simp only [hsK, r2, evalPoly2_pAdd, evalPoly2_pMul, evalPoly2_pSq, evalPoly2_pScale, hrP]
      push_cast; ring
    have hlamH : evalPoly2 v w twiceLam = 2 * pairLam s C k := by
      have hoff : Complex.normSq (H 0 2 - conj (H 1 2)) =
          (2 * s i * s j) * (evalPoly2 v w X - (sign : ℝ) * evalPoly2 v w Y) ^ 2 := by
        rw [hH02_val, hH12_val]
        rcases hsign with rfl | rfl
        · simp only [↓reduceIte, map_mul, Complex.conj_ofReal, Int.cast_one, one_mul]
          have hfact : ((Real.sqrt (2 * s i * s j) : ℝ) : ℂ) * (evalPoly2 v w X : ℂ) -
              ((Real.sqrt (2 * s i * s j) : ℝ) : ℂ) * (evalPoly2 v w Y : ℂ) =
              ((Real.sqrt (2 * s i * s j) * (evalPoly2 v w X - evalPoly2 v w Y) : ℝ) : ℂ) := by
            push_cast; ring
          rw [hfact, Complex.normSq_ofReal, ← sq, mul_pow, hsr2]
        · simp only [show (-1 : Int) ≠ 1 by decide, ↓reduceIte, map_mul, Complex.conj_ofReal,
            Complex.conj_I, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add]
          have hfact : ((Real.sqrt (2 * s i * s j) : ℝ) : ℂ) * (Complex.I * (evalPoly2 v w X : ℂ)) -
              ((Real.sqrt (2 * s i * s j) : ℝ) : ℂ) * (-Complex.I * (evalPoly2 v w Y : ℂ)) =
              Complex.I * ((Real.sqrt (2 * s i * s j) * (evalPoly2 v w X + evalPoly2 v w Y) : ℝ) : ℂ) := by
            push_cast; ring
          rw [hfact, Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal,
            ← sq, mul_pow, hsr2]
      have hre00 : (H 0 0).re = (2 * s i * s j) * evalPoly2 v w U := by
        rw [hH_entries.1, Complex.re_ofReal_mul, hU_eq]; rfl
      have hre11 : (H 1 1).re = (2 * s i * s j) * evalPoly2 v w V := by
        rw [hH_entries.2.1, Complex.re_ofReal_mul, hV_eq]; rfl
      dsimp only [H] at hre00 hre11 hoff
      simp only [twiceLam, r2, evalPoly2_pAdd, evalPoly2_pMul, evalPoly2_pSq, evalPoly2_pSub,
        evalPoly2_pScale, hrP, pairLam, hre00, hre11, hoff]
      push_cast; ring
    refine ⟨?_, ?_, hU_eq, hV_eq, ?_, ?_⟩
    · rw [pairHQF_eval, pairHForm]
      simp only [fH, evalPoly2_pSub, evalPoly2_pScale, evalPoly2_pSq, htrH, hhsH, hlamH]
      push_cast; ring
    · rw [pairMinorQF_eval, pairMinor]
      simp only [fMin, evalPoly2_pScale, evalPoly2_pSub, evalPoly2_pMul, evalPoly2_pSq,
        hC_re, hC_normSq, hik, hjk]
      rcases hsign with rfl | rfl
      · simp; push_cast; ring
      · simp only [show (-1 : Int) ≠ 1 by decide, ↓reduceIte, mul_zero, zero_sub]
        rw [hdiag_skew rfl (natOfTT (i, k)) (natOfTT_lt _),
            hdiag_skew rfl (natOfTT (j, k)) (natOfTT_lt _)]
        push_cast; ring
    · simp only [GUV, evalPoly2_pAdd, hG_eq, hU_eq, hV_eq]
    · simp only [Lf, evalPoly2_pAdd, evalPoly2_pMul, hG_eq, hsi, hsj, hU_eq, hV_eq, pairL, i, j]
  -- Assemble all 70 forms!
  have hlen_fCof : (BernsteinPoly.radii12.map fun r =>
      (sortedTriples.zip (cofactorCoeffs A sign)).foldl (fun acc ((i0, i1, i2), p) =>
        if p.isEmpty then acc
        else pAdd acc (pScale (5400 * rAt r i0 * rAt r i1 * rAt r i2) p)) []).length = 12 := by
    simp [BernsteinPoly.radii12]
  have hlen_fPair : (pairs3.flatMap fun (k, i, j) => [pZero, pZero]).length = 6 := by decide
  have hlen_fLin : ((listRange 9).flatMap fun i =>
      (listRange (9 - i)).flatMap fun d =>
        let j := i + d
        if i % 3 == 0 && j % 3 == 0 then [pZero, pZero] else [pZero]).length = 51 := by decide
  have hlen_all : (formsPoly kNum A sign).length = 70 := by
    unfold formsPoly
    dsimp only
    simp only [List.length_cons, List.length_append, List.length_map, List.length_flatMap]
    have h1 : BernsteinPoly.radii12.length = 12 := by decide
    have h2 : (pairs3.map fun x => (2 : Nat)).sum = 6 := by decide
    have h3 : ((listRange 9).map fun i => ((listRange (9 - i)).map fun d =>
        if i % 3 == 0 && (i + d) % 3 == 0 then (2 : Nat) else 1).sum).sum = 51 := by decide
    have h2' : ((pairs3.map fun x => ([pZero, pZero], ([] : List (Poly2 × Poly2)))).map fun x => x.1.length).sum = 6 := by decide
    rw [h1]
    have hp_len : ((pairs3.map fun (k, i, j) =>
        let a := 3 * i + j; let b := 3 * j + i; let r := pScale 2 (pMul (pS i) (pS j))
        let d := [(4 * i, pS j), (4 * j, pNeg (pS i))]
        let G := pSum (d.flatMap fun (t, x) => d.map fun (u, y) => pMul (pMul x y) (matGet A t u))
        let X := pSum (d.map fun (t, x) => pMul (matGet A a t) x)
        let Y := pSum (d.map fun (t, x) => pMul (matGet A b t) x)
        let U := matGet A a a; let V := matGet A b b
        let trK := pAdd (pMul r (pAdd U V)) G; let r2 := pSq r
        let hsK := pAdd (pMul r2 (pAdd (pAdd (pSq U) (pSq V)) (pScale 2 (pSq (matGet A a b)))))
                    (pAdd (pSq G) (pMul (pScale 2 r) (pAdd (pSq X) (pSq Y))))
        let twiceLam := pAdd (pMul r2 (pSq (pSub U V)))
                             (pMul (pScale 2 r) (pSq (pSub X (pScale sign Y))))
        let fH := pSub (pSub (pScale 18700 (pSq trK)) (pScale 5400 hsK)) (pScale 6075 twiceLam)
        let t := 3 * i + k; let u := 3 * j + k
        let fMin := pScale 5400 (pSub (pMul (matGet A t t) (matGet A u u)) (pSq (matGet A t u)))
        let GUV := pAdd (pAdd G U) V
        let Lf := pAdd G (pMul (pMul (pS i) (pS j)) (pAdd U V))
        ([fH, fMin], [(U, V), (GUV, GUV), (Lf, Lf)])).map (fun x => x.1.length)).sum = 6 := by
      simp [pairs3]
    have hl_len : ((listRange 9).map fun i => ((listRange (9 - i)).map fun d =>
        (if i % 3 == 0 && (i + d) % 3 == 0 then
          [pScale 5400 (pMul (([] : Poly2), ([] : Poly2)).1 (([] : Poly2), ([] : Poly2)).1),
           pScale 5400 (pMul (([] : Poly2), ([] : Poly2)).1 (([] : Poly2), ([] : Poly2)).2)]
        else [pScale 5400 (pMul (([] : Poly2), ([] : Poly2)).1 (([] : Poly2), ([] : Poly2)).1)]).length).sum).sum = 51 := by
      have : ∀ i d, (if i % 3 == 0 && (i + d) % 3 == 0 then
          [pScale 5400 (pMul (([] : Poly2), ([] : Poly2)).1 (([] : Poly2), ([] : Poly2)).1),
           pScale 5400 (pMul (([] : Poly2), ([] : Poly2)).1 (([] : Poly2), ([] : Poly2)).2)]
        else [pScale 5400 (pMul (([] : Poly2), ([] : Poly2)).1 (([] : Poly2), ([] : Poly2)).1)]).length =
        if i % 3 == 0 && (i + d) % 3 == 0 then 2 else 1 := fun i d => by split_ifs <;> rfl
      simp_rw [this]; exact h3
    simp only [List.map_map, Function.comp_def] at hp_len ⊢
    have hl_len' : ∀ (linear : List (Poly2 × Poly2)),
        ((listRange 9).map fun i => ((listRange (9 - i)).map fun d =>
          (if i % 3 == 0 && (i + d) % 3 == 0 then
            [pScale 5400 (pMul (linear.getD i ([], [])).1 (linear.getD (i + d) ([], [])).1),
             pScale 5400 (pMul (linear.getD i ([], [])).1 (linear.getD (i + d) ([], [])).2)]
          else [pScale 5400 (pMul (linear.getD i ([], [])).1 (linear.getD (i + d) ([], [])).1)]).length).sum).sum = 51 := by
      intro linear
      have hite : ∀ i d, (if i % 3 == 0 && (i + d) % 3 == 0 then
            [pScale 5400 (pMul (linear.getD i ([], [])).1 (linear.getD (i + d) ([], [])).1),
             pScale 5400 (pMul (linear.getD i ([], [])).1 (linear.getD (i + d) ([], [])).2)]
          else [pScale 5400 (pMul (linear.getD i ([], [])).1 (linear.getD (i + d) ([], [])).1)]).length =
          if i % 3 == 0 && (i + d) % 3 == 0 then 2 else 1 := fun i d => by split_ifs <;> rfl
      simp_rw [hite]; exact h3
    rw [hp_len, hl_len']
  refine ⟨hlen_all, fun m => ?_⟩
  unfold formsPoly
  dsimp only
  -- Split into the 4 segments: `m = 0`, `1..12`, `13..18`, `19..69`!
  by_cases hm0 : m.val = 0
  · have hm' : m = 0 := Fin.ext hm0
    subst hm'
    rw [form70QF_zero_eval]
    simp only [Fin.val_zero, List.getD, List.getElem?_cons_zero, Option.getD_some,
      evalPoly2_pSub, evalPoly2_pScale, evalPoly2_pSq, evalPoly2_pSum]
    have htr : (((listRange 9).map fun i => matGet A i i).map (evalPoly2 v w)).sum = C.trace.re := by
      rw [List.map_map]
      change ((listRange 9).map fun i => evalPoly2 v w (matGet A i i)).sum = _
      rw [sum_range_nine]
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, hC_re]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases hsign with rfl | rfl
      · simp
      · simp only [show (-1 : Int) ≠ 1 by decide, ↓reduceIte]
        exact hdiag_skew rfl (natOfTT p) (natOfTT_lt p)
    have hhs : (((listRange 9).flatMap fun i => (listRange 9).map fun j => pSq (matGet A i j)).map
        (evalPoly2 v w)).sum = frobSq C := by
      have hfm : ∀ (l : List Nat) (g : Nat → List Poly2),
          ((l.flatMap g).map (evalPoly2 v w)).sum = (l.map fun i => ((g i).map (evalPoly2 v w)).sum).sum := by
        intro l g; induction l with | nil => simp | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
      rw [hfm, sum_range_nine, frobSq_eq_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [List.map_map]
      change ((listRange 9).map fun j => evalPoly2 v w (pSq (matGet A (natOfTT p) j))).sum = _
      rw [sum_range_nine]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [evalPoly2_pSq, hC_normSq]
    rw [htr, hhs]; push_cast; ring
  · have hm_pos : 1 ≤ m.val := by omega
    have htail : ∀ (a : Poly2) (l : List Poly2), (a :: l).getD m.val [] = l.getD (m.val - 1) [] := by
      intro a l
      cases hm_val : m.val with
      | zero => omega
      | succ k => simp [List.getD]
    rw [htail]
    -- Name the 3 tail pieces cleanly!
    set fCof := BernsteinPoly.radii12.map fun r =>
      (sortedTriples.zip (cofactorCoeffs A sign)).foldl (fun acc ((i0, i1, i2), p) =>
        if p.isEmpty then acc
        else pAdd acc (pScale (5400 * rAt r i0 * rAt r i1 * rAt r i2) p)) []
    set pairRes := pairs3.map fun (k, i, j) =>
      let a := 3 * i + j; let b := 3 * j + i; let r := pScale 2 (pMul (pS i) (pS j))
      let d := [(4 * i, pS j), (4 * j, pNeg (pS i))]
      let G := pSum (d.flatMap fun (t, x) => d.map fun (u, y) => pMul (pMul x y) (matGet A t u))
      let X := pSum (d.map fun (t, x) => pMul (matGet A a t) x)
      let Y := pSum (d.map fun (t, x) => pMul (matGet A b t) x)
      let U := matGet A a a; let V := matGet A b b
      let trK := pAdd (pMul r (pAdd U V)) G; let r2 := pSq r
      let hsK := pAdd (pMul r2 (pAdd (pAdd (pSq U) (pSq V)) (pScale 2 (pSq (matGet A a b)))))
                  (pAdd (pSq G) (pMul (pScale 2 r) (pAdd (pSq X) (pSq Y))))
      let twiceLam := pAdd (pMul r2 (pSq (pSub U V)))
                           (pMul (pScale 2 r) (pSq (pSub X (pScale sign Y))))
      let fH := pSub (pSub (pScale 18700 (pSq trK)) (pScale 5400 hsK)) (pScale 6075 twiceLam)
      let t := 3 * i + k; let u := 3 * j + k
      let fMin := pScale 5400 (pSub (pMul (matGet A t t) (matGet A u u)) (pSq (matGet A t u)))
      let GUV := pAdd (pAdd G U) V
      let Lf := pAdd G (pMul (pMul (pS i) (pS j)) (pAdd U V))
      ([fH, fMin], [(U, V), (GUV, GUV), (Lf, Lf)])
    set fPair := pairRes.flatMap Prod.fst
    set linear := pairRes.flatMap Prod.snd
    set fLin := (listRange 9).flatMap fun i =>
      let li := linear.getD i ([], [])
      (listRange (9 - i)).flatMap fun d =>
        let j := i + d
        let lj := linear.getD j ([], [])
        let p1 := pScale 5400 (pMul li.1 lj.1)
        if i % 3 == 0 && j % 3 == 0 then
          [p1, pScale 5400 (pMul li.1 lj.2)]
        else [p1]
    have hfCof_len : fCof.length = 12 := by simp [fCof, BernsteinPoly.radii12]
    have hfPair_len : fPair.length = 6 := by simp [fPair, pairRes, pairs3]
    have hgetD_append {α : Type} (l1 l2 : List α) (d : α) (n : Nat) :
        (l1 ++ l2).getD n d = if n < l1.length then l1.getD n d else l2.getD (n - l1.length) d := by
      simp only [List.getD]
      by_cases h : n < l1.length
      · rw [if_pos h, List.getElem?_append_left h]
      · rw [if_neg h, List.getElem?_append_right (Nat.le_of_not_lt h)]
    rw [List.append_assoc]
    by_cases hm1 : m.val < 13
    · rw [hgetD_append, if_pos (by omega)]
      have hidx : m.val - 1 < 12 := by omega
      let r : Fin 12 := ⟨m.val - 1, hidx⟩
      have hget_fCof : fCof.getD (m.val - 1) [] =
          (sortedTriples.zip (cofactorCoeffs A sign)).foldl (fun acc ((i0, i1, i2), p) =>
            if p.isEmpty then acc
            else pAdd acc (pScale (5400 * rAt (BernsteinPoly.radii12.getD r.val (0,0,0)) i0 *
              rAt (BernsteinPoly.radii12.getD r.val (0,0,0)) i1 *
              rAt (BernsteinPoly.radii12.getD r.val (0,0,0)) i2) p)) [] := by
        have hlen_r : BernsteinPoly.radii12.length = 12 := by decide
        simp only [fCof, List.getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : m.val - 1 < BernsteinPoly.radii12.length),
          Option.map_some, Option.getD_some, r]
      rw [hget_fCof, eval_cofactorCoeffs v w hs0 hs1 hs2 hsign A r]
      unfold form70QF
      rw [dif_neg hm0, dif_pos hm1]
      rfl
    · rw [hgetD_append, if_neg (by omega), hfCof_len]
      by_cases hm2 : m.val < 19
      · rw [hgetD_append, if_pos (by omega)]
        have hp0 := hpair_eval 0; have hp1 := hpair_eval 1; have hp2 := hpair_eval 2
        have hval_cases : m.val = 13 ∨ m.val = 14 ∨ m.val = 15 ∨ m.val = 16 ∨ m.val = 17 ∨ m.val = 18 := by omega
        rcases hval_cases with h | h | h | h | h | h
        · rw [h]; simp only [form70QF, h, show (13 : Nat) ≠ 0 by decide, ↓reduceDIte,
            show (13 : Nat) < 13 → False by decide, show (13 : Nat) < 19 by decide,
            fPair, pairRes, pairs3, List.map_cons, List.map_nil, List.flatMap_cons,
            List.flatMap_nil, List.cons_append, List.nil_append, List.getD,
            List.getElem?_cons_zero, Option.getD_some]
          simpa [pairI, pairJ] using hp0.1
        · rw [h]; simp only [form70QF, h, show (14 : Nat) ≠ 0 by decide, ↓reduceDIte,
            show (14 : Nat) < 13 → False by decide, show (14 : Nat) < 19 by decide,
            fPair, pairRes, pairs3, List.map_cons, List.map_nil, List.flatMap_cons,
            List.flatMap_nil, List.cons_append, List.nil_append, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          simpa [pairI, pairJ] using hp0.2.1
        · rw [h]; simp only [form70QF, h, show (15 : Nat) ≠ 0 by decide, ↓reduceDIte,
            show (15 : Nat) < 13 → False by decide, show (15 : Nat) < 19 by decide,
            fPair, pairRes, pairs3, List.map_cons, List.map_nil, List.flatMap_cons,
            List.flatMap_nil, List.cons_append, List.nil_append, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          simpa [pairI, pairJ] using hp1.1
        · rw [h]; simp only [form70QF, h, show (16 : Nat) ≠ 0 by decide, ↓reduceDIte,
            show (16 : Nat) < 13 → False by decide, show (16 : Nat) < 19 by decide,
            fPair, pairRes, pairs3, List.map_cons, List.map_nil, List.flatMap_cons,
            List.flatMap_nil, List.cons_append, List.nil_append, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          simpa [pairI, pairJ] using hp1.2.1
        · rw [h]; simp only [form70QF, h, show (17 : Nat) ≠ 0 by decide, ↓reduceDIte,
            show (17 : Nat) < 13 → False by decide, show (17 : Nat) < 19 by decide,
            fPair, pairRes, pairs3, List.map_cons, List.map_nil, List.flatMap_cons,
            List.flatMap_nil, List.cons_append, List.nil_append, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          simpa [pairI, pairJ] using hp2.1
        · rw [h]; simp only [form70QF, h, show (18 : Nat) ≠ 0 by decide, ↓reduceDIte,
            show (18 : Nat) < 13 → False by decide, show (18 : Nat) < 19 by decide,
            fPair, pairRes, pairs3, List.map_cons, List.map_nil, List.flatMap_cons,
            List.flatMap_nil, List.cons_append, List.nil_append, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          simpa [pairI, pairJ] using hp2.2.1
      · rw [hgetD_append, if_neg (by omega), hfPair_len]
        have hlin_eval (q : Fin 9) :
            evalPoly2 v w (linear.getD q.val ([], [])).1 = (linPair s C q).1 ∧
            evalPoly2 v w (linear.getD q.val ([], [])).2 = (linPair s C q).2 := by
          have hp0 := hpair_eval 0; have hp1 := hpair_eval 1; have hp2 := hpair_eval 2
          fin_cases q
          · exact ⟨by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp0.2.2.1,
                   by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp0.2.2.2.1⟩
          · exact ⟨by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp0.2.2.2.2.1,
                   by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp0.2.2.2.2.1⟩
          · exact ⟨by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp0.2.2.2.2.2,
                   by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp0.2.2.2.2.2⟩
          · exact ⟨by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp1.2.2.1,
                   by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp1.2.2.2.1⟩
          · exact ⟨by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp1.2.2.2.2.1,
                   by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp1.2.2.2.2.1⟩
          · exact ⟨by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp1.2.2.2.2.2,
                   by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp1.2.2.2.2.2⟩
          · exact ⟨by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp2.2.2.1,
                   by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp2.2.2.2.1⟩
          · exact ⟨by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp2.2.2.2.2.1,
                   by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp2.2.2.2.2.1⟩
          · exact ⟨by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp2.2.2.2.2.2,
                   by simpa [linear, pairRes, pairs3, pairI, pairJ, linPair] using hp2.2.2.2.2.2⟩
        have hfLin_eq : fLin = linProdSpecs.map fun (fi, fj, isAB) =>
            let li := linear.getD fi.val ([], [])
            let lj := linear.getD fj.val ([], [])
            pScale 5400 (pMul li.1 (if isAB then lj.2 else lj.1)) := by
          unfold fLin linProdSpecs
          rw [List.map_flatMap]
          refine List.flatMap_congr fun i hi => ?_
          rw [listRange_eq_range, List.mem_range] at hi
          rw [List.map_flatMap]
          refine List.flatMap_congr fun d hd => ?_
          rw [listRange_eq_range, List.mem_range] at hd
          have hij_lt : i + d < 9 := by omega
          simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hij_lt]
          split_ifs <;> simp
        have hidx : m.val - 1 - 12 - 6 = m.val - 19 := by omega
        have hlt51 : m.val - 19 < linProdSpecs.length := by rw [linProdSpecs_length]; omega
        rw [hidx, hfLin_eq]
        have hget : (linProdSpecs.map fun (fi, fj, isAB) =>
            pScale 5400 (pMul (linear.getD fi.val ([], [])).1
              (if isAB then (linear.getD fj.val ([], [])).2 else (linear.getD fj.val ([], [])).1))).getD
            (m.val - 19) [] =
            let spec := linProdSpecs.getD (m.val - 19) (0, 0, false)
            pScale 5400 (pMul (linear.getD spec.1.val ([], [])).1
              (if spec.2.2 then (linear.getD spec.2.1.val ([], [])).2 else (linear.getD spec.2.1.val ([], [])).1)) := by
          simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt51]
        rw [hget]
        unfold form70QF
        rw [dif_neg hm0, dif_neg hm1, dif_neg hm2]
        dsimp only [RealQuadForm.eval, RealQuadForm.scale, RealQuadForm.ofLinProd]
        rw [evalPoly2_pScale, evalPoly2_pMul]
        split_ifs
        · rw [(hlin_eval _).1, (hlin_eval _).2]; push_cast; ring
        · rw [(hlin_eval _).1, (hlin_eval _).1]; push_cast; ring

/-! ### 6. Basis matrices `basisMat` ↔ `expandPoly` ↔ `groupEntries` ↔ `BlocksPSDReal` -/

def ecol (v w : ℝ) (i a : Nat) : ℝ :=
  (if a = i then 1 else 0) +
  (if a = 0 ∧ i % 4 = 0 then -(if i / 4 = 0 then 1 else if i / 4 = 1 then v else w) else 0)

def basisMat (v w : ℝ) (sign : Int) (ij : Nat × Nat) : Big :=
  Matrix.of fun a b =>
    let val : ℝ := ecol v w ij.1 (natOfTT a) * ecol v w ij.2 (natOfTT b) +
                   (sign : ℝ) * (ecol v w ij.1 (natOfTT b) * ecol v w ij.2 (natOfTT a))
    if sign = 1 then (val : ℂ) else Complex.I * (val : ℂ)

private theorem eval_expandEntry (v w : ℝ) (indices : List (Nat × Nat)) (sign : Int) (a b : Nat) :
    evalPoly2 v w (expandEntry indices sign a b) =
      (indices.map fun (i, j) =>
        ecol v w i a * ecol v w j b + (sign : ℝ) * (ecol v w i b * ecol v w j a)).sum := by
  have hcol (i a' : Nat) :
      ((columnPoly i).map fun (idx, x) => if idx == a' then evalPoly2 v w x else 0).sum =
      ecol v w i a' := by
    unfold columnPoly ecol
    by_cases h4 : i % 4 = 0
    · have h4b : (i % 4 == 0) = true := beq_iff_eq.mpr h4
      simp only [h4b, ↓reduceIte, h4, and_true, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, evalPoly2_pOne, evalPoly2_pNeg, evalPoly2_pS]
      congr 1
      · by_cases hia : a' = i
        · subst hia; simp
        · simp [hia, beq_false_of_ne (Ne.symm hia)]
      · by_cases ha0 : a' = 0
        · subst ha0; simp [evalPoly2_pNeg, evalPoly2_pS]
        · simp [ha0, Ne.symm ha0, beq_false_of_ne (Ne.symm ha0)]
    · have h4b : (i % 4 == 0) = false := beq_false_of_ne h4
      simp only [h4b, Bool.false_eq_true, ↓reduceIte, h4, and_false, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, evalPoly2_pOne]
      by_cases hia : i = a'
      · subst hia; simp
      · have h1 : (i == a') = false := beq_false_of_ne hia
        simp [h1, hia, Ne.symm hia]
  have hpair (i j : Nat) (acc : Poly2) :
      evalPoly2 v w ((columnPoly i).foldl (fun acc1 (a', x) =>
        (columnPoly j).foldl (fun acc2 (b', y) =>
          let xy := pMul x y
          let acc3 := if a' == a && b' == b then pAdd acc2 xy else acc2
          if b' == a && a' == b then pAdd acc3 (pScale sign xy) else acc3)
        acc1) acc) =
      evalPoly2 v w acc +
        (ecol v w i a * ecol v w j b + (sign : ℝ) * (ecol v w i b * ecol v w j a)) := by
    have hinner : ∀ (xs ys : List (Nat × Poly2)) (init : Poly2),
        evalPoly2 v w (xs.foldl (fun acc1 (a', x) =>
          ys.foldl (fun acc2 (b', y) =>
            let xy := pMul x y
            let acc3 := if a' == a && b' == b then pAdd acc2 xy else acc2
            if b' == a && a' == b then pAdd acc3 (pScale sign xy) else acc3) acc1) init) =
        evalPoly2 v w init +
          ((xs.map fun (a', x) => if a' == a then evalPoly2 v w x else 0).sum *
           (ys.map fun (b', y) => if b' == b then evalPoly2 v w y else 0).sum +
           (sign : ℝ) *
           ((xs.map fun (a', x) => if a' == b then evalPoly2 v w x else 0).sum *
            (ys.map fun (b', y) => if b' == a then evalPoly2 v w y else 0).sum)) := by
      intro xs ys
      induction xs with
      | nil => intro init; simp
      | cons hx txs ihx =>
        rcases hx with ⟨a', x⟩
        intro init
        simp only [List.foldl_cons, ihx]
        have hy : ∀ (l : List (Nat × Poly2)) (acc0 : Poly2),
            evalPoly2 v w (l.foldl (fun acc2 (b', y) =>
              let xy := pMul x y
              let acc3 := if a' == a && b' == b then pAdd acc2 xy else acc2
              if b' == a && a' == b then pAdd acc3 (pScale sign xy) else acc3) acc0) =
            evalPoly2 v w acc0 +
              ((if a' == a then evalPoly2 v w x else 0) *
               (l.map fun (b', y) => if b' == b then evalPoly2 v w y else 0).sum +
               (sign : ℝ) *
               ((if a' == b then evalPoly2 v w x else 0) *
                (l.map fun (b', y) => if b' == a then evalPoly2 v w y else 0).sum)) := by
          intro l; induction l with
          | nil => intro acc0; simp
          | cons hy' tys ihy =>
            rcases hy' with ⟨b', y⟩
            intro acc0
            simp only [List.foldl_cons, ihy, List.map_cons, List.sum_cons]
            cases haa : (a' == a) <;> cases hbb : (b' == b) <;>
              cases hba : (b' == a) <;> cases hab : (a' == b) <;>
              simp [evalPoly2_pAdd, evalPoly2_pScale, evalPoly2_pMul] <;> ring
        rw [hy ys init]
        simp only [List.map_cons, List.sum_cons]; ring
    rw [hinner (columnPoly i) (columnPoly j) acc, hcol i a, hcol j b, hcol i b, hcol j a]
  unfold expandEntry
  have hgo : ∀ (l : List (Nat × Nat)) (acc : Poly2),
      evalPoly2 v w (l.foldl (fun a0 (i, j) =>
        (columnPoly i).foldl (fun acc1 (a', x) =>
          (columnPoly j).foldl (fun acc2 (b', y) =>
            let xy := pMul x y
            let acc3 := if a' == a && b' == b then pAdd acc2 xy else acc2
            if b' == a && a' == b then pAdd acc3 (pScale sign xy) else acc3)
          acc1) a0) acc) =
      evalPoly2 v w acc +
        (l.map fun (i, j) =>
          ecol v w i a * ecol v w j b + (sign : ℝ) * (ecol v w i b * ecol v w j a)).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      rcases hd with ⟨i, j⟩
      intro acc
      simp only [List.foldl_cons, ih, hpair, List.map_cons, List.sum_cons]; ring
  simpa [evalPoly2] using hgo indices []

theorem expandPoly_symm (v w : ℝ) {sign : Int} (hsign : sign = 1 ∨ sign = -1)
    (indices : List (Nat × Nat)) :
    MatPolySymm v w sign (expandPoly indices sign) := by
  intro i j hi hj
  have hget : ∀ a b, a < 9 → b < 9 →
      matGet (expandPoly indices sign) a b = expandEntry indices sign a b := by
    intro a b ha hb
    simp only [matGet, expandPoly, List.getD, List.getElem?_map,
      listRange_getElem? 9 a ha, listRange_getElem? 9 b hb, Option.map_some, Option.getD_some]
  rw [hget j i hj hi, hget i j hi hj, eval_expandEntry, eval_expandEntry]
  have hmul_sum : ∀ (l : List (Nat × Nat)) (f : Nat × Nat → ℝ),
      (sign : ℝ) * (l.map f).sum = (l.map fun x => (sign : ℝ) * f x).sum := by
    intro l f; induction l with | nil => simp | cons _ _ ih => simp [mul_add, ih]
  rw [hmul_sum]
  congr 1
  refine List.map_congr_left fun (p, q) _ => ?_
  rcases hsign with rfl | rfl <;> push_cast <;> ring

theorem matOfPoly_expandPoly_singleton (v w : ℝ) (sign : Int) (p : Nat × Nat) :
    matOfPoly v w sign (expandPoly [p] sign) = basisMat v w sign p := by
  ext a b
  have hget : matGet (expandPoly [p] sign) (natOfTT a) (natOfTT b) =
      expandEntry [p] sign (natOfTT a) (natOfTT b) := by
    simp only [matGet, expandPoly, List.getD, List.getElem?_map,
      listRange_getElem? 9 (natOfTT a) (natOfTT_lt a),
      listRange_getElem? 9 (natOfTT b) (natOfTT_lt b), Option.map_some, Option.getD_some]
  simp only [matOfPoly, basisMat, of_apply, hget, eval_expandEntry, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem matOfPoly_expandPoly_pair (v w : ℝ) (sign : Int) (p q : Nat × Nat) :
    matOfPoly v w sign (expandPoly [p, q] sign) = basisMat v w sign p + basisMat v w sign q := by
  ext a b
  have hget : matGet (expandPoly [p, q] sign) (natOfTT a) (natOfTT b) =
      expandEntry [p, q] sign (natOfTT a) (natOfTT b) := by
    simp only [matGet, expandPoly, List.getD, List.getElem?_map,
      listRange_getElem? 9 (natOfTT a) (natOfTT_lt a),
      listRange_getElem? 9 (natOfTT b) (natOfTT_lt b), Option.map_some, Option.getD_some]
  simp only [matOfPoly, basisMat, Matrix.add_apply, of_apply, hget, eval_expandEntry,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  split_ifs <;> push_cast <;> ring

private theorem valuesPoly_eval (kNum : Int) {v w : ℝ} (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    {s : T → ℝ} (hs0 : s 0 = 1) (hs1 : s 1 = v) (hs2 : s 2 = w)
    (r : Nat → ℝ) {sign : Int} (hsign : sign = 1 ∨ sign = -1)
    (indices : List (Nat × Nat)) :
    (valuesPoly kNum indices sign).length = 70 ∧
    ∀ m : Fin 70, evalPoly2 v w ((valuesPoly kNum indices sign).getD m.val []) =
      (form70QF kNum s m).eval (matOfPoly v w sign (expandPoly indices sign)) +
      (form70QF kNum s m).eval (swapConj (matOfPoly v w sign (expandPoly indices sign))) := by
  have hsym := expandPoly_symm v w hsign indices
  have hsymB : MatPolySymm v w sign (flipMatPoly (expandPoly indices sign)) := by
    intro i j hi hj
    have hget : ∀ a b, a < 9 → b < 9 →
        matGet (flipMatPoly (expandPoly indices sign)) a b =
          matGet (expandPoly indices sign) (flipIdx b) (flipIdx a) := by
      intro a b ha hb
      simp only [matGet, flipMatPoly, List.getD, List.getElem?_map,
        listRange_getElem? 9 a ha, listRange_getElem? 9 b hb, Option.map_some, Option.getD_some]
    have hfi : flipIdx i < 9 := by interval_cases i <;> decide
    have hfj : flipIdx j < 9 := by interval_cases j <;> decide
    rw [hget j i hj hi, hget i j hi hj]
    exact hsym (flipIdx j) (flipIdx i) hfj hfi
  obtain ⟨hl1, hf1⟩ := formsPoly_eval kNum hv0 hw0 hs0 hs1 hs2 hsign hsym
  obtain ⟨hl2, hf2⟩ := formsPoly_eval kNum hv0 hw0 hs0 hs1 hs2 hsign hsymB
  unfold valuesPoly
  refine ⟨by simp [List.length_zipWith, hl1, hl2], fun m => ?_⟩
  have hget : (List.zipWith pAdd (formsPoly kNum (expandPoly indices sign) sign)
      (formsPoly kNum (flipMatPoly (expandPoly indices sign)) sign)).getD m.val [] =
      pAdd ((formsPoly kNum (expandPoly indices sign) sign).getD m.val [])
           ((formsPoly kNum (flipMatPoly (expandPoly indices sign)) sign).getD m.val []) := by
    have hm1 : m.val < (formsPoly kNum (expandPoly indices sign) sign).length := by rw [hl1]; exact m.isLt
    have hm2 : m.val < (formsPoly kNum (flipMatPoly (expandPoly indices sign)) sign).length := by rw [hl2]; exact m.isLt
    simp only [List.getD, List.getElem?_zipWith, List.getElem?_eq_getElem hm1,
      List.getElem?_eq_getElem hm2, Option.getD_some]
  rw [hget, evalPoly2_pAdd, hf1 m, hf2 m, matOfPoly_flipMatPoly v w hsign hsym]

/-- Core block-PSD bridge: if a flat list `evalEntriesReal r v w (groupEntries kNum g)` satisfies
the single-block PSD condition `∀ x, 0 ≤ ∑ i j, flatToSymMat d ... x_i x_j`, then
`0 ≤ (phiQF kNum s r).eval (∑ i, x_i • basisMat v w sign (indices[i]))` for ALL `x : Fin d → ℝ`! -/
theorem groupEntries_psd_implies_phi_nonneg (kNum : Int) {v w : ℝ} (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    {s : T → ℝ} (hs0 : s 0 = 1) (hs1 : s 1 = v) (hs2 : s 2 = w)
    (r : Nat → ℝ) (g : Nat) (hg : g < 11)
    (hpsd : ∀ x : Fin (basisGroup g).2.length → ℝ,
      0 ≤ ∑ i : Fin (basisGroup g).2.length, ∑ j : Fin (basisGroup g).2.length,
        flatToSymMat (basisGroup g).2.length
          (evalEntriesReal r v w (groupEntries kNum g)) i.val j.val * x i * x j)
    (x : Fin (basisGroup g).2.length → ℝ) :
    0 ≤ (phiQF kNum s r).eval
      (∑ i : Fin (basisGroup g).2.length,
        (x i : ℂ) • basisMat v w (basisGroup g).1 ((basisGroup g).2.getD i.val (0, 0))) := by
  let sign := (basisGroup g).1
  let indices := (basisGroup g).2
  let d := indices.length
  have hsign : sign = 1 ∨ sign = -1 := by
    dsimp only [sign]; interval_cases g <;> decide
  have hphi_of_vals (ps : List (Nat × Nat)) :
      evalEntryReal r v w (polysToEntry (valuesPoly kNum ps sign)) =
        (phiQF kNum s r).eval (matOfPoly v w sign (expandPoly ps sign)) := by
    obtain ⟨hlen, hval⟩ := valuesPoly_eval kNum hv0 hw0 hs0 hs1 hs2 r hsign ps
    rw [evalEntryReal_polysToEntry, hlen]
    have hsum70 : ∀ (F : Nat → ℝ), ((List.range 70).map F).sum = ∑ m : Fin 70, F m.val := by
      intro F
      rw [Fin.sum_univ_eq_sum_range]
      have : ∀ n, ((List.range n).map F).sum = ∑ k ∈ Finset.range n, F k := by
        intro n; induction n with
        | zero => simp
        | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]
      exact this 70
    rw [hsum70]
    simp only [phiQF, RealQuadForm.eval, RealQuadForm.finSum, RealQuadForm.scale,
      RealQuadForm.add, RealQuadForm.compSwapConj]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact congrArg (r m.val * ·) (hval m)
  -- Locate entry `upperIdx d a b` inside `groupPolys kNum g`!
  have hflat_get (a b : Nat) (hab : a ≤ b) (hb : b < d) :
      (evalEntriesReal r v w (groupEntries kNum g)).getD (upperIdx d a b) 0 =
        if a = b then 2 * (phiQF kNum s r).eval (basisMat v w sign (indices.getD a (0, 0)))
        else (phiQF kNum s r).eval
               (basisMat v w sign (indices.getD a (0, 0)) + basisMat v w sign (indices.getD b (0, 0))) -
             (phiQF kNum s r).eval (basisMat v w sign (indices.getD a (0, 0))) -
             (phiQF kNum s r).eval (basisMat v w sign (indices.getD b (0, 0))) := by
    have hgp_get : (groupPolys kNum g).getD (upperIdx d a b) [] =
        let pa := indices.getD a (0, 0)
        let da := valuesPoly kNum [pa] sign
        if a = b then da.map (pScale 2)
        else
          let pb := indices.getD b (0, 0)
          let db := valuesPoly kNum [pb] sign
          List.zipWith pSub (List.zipWith pSub (valuesPoly kNum [pa, pb] sign) da) db := by
      -- Index into `flatMap` over `listRange d` where row `i` has length `d - i`!
      have hfm_get : ∀ {α : Type} (row : Nat → List α) (n i off : Nat),
          (∀ k, k < n → (row k).length = n - k) →
          i < n → off < n - i →
          ((List.range n).flatMap row)[i * n - i * (i - 1) / 2 + off]? = (row i)[off]? := by
        intro α row n i off hlen hi hoff
        -- Prove by induction on `n`? Easier: split `List.range n = List.range i ++ [i] ++ ...`!
        have hsplit : List.range n = List.range i ++ i :: (List.range (n - i - 1)).map (fun k => i + 1 + k) := by
          have h1 : ∀ k, List.range (i + 1 + k) =
              List.range (i + 1) ++ (List.range k).map (fun m => i + 1 + m) := by
            intro k; induction k with
            | zero => simp
            | succ k ih =>
              rw [show i + 1 + (k + 1) = (i + 1 + k) + 1 by omega, List.range_succ, ih,
                List.range_succ (n := k), List.map_append, List.map_singleton, List.append_assoc]
          have h1' := h1 (n - (i + 1))
          rw [Nat.add_sub_of_le (by omega)] at h1'
          rw [h1', List.range_succ, List.append_assoc]; rfl
        have hpre_len : ((List.range i).flatMap row).length = i * n - i * (i - 1) / 2 := by
          rw [List.length_flatMap]
          have hsum_range : ∀ k, k ≤ n →
              ((List.range k).map fun j => (row j).length).sum = k * n - k * (k - 1) / 2 := by
            intro k; induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hkn
              rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, ih (by omega), hlen k (by omega)]
              have hk2 : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
                cases k with
                | zero => simp
                | succ k' =>
                  have hmul : (k' + 1 + 1) * (k' + 1) = (k' + 1) * k' + 2 * (k' + 1) := by ring
                  rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
              have hle1 : k * (k - 1) / 2 ≤ k * n := by
                have : k * (k - 1) / 2 ≤ k * k := by
                  have h1 : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
                  exact (Nat.div_le_self _ _).trans h1
                exact this.trans (Nat.mul_le_mul_left k (by omega))
              have hmul' : (k + 1) * n = k * n + n := by ring
              rw [Nat.add_sub_cancel, hk2, hmul']; omega
          exact hsum_range i (by omega)
        rw [hsplit, List.flatMap_append, List.flatMap_cons]
        rw [List.getElem?_append_right (by omega), hpre_len, Nat.add_sub_cancel_left]
        rw [List.getElem?_append_left (by rw [hlen i hi]; exact hoff)]
      unfold groupPolys
      dsimp only [sign, indices, d]
      rw [listRange_eq_range]
      let diag := indices.map fun p => valuesPoly kNum [p] sign
      let row := fun i =>
        let pi := indices.getD i (0, 0)
        let di := diag.getD i []
        (listRange (d - i)).map fun off =>
          let j := i + off
          if off == 0 then di.map (pScale 2)
          else
            let pj := indices.getD j (0, 0)
            let dj := diag.getD j []
            List.zipWith pSub (List.zipWith pSub (valuesPoly kNum [pi, pj] sign) di) dj
      have hrow_len : ∀ k, k < d → (row k).length = d - k := fun k _ => by
        simp [row, listRange_eq_range]
      have hget' := hfm_get row d a (b - a) hrow_len (by omega) (by omega)
      simp only [List.getD, upperIdx]
      change ((List.range d).flatMap row)[a * d - a * (a - 1) / 2 + (b - a)]?.getD [] = _
      rw [hget']
      have hba_lt : b - a < d - a := by omega
      simp only [row, listRange_eq_range, List.getElem?_map, List.getElem?_range hba_lt,
        Option.map_some, Option.getD_some, Nat.add_sub_of_le hab]
      have hdi : diag.getD a [] = valuesPoly kNum [indices.getD a (0, 0)] sign := by
        simp [diag, List.getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : a < indices.length)]
      have hdj : diag.getD b [] = valuesPoly kNum [indices.getD b (0, 0)] sign := by
        simp [diag, List.getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : b < indices.length)]
      rw [hdi, hdj]
      by_cases heq : a = b
      · subst heq; simp only [Nat.sub_self, beq_self_eq_true, ↓reduceIte]
        rfl
      · have hne : (b - a == 0) = false := beq_false_of_ne (by omega)
        simp only [heq, hne, Bool.false_eq_true, ↓reduceIte]
        rfl
    have hidx_lt : upperIdx d a b < (groupPolys kNum g).length := by
      have hlen : (groupPolys kNum g).length = d * (d + 1) / 2 := by
        unfold groupPolys; dsimp only [sign, indices, d]
        rw [listRange_eq_range, List.length_flatMap]
        have hcongr : ∀ {α : Type} (l : List Nat) (f : Nat → List α),
            (∀ i ∈ l, (f i).length = d - i) →
            (l.map fun i => (f i).length).sum = (l.map fun i => d - i).sum := by
          intro α l f hf; congr 1; exact List.map_congr_left hf
        rw [hcongr _ _ (fun i _ => by simp only [List.length_map, listRange_eq_range, List.length_range]; rfl)]
        have hsum_tri : ∀ n, ((List.range n).map fun i => n - i).sum = n * (n + 1) / 2 := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
            rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
            have hstep : ((List.range n).map ((fun i => n + 1 - i) ∘ Nat.succ)).sum =
                ((List.range n).map fun i => n - i).sum := by
              congr 1; refine List.map_congr_left fun k _ => by simp [Function.comp_def]
            rw [hstep, ih, Nat.sub_zero]
            have : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
            rw [this, Nat.add_mul_div_left _ _ (by omega)]; omega
        exact hsum_tri d
      rw [hlen]; unfold upperIdx
      have h1 : 2 * (a * (a - 1) / 2) = a * (a - 1) := by
        cases a with | zero => rfl | succ k =>
          rcases Nat.even_mul_pred_self (k + 1) with ⟨m, hm⟩; omega
      have h2 : 2 * (d * (d + 1) / 2) = d * (d + 1) := by
        rcases Nat.even_mul_pred_self (d + 1) with ⟨m, hm⟩
        rw [Nat.add_sub_cancel, Nat.mul_comm] at hm; omega
      have h3 : a * (a - 1) ≤ a * a := Nat.mul_le_mul_left a (Nat.sub_le a 1)
      have h4 : a * (a - 1) / 2 ≤ a * d :=
        (Nat.div_le_self _ _).trans (h3.trans (Nat.mul_le_mul_left a (by omega)))
      have hda : a * (a - 1) + a = a * a := by cases a <;> simp <;> ring
      have hkey : 2 * (a * d) + 2 * b + 2 ≤ d * (d + 1) + a * (a - 1) + 2 * a := by
        have ha_le : a ≤ d := by omega
        have hsq : d - a ≤ (d - a) * (d - a) := Nat.le_mul_self (d - a)
        zify [ha_le] at hsq ⊢
        have hdaZ : (a : Int) * ((a - 1 : Nat) : Int) + (a : Int) = (a : Int) * (a : Int) := by exact_mod_cast hda
        have hbZ : (b : Int) + 1 ≤ (d : Int) := by exact_mod_cast (show b + 1 ≤ d by omega)
        nlinarith
      omega
    have hge : (evalEntriesReal r v w (groupEntries kNum g)).getD (upperIdx d a b) 0 =
        evalEntryReal r v w (polysToEntry ((groupPolys kNum g).getD (upperIdx d a b) [])) := by
      simp only [evalEntriesReal_eq_map, groupEntries, List.map_map, Function.comp_def,
        List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx_lt, Option.map_some,
        Option.getD_some]
    rw [hge, hgp_get]
    by_cases heq : a = b
    · rw [if_pos heq, if_pos heq]
      obtain ⟨hl, _⟩ := valuesPoly_eval kNum hv0 hw0 hs0 hs1 hs2 r hsign [indices.getD a (0, 0)]
      rw [evalEntryReal_polysToEntry, List.length_map, ← matOfPoly_expandPoly_singleton,
        ← hphi_of_vals [indices.getD a (0, 0)], evalEntryReal_polysToEntry, hl]
      have h2mul : ∀ (l : List Nat) (f : Nat → ℝ),
          (l.map fun k => 2 * f k).sum = 2 * (l.map f).sum := by
        intro l f; induction l with | nil => simp | cons _ _ ih => simp [mul_add, ih]
      rw [← h2mul]
      congr 1
      refine List.map_congr_left fun k hk => ?_
      rw [List.mem_range] at hk
      have hgetm : ((valuesPoly kNum [indices.getD a (0, 0)] sign).map (pScale 2)).getD k [] =
          pScale 2 ((valuesPoly kNum [indices.getD a (0, 0)] sign).getD k []) := by
        let vs := valuesPoly kNum [indices.getD a (0, 0)] sign
        have hk' : k < vs.length := by rw [hl]; exact hk
        change (vs.map (pScale 2)).getD k [] = pScale 2 (vs.getD k [])
        rw [List.getD, List.getD, List.getElem?_map, List.getElem?_eq_getElem hk']; rfl
      rw [hgetm, evalPoly2_pScale]; push_cast; ring
    · rw [if_neg heq, if_neg heq]
      let pa := indices.getD a (0, 0); let pb := indices.getD b (0, 0)
      obtain ⟨hla, _⟩ := valuesPoly_eval kNum hv0 hw0 hs0 hs1 hs2 r hsign [pa]
      obtain ⟨hlb, _⟩ := valuesPoly_eval kNum hv0 hw0 hs0 hs1 hs2 r hsign [pb]
      obtain ⟨hlab, _⟩ := valuesPoly_eval kNum hv0 hw0 hs0 hs1 hs2 r hsign [pa, pb]
      have hlen_sub : (List.zipWith pSub (List.zipWith pSub (valuesPoly kNum [pa, pb] sign)
          (valuesPoly kNum [pa] sign)) (valuesPoly kNum [pb] sign)).length = 70 := by
        simp [List.length_zipWith, hla, hlb, hlab]
      rw [evalEntryReal_polysToEntry, hlen_sub,
        ← matOfPoly_expandPoly_pair, ← matOfPoly_expandPoly_singleton (p := pa),
        ← matOfPoly_expandPoly_singleton (p := pb),
        ← hphi_of_vals [pa, pb], ← hphi_of_vals [pa], ← hphi_of_vals [pb],
        evalEntryReal_polysToEntry, evalEntryReal_polysToEntry, evalEntryReal_polysToEntry,
        hlab, hla, hlb]
      have hsub_sum : ∀ (l : List Nat) (f g h : Nat → ℝ),
          (l.map fun k => f k - g k - h k).sum = (l.map f).sum - (l.map g).sum - (l.map h).sum := by
        intro l f g h; induction l with | nil => simp | cons _ _ ih => simp [ih]; ring
      rw [← hsub_sum]
      congr 1
      refine List.map_congr_left fun k hk => ?_
      rw [List.mem_range] at hk
      have hgets : (List.zipWith pSub (List.zipWith pSub (valuesPoly kNum [pa, pb] sign)
          (valuesPoly kNum [pa] sign)) (valuesPoly kNum [pb] sign)).getD k [] =
          pSub (pSub ((valuesPoly kNum [pa, pb] sign).getD k [])
                     ((valuesPoly kNum [pa] sign).getD k []))
               ((valuesPoly kNum [pb] sign).getD k []) := by
        have hka : k < (valuesPoly kNum [pa] sign).length := by rw [hla]; exact hk
        have hkb : k < (valuesPoly kNum [pb] sign).length := by rw [hlb]; exact hk
        have hkab : k < (valuesPoly kNum [pa, pb] sign).length := by rw [hlab]; exact hk
        simp [List.getD, List.getElem?_zipWith, List.getElem?_eq_getElem hka,
          List.getElem?_eq_getElem hkb, List.getElem?_eq_getElem hkab]
      rw [hgets, evalPoly2_pSub, evalPoly2_pSub]; ring
  -- Now compare `2 * phiQF.eval (∑ x_i E_i)` directly with `hpsd x`!
  have h2eq : 2 * (phiQF kNum s r).eval
      (∑ i : Fin d, (x i : ℂ) • basisMat v w sign (indices.getD i.val (0, 0))) =
      ∑ i : Fin d, ∑ j : Fin d,
        flatToSymMat d (evalEntriesReal r v w (groupEntries kNum g)) i.val j.val * x i * x j := by
    rw [RealQuadForm.eval_linear_comb]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2
    unfold flatToSymMat
    by_cases hij : i.val ≤ j.val
    · rw [if_pos hij, hflat_get i.val j.val hij j.isLt]
      by_cases heq : i = j
      · subst heq; simp
      · have hne : i.val ≠ j.val := fun h => heq (Fin.ext h)
        simp [heq, hne]
    · rw [if_neg hij, hflat_get j.val i.val (Nat.le_of_not_ge hij) i.isLt]
      have hne : i ≠ j := fun h => hij (by simp [h])
      have hne' : j.val ≠ i.val := fun h => hij (by omega)
      simp only [hne, hne', ↓reduceIte, add_comm]
      ring
  have hnn := hpsd x
  linarith

/-! ### 7. Conjugation & Torus Symmetry Invariance of `phiQF` and Weight-Space Orthogonal Decomposition -/

private theorem form70QF_conjMat (kNum : Int) (s : T → ℝ) (m : Fin 70) (C : Big) :
    (form70QF kNum s m).eval (conjMat C) = (form70QF kNum s m).eval C := by
  unfold form70QF
  by_cases h0 : m.val = 0
  · rw [dif_pos h0]
    simp only [RealQuadForm.eval, RealQuadForm.sub, RealQuadForm.scale, traceReQF,
      RealQuadForm.ofLinProd]
    have htr : (conjMat C).trace.re = C.trace.re := by
      simp [Matrix.trace, Matrix.diag_apply, conjMat, Complex.re_sum]
    have hfrob : frobSqQF.B (conjMat C) (conjMat C) = frobSqQF.B C C := by
      change frobSqQF.eval (conjMat C) = frobSqQF.eval C
      rw [frobSqQF_eval, frobSqQF_eval]
      simp [frobSq_eq_sum, conjMat, Complex.normSq_conj]
    rw [htr, hfrob]
  · rw [dif_neg h0]
    by_cases h1 : m.val < 13
    · rw [dif_pos h1]
      change 5400 * (cofactorQF s _).eval (conjMat C) = 5400 * (cofactorQF s _).eval C
      apply congrArg (5400 * ·)
      unfold RealQuadForm.eval cofactorQF
      dsimp only
      rw [← Complex.conj_re]
      apply congrArg Complex.re
      rw [sumPerm6_conj]
      exact sumPerm6_congr fun p q a b c d => by
        unfold cofactorTerm
        split_ifs <;> simp only [map_zero, map_mul, map_div₀, map_add, map_ofNat,
          Complex.conj_ofReal, map_intCast, conjMat, of_apply, starRingEnd_self_apply]
    · rw [dif_neg h1]
      by_cases h2 : m.val < 19
      · rw [dif_pos h2]; dsimp only
        split_ifs
        · rw [pairHQF_eval, pairHQF_eval]
          congr 1
          let k : T := ⟨(m.val - 13) / 2, by omega⟩
          have hH_conj : ∀ p q : T, pairH s (conjMat C) k p q = conj (pairH s C k p q) := by
            intro p q
            simp only [pairH, Matrix.mul_apply, conjTranspose_apply, Complex.star_def, conjMat,
              of_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have hBr : ∀ u v', conj (pairB s k u v') = pairB s k u v' := by
              intro u v'; fin_cases v' <;>
                simp [pairB, pairD, eij, Complex.conj_ofReal] <;> split_ifs <;> simp
            simp only [hBr]
          unfold pairHForm pairLam
          dsimp only
          have htr : (pairH s (conjMat C) k).trace.re = (pairH s C k).trace.re := by
            simp [Matrix.trace, Matrix.diag_apply, hH_conj, Complex.re_sum]
          have hfrob : frobSq (pairH s (conjMat C) k) = frobSq (pairH s C k) := by
            simp [frobSq_eq_sum, hH_conj, Complex.normSq_conj]
          have h00 : (pairH s (conjMat C) k 0 0).re = (pairH s C k 0 0).re := by
            simp [hH_conj]
          have h11 : (pairH s (conjMat C) k 1 1).re = (pairH s C k 1 1).re := by
            simp [hH_conj]
          have h0212 : Complex.normSq (pairH s (conjMat C) k 0 2 - conj (pairH s (conjMat C) k 1 2)) =
              Complex.normSq (pairH s C k 0 2 - conj (pairH s C k 1 2)) := by
            rw [hH_conj 0 2, hH_conj 1 2, ← Complex.normSq_conj (pairH s C k 0 2 - conj (pairH s C k 1 2))]
            simp
          rw [htr, hfrob, h00, h11, h0212]
        · rw [pairMinorQF_eval, pairMinorQF_eval]
          simp [pairMinor, conjMat, Complex.normSq_conj]
      · rw [dif_neg h2]; dsimp only
        have hlin (q : Fin 9) : linPair s (conjMat C) q = linPair s C q := by
          have hU (k : T) : pairU0 (conjMat C) k = pairU0 C k := by simp [pairU0, conjMat]
          have hV (k : T) : pairV0 (conjMat C) k = pairV0 C k := by simp [pairV0, conjMat]
          have hG (k : T) : pairG0 s (conjMat C) k = pairG0 s C k := by
            unfold pairG0
            rw [← Complex.conj_re (star (pairD s k) ⬝ᵥ (C *ᵥ pairD s k))]
            congr 1
            simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, conjMat, of_apply,
              map_sum, map_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have hDr : ∀ u, conj (pairD s k u) = pairD s k u := fun u => by
              simp [pairD, eij, Complex.conj_ofReal]; split_ifs <;> simp
            simp only [hDr]
          have hL (k : T) : pairL s (conjMat C) k = pairL s C k := by
            simp [pairL, hG, hU, hV]
          fin_cases q <;> simp [linPair, hU, hV, hG, hL]
        simp [RealQuadForm.eval, RealQuadForm.scale, RealQuadForm.ofLinProd, hlin]

theorem phiQF_conjMat (kNum : Int) (s : T → ℝ) (r : Nat → ℝ) (C : Big) :
    (phiQF kNum s r).eval (conjMat C) = (phiQF kNum s r).eval C := by
  simp only [phiQF, RealQuadForm.eval, RealQuadForm.finSum, RealQuadForm.scale,
    RealQuadForm.add, RealQuadForm.compSwapConj, swapConj_conjMat]
  refine Finset.sum_congr rfl fun m _ => congrArg (r m.val * ·) ?_
  exact congrArg₂ (· + ·) (form70QF_conjMat kNum s m C) (form70QF_conjMat kNum s m (swapConj C))

private theorem form70QF_diagConj (kNum : Int) (s : T → ℝ) (θ : T → ℝ) (m : Fin 70) (C : Big) :
    (form70QF kNum s m).eval (diagConj θ C) = (form70QF kNum s m).eval C := by
  have hexp_normSq (x : ℝ) : Complex.normSq (Complex.exp (Complex.I * (x : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hdiag_phase (p : T × T) : diagConj θ C p p = C p p := by
    simp [diagConj]
  unfold form70QF
  by_cases h0 : m.val = 0
  · rw [dif_pos h0]
    simp only [RealQuadForm.eval, RealQuadForm.sub, RealQuadForm.scale, traceReQF,
      RealQuadForm.ofLinProd]
    have htr : (diagConj θ C).trace.re = C.trace.re := by
      simp [Matrix.trace, Matrix.diag_apply, hdiag_phase]
    have hfrob : frobSqQF.B (diagConj θ C) (diagConj θ C) = frobSqQF.B C C := by
      change frobSqQF.eval (diagConj θ C) = frobSqQF.eval C
      rw [frobSqQF_eval, frobSqQF_eval, frobSq_eq_sum, frobSq_eq_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp only [diagConj, of_apply, Complex.normSq_mul]
      rw [hexp_normSq, one_mul]
    rw [htr, hfrob]
  · rw [dif_neg h0]
    by_cases h1 : m.val < 13
    · rw [dif_pos h1]
      change 5400 * (cofactorQF s _).eval (diagConj θ C) = 5400 * (cofactorQF s _).eval C
      apply congrArg (5400 * ·)
      unfold RealQuadForm.eval cofactorQF
      dsimp only
      apply congrArg Complex.re
      refine sumPerm6_congr fun p q a b c d => ?_
      unfold cofactorTerm
      by_cases hs : same (a, b, q 0) (c, d, p 0)
      · rw [if_pos hs, if_pos hs]
        have hsum_same : θ a + θ b + θ (q 0) = θ c + θ d + θ (p 0) := by
          have hexp (t : Triple) : θ t.1 + θ t.2.1 + θ t.2.2 =
              (exponent 0 t : ℝ) * θ 0 + (exponent 1 t : ℝ) * θ 1 + (exponent 2 t : ℝ) * θ 2 := by
            rcases t with ⟨t1, t2, t3⟩
            fin_cases t1 <;> fin_cases t2 <;> fin_cases t3 <;>
              simp [exponent] <;> ring
          rw [hexp (a, b, q 0), hexp (c, d, p 0), hs.1, hs.2.1, hs.2.2]
        have hsum_perm (σ : Equiv.Perm T) : θ (σ 0) + θ (σ 1) + θ (σ 2) = θ 0 + θ 1 + θ 2 := by
          simpa [Fin.sum_univ_three] using Equiv.sum_comp σ θ
        have hphase_zero :
            (θ a - θ (q 1) - θ c + θ (p 1)) + (θ b - θ (q 2) - θ d + θ (p 2)) = 0 := by
          have hp := hsum_perm p; have hq := hsum_perm q; linarith
        have hprod_eq :
            diagConj θ C (a, q 1) (c, p 1) * diagConj θ C (b, q 2) (d, p 2) =
            C (a, q 1) (c, p 1) * C (b, q 2) (d, p 2) := by
          simp only [diagConj, of_apply]
          calc _ = (Complex.exp (Complex.I * ((θ a - θ (q 1) - θ c + θ (p 1) : ℝ) : ℂ)) *
                    Complex.exp (Complex.I * ((θ b - θ (q 2) - θ d + θ (p 2) : ℝ) : ℂ))) *
                   (C (a, q 1) (c, p 1) * C (b, q 2) (d, p 2)) := by ring
            _ = Complex.exp (Complex.I * (((θ a - θ (q 1) - θ c + θ (p 1)) +
                  (θ b - θ (q 2) - θ d + θ (p 2)) : ℝ) : ℂ)) *
                  (C (a, q 1) (c, p 1) * C (b, q 2) (d, p 2)) := by
                rw [← Complex.exp_add]; congr 2; push_cast; ring
            _ = _ := by rw [hphase_zero]; simp
        rw [hprod_eq]
      · rw [if_neg hs, if_neg hs]
    · rw [dif_neg h1]
      by_cases h2 : m.val < 19
      · rw [dif_pos h2]; dsimp only
        split_ifs
        · rw [pairHQF_eval, pairHQF_eval]
          congr 1
          let k : T := ⟨(m.val - 13) / 2, by omega⟩
          let i := pairI k; let j := pairJ k
          let φ : ℝ := θ i - θ j
          let phase (c : T) : ℝ := match c with | 0 => φ | 1 => -φ | 2 => 0
          have hH_phase : ∀ p q : T,
              pairH s (diagConj θ C) k p q =
                Complex.exp (Complex.I * ((phase p - phase q : ℝ) : ℂ)) * pairH s C k p q := by
            intro p q
            have hB : ∀ M : Big, pairH s M k p q = ∑ x : T × T, ∑ y : T × T,
                conj (pairB s k x p) * M x y * pairB s k y q := fun M => by
              simp only [pairH, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
                Finset.sum_mul, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
            rw [hB, hB, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            -- Whenever `pairB s k x p ≠ 0`, `θ x.1 - θ x.2 = phase p`!
            have hsupp (z : T × T) (c : T) (h : pairB s k z c ≠ 0) :
                θ z.1 - θ z.2 = phase c := by
              fin_cases c
              · have : z = (i, j) := by
                  by_contra hne; apply h; simp [pairB, eij, hne, i, j]
                subst this; simp [phase, φ]
              · have : z = (j, i) := by
                  by_contra hne; apply h; simp [pairB, eij, hne, i, j]
                subst this; simp [phase, φ]
              · have : z = (i, i) ∨ z = (j, j) := by
                  by_contra hne; push Not at hne; apply h
                  simp [pairB, pairD, eij, hne.1, hne.2, i, j]
                rcases this with rfl | rfl <;> simp [phase]
            by_cases hx : pairB s k x p = 0
            · simp [hx]
            · by_cases hy : pairB s k y q = 0
              · simp [hy]
              · have hxp := hsupp x p hx
                have hyq := hsupp y q hy
                simp only [diagConj, of_apply]
                have hexp_eq : (θ x.1 - θ x.2 - θ y.1 + θ y.2 : ℝ) = phase p - phase q := by
                  linarith
                rw [hexp_eq]; ring
          unfold pairHForm pairLam
          dsimp only
          have htr : (pairH s (diagConj θ C) k).trace.re = (pairH s C k).trace.re := by
            simp [Matrix.trace, Matrix.diag_apply, hH_phase]
          have hfrob : frobSq (pairH s (diagConj θ C) k) = frobSq (pairH s C k) := by
            simp only [frobSq_eq_sum, hH_phase, Complex.normSq_mul, hexp_normSq, one_mul]
          have h00 : (pairH s (diagConj θ C) k 0 0).re = (pairH s C k 0 0).re := by
            simp [hH_phase]
          have h11 : (pairH s (diagConj θ C) k 1 1).re = (pairH s C k 1 1).re := by
            simp [hH_phase]
          have h0212 : Complex.normSq (pairH s (diagConj θ C) k 0 2 - conj (pairH s (diagConj θ C) k 1 2)) =
              Complex.normSq (pairH s C k 0 2 - conj (pairH s C k 1 2)) := by
            rw [hH_phase 0 2, hH_phase 1 2]
            simp only [phase, sub_zero, map_mul, map_neg, ← Complex.exp_conj, Complex.conj_I,
              Complex.conj_ofReal, Complex.ofReal_neg]
            have hfact : Complex.exp (Complex.I * (φ : ℂ)) * pairH s C k 0 2 -
                Complex.exp (-Complex.I * -(φ : ℂ)) * conj (pairH s C k 1 2) =
                Complex.exp (Complex.I * (φ : ℂ)) * (pairH s C k 0 2 - conj (pairH s C k 1 2)) := by
              rw [show -Complex.I * -(φ : ℂ) = Complex.I * (φ : ℂ) by ring]; ring
            rw [hfact, Complex.normSq_mul, hexp_normSq, one_mul]
          rw [htr, hfrob, h00, h11, h0212]
        · rw [pairMinorQF_eval, pairMinorQF_eval]
          simp only [pairMinor, hdiag_phase]
          simp only [diagConj, of_apply, Complex.normSq_mul]
          rw [hexp_normSq, one_mul]
      · rw [dif_neg h2]; dsimp only
        have hlin (q : Fin 9) : linPair s (diagConj θ C) q = linPair s C q := by
          have hU (k : T) : pairU0 (diagConj θ C) k = pairU0 C k := by simp [pairU0, hdiag_phase]
          have hV (k : T) : pairV0 (diagConj θ C) k = pairV0 C k := by simp [pairV0, hdiag_phase]
          have hG (k : T) : pairG0 s (diagConj θ C) k = pairG0 s C k := by
            unfold pairG0; congr 1
            simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases hx : pairD s k x = 0
            · simp [hx]
            · by_cases hy : pairD s k y = 0
              · simp [hy]
              · have hx_eq : x.1 = x.2 := by
                  by_contra hne; apply hx; simp [pairD, eij]; split_ifs <;> simp_all
                have hy_eq : y.1 = y.2 := by
                  by_contra hne; apply hy; simp [pairD, eij]; split_ifs <;> simp_all
                simp [diagConj, hx_eq, hy_eq]
          have hL (k : T) : pairL s (diagConj θ C) k = pairL s C k := by
            simp [pairL, hG, hU, hV]
          fin_cases q <;> simp [linPair, hU, hV, hG, hL]
        simp [RealQuadForm.eval, RealQuadForm.scale, RealQuadForm.ofLinProd, hlin]

theorem phiQF_diagConj (kNum : Int) (s : T → ℝ) (r : Nat → ℝ) (θ : T → ℝ) (C : Big) :
    (phiQF kNum s r).eval (diagConj θ C) = (phiQF kNum s r).eval C := by
  simp only [phiQF, RealQuadForm.eval, RealQuadForm.finSum, RealQuadForm.scale,
    RealQuadForm.add, RealQuadForm.compSwapConj, swapConj_diagConj]
  refine Finset.sum_congr rfl fun m _ => congrArg (r m.val * ·) ?_
  exact congrArg₂ (· + ·) (form70QF_diagConj kNum s θ m C) (form70QF_diagConj kNum s θ m (swapConj C))

/-- The integer torus weight `k_g ∈ ℤ³` for each of the 10 real basis groups `G0..G9`. -/
def groupKey : Fin 10 → T → Int
  | 0 => ![0, 0, 0]
  | 1 => ![0, 1, -1]
  | 2 => ![2, -2, 0]
  | 3 => ![1, -1, 0]
  | 4 => ![1, -2, 1]
  | 5 => ![2, -1, -1]
  | 6 => ![1, 0, -1]
  | 7 => ![2, 0, -2]
  | 8 => ![1, 1, -2]
  | 9 => ![0, 2, -2]

def idxWeight (p : Nat) (t : T) : Int :=
  let a := p / 3 % 3; let b := p % 3
  (if t.val = a then 1 else 0) - (if t.val = b then 1 else 0)

def pairWeight (ij : Nat × Nat) (t : T) : Int :=
  idxWeight ij.1 t - idxWeight ij.2 t

/-- Orientation sign `σ(i, j) ∈ {+1, -1}` so that `pairWeight (i, j) = σ(i, j) * groupKey g`. -/
def pairSign (g : Fin 10) (ij : Nat × Nat) : Int :=
  if pairWeight ij 0 = groupKey g 0 ∧ pairWeight ij 1 = groupKey g 1 ∧
     pairWeight ij 2 = groupKey g 2 then 1 else -1

private theorem pairWeight_eq_pairSign_groupKey (g : Fin 10) :
    ∀ p ∈ (basisGroup g.val).2, ∀ t : T,
      pairWeight p t = pairSign g p * groupKey g t := by
  revert g; decide

private theorem groupKey_distinct_mod9 (g1 g2 : Fin 10) (hne : g1 ≠ g2) :
    (∃ t : T, groupKey g1 t + groupKey g2 t ≠ 0 ∧ -4 ≤ groupKey g1 t + groupKey g2 t ∧
      groupKey g1 t + groupKey g2 t ≤ 4) ∧
    (∃ t : T, groupKey g1 t - groupKey g2 t ≠ 0 ∧ -4 ≤ groupKey g1 t - groupKey g2 t ∧
      groupKey g1 t - groupKey g2 t ≤ 4) := by
  revert g1 g2 hne; decide

private theorem groupKey_nonzero_coord (g : Fin 10) (hg : g ≠ 0) :
    ∃ t : T, groupKey g t ≠ 0 := by
  revert g hg; decide

private theorem basisGroup_bounds (g : Fin 10) :
    ∀ p ∈ (basisGroup g.val).2, 1 ≤ p.1 ∧ p.1 < 9 ∧ 1 ≤ p.2 ∧ p.2 < 9 := by
  revert g; decide

private theorem phase_of_ecol_ne_zero (v w : ℝ) (θ : T → ℝ) (q : T × T) {n : Nat}
    (hn1 : 1 ≤ n) (hn9 : n < 9) (h : ecol v w n (natOfTT q) ≠ 0) :
    θ q.1 - θ q.2 = ∑ t : T, (idxWeight n t : ℝ) * θ t := by
  have hcase : natOfTT q = n ∨ (natOfTT q = 0 ∧ n % 4 = 0) := by
    by_contra hno
    push Not at hno
    apply h
    by_cases hq0 : natOfTT q = 0
    · have hn0 : 0 ≠ n := by omega
      simp [ecol, hq0, hn0, hno.2 hq0]
    · simp [ecol, hno.1, hq0]
  rcases hcase with hq | ⟨hq0, h4⟩
  · have hq_eq : q = ttOfNat n := by rw [← ttOfNat_natOfTT q, hq]
    subst hq_eq
    have h2 : ∀ h, (⟨2, h⟩ : T) = 2 := fun _ => rfl
    interval_cases n <;>
      (simp only [ttOfNat, idxWeight, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, h2];
       norm_num; try ring)
  · have hq_eq : q = (0, 0) := by rw [← ttOfNat_natOfTT q, hq0]; rfl
    subst hq_eq
    interval_cases n <;>
      first
      | omega
      | (simp only [idxWeight, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two];
         norm_num; try ring)

/-- Action of `diagConj θ` on `basisMat v w 1 p` (`p ∈ basisGroup g`)! -/
private theorem diagConj_basisMat_pos (v w : ℝ) (g : Fin 10) {p : Nat × Nat}
    (hp : p ∈ (basisGroup g.val).2) (θ : T → ℝ) :
    let α : ℝ := ∑ t : T, (groupKey g t : ℝ) * θ t
    diagConj θ (basisMat v w 1 p) =
      (Real.cos α : ℂ) • basisMat v w 1 p +
      (((pairSign g p : ℝ) * Real.sin α : ℝ) : ℂ) • basisMat v w (-1) p := by
  intro α
  obtain ⟨hp1l, hp1u, hp2l, hp2u⟩ := basisGroup_bounds g p hp
  have hpw := pairWeight_eq_pairSign_groupKey g p hp
  have hps : pairSign g p = 1 ∨ pairSign g p = -1 := by
    unfold pairSign; split_ifs <;> simp
  have hσ_mul : ∑ t : T, (pairWeight p t : ℝ) * θ t = (pairSign g p : ℝ) * α := by
    dsimp only [α]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hpw t]; push_cast; ring
  ext a b
  set A : ℝ := ecol v w p.1 (natOfTT a) * ecol v w p.2 (natOfTT b)
  set B : ℝ := ecol v w p.1 (natOfTT b) * ecol v w p.2 (natOfTT a)
  set φ : ℝ := θ a.1 - θ a.2 - θ b.1 + θ b.2
  have hA_term : Complex.exp (Complex.I * (φ : ℂ)) * (A : ℂ) =
      ((Real.cos α : ℂ) + Complex.I * ((pairSign g p : ℝ) * Real.sin α : ℂ)) * (A : ℂ) := by
    by_cases hA : A = 0
    · simp [hA]
    · have ha1 : ecol v w p.1 (natOfTT a) ≠ 0 := left_ne_zero_of_mul hA
      have hb2 : ecol v w p.2 (natOfTT b) ≠ 0 := right_ne_zero_of_mul hA
      have h1 := phase_of_ecol_ne_zero v w θ a hp1l hp1u ha1
      have h2 := phase_of_ecol_ne_zero v w θ b hp2l hp2u hb2
      have hφ : φ = (pairSign g p : ℝ) * α := by
        rw [← hσ_mul]
        have : φ = (θ a.1 - θ a.2) - (θ b.1 - θ b.2) := by dsimp [φ]; ring
        rw [this, h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [pairWeight]; ring
      rw [hφ, mul_comm Complex.I, Complex.exp_mul_I]
      rcases hps with h1' | h1' <;> rw [h1'] <;>
        (simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Complex.ofReal_neg,
          Complex.ofReal_one, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]; ring)
  have hB_term : Complex.exp (Complex.I * (φ : ℂ)) * (B : ℂ) =
      ((Real.cos α : ℂ) - Complex.I * ((pairSign g p : ℝ) * Real.sin α : ℂ)) * (B : ℂ) := by
    by_cases hB : B = 0
    · simp [hB]
    · have hb1 : ecol v w p.1 (natOfTT b) ≠ 0 := left_ne_zero_of_mul hB
      have ha2 : ecol v w p.2 (natOfTT a) ≠ 0 := right_ne_zero_of_mul hB
      have h1 := phase_of_ecol_ne_zero v w θ b hp1l hp1u hb1
      have h2 := phase_of_ecol_ne_zero v w θ a hp2l hp2u ha2
      have hφ : φ = -((pairSign g p : ℝ) * α) := by
        rw [← hσ_mul]
        have : φ = -((θ b.1 - θ b.2) - (θ a.1 - θ a.2)) := by dsimp [φ]; ring
        rw [this, h1, h2, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [pairWeight]; ring
      rw [hφ, mul_comm Complex.I, Complex.exp_mul_I]
      rcases hps with h1' | h1' <;> rw [h1'] <;>
        (simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, neg_neg, Complex.ofReal_neg,
          Complex.ofReal_one, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]; ring)
  have h_goal : Complex.exp (Complex.I * (φ : ℂ)) * ((A + B : ℝ) : ℂ) =
      (Real.cos α : ℂ) * ((A + B : ℝ) : ℂ) +
      (((pairSign g p : ℝ) * Real.sin α : ℝ) : ℂ) * (Complex.I * ((A + -B : ℝ) : ℂ)) := by
    rw [Complex.ofReal_add A B, mul_add, hA_term, hB_term]
    rw [Complex.ofReal_add A (-B), Complex.ofReal_neg B, Complex.ofReal_mul (pairSign g p : ℝ) (Real.sin α)]
    ring
  simpa only [diagConj, basisMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
    ↓reduceIte, show (-1 : Int) ≠ 1 by decide, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul] using h_goal

/-- Action of `diagConj θ` on `basisMat v w (-1) p` (`p ∈ basisGroup g`)! -/
private theorem diagConj_basisMat_neg (v w : ℝ) (g : Fin 10) {p : Nat × Nat}
    (hp : p ∈ (basisGroup g.val).2) (θ : T → ℝ) :
    let α : ℝ := ∑ t : T, (groupKey g t : ℝ) * θ t
    diagConj θ (basisMat v w (-1) p) =
      (Real.cos α : ℂ) • basisMat v w (-1) p +
      ((-(pairSign g p : ℝ) * Real.sin α : ℝ) : ℂ) • basisMat v w 1 p := by
  intro α
  obtain ⟨hp1l, hp1u, hp2l, hp2u⟩ := basisGroup_bounds g p hp
  have hpw := pairWeight_eq_pairSign_groupKey g p hp
  have hps : pairSign g p = 1 ∨ pairSign g p = -1 := by
    unfold pairSign; split_ifs <;> simp
  have hσ_mul : ∑ t : T, (pairWeight p t : ℝ) * θ t = (pairSign g p : ℝ) * α := by
    dsimp only [α]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hpw t]; push_cast; ring
  ext a b
  set A : ℝ := ecol v w p.1 (natOfTT a) * ecol v w p.2 (natOfTT b)
  set B : ℝ := ecol v w p.1 (natOfTT b) * ecol v w p.2 (natOfTT a)
  set φ : ℝ := θ a.1 - θ a.2 - θ b.1 + θ b.2
  have hA_term : Complex.exp (Complex.I * (φ : ℂ)) * (A : ℂ) =
      ((Real.cos α : ℂ) + Complex.I * ((pairSign g p : ℝ) * Real.sin α : ℂ)) * (A : ℂ) := by
    by_cases hA : A = 0
    · simp [hA]
    · have ha1 : ecol v w p.1 (natOfTT a) ≠ 0 := left_ne_zero_of_mul hA
      have hb2 : ecol v w p.2 (natOfTT b) ≠ 0 := right_ne_zero_of_mul hA
      have h1 := phase_of_ecol_ne_zero v w θ a hp1l hp1u ha1
      have h2 := phase_of_ecol_ne_zero v w θ b hp2l hp2u hb2
      have hφ : φ = (pairSign g p : ℝ) * α := by
        rw [← hσ_mul]
        have : φ = (θ a.1 - θ a.2) - (θ b.1 - θ b.2) := by dsimp [φ]; ring
        rw [this, h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [pairWeight]; ring
      rw [hφ, mul_comm Complex.I, Complex.exp_mul_I]
      rcases hps with h1' | h1' <;> rw [h1'] <;>
        (simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Complex.ofReal_neg,
          Complex.ofReal_one, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]; ring)
  have hB_term : Complex.exp (Complex.I * (φ : ℂ)) * (B : ℂ) =
      ((Real.cos α : ℂ) - Complex.I * ((pairSign g p : ℝ) * Real.sin α : ℂ)) * (B : ℂ) := by
    by_cases hB : B = 0
    · simp [hB]
    · have hb1 : ecol v w p.1 (natOfTT b) ≠ 0 := left_ne_zero_of_mul hB
      have ha2 : ecol v w p.2 (natOfTT a) ≠ 0 := right_ne_zero_of_mul hB
      have h1 := phase_of_ecol_ne_zero v w θ b hp1l hp1u hb1
      have h2 := phase_of_ecol_ne_zero v w θ a hp2l hp2u ha2
      have hφ : φ = -((pairSign g p : ℝ) * α) := by
        rw [← hσ_mul]
        have : φ = -((θ b.1 - θ b.2) - (θ a.1 - θ a.2)) := by dsimp [φ]; ring
        rw [this, h1, h2, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [pairWeight]; ring
      rw [hφ, mul_comm Complex.I, Complex.exp_mul_I]
      rcases hps with h1' | h1' <;> rw [h1'] <;>
        (simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, neg_neg, Complex.ofReal_neg,
          Complex.ofReal_one, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]; ring)
  have h_goal : Complex.exp (Complex.I * (φ : ℂ)) * (Complex.I * ((A + -B : ℝ) : ℂ)) =
      (Real.cos α : ℂ) * (Complex.I * ((A + -B : ℝ) : ℂ)) +
      ((-(pairSign g p : ℝ) * Real.sin α : ℝ) : ℂ) * ((A + B : ℝ) : ℂ) := by
    rw [Complex.ofReal_add A (-B), Complex.ofReal_neg B, mul_add, mul_neg]
    have h1 : Complex.exp (Complex.I * (φ : ℂ)) * (Complex.I * (A : ℂ)) =
        Complex.I * (Complex.exp (Complex.I * (φ : ℂ)) * (A : ℂ)) := by ring
    have h2 : Complex.exp (Complex.I * (φ : ℂ)) * -(Complex.I * (B : ℂ)) =
        -Complex.I * (Complex.exp (Complex.I * (φ : ℂ)) * (B : ℂ)) := by ring
    rw [mul_add, h1, h2, hA_term, hB_term, Complex.ofReal_add A B,
      Complex.ofReal_mul (-(pairSign g p : ℝ)) (Real.sin α), Complex.ofReal_neg (pairSign g p : ℝ)]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (((pairSign g p : ℝ) : ℂ) * (Real.sin α : ℂ) * ((A : ℂ) + (B : ℂ))) * hI2
  simpa only [diagConj, basisMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
    ↓reduceIte, show (-1 : Int) ≠ 1 by decide, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul] using h_goal

private theorem sum_cos_fin9_zero {k : T → Int}
    (hk : ∃ t : T, k t ≠ 0 ∧ -4 ≤ k t ∧ k t ≤ 4) :
    ∑ m : T → Fin 9,
      Real.cos (∑ t : T, (k t : ℝ) * (2 * Real.pi / 9 * ((m t).val : ℝ))) = 0 := by
  have hexp_sum : ∑ m : T → Fin 9,
      Complex.exp (Complex.I * ((∑ t : T, (k t : ℝ) * (2 * Real.pi / 9 * ((m t).val : ℝ)) : ℝ) : ℂ)) = 0 := by
    have hprod : ∑ m : T → Fin 9,
        Complex.exp (Complex.I * ((∑ t : T, (k t : ℝ) * (2 * Real.pi / 9 * ((m t).val : ℝ)) : ℝ) : ℂ)) =
        ∏ t : T, ∑ n : Fin 9,
          Complex.exp (Complex.I * (((k t : ℝ) * (2 * Real.pi / 9 * (n.val : ℝ)) : ℝ) : ℂ)) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Complex.exp_sum]
      congr 1; push_cast; rw [Finset.mul_sum]
    rw [hprod]
    obtain ⟨t0, hkt0, hlo, hhi⟩ := hk
    refine Finset.prod_eq_zero (Finset.mem_univ t0) ?_
    let ω : ℂ := Complex.exp (Complex.I * (((k t0 : ℝ) * (2 * Real.pi / 9) : ℝ) : ℂ))
    have hω_pow (n : Nat) :
        Complex.exp (Complex.I * (((k t0 : ℝ) * (2 * Real.pi / 9 * (n : ℝ)) : ℝ) : ℂ)) = ω ^ n := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hω9 : ω ^ 9 = 1 := by
      rw [← hω_pow 9]
      have harg : Complex.I * (((k t0 : ℝ) * (2 * Real.pi / 9 * ((9 : Nat) : ℝ)) : ℝ) : ℂ) =
          (k t0 : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (k t0)
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hre : (k t0 : ℝ) * (2 * Real.pi / 9) = (m : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hm
        simp [Complex.mul_im] at him
        linarith
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hkm : (k t0 : ℝ) = 9 * (m : ℝ) := by
        have : ((k t0 : ℝ) / 9) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) := by linarith
        have := mul_right_cancel₀ h2pi this
        linarith
      have hkm_int : k t0 = 9 * m := by exact_mod_cast hkm
      omega
    have hgeom : (ω - 1) * ∑ n : Fin 9, ω ^ n.val = ω ^ 9 - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun n => ω ^ n)]
      have h := mul_geom_sum ω 9
      simpa [mul_comm] using h
    have hzero : (ω - 1) * ∑ n : Fin 9, ω ^ n.val = 0 := by rw [hgeom, hω9, sub_self]
    have hsum0 : ∑ n : Fin 9, ω ^ n.val = 0 := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hω_ne1)
    convert hsum0 using 2 with n
    exact hω_pow n.val
  have hre := congrArg Complex.re hexp_sum
  rw [Complex.re_sum, Complex.zero_re] at hre
  refine Eq.trans ?_ hre
  refine Finset.sum_congr rfl fun m _ => ?_
  symm
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero]
  ring

private theorem phiQF_orthog_groups (kNum : Int) (s : T → ℝ) (r : Nat → ℝ) (v w : ℝ)
    {g1 g2 : Fin 10} (hne : g1 ≠ g2)
    (X1 : Big) (hX1_conj : conjMat X1 = X1 ∨ conjMat X1 = -X1)
    (X1' : Big) (hX1'_conj : conjMat X1' = -X1' ∨ conjMat X1' = X1')
    (hX1_opp : (conjMat X1 = X1 ∧ conjMat X1' = -X1') ∨ (conjMat X1 = -X1 ∧ conjMat X1' = X1'))
    (hX1_rot : ∀ θ : T → ℝ,
      let α := ∑ t : T, (groupKey g1 t : ℝ) * θ t
      diagConj θ X1 = (Real.cos α : ℂ) • X1 + (Real.sin α : ℂ) • X1')
    (X2 : Big) (X2' : Big)
    (hX2_opp : (conjMat X2 = X2 ∧ conjMat X2' = -X2') ∨ (conjMat X2 = -X2 ∧ conjMat X2' = X2'))
    (hX2_rot : ∀ θ : T → ℝ,
      let α := ∑ t : T, (groupKey g2 t : ℝ) * θ t
      diagConj θ X2 = (Real.cos α : ℂ) • X2 + (Real.sin α : ℂ) • X2')
    (hsame_parity : (conjMat X1 = X1 ∧ conjMat X2 = X2) ∨ (conjMat X1 = -X1 ∧ conjMat X2 = -X2)) :
    (phiQF kNum s r).B X1 X2 = 0 := by
  let q := phiQF kNum s r
  by_cases hX1_0 : X1 = 0
  · subst hX1_0; exact q.zero_left X2
  by_cases hX2_0 : X2 = 0
  · subst hX2_0; exact q.zero_right X1
  have hB_conj : ∀ A B : Big, q.B (conjMat A) (conjMat B) = q.B A B :=
    q.B_eq_of_eval_eq conjMat (fun A B => by ext p q'; simp [conjMat]) (phiQF_conjMat kNum s r)
  have hB_diag (θ : T → ℝ) : ∀ A B : Big, q.B (diagConj θ A) (diagConj θ B) = q.B A B :=
    q.B_eq_of_eval_eq (diagConj θ) (fun A B => by ext p q'; simp [diagConj, mul_add]) (phiQF_diagConj kNum s r θ)
  have hne_neg : ∀ M : Big, M ≠ 0 → conjMat M = M → conjMat M = -M → False := by
    intro M hM hp hn
    apply hM; ext p q'
    have := congrFun (congrFun (hp.symm.trans hn) p) q'
    simp only [Matrix.neg_apply] at this
    exact CharZero.eq_neg_self_iff.mp this
  have hcross1 : q.B X1 X2' = 0 := by
    have h := hB_conj X1 X2'
    rcases hsame_parity with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h2' : conjMat X2' = -X2' := by
        rcases hX2_opp with ⟨_, h'⟩ | ⟨hneg, _⟩
        · exact h'
        · exact False.elim (hne_neg X2 hX2_0 h2 hneg)
      rw [h1, h2', q.neg_right] at h; linarith
    · have h2' : conjMat X2' = X2' := by
        rcases hX2_opp with ⟨hpos, _⟩ | ⟨_, h'⟩
        · exact False.elim (hne_neg X2 hX2_0 hpos h2)
        · exact h'
      rw [h1, h2', q.neg_left] at h; linarith
  have hcross2 : q.B X1' X2 = 0 := by
    have h := hB_conj X1' X2
    rcases hsame_parity with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : conjMat X1' = -X1' := by
        rcases hX1_opp with ⟨_, h'⟩ | ⟨hneg, _⟩
        · exact h'
        · exact False.elim (hne_neg X1 hX1_0 h1 hneg)
      rw [h1', h2, q.neg_left] at h; linarith
    · have h1' : conjMat X1' = X1' := by
        rcases hX1_opp with ⟨hpos, _⟩ | ⟨_, h'⟩
        · exact False.elim (hne_neg X1 hX1_0 hpos h1)
        · exact h'
      rw [h1', h2, q.neg_right] at h; linarith
  have hstep (θ : T → ℝ) :
      q.B X1 X2 =
        Real.cos (∑ t : T, (groupKey g1 t : ℝ) * θ t) * Real.cos (∑ t : T, (groupKey g2 t : ℝ) * θ t) * q.B X1 X2 +
        Real.sin (∑ t : T, (groupKey g1 t : ℝ) * θ t) * Real.sin (∑ t : T, (groupKey g2 t : ℝ) * θ t) * q.B X1' X2' := by
    have h := (hB_diag θ X1 X2).symm
    rw [hX1_rot θ, hX2_rot θ, q.add_left, q.add_right, q.add_right,
      q.smul_left, q.smul_left, q.smul_left, q.smul_left,
      q.smul_right, q.smul_right, q.smul_right, q.smul_right,
      hcross1, hcross2] at h
    linarith
  -- Average over `m : T → Fin 9`!
  let θm (m : T → Fin 9) : T → ℝ := fun t => 2 * Real.pi / 9 * ((m t).val : ℝ)
  have havg : ∑ m : T → Fin 9, q.B X1 X2 =
      (∑ m : T → Fin 9, Real.cos (∑ t : T, (groupKey g1 t : ℝ) * θm m t) *
        Real.cos (∑ t : T, (groupKey g2 t : ℝ) * θm m t)) * q.B X1 X2 +
      (∑ m : T → Fin 9, Real.sin (∑ t : T, (groupKey g1 t : ℝ) * θm m t) *
        Real.sin (∑ t : T, (groupKey g2 t : ℝ) * θm m t)) * q.B X1' X2' := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => hstep (θm m)
  obtain ⟨hplus, hminus⟩ := groupKey_distinct_mod9 g1 g2 hne
  have hsum_plus := sum_cos_fin9_zero (k := fun t => groupKey g1 t + groupKey g2 t) hplus
  have hsum_minus := sum_cos_fin9_zero (k := fun t => groupKey g1 t - groupKey g2 t) hminus
  have hcos_sum0 : ∑ m : T → Fin 9,
      Real.cos (∑ t : T, (groupKey g1 t : ℝ) * θm m t) *
      Real.cos (∑ t : T, (groupKey g2 t : ℝ) * θm m t) = 0 := by
    have htrig (m : T → Fin 9) :
        Real.cos (∑ t : T, (groupKey g1 t : ℝ) * θm m t) *
        Real.cos (∑ t : T, (groupKey g2 t : ℝ) * θm m t) =
        (Real.cos (∑ t : T, ((groupKey g1 t + groupKey g2 t : Int) : ℝ) * θm m t) +
         Real.cos (∑ t : T, ((groupKey g1 t - groupKey g2 t : Int) : ℝ) * θm m t)) / 2 := by
      have ha : ∑ t : T, ((groupKey g1 t + groupKey g2 t : Int) : ℝ) * θm m t =
          (∑ t : T, (groupKey g1 t : ℝ) * θm m t) + (∑ t : T, (groupKey g2 t : ℝ) * θm m t) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => by push_cast; ring
      have hb : ∑ t : T, ((groupKey g1 t - groupKey g2 t : Int) : ℝ) * θm m t =
          (∑ t : T, (groupKey g1 t : ℝ) * θm m t) - (∑ t : T, (groupKey g2 t : ℝ) * θm m t) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => by push_cast; ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
    simp_rw [htrig, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [hsum_plus, hsum_minus]; norm_num
  have hsin_sum0 : ∑ m : T → Fin 9,
      Real.sin (∑ t : T, (groupKey g1 t : ℝ) * θm m t) *
      Real.sin (∑ t : T, (groupKey g2 t : ℝ) * θm m t) = 0 := by
    have htrig (m : T → Fin 9) :
        Real.sin (∑ t : T, (groupKey g1 t : ℝ) * θm m t) *
        Real.sin (∑ t : T, (groupKey g2 t : ℝ) * θm m t) =
        (Real.cos (∑ t : T, ((groupKey g1 t - groupKey g2 t : Int) : ℝ) * θm m t) -
         Real.cos (∑ t : T, ((groupKey g1 t + groupKey g2 t : Int) : ℝ) * θm m t)) / 2 := by
      have ha : ∑ t : T, ((groupKey g1 t + groupKey g2 t : Int) : ℝ) * θm m t =
          (∑ t : T, (groupKey g1 t : ℝ) * θm m t) + (∑ t : T, (groupKey g2 t : ℝ) * θm m t) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => by push_cast; ring
      have hb : ∑ t : T, ((groupKey g1 t - groupKey g2 t : Int) : ℝ) * θm m t =
          (∑ t : T, (groupKey g1 t : ℝ) * θm m t) - (∑ t : T, (groupKey g2 t : ℝ) * θm m t) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => by push_cast; ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
    simp_rw [htrig, ← Finset.sum_div, Finset.sum_sub_distrib]
    rw [hsum_minus, hsum_plus]; norm_num
  rw [hcos_sum0, hsin_sum0, zero_mul, zero_mul, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at havg
  simp only [nsmul_eq_mul] at havg
  norm_num at havg
  exact havg

/-- Every `ConditionalAt ![1, v, w] C` decomposes as `C = ∑ g, C_{R,g} + ∑ g, C_{I,g}`,
and `phiQF` is nonneg whenever all 11 groups `G0..G10` are PSD! -/
theorem phiQF_nonneg_of_all_groups (kNum : Int) {v w : ℝ}
    {s : T → ℝ} (hs0 : s 0 = 1) (hs1 : s 1 = v) (hs2 : s 2 = w)
    (r : Nat → ℝ)
    (hgroups : ∀ g : Nat, g < 11 →
      ∀ x : Fin (basisGroup g).2.length → ℝ,
        0 ≤ (phiQF kNum s r).eval
          (∑ i : Fin (basisGroup g).2.length,
            (x i : ℂ) • basisMat v w (basisGroup g).1 ((basisGroup g).2.getD i.val (0, 0))))
    {C : Big} (hC_herm : C.IsHermitian) (hC_ker : C *ᵥ schmidtVec s = 0) :
    0 ≤ (phiQF kNum s r).eval C := by
  let q := phiQF kNum s r
  -- Split `C = C_R + C_I` into real symmetric + purely imaginary Hermitian parts!
  let CR : Big := ((1 / 2 : ℝ) : ℂ) • (C + conjMat C)
  let CI : Big := ((1 / 2 : ℝ) : ℂ) • (C - conjMat C)
  have hC_split : C = CR + CI := by
    ext p q'; simp [CR, CI]; ring
  have hCR_conj : conjMat CR = CR := by
    ext p q'; simp only [CR, conjMat, of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      map_mul, map_add, Complex.conj_ofReal, starRingEnd_self_apply]; ring
  have hCI_conj : conjMat CI = -CI := by
    ext p q'; simp only [CI, conjMat, of_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, map_mul, map_sub, Complex.conj_ofReal, starRingEnd_self_apply]; ring
  have hCR_herm : CR.IsHermitian := by
    have h1 := hC_herm.add (conjMat_herm hC_herm)
    ext p q'; have := h1.apply p q'
    simp only [CR, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul, Complex.star_def,
      map_mul, Complex.conj_ofReal] at this ⊢
    rw [this]
  have hCI_herm : CI.IsHermitian := by
    have h1 := hC_herm.sub (conjMat_herm hC_herm)
    ext p q'; have := h1.apply p q'
    simp only [CI, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul, Complex.star_def,
      map_mul, Complex.conj_ofReal] at this ⊢
    rw [this]
  have hC_conj_ker : conjMat C *ᵥ schmidtVec s = 0 := by
    ext p
    have h0 := congrArg conj (congrFun hC_ker p)
    simp only [mulVec, dotProduct, conjMat, of_apply, schmidtVec, Pi.zero_apply,
      map_sum, map_mul, map_zero] at h0 ⊢
    refine (Finset.sum_congr rfl fun q' _ => ?_).trans h0
    by_cases hq : q'.1 = q'.2
    · simp [hq, Complex.conj_ofReal]
    · simp [hq]
  have hCR_ker : CR *ᵥ schmidtVec s = 0 := by
    simp [CR, Matrix.smul_mulVec, Matrix.add_mulVec, hC_ker, hC_conj_ker]
  have hCI_ker : CI *ᵥ schmidtVec s = 0 := by
    simp [CI, Matrix.smul_mulVec, Matrix.sub_mulVec, hC_ker, hC_conj_ker]
  -- Conjugation kills cross-term: `q.eval C = q.eval CR + q.eval CI`!
  have hsplit_eval : q.eval C = q.eval CR + q.eval CI := by
    have hB_conj := q.B_eq_of_eval_eq conjMat (fun A B => by ext p q'; simp [conjMat]) (phiQF_conjMat kNum s r)
    have hcross : q.B CR CI = 0 := by
      have h := hB_conj CR CI; rw [hCR_conj, hCI_conj, q.neg_right] at h; linarith
    have hp := q.polar CR CI
    rw [← hC_split, hcross] at hp; linarith
  -- Any Hermitian `M` with `M *ᵥ schmidtVec s = 0` satisfies row/col 0 relation!
  have hker_rel (M : Big) (hMh : M.IsHermitian) (hMk : M *ᵥ schmidtVec s = 0) :
      (∀ p : T × T, M p (0, 0) = -(v : ℂ) * M p (1, 1) - (w : ℂ) * M p (2, 2)) ∧
      (∀ q' : T × T, M (0, 0) q' = -(v : ℂ) * M (1, 1) q' - (w : ℂ) * M (2, 2) q') := by
    have hcol (p : T × T) : M p (0, 0) = -(v : ℂ) * M p (1, 1) - (w : ℂ) * M p (2, 2) := by
      have h0 := congrFun hMk p
      simp only [mulVec, dotProduct, schmidtVec, Fintype.sum_prod_type, Fin.sum_univ_three,
        ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add, hs0, hs1, hs2,
        Complex.ofReal_one, mul_one, Pi.zero_apply] at h0
      linear_combination h0
    refine ⟨hcol, fun q' => ?_⟩
    have h1 := congrArg conj (hcol q')
    have hsym (a b : T × T) : conj (M a b) = M b a := by
      simpa [conjTranspose_apply, Complex.star_def] using hMh.apply b a
    simp only [map_sub, map_mul, map_neg, Complex.conj_ofReal, hsym] at h1
    exact h1
  -- Every `basisMat v w sign (i, j)` (`1 ≤ i, j < 9`) also satisfies row/col 0 relation!
  have hbm_rel (sign : Int) (ij : Nat × Nat) (h1l : 1 ≤ ij.1) (h1u : ij.1 < 9)
      (h2l : 1 ≤ ij.2) (h2u : ij.2 < 9) :
      (∀ p : T × T, basisMat v w sign ij p (0, 0) =
        -(v : ℂ) * basisMat v w sign ij p (1, 1) - (w : ℂ) * basisMat v w sign ij p (2, 2)) ∧
      (∀ q' : T × T, basisMat v w sign ij (0, 0) q' =
        -(v : ℂ) * basisMat v w sign ij (1, 1) q' - (w : ℂ) * basisMat v w sign ij (2, 2) q') := by
    have hecol0 (n : Nat) (hn1 : 1 ≤ n) (hn9 : n < 9) :
        ecol v w n 0 = -v * ecol v w n 4 - w * ecol v w n 8 := by
      interval_cases n <;> simp [ecol]
    have he1 := hecol0 ij.1 h1l h1u
    have he2 := hecol0 ij.2 h2l h2u
    constructor
    · intro p
      simp only [basisMat, of_apply, show natOfTT (0, 0) = 0 from rfl,
        show natOfTT (1, 1) = 4 from rfl, show natOfTT (2, 2) = 8 from rfl]
      rw [he1, he2]; split_ifs <;> push_cast <;> ring
    · intro q'
      simp only [basisMat, of_apply, show natOfTT (0, 0) = 0 from rfl,
        show natOfTT (1, 1) = 4 from rfl, show natOfTT (2, 2) = 8 from rfl]
      rw [he1, he2]; split_ifs <;> push_cast <;> ring
  -- Helper: if two matrices agree on `{1..8} × {1..8}` and both satisfy row/col 0 relations, they are equal!
  have heq_of_lower8 (M₁ M₂ : Big)
      (h1 : (∀ p, M₁ p (0, 0) = -(v : ℂ) * M₁ p (1, 1) - (w : ℂ) * M₁ p (2, 2)) ∧
            (∀ q', M₁ (0, 0) q' = -(v : ℂ) * M₁ (1, 1) q' - (w : ℂ) * M₁ (2, 2) q'))
      (h2 : (∀ p, M₂ p (0, 0) = -(v : ℂ) * M₂ p (1, 1) - (w : ℂ) * M₂ p (2, 2)) ∧
            (∀ q', M₂ (0, 0) q' = -(v : ℂ) * M₂ (1, 1) q' - (w : ℂ) * M₂ (2, 2) q'))
      (hlow : ∀ p q' : T × T, natOfTT p ≠ 0 → natOfTT q' ≠ 0 → M₁ p q' = M₂ p q') :
      M₁ = M₂ := by
    have hneq0 (p : T × T) : natOfTT p = 0 ↔ p = (0, 0) := by
      rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
    ext p q'
    by_cases hp : natOfTT p = 0
    · rw [(hneq0 p).mp hp, h1.2, h2.2]
      by_cases hq : natOfTT q' = 0
      · rw [(hneq0 q').mp hq, h1.1, h1.1, h2.1, h2.1,
          hlow (1, 1) (1, 1) (by decide) (by decide),
          hlow (1, 1) (2, 2) (by decide) (by decide),
          hlow (2, 2) (1, 1) (by decide) (by decide),
          hlow (2, 2) (2, 2) (by decide) (by decide)]
      · rw [hlow (1, 1) q' (by decide) hq, hlow (2, 2) q' (by decide) hq]
    · by_cases hq : natOfTT q' = 0
      · rw [(hneq0 q').mp hq, h1.1, h2.1,
          hlow p (1, 1) hp (by decide), hlow p (2, 2) hp (by decide)]
      · exact hlow p q' hp hq
  -- Helper: evaluate `basisMat v w sign (i, j)` at `(p, q')` when `natOfTT p ≠ 0` and `natOfTT q' ≠ 0`!
  have hbm_lower (sign : Int) (ij : Nat × Nat) (p q' : T × T)
      (hp : natOfTT p ≠ 0) (hq : natOfTT q' ≠ 0) :
      basisMat v w sign ij p q' =
        let val : ℝ := (if natOfTT p = ij.1 ∧ natOfTT q' = ij.2 then 1 else 0) +
                       (sign : ℝ) * (if natOfTT q' = ij.1 ∧ natOfTT p = ij.2 then 1 else 0)
        if sign = 1 then (val : ℂ) else Complex.I * (val : ℂ) := by
    have hecol_nz (n a : Nat) (ha : a ≠ 0) : ecol v w n a = if a = n then 1 else 0 := by
      simp [ecol, ha]
    rcases ij with ⟨i, j⟩
    simp only [basisMat, of_apply, hecol_nz _ _ hp, hecol_nz _ _ hq]
    by_cases h5 : i = j
    · subst h5
      by_cases hs : sign = 1 <;> by_cases h1 : natOfTT p = i <;> by_cases h2 : natOfTT q' = i <;>
        simp [hs, h1, h2]
    · by_cases hs : sign = 1 <;>
        by_cases h1 : natOfTT p = i <;> by_cases h2 : natOfTT q' = j <;>
        by_cases h3 : natOfTT q' = i <;> by_cases h4 : natOfTT p = j <;>
        simp [hs, h1, h2, h3, h4, h5, Ne.symm h5]
  -- Helper: every `1 ≤ a ≤ b < 9` appears uniquely among the 10 groups `G0..G9`!
  have hsum_groups_filter (F : Nat × Nat → ℂ) :
      ∑ g : Fin 10, ∑ idx : Fin (basisGroup g.val).2.length,
        F ((basisGroup g.val).2.getD idx.val (0, 0)) =
      (((List.range 10).flatMap fun g => (basisGroup g).2).map F).sum := by
    have hfin_list : ∀ (l : List (Nat × Nat)),
        ∑ idx : Fin l.length, F (l.getD idx.val (0, 0)) = (l.map F).sum := by
      intro l
      rw [Fin.sum_univ_eq_sum_range (fun k => F (l.getD k (0, 0)))]
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
        congr 1
    simp_rw [hfin_list]
    rw [Fin.sum_univ_eq_sum_range (fun g => ((basisGroup g).2.map F).sum)]
    have hfm : ∀ (n : Nat),
        (((List.range n).flatMap fun g => (basisGroup g).2).map F).sum =
        ∑ g ∈ Finset.range n, ((basisGroup g).2.map F).sum := by
      intro n; induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append,
          Finset.sum_range_succ, ih]
        simp
    exact (hfm 10).symm
  let allPairs36 : List (Nat × Nat) := (List.range 10).flatMap fun g => (basisGroup g).2
  have hallPairs_unique : ∀ a b : Nat, 1 ≤ a → a < 9 → 1 ≤ b → b < 9 →
      allPairs36.filter (fun ij => ij == (min a b, max a b)) = [(min a b, max a b)] := by
    intro a b ha1 ha9 hb1 hb9
    interval_cases a <;> interval_cases b <;> decide
  have hallPairs_ord : ∀ ij ∈ allPairs36, ij.1 ≤ ij.2 := by decide
  have hsum_unique (a b : Nat) (ha1 : 1 ≤ a) (ha9 : a < 9) (hb1 : 1 ≤ b) (hb9 : b < 9)
      (F : Nat × Nat → ℂ)
      (hsupp : ∀ ij ∈ allPairs36, ij ≠ (min a b, max a b) → F ij = 0) :
      (allPairs36.map F).sum = F (min a b, max a b) := by
    have hfilt : ∀ (l : List (Nat × Nat)),
        (∀ ij ∈ l, ij ≠ (min a b, max a b) → F ij = 0) →
        (l.map F).sum = ((l.filter (fun ij => ij == (min a b, max a b))).map F).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hs
        have htl := ih (fun ij hij => hs ij (List.mem_cons_of_mem _ hij))
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases he : hd = (min a b, max a b)
        · subst he; simp [htl]
        · have hne : (hd == (min a b, max a b)) = false := beq_false_of_ne he
          rw [if_neg (by simp [hne]), hs hd (List.mem_cons_self ..) he, zero_add, htl]
    rw [hfilt allPairs36 hsupp, hallPairs_unique a b ha1 ha9 hb1 hb9]; simp
  -- Define `CR_g`, `CR'_g` and prove `CR = ∑ g, CR_g` and `0 ≤ q.eval CR`!
  let coeffR (ij : Nat × Nat) : ℝ :=
    if ij.1 = ij.2 then (CR (ttOfNat ij.1) (ttOfNat ij.1)).re / 2
    else (CR (ttOfNat ij.1) (ttOfNat ij.2)).re
  let CR_g (g : Fin 10) : Big :=
    ∑ idx : Fin (basisGroup g.val).2.length,
      ((coeffR ((basisGroup g.val).2.getD idx.val (0, 0)) : ℝ) : ℂ) •
        basisMat v w 1 ((basisGroup g.val).2.getD idx.val (0, 0))
  let CR'_g (g : Fin 10) : Big :=
    ∑ idx : Fin (basisGroup g.val).2.length,
      (((pairSign g ((basisGroup g.val).2.getD idx.val (0, 0)) : ℝ) *
        coeffR ((basisGroup g.val).2.getD idx.val (0, 0)) : ℝ) : ℂ) •
        basisMat v w (-1) ((basisGroup g.val).2.getD idx.val (0, 0))
  have hbm_conj_pos (ij : Nat × Nat) : conjMat (basisMat v w 1 ij) = basisMat v w 1 ij := by
    ext p q'; simp [conjMat, basisMat, Complex.conj_ofReal]
  have hbm_conj_neg (ij : Nat × Nat) : conjMat (basisMat v w (-1) ij) = -basisMat v w (-1) ij := by
    ext p q'; simp [conjMat, basisMat, show (-1 : Int) ≠ 1 by decide, Complex.conj_I, Complex.conj_ofReal]
  have hCR_g_conj (g : Fin 10) : conjMat (CR_g g) = CR_g g := by
    ext p q'
    simp only [CR_g, conjMat, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have := congrFun (congrFun (hbm_conj_pos ((basisGroup g.val).2.getD idx.val (0, 0))) p) q'
    simp only [conjMat, of_apply] at this; rw [this]
  have hCR'_g_conj (g : Fin 10) : conjMat (CR'_g g) = -CR'_g g := by
    ext p q'
    simp only [CR'_g, conjMat, of_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have := congrFun (congrFun (hbm_conj_neg ((basisGroup g.val).2.getD idx.val (0, 0))) p) q'
    simp only [conjMat, Matrix.neg_apply, of_apply] at this; rw [this]; ring
  have hCR_g_rot (g : Fin 10) (θ : T → ℝ) :
      let α := ∑ t : T, (groupKey g t : ℝ) * θ t
      diagConj θ (CR_g g) = (Real.cos α : ℂ) • CR_g g + (Real.sin α : ℂ) • CR'_g g := by
    intro α
    have hlin : ∀ (s' : Finset (Fin (basisGroup g.val).2.length)) (f : Fin (basisGroup g.val).2.length → Big),
        diagConj θ (∑ i ∈ s', f i) = ∑ i ∈ s', diagConj θ (f i) := by
      intro s' f; ext p q'; simp [diagConj, Matrix.sum_apply, Finset.mul_sum]
    have hsm : ∀ (c : ℂ) (M : Big), diagConj θ (c • M) = c • diagConj θ M := by
      intro c M; ext p q'; simp [diagConj]; ring
    dsimp only [CR_g, CR'_g]
    rw [hlin, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hmem : (basisGroup g.val).2.getD idx.val (0, 0) ∈ (basisGroup g.val).2 := by
      simp [List.getD, List.getElem?_eq_getElem idx.isLt]
    rw [hsm, diagConj_basisMat_pos v w g hmem θ]
    ext p q'
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hCR_sum : CR = ∑ g : Fin 10, CR_g g := by
    refine heq_of_lower8 CR (∑ g : Fin 10, CR_g g) (hker_rel CR hCR_herm hCR_ker) ?_ ?_
    · constructor
      · intro p
        simp only [Matrix.sum_apply, CR_g, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun idx _ => ?_
        have hmem : (basisGroup g.val).2.getD idx.val (0, 0) ∈ (basisGroup g.val).2 := by
          simp [List.getD, List.getElem?_eq_getElem idx.isLt]
        obtain ⟨h1l, h1u, h2l, h2u⟩ := basisGroup_bounds g _ hmem
        rw [(hbm_rel 1 _ h1l h1u h2l h2u).1 p]; ring
      · intro q'
        simp only [Matrix.sum_apply, CR_g, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun idx _ => ?_
        have hmem : (basisGroup g.val).2.getD idx.val (0, 0) ∈ (basisGroup g.val).2 := by
          simp [List.getD, List.getElem?_eq_getElem idx.isLt]
        obtain ⟨h1l, h1u, h2l, h2u⟩ := basisGroup_bounds g _ hmem
        rw [(hbm_rel 1 _ h1l h1u h2l h2u).2 q']; ring
    · intro p q' hp hq
      have ha1 : 1 ≤ natOfTT p := by omega
      have ha9 : natOfTT p < 9 := natOfTT_lt p
      have hb1 : 1 ≤ natOfTT q' := by omega
      have hb9 : natOfTT q' < 9 := natOfTT_lt q'
      simp only [Matrix.sum_apply, CR_g, Matrix.smul_apply, smul_eq_mul]
      rw [hsum_groups_filter (fun ij => (coeffR ij : ℂ) * basisMat v w 1 ij p q')]
      rw [hsum_unique (natOfTT p) (natOfTT q') ha1 ha9 hb1 hb9]
      · rw [hbm_lower 1 _ p q' hp hq]
        have hCR_im0 (x y : T × T) : (CR x y).im = 0 := by
          have := congrArg Complex.im (congrFun (congrFun hCR_conj x) y)
          simp [conjMat] at this; linarith
        have hCR_real (x y : T × T) : CR x y = ((CR x y).re : ℂ) :=
          Complex.ext rfl (by simp [hCR_im0])
        have hCR_symm (x y : T × T) : CR y x = CR x y := by
          have h1 := hCR_herm.apply x y
          have h2 := congrFun (congrFun hCR_conj y) x
          simp only [conjTranspose_apply, Complex.star_def, conjMat, of_apply] at h1 h2
          rw [← h1, h2]
        by_cases heq : natOfTT p = natOfTT q'
        · have hpq : p = q' := by
            rw [← ttOfNat_natOfTT p, ← ttOfNat_natOfTT q', heq]
          subst hpq
          simp only [min_self, max_self, coeffR, ↓reduceIte, ttOfNat_natOfTT, and_self,
            Int.cast_one, one_mul]
          conv_lhs => rw [hCR_real p p]
          push_cast; ring
        · by_cases hlt : natOfTT p < natOfTT q'
          · rw [min_eq_left hlt.le, max_eq_right hlt.le]
            have hne2 : ¬ (natOfTT q' = natOfTT p ∧ natOfTT p = natOfTT q') := by omega
            simp only [coeffR, heq, hne2, ↓reduceIte, ttOfNat_natOfTT, and_self, Int.cast_one,
              one_mul, add_zero, and_false]
            conv_lhs => rw [hCR_real p q']
            push_cast; ring
          · have hgt : natOfTT q' < natOfTT p := by omega
            rw [min_eq_right hgt.le, max_eq_left hgt.le]
            have hne1 : ¬ (natOfTT p = natOfTT q' ∧ natOfTT q' = natOfTT p) := by omega
            simp only [coeffR, Ne.symm heq, hne1, ↓reduceIte, ttOfNat_natOfTT, and_self,
              Int.cast_one, one_mul, zero_add, and_false]
            conv_lhs => rw [hCR_symm q' p, hCR_real q' p]
            push_cast; ring
      · intro ij hij hne
        rw [hbm_lower 1 ij p q' hp hq]
        have hord := hallPairs_ord ij hij
        have h1 : ¬ (natOfTT p = ij.1 ∧ natOfTT q' = ij.2) := by
          rintro ⟨e1, e2⟩; apply hne
          ext <;> dsimp <;> omega
        have h2 : ¬ (natOfTT q' = ij.1 ∧ natOfTT p = ij.2) := by
          rintro ⟨e1, e2⟩; apply hne
          ext <;> dsimp <;> omega
        simp [h1, h2]
  have hCR_nn : 0 ≤ q.eval CR := by
    rw [hCR_sum]
    have hdiag_sum : q.eval (∑ g : Fin 10, CR_g g) = ∑ g : Fin 10, q.eval (CR_g g) := by
      simp only [RealQuadForm.eval, q.sum_left, q.sum_right]
      refine Finset.sum_congr rfl fun g1 _ => ?_
      rw [Finset.sum_eq_single g1]
      · intro g2 _ hne
        exact phiQF_orthog_groups kNum s r v w hne.symm
          (CR_g g1) (Or.inl (hCR_g_conj g1)) (CR'_g g1) (Or.inl (hCR'_g_conj g1))
          (Or.inl ⟨hCR_g_conj g1, hCR'_g_conj g1⟩) (hCR_g_rot g1)
          (CR_g g2) (CR'_g g2) (Or.inl ⟨hCR_g_conj g2, hCR'_g_conj g2⟩) (hCR_g_rot g2)
          (Or.inl ⟨hCR_g_conj g1, hCR_g_conj g2⟩)
      · intro h; exact absurd (Finset.mem_univ g1) h
    rw [hdiag_sum]
    refine Finset.sum_nonneg fun g _ => ?_
    have hsg : (basisGroup g.val).1 = 1 := by fin_cases g <;> rfl
    have h := hgroups g.val (by omega) (fun idx => coeffR ((basisGroup g.val).2.getD idx.val (0, 0)))
    simpa [CR_g, hsg] using h
  -- Define `CI_g`, `CI'_g` and prove `CI = ∑ g, CI_g` and `0 ≤ q.eval CI`!
  let coeffI (ij : Nat × Nat) : ℝ :=
    if ij.1 = ij.2 then 0 else (CI (ttOfNat ij.1) (ttOfNat ij.2)).im
  let CI_g (g : Fin 10) : Big :=
    ∑ idx : Fin (basisGroup g.val).2.length,
      ((coeffI ((basisGroup g.val).2.getD idx.val (0, 0)) : ℝ) : ℂ) •
        basisMat v w (-1) ((basisGroup g.val).2.getD idx.val (0, 0))
  let CI'_g (g : Fin 10) : Big :=
    ∑ idx : Fin (basisGroup g.val).2.length,
      (((-(pairSign g ((basisGroup g.val).2.getD idx.val (0, 0)) : ℝ)) *
        coeffI ((basisGroup g.val).2.getD idx.val (0, 0)) : ℝ) : ℂ) •
        basisMat v w 1 ((basisGroup g.val).2.getD idx.val (0, 0))
  have hCI_g_conj (g : Fin 10) : conjMat (CI_g g) = -CI_g g := by
    ext p q'
    simp only [CI_g, conjMat, of_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have := congrFun (congrFun (hbm_conj_neg ((basisGroup g.val).2.getD idx.val (0, 0))) p) q'
    simp only [conjMat, Matrix.neg_apply, of_apply] at this; rw [this]; ring
  have hCI'_g_conj (g : Fin 10) : conjMat (CI'_g g) = CI'_g g := by
    ext p q'
    simp only [CI'_g, conjMat, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have := congrFun (congrFun (hbm_conj_pos ((basisGroup g.val).2.getD idx.val (0, 0))) p) q'
    simp only [conjMat, of_apply] at this; rw [this]
  have hCI_g_rot (g : Fin 10) (θ : T → ℝ) :
      let α := ∑ t : T, (groupKey g t : ℝ) * θ t
      diagConj θ (CI_g g) = (Real.cos α : ℂ) • CI_g g + (Real.sin α : ℂ) • CI'_g g := by
    intro α
    have hlin : ∀ (s' : Finset (Fin (basisGroup g.val).2.length)) (f : Fin (basisGroup g.val).2.length → Big),
        diagConj θ (∑ i ∈ s', f i) = ∑ i ∈ s', diagConj θ (f i) := by
      intro s' f; ext p q'; simp [diagConj, Matrix.sum_apply, Finset.mul_sum]
    have hsm : ∀ (c : ℂ) (M : Big), diagConj θ (c • M) = c • diagConj θ M := by
      intro c M; ext p q'; simp [diagConj]; ring
    dsimp only [CI_g, CI'_g]
    rw [hlin, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hmem : (basisGroup g.val).2.getD idx.val (0, 0) ∈ (basisGroup g.val).2 := by
      simp [List.getD, List.getElem?_eq_getElem idx.isLt]
    rw [hsm, diagConj_basisMat_neg v w g hmem θ]
    ext p q'
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_neg]
    ring
  have hCI_sum : CI = ∑ g : Fin 10, CI_g g := by
    refine heq_of_lower8 CI (∑ g : Fin 10, CI_g g) (hker_rel CI hCI_herm hCI_ker) ?_ ?_
    · constructor
      · intro p
        simp only [Matrix.sum_apply, CI_g, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun idx _ => ?_
        have hmem : (basisGroup g.val).2.getD idx.val (0, 0) ∈ (basisGroup g.val).2 := by
          simp [List.getD, List.getElem?_eq_getElem idx.isLt]
        obtain ⟨h1l, h1u, h2l, h2u⟩ := basisGroup_bounds g _ hmem
        rw [(hbm_rel (-1) _ h1l h1u h2l h2u).1 p]; ring
      · intro q'
        simp only [Matrix.sum_apply, CI_g, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun idx _ => ?_
        have hmem : (basisGroup g.val).2.getD idx.val (0, 0) ∈ (basisGroup g.val).2 := by
          simp [List.getD, List.getElem?_eq_getElem idx.isLt]
        obtain ⟨h1l, h1u, h2l, h2u⟩ := basisGroup_bounds g _ hmem
        rw [(hbm_rel (-1) _ h1l h1u h2l h2u).2 q']; ring
    · intro p q' hp hq
      have ha1 : 1 ≤ natOfTT p := by omega
      have ha9 : natOfTT p < 9 := natOfTT_lt p
      have hb1 : 1 ≤ natOfTT q' := by omega
      have hb9 : natOfTT q' < 9 := natOfTT_lt q'
      simp only [Matrix.sum_apply, CI_g, Matrix.smul_apply, smul_eq_mul]
      rw [hsum_groups_filter (fun ij => (coeffI ij : ℂ) * basisMat v w (-1) ij p q')]
      rw [hsum_unique (natOfTT p) (natOfTT q') ha1 ha9 hb1 hb9]
      · rw [hbm_lower (-1) _ p q' hp hq]
        have hCI_re0 (x y : T × T) : (CI x y).re = 0 := by
          have := congrArg Complex.re (congrFun (congrFun hCI_conj x) y)
          simp [conjMat] at this; linarith
        have hCI_imag (x y : T × T) : CI x y = Complex.I * ((CI x y).im : ℂ) :=
          Complex.ext (by simp [hCI_re0]) (by simp)
        have hCI_skew (x y : T × T) : CI y x = -CI x y := by
          have h1 := hCI_herm.apply x y
          have h2 := congrFun (congrFun hCI_conj y) x
          simp only [conjTranspose_apply, Complex.star_def, conjMat, Matrix.neg_apply, of_apply] at h1 h2
          have h3 : CI x y = -CI y x := h1.symm.trans h2
          rw [h3, neg_neg]
        by_cases heq : natOfTT p = natOfTT q'
        · have hpq : p = q' := by
            rw [← ttOfNat_natOfTT p, ← ttOfNat_natOfTT q', heq]
          subst hpq
          have hdiag0 : CI p p = 0 := by
            have := hCI_skew p p; exact CharZero.eq_neg_self_iff.mp this
          simp [hdiag0, coeffI]
        · by_cases hlt : natOfTT p < natOfTT q'
          · rw [min_eq_left hlt.le, max_eq_right hlt.le]
            have hne2 : ¬ (natOfTT q' = natOfTT p ∧ natOfTT p = natOfTT q') := by omega
            simp only [coeffI, heq, hne2, ↓reduceIte, ttOfNat_natOfTT, and_self, and_false,
              show (-1 : Int) ≠ 1 by decide, Int.cast_neg, Int.cast_one, neg_one_mul, neg_zero, add_zero]
            conv_lhs => rw [hCI_imag p q']
            push_cast; ring
          · have hgt : natOfTT q' < natOfTT p := by omega
            rw [min_eq_right hgt.le, max_eq_left hgt.le]
            have hne1 : ¬ (natOfTT p = natOfTT q' ∧ natOfTT q' = natOfTT p) := by omega
            simp only [coeffI, Ne.symm heq, hne1, ↓reduceIte, ttOfNat_natOfTT, and_self, and_false,
              show (-1 : Int) ≠ 1 by decide, Int.cast_neg, Int.cast_one, neg_one_mul, zero_add]
            conv_lhs => rw [hCI_skew q' p, hCI_imag q' p]
            push_cast; ring
      · intro ij hij hne
        rw [hbm_lower (-1) ij p q' hp hq]
        have hord := hallPairs_ord ij hij
        have h1 : ¬ (natOfTT p = ij.1 ∧ natOfTT q' = ij.2) := by
          rintro ⟨e1, e2⟩; apply hne; ext <;> dsimp <;> omega
        have h2 : ¬ (natOfTT q' = ij.1 ∧ natOfTT p = ij.2) := by
          rintro ⟨e1, e2⟩; apply hne; ext <;> dsimp <;> omega
        simp [h1, h2]
  have hCI_nn : 0 ≤ q.eval CI := by
    rw [hCI_sum]
    have hdiag_sum : q.eval (∑ g : Fin 10, CI_g g) = ∑ g : Fin 10, q.eval (CI_g g) := by
      simp only [RealQuadForm.eval, q.sum_left, q.sum_right]
      refine Finset.sum_congr rfl fun g1 _ => ?_
      rw [Finset.sum_eq_single g1]
      · intro g2 _ hne
        exact phiQF_orthog_groups kNum s r v w hne.symm
          (CI_g g1) (Or.inr (hCI_g_conj g1)) (CI'_g g1) (Or.inr (hCI'_g_conj g1))
          (Or.inr ⟨hCI_g_conj g1, hCI'_g_conj g1⟩) (hCI_g_rot g1)
          (CI_g g2) (CI'_g g2) (Or.inr ⟨hCI_g_conj g2, hCI'_g_conj g2⟩) (hCI_g_rot g2)
          (Or.inr ⟨hCI_g_conj g1, hCI_g_conj g2⟩)
      · intro h; exact absurd (Finset.mem_univ g1) h
    rw [hdiag_sum]
    refine Finset.sum_nonneg fun g _ => ?_
    by_cases hg0 : g = 0
    · subst hg0
      -- `CI_g 0` has only one nonzero term `(4, 8)`, which is literally `basisGroup 10`!
      have hG10 : CI_g 0 = ∑ idx : Fin (basisGroup 10).2.length,
          ((coeffI (4, 8) : ℝ) : ℂ) • basisMat v w (basisGroup 10).1 ((basisGroup 10).2.getD idx.val (0, 0)) := by
        dsimp only [CI_g]
        change (∑ idx : Fin 9, ((coeffI ((basisGroup 0).2.getD idx.val (0, 0)) : ℝ) : ℂ) •
            basisMat v w (-1) ((basisGroup 0).2.getD idx.val (0, 0))) =
          ∑ idx : Fin 1, ((coeffI (4, 8) : ℝ) : ℂ) •
            basisMat v w (-1) ((basisGroup 10).2.getD idx.val (0, 0))
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, basisGroup, List.getD, Fin.val_zero,
          Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          coeffI, ↓reduceIte, Complex.ofReal_zero, zero_smul, add_zero, zero_add]
      rw [hG10]
      exact hgroups 10 (by omega) (fun _ => coeffI (4, 8))
    · -- For `g ≠ 0`, rotate `CI_g g` into real `CI'_g g` via `θ_g` with `groupKey g · θ_g = π/2`!
      obtain ⟨t0, hkt0⟩ := groupKey_nonzero_coord g hg0
      let θg : T → ℝ := fun t => if t = t0 then Real.pi / (2 * (groupKey g t0 : ℝ)) else 0
      have hα : ∑ t : T, (groupKey g t : ℝ) * θg t = Real.pi / 2 := by
        rw [Finset.sum_eq_single t0]
        · have hne : (groupKey g t0 : ℝ) ≠ 0 := by exact_mod_cast hkt0
          dsimp only [θg]; rw [if_pos rfl]; field_simp [hne]
        · intro t _ ht; simp [θg, ht]
        · intro h; exact absurd (Finset.mem_univ t0) h
      have hrot := hCI_g_rot g θg
      dsimp only at hrot
      rw [hα, Real.cos_pi_div_two, Real.sin_pi_div_two] at hrot
      simp only [Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul] at hrot
      rw [← phiQF_diagConj kNum s r θg (CI_g g), hrot]
      have hsg : (basisGroup g.val).1 = 1 := by fin_cases g <;> rfl
      have h := hgroups g.val (by omega) (fun idx =>
        (-(pairSign g ((basisGroup g.val).2.getD idx.val (0, 0)) : ℝ)) *
          coeffI ((basisGroup g.val).2.getD idx.val (0, 0)))
      simpa [CI'_g, hsg] using h
  linarith

/-! ### 8. Master Unconditional Theorem: Certified 7-Section Bernstein Cover ⇒ Frobenius Norm Bound -/

private theorem blocksPSDReal_peel {d : Nat} {ds : List Nat} {xs ys : List ℝ}
    (hlen : xs.length = d * (d + 1) / 2)
    (h : BlocksPSDReal (d :: ds) (xs ++ ys)) :
    (∀ x : Fin d → ℝ, 0 ≤ ∑ i : Fin d, ∑ j : Fin d, flatToSymMat d xs i.val j.val * x i * x j) ∧
    BlocksPSDReal ds ys := by
  obtain ⟨_, hpsd, hrest⟩ := h
  have ht : (xs ++ ys).take (d * (d + 1) / 2) = xs := by rw [← hlen, List.take_left]
  have hd : (xs ++ ys).drop (d * (d + 1) / 2) = ys := by rw [← hlen, List.drop_left]
  rw [ht] at hpsd; rw [hd] at hrest
  exact ⟨hpsd, hrest⟩

private theorem groupEntries_length (kNum : Int) (g : Nat) (hg : g < 11) :
    (groupEntries kNum g).length = (basisGroup g).2.length * ((basisGroup g).2.length + 1) / 2 := by
  interval_cases g <;>
    (simp [groupEntries, groupPolys, basisGroup, listRange_eq_range, List.length_flatMap]; try decide)

/-- **MASTER BRIDGE THEOREM**:
Any certified 7-section Bernstein grid cover (`coversGrid lo hi cells = true`, `SectionOK` on all
7 sections matching `sectionEntriesPoly kNum`, and degree bounds `entriesDegOK`) unconditionally
implies `5400 * frobSq C ≤ 54 * kNum * (C.trace.re)^2` for EVERY `ConditionalAt s C` with
`s 0 = 1, 0 ≤ s 2 ≤ s 1 ≤ 1`, and `lo/100 ≤ s 1^2 + s 2^2 ≤ hi/100`! -/
theorem cert_implies_norm_bound
    (kNum : Int) (lo hi : Nat)
    (cells : List (Nat × Nat × Nat))
    (e0 e1 e2 e3 e4 e5 e6 : Entries)
    (he0 : e0 = sectionEntriesPoly kNum 0) (hd0 : entriesDegOK 0 2 e0 = true)
    (he1 : e1 = sectionEntriesPoly kNum 1) (hd1 : entriesDegOK 2 0 e1 = true)
    (he2 : e2 = sectionEntriesPoly kNum 2) (hd2 : entriesDegOK 2 2 e2 = true)
    (he3 : e3 = sectionEntriesPoly kNum 3) (hd3 : entriesDegOK 4 4 e3 = true)
    (he4 : e4 = sectionEntriesPoly kNum 4) (hd4 : entriesDegOK 4 5 e4 = true)
    (he5 : e5 = sectionEntriesPoly kNum 5) (hd5 : entriesDegOK 5 4 e5 = true)
    (he6 : e6 = sectionEntriesPoly kNum 6) (hd6 : entriesDegOK 8 8 e6 = true)
    (hcov : coversGrid lo hi cells = true)
    (hsq : ∀ cell ∈ cells,
      ∃ r00 r01 r10 r11,
        isValidCorner r00 = true ∧ isValidCorner r01 = true ∧
        isValidCorner r10 = true ∧ isValidCorner r11 = true ∧
        SectionOK 64 cell.1 cell.2.1 cell.2.2 0 2 [2] r00 r01 r10 r11 e0 ∧
        SectionOK 64 cell.1 cell.2.1 cell.2.2 2 0 [2] r00 r01 r10 r11 e1 ∧
        SectionOK 64 cell.1 cell.2.1 cell.2.2 2 2 [1, 2, 1, 1] r00 r01 r10 r11 e2 ∧
        SectionOK 64 cell.1 cell.2.1 cell.2.2 4 4 [6, 1] r00 r01 r10 r11 e3 ∧
        SectionOK 64 cell.1 cell.2.1 cell.2.2 4 5 [6] r00 r01 r10 r11 e4 ∧
        SectionOK 64 cell.1 cell.2.1 cell.2.2 5 4 [6] r00 r01 r10 r11 e5 ∧
        SectionOK 64 cell.1 cell.2.1 cell.2.2 8 8 [9] r00 r01 r10 r11 e6)
    {s : T → ℝ} {C : Big}
    (hs0 : s 0 = 1) (hw0 : 0 ≤ s 2) (hwv : s 2 ≤ s 1) (hv1 : s 1 ≤ 1)
    (hlo : (lo : ℝ) / 100 ≤ s 1 ^ 2 + s 2 ^ 2)
    (hhi : s 1 ^ 2 + s 2 ^ 2 ≤ (hi : ℝ) / 100)
    (hC : ConditionalAt s C) :
    5400 * frobSq C ≤ 54 * (kNum : ℝ) * (C.trace.re) ^ 2 := by
  set v : ℝ := s 1
  set w : ℝ := s 2
  have hv0 : 0 ≤ v := le_trans hw0 hwv
  obtain ⟨cell, hcell, t, u, ht0, ht1, hu0, hu1, hv_eq, hw_eq⟩ :=
    coversGrid_sound hcov hw0 hwv hv1 hlo hhi
  obtain ⟨r00, r01, r10, r11, hr00, hr01, hr10, hr11, hs_0, hs_1, hs_2, hs_3, hs_4, hs_5, hs_6⟩ :=
    hsq cell hcell
  let r : Nat → ℝ := rInterp r00 r01 r10 r11 t u
  obtain ⟨hr0, hr_neg⟩ := rInterp_valid hr00 hr01 hr10 hr11 ht0 ht1 hu0 hu1
  -- Apply `sectionOK_psd` to all 7 sections!
  have hpsd0 := sectionOK_psd (by decide : 0 < 64) (entriesDegOK_sound hd0) hs_0 ht0 ht1 hu0 hu1
  have hpsd1 := sectionOK_psd (by decide : 0 < 64) (entriesDegOK_sound hd1) hs_1 ht0 ht1 hu0 hu1
  have hpsd2 := sectionOK_psd (by decide : 0 < 64) (entriesDegOK_sound hd2) hs_2 ht0 ht1 hu0 hu1
  have hpsd3 := sectionOK_psd (by decide : 0 < 64) (entriesDegOK_sound hd3) hs_3 ht0 ht1 hu0 hu1
  have hpsd4 := sectionOK_psd (by decide : 0 < 64) (entriesDegOK_sound hd4) hs_4 ht0 ht1 hu0 hu1
  have hpsd5 := sectionOK_psd (by decide : 0 < 64) (entriesDegOK_sound hd5) hs_5 ht0 ht1 hu0 hu1
  have hpsd6 := sectionOK_psd (by decide : 0 < 64) (entriesDegOK_sound hd6) hs_6 ht0 ht1 hu0 hu1
  simp only [Nat.cast_ofNat] at hpsd0 hpsd1 hpsd2 hpsd3 hpsd4 hpsd5 hpsd6
  rw [← hv_eq, ← hw_eq, he0] at hpsd0
  rw [← hv_eq, ← hw_eq, he1] at hpsd1
  rw [← hv_eq, ← hw_eq, he2] at hpsd2
  rw [← hv_eq, ← hw_eq, he3] at hpsd3
  rw [← hv_eq, ← hw_eq, he4] at hpsd4
  rw [← hv_eq, ← hw_eq, he5] at hpsd5
  rw [← hv_eq, ← hw_eq, he6] at hpsd6
  -- Peel off PSD for each of the 11 groups `G0..G10`!
  have hmap_append (a b : Entries) :
      evalEntriesReal r v w (a ++ b) = evalEntriesReal r v w a ++ evalEntriesReal r v w b := by
    simp [evalEntriesReal_eq_map]
  have hG4 : ∀ x : Fin (basisGroup 4).2.length → ℝ,
      0 ≤ ∑ i, ∑ j, flatToSymMat (basisGroup 4).2.length (evalEntriesReal r v w (groupEntries kNum 4)) i.val j.val * x i * x j := by
    have hs : sectionEntriesPoly kNum 0 = groupEntries kNum 4 ++ [] := by simp [sectionEntriesPoly, sectionGroups]
    rw [hs, hmap_append] at hpsd0
    exact (blocksPSDReal_peel (by simp [evalEntriesReal_eq_map, groupEntries_length kNum 4 (by omega), basisGroup]) hpsd0).1
  have hG8 : ∀ x : Fin (basisGroup 8).2.length → ℝ,
      0 ≤ ∑ i, ∑ j, flatToSymMat (basisGroup 8).2.length (evalEntriesReal r v w (groupEntries kNum 8)) i.val j.val * x i * x j := by
    have hs : sectionEntriesPoly kNum 1 = groupEntries kNum 8 ++ [] := by simp [sectionEntriesPoly, sectionGroups]
    rw [hs, hmap_append] at hpsd1
    exact (blocksPSDReal_peel (by simp [evalEntriesReal_eq_map, groupEntries_length kNum 8 (by omega), basisGroup]) hpsd1).1
  have hG2579 :
      (∀ x : Fin (basisGroup 2).2.length → ℝ, 0 ≤ ∑ i, ∑ j, flatToSymMat (basisGroup 2).2.length (evalEntriesReal r v w (groupEntries kNum 2)) i.val j.val * x i * x j) ∧
      (∀ x : Fin (basisGroup 5).2.length → ℝ, 0 ≤ ∑ i, ∑ j, flatToSymMat (basisGroup 5).2.length (evalEntriesReal r v w (groupEntries kNum 5)) i.val j.val * x i * x j) ∧
      (∀ x : Fin (basisGroup 7).2.length → ℝ, 0 ≤ ∑ i, ∑ j, flatToSymMat (basisGroup 7).2.length (evalEntriesReal r v w (groupEntries kNum 7)) i.val j.val * x i * x j) ∧
      (∀ x : Fin (basisGroup 9).2.length → ℝ, 0 ≤ ∑ i, ∑ j, flatToSymMat (basisGroup 9).2.length (evalEntriesReal r v w (groupEntries kNum 9)) i.val j.val * x i * x j) := by
    have hs : sectionEntriesPoly kNum 2 =
        groupEntries kNum 2 ++ (groupEntries kNum 5 ++ (groupEntries kNum 7 ++ (groupEntries kNum 9 ++ []))) := by
      simp [sectionEntriesPoly, sectionGroups]
    rw [hs, hmap_append, hmap_append, hmap_append, hmap_append] at hpsd2
    obtain ⟨p2, r2⟩ := blocksPSDReal_peel (by simp [evalEntriesReal_eq_map, groupEntries_length kNum 2 (by omega), basisGroup]) hpsd2
    obtain ⟨p5, r5⟩ := blocksPSDReal_peel (by simp [evalEntriesReal_eq_map, groupEntries_length kNum 5 (by omega), basisGroup]) r2
    obtain ⟨p7, r7⟩ := blocksPSDReal_peel (by simp [evalEntriesReal_eq_map, groupEntries_length kNum 7 (by omega), basisGroup]) r5
    obtain ⟨p9, _⟩ := blocksPSDReal_peel (by simp [evalEntriesReal_eq_map, groupEntries_length kNum 9 (by omega), basisGroup]) r7
    exact ⟨p2, p5, p7, p9⟩
  have hG110 :
      (∀ x : Fin (basisGroup 1).2.length → ℝ, 0 ≤ ∑ i, ∑ j, flatToSymMat (basisGroup 1).2.length (evalEntriesReal r v w (groupEntries kNum 1)) i.val j.val * x i * x j) ∧
      (∀ x : Fin (basisGroup 10).2.length → ℝ, 0 ≤ ∑ i, ∑ j, flatToSymMat (basisGroup 10).2.length (evalEntriesReal r v w (groupEntries kNum 10)) i.val j.val * x i * x j) := by
    have hs : sectionEntriesPoly kNum 3 = groupEntries kNum 1 ++ (groupEntries kNum 10 ++ []) := by
      simp [sectionEntriesPoly, sectionGroups]
    rw [hs, hmap_append, hmap_append] at hpsd3
    obtain ⟨p1, r1⟩ := blocksPSDReal_peel (by simp [evalEntriesReal_eq_map, groupEntries_length kNum 1 (by omega), basisGroup]) hpsd3
    obtain ⟨p10, _⟩ := blocksPSDReal_peel (by simp [evalEntriesReal_eq_map, groupEntries_length kNum 10 (by omega), basisGroup]) r1
    exact ⟨p1, p10⟩
  have hG6 : ∀ x : Fin (basisGroup 6).2.length → ℝ,
      0 ≤ ∑ i, ∑ j, flatToSymMat (basisGroup 6).2.length (evalEntriesReal r v w (groupEntries kNum 6)) i.val j.val * x i * x j := by
    have hs : sectionEntriesPoly kNum 4 = groupEntries kNum 6 ++ [] := by simp [sectionEntriesPoly, sectionGroups]
    rw [hs, hmap_append] at hpsd4
    exact (blocksPSDReal_peel (by simp [evalEntriesReal_eq_map, groupEntries_length kNum 6 (by omega), basisGroup]) hpsd4).1
  have hG3 : ∀ x : Fin (basisGroup 3).2.length → ℝ,
      0 ≤ ∑ i, ∑ j, flatToSymMat (basisGroup 3).2.length (evalEntriesReal r v w (groupEntries kNum 3)) i.val j.val * x i * x j := by
    have hs : sectionEntriesPoly kNum 5 = groupEntries kNum 3 ++ [] := by simp [sectionEntriesPoly, sectionGroups]
    rw [hs, hmap_append] at hpsd5
    exact (blocksPSDReal_peel (by simp [evalEntriesReal_eq_map, groupEntries_length kNum 3 (by omega), basisGroup]) hpsd5).1
  have hG0 : ∀ x : Fin (basisGroup 0).2.length → ℝ,
      0 ≤ ∑ i, ∑ j, flatToSymMat (basisGroup 0).2.length (evalEntriesReal r v w (groupEntries kNum 0)) i.val j.val * x i * x j := by
    have hs : sectionEntriesPoly kNum 6 = groupEntries kNum 0 ++ [] := by simp [sectionEntriesPoly, sectionGroups]
    rw [hs, hmap_append] at hpsd6
    exact (blocksPSDReal_peel (by simp [evalEntriesReal_eq_map, groupEntries_length kNum 0 (by omega), basisGroup]) hpsd6).1
  -- Conclude `0 ≤ (phiQF kNum s r).eval C`!
  have hgroups : ∀ g : Nat, g < 11 →
      ∀ x : Fin (basisGroup g).2.length → ℝ,
        0 ≤ (phiQF kNum s r).eval
          (∑ i : Fin (basisGroup g).2.length,
            (x i : ℂ) • basisMat v w (basisGroup g).1 ((basisGroup g).2.getD i.val (0, 0))) := by
    intro g hg x
    refine groupEntries_psd_implies_phi_nonneg kNum hv0 hw0 hs0 rfl rfl r g hg ?_ x
    interval_cases g
    · exact hG0
    · exact hG110.1
    · exact hG2579.1
    · exact hG3
    · exact hG4
    · exact hG2579.2.1
    · exact hG6
    · exact hG2579.2.2.1
    · exact hG8
    · exact hG2579.2.2.2
    · exact hG110.2
  have hphi_nn : 0 ≤ (phiQF kNum s r).eval C :=
    phiQF_nonneg_of_all_groups kNum hs0 rfl rfl r hgroups hC.1 hC.2.1
  -- Expand `(phiQF kNum s r).eval C`: form 0 has weight `r 0 = 10^7 > 0`, forms `1..69` are `≤ 0`!
  have hs_nn : ∀ i : T, 0 ≤ s i := by
    intro i; fin_cases i
    · change 0 ≤ s 0; rw [hs0]; norm_num
    · change 0 ≤ s 1; exact hv0
    · change 0 ≤ s 2; exact hw0
  have hs_le1 : ∀ i : T, s i ≤ 1 := by
    intro i; fin_cases i
    · change s 0 ≤ 1; rw [hs0]
    · change s 1 ≤ 1; exact hv1
    · change s 2 ≤ 1; exact le_trans hwv hv1
  have hC_swap : ConditionalAt s (swapConj C) := swapConj_conditionalAt hC
  have hsum_split : (phiQF kNum s r).eval C =
      r 0 * ((form70QF kNum s 0).eval C + (form70QF kNum s 0).eval (swapConj C)) +
      ∑ m ∈ (Finset.univ : Finset (Fin 70)).erase 0,
        r m.val * ((form70QF kNum s m).eval C + (form70QF kNum s m).eval (swapConj C)) := by
    simp only [phiQF, RealQuadForm.eval, RealQuadForm.finSum, RealQuadForm.scale,
      RealQuadForm.add, RealQuadForm.compSwapConj]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 70))]
    rfl
  have hrest_nonpos :
      ∑ m ∈ (Finset.univ : Finset (Fin 70)).erase 0,
        r m.val * ((form70QF kNum s m).eval C + (form70QF kNum s m).eval (swapConj C)) ≤ 0 := by
    refine Finset.sum_nonpos fun m hm => ?_
    have hm_ne0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hm1 : 1 ≤ m.val := by
      have : m.val ≠ 0 := fun h => hm_ne0 (Fin.ext h)
      omega
    have hrm : r m.val ≤ 0 := hr_neg m.val hm1 m.isLt
    have hf1 : 0 ≤ (form70QF kNum s m).eval C := form70QF_nonneg_of_pos kNum hC hs_nn hs_le1 hm1
    have hf2 : 0 ≤ (form70QF kNum s m).eval (swapConj C) := form70QF_nonneg_of_pos kNum hC_swap hs_nn hs_le1 hm1
    exact mul_nonpos_of_nonpos_of_nonneg hrm (add_nonneg hf1 hf2)
  have hf0_eq : (form70QF kNum s 0).eval C + (form70QF kNum s 0).eval (swapConj C) =
      2 * (54 * (kNum : ℝ) * (C.trace.re) ^ 2 - 5400 * frobSq C) := by
    rw [form70QF_zero_eval, form70QF_zero_eval, swapConj_trace_re, swapConj_frobSq]; ring
  rw [hsum_split, hf0_eq] at hphi_nn
  have hr0' : r 0 = 10000000 := hr0
  rw [hr0'] at hphi_nn
  linarith

#print axioms cert_implies_norm_bound

end Qutrit.BernsteinBridge



