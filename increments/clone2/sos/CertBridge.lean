import sos.Symmetry

/-!
# Computable Certificate Canonicalizer and Unconditional `Clone2.Physical.omega2` Bridge

Provides a purely computable canonicalizer `canonMom` / `canonEntry` matching `verify.py`
(with zero rotation derivatives and zero stationarity assumptions), proves its exact
soundness on `symMom U V ψ`, and establishes the master theorem `omega2_le_of_sos_cert`
bounding `Clone2.Physical.omega2` unconditionally from any kernel-verified integer SOS
certificate.
-/

noncomputable section
namespace Clone2.SOS

open Matrix Clone2.Physical
open scoped ComplexOrder BigOperators InnerProductSpace

/-- Canonical moment tag `(x, y, a, b)`. -/
abbrev Tag := Fin 4 × Fin 4 × List Nat × List Nat

/-! ### 1. Computable boundary stripping and axis canonicalization -/

def stripHeadA (x : Fin 4) (a : List Nat) : List Nat :=
  match a with
  | l :: rest => if l / 16 = x.val then rest else a
  | [] => []

def stripLastB (y : Fin 4) (b : List Nat) : List Nat :=
  match b.reverse with
  | l :: revRest => if l / 16 = y.val then revRest.reverse else b
  | [] => []

def stripLastA (y : Fin 4) (a b : List Nat) : List Nat × ℤ :=
  match a.reverse with
  | l :: revRest =>
    if l / 16 = y.val then (revRest.reverse, sign16 (letterMask l) (chargeW b))
    else (a, 1)
  | [] => ([], 1)

def stripHeadB (x : Fin 4) (a b : List Nat) : List Nat × ℤ :=
  match b with
  | l :: rest =>
    if l / 16 = x.val then (rest, sign16 (chargeW a) (letterMask l))
    else (b, 1)
  | [] => ([], 1)

/-- Exact 4-step boundary stripping matching `verify.py`'s `moment(x, y, a, b)`. -/
def stripBoundary (x y : Fin 4) (a b : List Nat) : List Nat × List Nat × ℤ :=
  let a1 := stripHeadA x a
  let b1 := stripLastB y b
  let p3 := stripLastA y a1 b1
  let p4 := stripHeadB x p3.1 b1
  (p3.1, p4.1, p3.2 * p4.2)

theorem symMom_stripBoundary {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat)
    (ha : validWordA a = true) (hb : validWordB b = true) :
    let res := stripBoundary x y a b
    symMom U V ψ x y a b = (res.2.2 : ℝ) * symMom U V ψ x y res.1 res.2.1 := by
  have h1 : symMom U V ψ x y a b = symMom U V ψ x y (stripHeadA x a) b ∧
      validWordA (stripHeadA x a) = true := by
    unfold stripHeadA
    cases a with
    | nil => exact ⟨rfl, ha⟩
    | cons l rest =>
      dsimp only
      by_cases hch : l / 16 = x.val
      · simp only [hch, ↓reduceIte]
        simp only [validWordA, List.all_cons, Bool.and_eq_true] at ha
        exact ⟨symMom_strip_headA hU hV ψ x y l rest b ha.1 hch, ha.2⟩
      · simp [hch, ha]
  have h2 : symMom U V ψ x y (stripHeadA x a) b =
      symMom U V ψ x y (stripHeadA x a) (stripLastB y b) ∧
      validWordB (stripLastB y b) = true := by
    unfold stripLastB
    cases hrev : b.reverse with
    | nil =>
      have hb_nil : b = [] := List.reverse_eq_nil_iff.mp hrev
      subst hb_nil; exact ⟨rfl, hb⟩
    | cons l revRest =>
      dsimp only
      have hb_eq : b = revRest.reverse ++ [l] := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_cons] using this
      by_cases hch : l / 16 = y.val
      · simp only [hch, ↓reduceIte]
        rw [hb_eq] at hb ⊢
        simp only [validWordB, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true] at hb
        exact ⟨symMom_strip_lastB hU hV ψ x y (stripHeadA x a) revRest.reverse l hb.2 hch, hb.1⟩
      · simp [hch, hb]
  have h3 : symMom U V ψ x y (stripHeadA x a) (stripLastB y b) =
      ((stripLastA y (stripHeadA x a) (stripLastB y b)).2 : ℝ) *
      symMom U V ψ x y (stripLastA y (stripHeadA x a) (stripLastB y b)).1 (stripLastB y b) := by
    have ha1 := h1.2
    generalize stripHeadA x a = a1 at ha1 ⊢
    generalize stripLastB y b = b1
    unfold stripLastA
    cases hrev : a1.reverse with
    | nil =>
      have ha_nil : a1 = [] := List.reverse_eq_nil_iff.mp hrev
      subst ha_nil; simp
    | cons l revRest =>
      dsimp only
      have ha_eq : a1 = revRest.reverse ++ [l] := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_cons] using this
      by_cases hch : l / 16 = y.val
      · simp only [hch, ↓reduceIte]
        rw [ha_eq] at ha1 ⊢
        simp only [validWordA, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true] at ha1
        exact symMom_strip_lastA hU hV ψ x y revRest.reverse b1 l ha1.2 hch
      · simp [hch]
  have h4 : symMom U V ψ x y (stripLastA y (stripHeadA x a) (stripLastB y b)).1 (stripLastB y b) =
      ((stripHeadB x (stripLastA y (stripHeadA x a) (stripLastB y b)).1 (stripLastB y b)).2 : ℝ) *
      symMom U V ψ x y (stripLastA y (stripHeadA x a) (stripLastB y b)).1
        (stripHeadB x (stripLastA y (stripHeadA x a) (stripLastB y b)).1 (stripLastB y b)).1 := by
    have hb1 := h2.2
    generalize (stripLastA y (stripHeadA x a) (stripLastB y b)).1 = a2
    generalize stripLastB y b = b1 at hb1 ⊢
    unfold stripHeadB
    cases b1 with
    | nil => simp
    | cons l rest =>
      dsimp only
      by_cases hch : l / 16 = x.val
      · simp only [hch, ↓reduceIte]
        simp only [validWordB, List.all_cons, Bool.and_eq_true] at hb1
        exact symMom_strip_headB hU hV ψ x y l a2 rest hb1.1 hch
      · simp [hch]
  dsimp only [stripBoundary]
  rw [h1.1, h2.1, h3, h4, Int.cast_mul, mul_assoc]

/-- Find the first two distinct nonzero elements of `Fin 4` in a list, and return the
    exact `S₃` permutation `p : Fin 6` sending `first ↦ 1, second ↦ 2`. -/
def firstTwoNonzero : List (Fin 4) → Fin 4 → Fin 4 → Fin 4 × Fin 4
  | [], f1, f2 => (f1, f2)
  | u :: us, f1, f2 =>
    if u = 0 then firstTwoNonzero us f1 f2
    else if f1 = 0 then firstTwoNonzero us u 0
    else if u = f1 then firstTwoNonzero us f1 f2
    else if f2 = 0 then (f1, u)
    else (f1, f2)

/-- Permutation `p : Fin 6` sending `f1 ↦ 1` (if `f1 ≠ 0`) and `f2 ↦ 2` (if `f2 ≠ 0, f2 ≠ f1`). -/
def permForPair (f1 f2 : Fin 4) : Fin 6 :=
  match f1.val, f2.val with
  | 0, _ => 0
  | 1, 0 => 0 | 1, 2 => 0 | 1, 3 => 1
  | 2, 0 => 2 | 2, 1 => 2 | 2, 3 => 4
  | 3, 0 => 5 | 3, 1 => 3 | 3, 2 => 5
  | _, _ => 0

def axesPerm (a b : List Nat) : Fin 6 × Fin 6 :=
  let all := a ++ b
  let (s0a, s0b) := firstTwoNonzero (all.map fun l => slot0 (letterMask l)) 0 0
  let (s1a, s1b) := firstTwoNonzero (all.map fun l => slot1 (letterMask l)) 0 0
  (permForPair s0a s0b, permForPair s1a s1b)

def axesTag (x y : Fin 4) (a b : List Nat) : Tag :=
  let pq := axesPerm a b
  (x, y, relabelW pq.1 pq.2 a, relabelW pq.1 pq.2 b)

theorem symMom_axesTag {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) :
    let t := axesTag x y a b
    symMom U V ψ t.1 t.2.1 t.2.2.1 t.2.2.2 = symMom U V ψ x y a b :=
  symMom_relabel U V ψ x y a b (axesPerm a b).1 (axesPerm a b).2

/-- 8-element `V₄ × {id, rev}` orbit candidates with exact signs `±1`. -/
def orbitCands (x y : Fin 4) (a b : List Nat) : List (Tag × ℤ) :=
  let flip := sign16 (chargeW a) (chargeW b)
  let csa := copySwapW a
  let csb := copySwapW b
  let psa := playerSwapW a
  let psb := playerSwapW b
  let cpsa := copySwapW psa
  let cpsb := copySwapW psb
  [ (axesTag x y a b, 1),
    (axesTag y x a.reverse b.reverse, flip),
    (axesTag (swapFin4 x) (swapFin4 y) csa csb, 1),
    (axesTag (swapFin4 y) (swapFin4 x) csa.reverse csb.reverse, flip),
    (axesTag (pswapFin4 x) (pswapFin4 y) psb psa, flip),
    (axesTag (pswapFin4 y) (pswapFin4 x) psb.reverse psa.reverse, 1),
    (axesTag (swapFin4 (pswapFin4 x)) (swapFin4 (pswapFin4 y)) cpsb cpsa, flip),
    (axesTag (swapFin4 (pswapFin4 y)) (swapFin4 (pswapFin4 x)) cpsb.reverse cpsa.reverse, 1) ]

theorem symMom_orbitCands {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) :
    ∀ p ∈ orbitCands x y a b,
      symMom U V ψ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (p.2 : ℝ) * symMom U V ψ x y a b := by
  have hch_cs : ∀ w : List Nat, chargeW (copySwapW w) = swapMask (chargeW w) := by
    intro w; induction w with
    | nil => change (0 : Fin 16) = swapMask 0; decide
    | cons l ls ih =>
      change xor16 (letterMask (copySwapLetter l)) (chargeW (copySwapW ls)) =
        swapMask (xor16 (letterMask l) (chargeW ls))
      have hlt := (swapMask (letterMask l)).isLt
      have hm : letterMask (copySwapLetter l) = swapMask (letterMask l) :=
        Fin.ext (by simp only [copySwapLetter, letterMask]; omega)
      rw [hm, ih]
      generalize letterMask l = m₁; generalize chargeW ls = m₂
      apply Fin.ext
      have h0 : ∀ m : Fin 16, slot0 (swapMask m) = slot1 m := fun m => by
        ext; simp only [slot0, swapMask]; have := (slot0 m).isLt; omega
      have h1 : ∀ m : Fin 16, slot1 (swapMask m) = slot0 m := fun m => by
        ext; simp only [slot1, swapMask]; have := (slot0 m).isLt; omega
      have e0 := congrArg Fin.val (show slot0 (swapMask (xor16 m₁ m₂)) = slot0 (xor16 (swapMask m₁) (swapMask m₂)) by
        rw [h0, slot1_xor16, slot0_xor16, h0, h0])
      have e1 := congrArg Fin.val (show slot1 (swapMask (xor16 m₁ m₂)) = slot1 (xor16 (swapMask m₁) (swapMask m₂)) by
        rw [h1, slot0_xor16, slot1_xor16, h1, h1])
      have hd1 := Nat.div_add_mod (swapMask (xor16 m₁ m₂)).val 4
      have hd2 := Nat.div_add_mod (xor16 (swapMask m₁) (swapMask m₂)).val 4
      simp only [slot0, slot1] at e0 e1; omega
  have hsg_sw : ∀ m n : Fin 16, sign16 (swapMask m) (swapMask n) = sign16 m n := by
    intro m n
    have h0 : ∀ k : Fin 16, slot0 (swapMask k) = slot1 k := fun k => by
      ext; simp only [slot0, swapMask]; have := (slot0 k).isLt; omega
    have h1 : ∀ k : Fin 16, slot1 (swapMask k) = slot0 k := fun k => by
      ext; simp only [slot1, swapMask]; have := (slot0 k).isLt; omega
    simp only [sign16, h0, h1, mul_comm]
  have hch_ps : ∀ w : List Nat, chargeW (playerSwapW w) = chargeW w := by
    intro w; induction w with
    | nil => rfl
    | cons l ls ih =>
      change xor16 (letterMask (playerSwapLetter l)) (chargeW (playerSwapW ls)) =
        xor16 (letterMask l) (chargeW ls)
      rw [ih]; congr 1; ext; simp only [letterMask, playerSwapLetter]; omega
  intro p hp
  simp only [orbitCands, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [symMom_axesTag]
  · rw [symMom_axesTag, symMom_rev]
  · rw [symMom_axesTag, symMom_copySwap]; simp
  · rw [symMom_axesTag, symMom_rev, hch_cs, hch_cs, hsg_sw, symMom_copySwap]
  · rw [symMom_axesTag, symMom_playerSwap]
  · rw [symMom_axesTag, symMom_rev, hch_ps, hch_ps, sign16_symm, symMom_playerSwap,
        ← mul_assoc, ← Int.cast_mul, sign16_sq, Int.cast_one, one_mul]
  · rw [symMom_axesTag, symMom_copySwap, symMom_playerSwap]
  · rw [symMom_axesTag, symMom_rev, hch_cs, hch_cs, hsg_sw, hch_ps, hch_ps, sign16_symm,
        symMom_copySwap, symMom_playerSwap, ← mul_assoc, ← Int.cast_mul, sign16_sq,
        Int.cast_one, one_mul]

/-- Lexicographic strict order on `List Nat` and `Tag`. -/
def listNatLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else listNatLt as bs

def tagLt (t₁ t₂ : Tag) : Bool :=
  if t₁.1.val < t₂.1.val then true
  else if t₂.1.val < t₁.1.val then false
  else if t₁.2.1.val < t₂.2.1.val then true
  else if t₂.2.1.val < t₁.2.1.val then false
  else if t₁.2.2.1 != t₂.2.2.1 then listNatLt t₁.2.2.1 t₂.2.2.1
  else listNatLt t₁.2.2.2 t₂.2.2.2

/-- Pick the lexicographically smallest `(tag, s)` from a nonempty list, returning `(tag, 0)`
    if both `(tag, s)` and `(tag, -s)` appear. -/
def pickMinCand (cands : List (Tag × ℤ)) (fallback : Tag × ℤ) : Tag × ℤ :=
  let best := cands.foldl (fun acc cur => if tagLt cur.1 acc.1 then cur else acc) fallback
  if cands.any (fun cur => decide (cur.1 = best.1) && decide (cur.2 = -best.2)) then
    (best.1, 0)
  else
    best

private theorem pickMinCand_mem_or_zero (cands : List (Tag × ℤ)) (fb : Tag × ℤ)
    (hfb : fb ∈ cands) :
    let res := pickMinCand cands fb
    (res ∈ cands) ∨ (res.2 = 0 ∧ (res.1, 1) ∈ cands ∧ (res.1, -1) ∈ cands ∨
      res.2 = 0 ∧ ∃ s : ℤ, (res.1, s) ∈ cands ∧ (res.1, -s) ∈ cands) := by
  dsimp only [pickMinCand]
  have hfold_mem : ∀ (l : List (Tag × ℤ)) (acc : Tag × ℤ),
      acc ∈ cands → (∀ z ∈ l, z ∈ cands) →
      l.foldl (fun a cur => if tagLt cur.1 a.1 then cur else a) acc ∈ cands := by
    intro l; induction l with
    | nil => intro acc hacc _; exact hacc
    | cons h t ih =>
      intro acc hacc hsub
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun z hz => hsub z (List.mem_cons_of_mem h hz))
      split_ifs
      · exact hsub h (List.mem_cons_self ..)
      · exact hacc
  set best := cands.foldl (fun acc cur => if tagLt cur.1 acc.1 then cur else acc) fb
  have hbest_mem : best ∈ cands := hfold_mem cands fb hfb (fun _ hz => hz)
  by_cases hany : cands.any (fun cur => decide (cur.1 = best.1) && decide (cur.2 = -best.2)) = true
  · simp only [hany, ↓reduceIte]
    right; right
    rw [List.any_eq_true] at hany
    obtain ⟨cur, hcur_mem, hcur_eq⟩ := hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcur_eq
    refine ⟨trivial, best.2, hbest_mem, ?_⟩
    rcases cur with ⟨t, s⟩
    simp only at hcur_eq
    rw [hcur_eq.1, hcur_eq.2] at hcur_mem
    exact hcur_mem
  · simp only [hany, Bool.false_eq_true, ↓reduceIte]
    left; exact hbest_mem

/-- Canonical `(tag, sign)` reduction matching `verify.py`'s `moment(x, y, a, b)`. -/
def canonMom (x y : Fin 4) (a b : List Nat) : Tag × ℤ :=
  let (a2, b2, s0) := stripBoundary x y a b
  if x = y ∧ ((a2.isEmpty ∧ ((chargeW b2).val &&& allowedA x ≠ 0)) ∨
              (b2.isEmpty ∧ ((chargeW a2).val &&& allowedB x ≠ 0))) then
    ((0, 0, [], []), 0)
  else
    let cands := orbitCands x y a2 b2
    let best := pickMinCand cands (axesTag x y a2 b2, 1)
    (best.1, s0 * best.2)

/-- Canonical `(tag, sign)` for an entry `u, v` matching `verify.py`'s `entry(left, right)`. -/
def canonEntry (u v : Fin 4 × List Nat × List Nat) : Tag × ℤ :=
  let e := joinW u.2.1.reverse v.2.1
  let f := joinW u.2.2.reverse v.2.2
  let (t, s) := canonMom u.1 v.1 e f
  (t, s * sign16 (chargeW u.2.2) (chargeW e))

theorem validWordA_joinCons (u : Nat) (b : List Nat)
    (hu : validLetterA u = true) (hb : validWordA b = true) :
    validWordA (joinCons u b) = true := by
  cases b with
  | nil => simp [joinCons, validWordA, hu]
  | cons v rest =>
    simp only [joinCons]
    simp only [validWordA, List.all_cons, Bool.and_eq_true] at hb
    by_cases hch : u / 16 = v / 16
    · simp only [hch, ↓reduceIte]
      by_cases hp : (u % 16) ^^^ (v % 16) = 0
      · simp [hp, validWordA, hb.2]
      · simp only [hp, ↓reduceIte, validWordA, List.all_cons, Bool.and_eq_true]
        refine ⟨?_, hb.2⟩
        simp only [validLetterA, Bool.and_eq_true, decide_eq_true_eq] at hu hb ⊢
        have hlt : (u % 16) ^^^ (v % 16) < 16 := (xor16 (letterMask u) (letterMask v)).isLt
        have hd : (16 * (v / 16) + ((u % 16) ^^^ (v % 16))) / 16 = v / 16 := by omega
        have hm : (16 * (v / 16) + ((u % 16) ^^^ (v % 16))) % 16 = (u % 16) ^^^ (v % 16) := by omega
        rw [hd, hm]
        refine ⟨⟨hb.1.1.1, by omega⟩, ?_⟩
        have ha1 : u % 16 &&& allowedANat (v / 16) = u % 16 := by rw [← hch]; exact hu.2
        have ha2 : v % 16 &&& allowedANat (v / 16) = v % 16 := hb.1.2
        apply Nat.eq_of_testBit_eq; intro k
        have h1 := congrArg (fun z => z.testBit k) ha1
        have h2 := congrArg (fun z => z.testBit k) ha2
        simp only [Nat.testBit_and, Nat.testBit_xor] at h1 h2 ⊢
        cases hu' : (u % 16).testBit k <;> cases hv' : (v % 16).testBit k <;>
          cases hm' : (allowedANat (v / 16)).testBit k <;> simp_all
    · simp [hch, validWordA, hu, hb.1, hb.2]

theorem validWordB_joinCons (u : Nat) (b : List Nat)
    (hu : validLetterB u = true) (hb : validWordB b = true) :
    validWordB (joinCons u b) = true := by
  cases b with
  | nil => simp [joinCons, validWordB, hu]
  | cons v rest =>
    simp only [joinCons]
    simp only [validWordB, List.all_cons, Bool.and_eq_true] at hb
    by_cases hch : u / 16 = v / 16
    · simp only [hch, ↓reduceIte]
      by_cases hp : (u % 16) ^^^ (v % 16) = 0
      · simp [hp, validWordB, hb.2]
      · simp only [hp, ↓reduceIte, validWordB, List.all_cons, Bool.and_eq_true]
        refine ⟨?_, hb.2⟩
        simp only [validLetterB, Bool.and_eq_true, decide_eq_true_eq] at hu hb ⊢
        have hlt : (u % 16) ^^^ (v % 16) < 16 := (xor16 (letterMask u) (letterMask v)).isLt
        have hd : (16 * (v / 16) + ((u % 16) ^^^ (v % 16))) / 16 = v / 16 := by omega
        have hm : (16 * (v / 16) + ((u % 16) ^^^ (v % 16))) % 16 = (u % 16) ^^^ (v % 16) := by omega
        rw [hd, hm]
        refine ⟨⟨hb.1.1.1, by omega⟩, ?_⟩
        have ha1 : u % 16 &&& allowedBNat (v / 16) = u % 16 := by rw [← hch]; exact hu.2
        have ha2 : v % 16 &&& allowedBNat (v / 16) = v % 16 := hb.1.2
        apply Nat.eq_of_testBit_eq; intro k
        have h1 := congrArg (fun z => z.testBit k) ha1
        have h2 := congrArg (fun z => z.testBit k) ha2
        simp only [Nat.testBit_and, Nat.testBit_xor] at h1 h2 ⊢
        cases hu' : (u % 16).testBit k <;> cases hv' : (v % 16).testBit k <;>
          cases hm' : (allowedBNat (v / 16)).testBit k <;> simp_all
    · simp [hch, validWordB, hu, hb.1, hb.2]

theorem validWordA_joinW (a b : List Nat) (ha : validWordA a = true) (hb : validWordA b = true) :
    validWordA (joinW a b) = true := by
  induction a with
  | nil => exact hb
  | cons u rest ih =>
    simp only [validWordA, List.all_cons, Bool.and_eq_true] at ha
    exact validWordA_joinCons u _ ha.1 (ih ha.2)

theorem validWordB_joinW (a b : List Nat) (ha : validWordB a = true) (hb : validWordB b = true) :
    validWordB (joinW a b) = true := by
  induction a with
  | nil => exact hb
  | cons u rest ih =>
    simp only [validWordB, List.all_cons, Bool.and_eq_true] at ha
    exact validWordB_joinCons u _ ha.1 (ih ha.2)

theorem validWordA_reverse (a : List Nat) (ha : validWordA a = true) :
    validWordA a.reverse = true := by
  simp only [validWordA, List.all_reverse]; exact ha

theorem validWordB_reverse (b : List Nat) (hb : validWordB b = true) :
    validWordB b.reverse = true := by
  simp only [validWordB, List.all_reverse]; exact hb

private theorem validLetterA_relabel_cb (p q : Fin 6) (l : Nat) (hl : validLetterA l = true) :
    validLetterA (relabelLetter p q l) = true := by
  simp only [validLetterA, Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
  obtain ⟨⟨hch, hpos⟩, hallow⟩ := hl
  have hlt := (relabelMask p q (letterMask l)).isLt
  have hd : relabelLetter p q l / 16 = l / 16 := by simp only [relabelLetter]; omega
  have hm : relabelLetter p q l % 16 = (relabelMask p q (letterMask l)).val := by simp only [relabelLetter]; omega
  rw [hd, hm]
  refine ⟨⟨hch, ?_⟩, ?_⟩
  · by_contra hz
    have h0 : relabelMask p q (letterMask l) = 0 := Fin.ext (by omega)
    have hinv := congrArg (relabelMask (inv6 p) (inv6 q)) h0
    rw [← relabelMask_mul6, mul6_inv6_left, mul6_inv6_left, relabelMask_zero] at hinv
    have hz0 : relabelMask (inv6 p) (inv6 q) 0 = 0 := by ext; simp [relabelMask, slot0, slot1, perm3]
    have hl0 : (letterMask l).val = 0 := congrArg Fin.val (hinv.trans hz0)
    simp only [letterMask] at hl0; omega
  · generalize hxc : l / 16 = c at hch hallow ⊢
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · simp only [allowedANat]; generalize relabelMask p q (letterMask l) = z; fin_cases z <;> decide
    · simp only [allowedANat] at hallow ⊢
      have hs1 : slot1 (letterMask l) = 0 := by
        have : (letterMask l).val &&& 12 = (letterMask l).val := hallow
        revert this; generalize letterMask l = z; fin_cases z <;> decide
      have hs1' : slot1 (relabelMask p q (letterMask l)) = 0 := by rw [slot1_relabelMask, hs1]; rfl
      revert hs1'; generalize relabelMask p q (letterMask l) = z; fin_cases z <;> decide
    · simp only [allowedANat] at hallow ⊢
      have hs0 : slot0 (letterMask l) = 0 := by
        have : (letterMask l).val &&& 3 = (letterMask l).val := hallow
        revert this; generalize letterMask l = z; fin_cases z <;> decide
      have hs0' : slot0 (relabelMask p q (letterMask l)) = 0 := by rw [slot0_relabelMask, hs0]; rfl
      revert hs0'; generalize relabelMask p q (letterMask l) = z; fin_cases z <;> decide
    · simp only [allowedANat, Nat.and_zero] at hallow; omega

private theorem validLetterB_relabel_cb (p q : Fin 6) (l : Nat) (hl : validLetterB l = true) :
    validLetterB (relabelLetter p q l) = true := by
  simp only [validLetterB, Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
  obtain ⟨⟨hch, hpos⟩, hallow⟩ := hl
  have hlt := (relabelMask p q (letterMask l)).isLt
  have hd : relabelLetter p q l / 16 = l / 16 := by simp only [relabelLetter]; omega
  have hm : relabelLetter p q l % 16 = (relabelMask p q (letterMask l)).val := by simp only [relabelLetter]; omega
  rw [hd, hm]
  refine ⟨⟨hch, ?_⟩, ?_⟩
  · by_contra hz
    have h0 : relabelMask p q (letterMask l) = 0 := Fin.ext (by omega)
    have hinv := congrArg (relabelMask (inv6 p) (inv6 q)) h0
    rw [← relabelMask_mul6, mul6_inv6_left, mul6_inv6_left, relabelMask_zero] at hinv
    have hz0 : relabelMask (inv6 p) (inv6 q) 0 = 0 := by ext; simp [relabelMask, slot0, slot1, perm3]
    have hl0 : (letterMask l).val = 0 := congrArg Fin.val (hinv.trans hz0)
    simp only [letterMask] at hl0; omega
  · generalize hxc : l / 16 = c at hch hallow ⊢
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · simp only [allowedBNat, Nat.and_zero] at hallow; omega
    · simp only [allowedBNat] at hallow ⊢
      have hs0 : slot0 (letterMask l) = 0 := by
        have : (letterMask l).val &&& 3 = (letterMask l).val := hallow
        revert this; generalize letterMask l = z; fin_cases z <;> decide
      have hs0' : slot0 (relabelMask p q (letterMask l)) = 0 := by rw [slot0_relabelMask, hs0]; rfl
      revert hs0'; generalize relabelMask p q (letterMask l) = z; fin_cases z <;> decide
    · simp only [allowedBNat] at hallow ⊢
      have hs1 : slot1 (letterMask l) = 0 := by
        have : (letterMask l).val &&& 12 = (letterMask l).val := hallow
        revert this; generalize letterMask l = z; fin_cases z <;> decide
      have hs1' : slot1 (relabelMask p q (letterMask l)) = 0 := by rw [slot1_relabelMask, hs1]; rfl
      revert hs1'; generalize relabelMask p q (letterMask l) = z; fin_cases z <;> decide
    · simp only [allowedBNat]; generalize relabelMask p q (letterMask l) = z; fin_cases z <;> decide

theorem validWordA_relabelW (p q : Fin 6) (a : List Nat) (ha : validWordA a = true) :
    validWordA (relabelW p q a) = true := by
  induction a with
  | nil => rfl
  | cons l ls ih =>
    simp only [validWordA, relabelW, List.map_cons, List.all_cons, Bool.and_eq_true] at ha ⊢
    exact ⟨validLetterA_relabel_cb p q l ha.1, ih ha.2⟩

theorem validWordB_relabelW (p q : Fin 6) (b : List Nat) (hb : validWordB b = true) :
    validWordB (relabelW p q b) = true := by
  induction b with
  | nil => rfl
  | cons l ls ih =>
    simp only [validWordB, relabelW, List.map_cons, List.all_cons, Bool.and_eq_true] at hb ⊢
    exact ⟨validLetterB_relabel_cb p q l hb.1, ih hb.2⟩

theorem symMom_eq_canonMom {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat)
    (ha : validWordA a = true) (hb : validWordB b = true) :
    let res := canonMom x y a b
    symMom U V ψ x y a b = (res.2 : ℝ) * symMom U V ψ res.1.1 res.1.2.1 res.1.2.2.1 res.1.2.2.2 := by
  dsimp only [canonMom]
  have hst := symMom_stripBoundary hU hV ψ x y a b ha hb
  generalize hsb : stripBoundary x y a b = sb at hst ⊢
  rcases sb with ⟨a2, b2, s0⟩
  dsimp only at hst ⊢
  rw [hst]
  by_cases hanti : x = y ∧ ((a2.isEmpty ∧ ((chargeW b2).val &&& allowedA x ≠ 0)) ∨
                            (b2.isEmpty ∧ ((chargeW a2).val &&& allowedB x ≠ 0)))
  · rw [if_pos hanti]
    dsimp only
    rw [Int.cast_zero, zero_mul]
    obtain ⟨rfl, h1 | h2⟩ := hanti
    · have ha2 : a2 = [] := List.isEmpty_iff.mp h1.1
      rw [ha2, symMom_zero_of_antiA hU hV ψ x b2 h1.2, mul_zero]
    · have hb2 : b2 = [] := List.isEmpty_iff.mp h2.1
      rw [hb2, symMom_zero_of_antiB hU hV ψ x a2 h2.2, mul_zero]
  · rw [if_neg hanti]
    dsimp only
    have hfb : (axesTag x y a2 b2, (1 : ℤ)) ∈ orbitCands x y a2 b2 := List.mem_cons_self ..
    have hpick := pickMinCand_mem_or_zero (orbitCands x y a2 b2) (axesTag x y a2 b2, 1) hfb
    set best := pickMinCand (orbitCands x y a2 b2) (axesTag x y a2 b2, 1)
    rcases hpick with hmem | hzero
    · have heq := symMom_orbitCands U V ψ x y a2 b2 best hmem
      have hsq : best.2 * best.2 = 1 := by
        simp only [orbitCands, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h | h | h | h <;> rw [h] <;>
          first | rfl | exact sign16_sq _ _
      have hsqR : (best.2 : ℝ) * (best.2 : ℝ) = 1 := by exact_mod_cast hsq
      rw [Int.cast_mul, mul_assoc]
      apply congrArg ((s0 : ℝ) * ·)
      rw [heq, ← mul_assoc, hsqR, one_mul]
    · have hb0 : best.2 = 0 := by rcases hzero with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have hzero_val : symMom U V ψ x y a2 b2 = 0 := by
        rcases hzero with ⟨_, h1, h2⟩ | ⟨_, s, h1, h2⟩
        · have e1 := symMom_orbitCands U V ψ x y a2 b2 (best.1, 1) h1
          have e2 := symMom_orbitCands U V ψ x y a2 b2 (best.1, -1) h2
          simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul] at e1 e2
          linarith
        · have e1 := symMom_orbitCands U V ψ x y a2 b2 (best.1, s) h1
          have e2 := symMom_orbitCands U V ψ x y a2 b2 (best.1, -s) h2
          have hs_sq : s * s = 1 := by
            simp only [orbitCands, List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with h | h | h | h | h | h | h | h
            all_goals
              have hs' := congrArg Prod.snd h
              dsimp at hs'
              rw [hs']
              first | rfl | exact sign16_sq _ _
          have hs_ne : (s : ℝ) ≠ 0 := by
            intro hz; have : (s : ℝ) * (s : ℝ) = 1 := by exact_mod_cast hs_sq
            rw [hz, zero_mul] at this; norm_num at this
          simp only [Int.cast_neg, neg_mul] at e2
          have h2s : (s : ℝ) * symMom U V ψ x y a2 b2 = 0 := by linarith
          exact (mul_eq_zero.mp h2s).resolve_left hs_ne
      rw [hb0, mul_zero, Int.cast_zero, zero_mul, hzero_val, mul_zero]

theorem symEntry_eq_canonEntry {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (u v : Fin 4 × List Nat × List Nat)
    (hua : validWordA u.2.1 = true) (hub : validWordB u.2.2 = true)
    (hva : validWordA v.2.1 = true) (hvb : validWordB v.2.2 = true) :
    let res := canonEntry u v
    symEntry U V ψ u v = (res.2 : ℝ) * symMom U V ψ res.1.1 res.1.2.1 res.1.2.2.1 res.1.2.2.2 := by
  dsimp only [canonEntry, symEntry]
  have he : validWordA (joinW u.2.1.reverse v.2.1) = true :=
    validWordA_joinW _ _ (validWordA_reverse _ hua) hva
  have hf : validWordB (joinW u.2.2.reverse v.2.2) = true :=
    validWordB_joinW _ _ (validWordB_reverse _ hub) hvb
  rw [symMom_eq_canonMom hU hV ψ u.1 v.1 _ _ he hf]
  simp only [Int.cast_mul]; ring

/-! ### 2. Indexed certificate accumulator and master upper-bound theorem -/

/-- A row in an SOS certificate block: `((x, a, b), f, g)`. -/
abbrev CertRow := (Fin 4 × List Nat × List Nat) × Fin 4 × Fin 4

/-- An SOS certificate block: `(rows, F)` where `F` has `rows.size` rows and `rank` columns. -/
structure CertBlock where
  rows : Array CertRow
  factor : Array (Array ℤ)

/-- Evaluate an integer coefficient array against a moment table `M : Tag → ℝ`. -/
def evalArr (M : Tag → ℝ) (tags : Array Tag) (acc : Array ℤ) : ℝ :=
  ∑ k : Fin tags.size, (acc.getD k.val 0 : ℝ) * M tags[k]

/-- Fast linear index scan for `t` in `tags` (zero `List.finRange` allocation). -/
def findTagIdxAux (tags : Array Tag) (t : Tag) : ℕ → Option (Fin tags.size)
  | 0 => none
  | n + 1 =>
    let idx := tags.size - (n + 1)
    if h : idx < tags.size then
      if tags[idx] = t then some ⟨idx, h⟩
      else findTagIdxAux tags t n
    else none

def findTagIdx (tags : Array Tag) (t : Tag) : Option (Fin tags.size) :=
  findTagIdxAux tags t tags.size

private theorem findTagIdxAux_spec (tags : Array Tag) (t : Tag) (n : ℕ) (k : Fin tags.size)
    (h : findTagIdxAux tags t n = some k) : tags[k] = t := by
  induction n with
  | zero => simp [findTagIdxAux] at h
  | succ m ih =>
    unfold findTagIdxAux at h
    dsimp only at h
    split_ifs at h with hlt heq
    · injection h with hk; rw [← hk]; exact heq
    · exact ih h

theorem findTagIdx_spec (tags : Array Tag) (t : Tag) (k : Fin tags.size)
    (h : findTagIdx tags t = some k) : tags[k] = t :=
  findTagIdxAux_spec tags t tags.size k h

/-- Add `c * M(t)` into `acc`, returning `none` if `c ≠ 0` and `t ∉ tags`. -/
def addTerm (tags : Array Tag) (acc : Array ℤ) (t : Tag) (c : ℤ) : Option (Array ℤ) :=
  if c = 0 then some acc
  else match findTagIdx tags t with
    | none => none
    | some k => some (acc.setIfInBounds k.val (acc.getD k.val 0 + c))

theorem addTerm_size (tags : Array Tag) (acc acc' : Array ℤ) (t : Tag) (c : ℤ)
    (h : addTerm tags acc t c = some acc') : acc'.size = acc.size := by
  unfold addTerm at h
  split_ifs at h with hc
  · injection h with h'; rw [← h']
  · cases hf : findTagIdx tags t with
    | none => simp [hf] at h
    | some k =>
      simp only [hf, Option.some.injEq] at h
      rw [← h, Array.size_setIfInBounds]

private theorem getD_eq_getElem {α : Type} (a : Array α) (i : ℕ) (d : α) (hi : i < a.size) :
    a.getD i d = a[i] := by simp [Array.getD, hi]

theorem evalArr_addTerm (M : Tag → ℝ) (tags : Array Tag) (acc acc' : Array ℤ)
    (hsz : acc.size = tags.size) (t : Tag) (c : ℤ)
    (h : addTerm tags acc t c = some acc') :
    evalArr M tags acc' = evalArr M tags acc + (c : ℝ) * M t := by
  unfold addTerm at h
  split_ifs at h with hc
  · injection h with h'; rw [← h', hc]; simp
  · cases hf : findTagIdx tags t with
    | none => simp [hf] at h
    | some k =>
      simp only [hf, Option.some.injEq] at h
      have htk : tags[k] = t := findTagIdx_spec tags t k hf
      rw [← h]
      unfold evalArr
      have hterm : ∀ j : Fin tags.size,
          ((acc.setIfInBounds k.val (acc.getD k.val 0 + c)).getD j.val 0 : ℝ) * M tags[j] =
          (acc.getD j.val 0 : ℝ) * M tags[j] + if j = k then (c : ℝ) * M t else 0 := by
        intro j
        have hkj : k.val < acc.size := by omega
        have hjlt : j.val < (acc.setIfInBounds k.val (acc.getD k.val 0 + c)).size := by
          rw [Array.size_setIfInBounds]; omega
        have hjlt' : j.val < acc.size := by omega
        rw [getD_eq_getElem _ _ _ hjlt, Array.getElem_setIfInBounds (hj := hjlt')]
        by_cases heq : k.val = j.val
        · have hjk : j = k := Fin.ext heq.symm
          simp only [heq, ↓reduceIte, hjk, htk, Int.cast_add]; ring
        · have hne : j ≠ k := fun h => heq (congrArg Fin.val h.symm)
          simp only [heq, hne, ↓reduceIte, add_zero, getD_eq_getElem _ _ _ hjlt']
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Fold `addTerm` over a list of `(Tag × ℤ)` pairs. -/
def addTerms (tags : Array Tag) (acc : Array ℤ) : List (Tag × ℤ) → Option (Array ℤ)
  | [] => some acc
  | (t, c) :: rest =>
    match addTerm tags acc t c with
    | none => none
    | some acc1 => addTerms tags acc1 rest

theorem addTerms_size (tags : Array Tag) (acc acc' : Array ℤ) (L : List (Tag × ℤ))
    (h : addTerms tags acc L = some acc') : acc'.size = acc.size := by
  induction L generalizing acc with
  | nil => simp only [addTerms, Option.some.injEq] at h; rw [← h]
  | cons p rest ih =>
    rcases p with ⟨t, c⟩
    simp only [addTerms] at h
    cases ha : addTerm tags acc t c with
    | none => simp [ha] at h
    | some acc1 =>
      simp only [ha] at h
      exact (ih acc1 h).trans (addTerm_size tags acc acc1 t c ha)

theorem evalArr_addTerms (M : Tag → ℝ) (tags : Array Tag) (acc acc' : Array ℤ)
    (hsz : acc.size = tags.size) (L : List (Tag × ℤ))
    (h : addTerms tags acc L = some acc') :
    evalArr M tags acc' = evalArr M tags acc + (L.map fun p => (p.2 : ℝ) * M p.1).sum := by
  induction L generalizing acc with
  | nil => simp only [addTerms, Option.some.injEq] at h; rw [← h]; simp
  | cons p rest ih =>
    rcases p with ⟨t, c⟩
    simp only [addTerms] at h
    cases ha : addTerm tags acc t c with
    | none => simp [ha] at h
    | some acc1 =>
      simp only [ha] at h
      have hsz1 : acc1.size = tags.size := (addTerm_size tags acc acc1 t c ha).trans hsz
      rw [ih acc1 hsz1 h, evalArr_addTerm M tags acc acc1 hsz t c ha]
      simp only [List.map_cons, List.sum_cons]; ring

/-- Objective terms `scale² * ∑_{x,y} canonMom x y [] []`. -/
def objTerms (scale : ℕ) : List (Tag × ℤ) :=
  (List.finRange 4).flatMap fun x =>
    (List.finRange 4).map fun y =>
      let (t, s) := canonMom x y [] []
      (t, (scale : ℤ) ^ 2 * s)

/-- All valid-word checks for a certificate block. -/
def blockValid (blk : CertBlock) : Bool :=
  decide (blk.rows.size = blk.factor.size) &&
  blk.rows.toList.all (fun r => validWordA r.1.2.1 && validWordB r.1.2.2) &&
  (match blk.factor.toList with
   | [] => true
   | r0 :: _ => blk.factor.toList.all (fun r => decide (r.size = r0.size)))

/-- Dot product of two integer factor rows `F[i] · F[j]`. -/
def rowDot (r1 r2 : Array ℤ) : ℤ :=
  (List.finRange r1.size).foldl (fun acc k => acc + r1[k] * r2.getD k.val 0) 0

/-- Insert `(k, v)` into an association list, summing duplicate keys. -/
def insertAcc {α : Type} [DecidableEq α] (k : α) (v : ℤ) : List (α × ℤ) → List (α × ℤ)
  | [] => [(k, v)]
  | (k', v') :: rest => if k = k' then (k', v' + v) :: rest else (k', v') :: insertAcc k v rest

private theorem eval_insertAcc {α : Type} [DecidableEq α] (F : α → ℝ) (k : α) (v : ℤ) (l : List (α × ℤ)) :
    ((insertAcc k v l).map fun x => (x.2 : ℝ) * F x.1).sum =
      (v : ℝ) * F k + (l.map fun x => (x.2 : ℝ) * F x.1).sum := by
  induction l with
  | nil => simp [insertAcc]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [insertAcc]
    split_ifs with h
    · subst h; simp only [List.map_cons, List.sum_cons, Int.cast_add]; ring
    · simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem mem_insertAcc {α : Type} [DecidableEq α] {P : α → Prop} {k : α} {v : ℤ} {l : List (α × ℤ)}
    (hk : P k) (hl : ∀ x ∈ l, P x.1) : ∀ x ∈ insertAcc k v l, P x.1 := by
  induction l with
  | nil =>
    intro x hx; simp only [insertAcc, List.mem_singleton] at hx; rw [hx]; exact hk
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [insertAcc]
    split_ifs with h
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hl (k', v') (List.mem_cons_self ..)
      · exact hl x (List.mem_cons_of_mem _ hx)
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hl (k', v') (List.mem_cons_self ..)
      · exact ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) x hx

/-- Fast lookup-table version of `correlC` (avoids `Finset.sum` inside kernel reduction!). -/
def correlFast (f h : Fin 4) (p : Fin 6) : ℤ :=
  match f.val, h.val, p.val with
  | 0, 0, _ => 6
  | 1, 1, 0 | 1, 1, 1 => 12
  | 1, 1, _ => -6
  | 1, 2, 0 | 1, 2, 1 => 0
  | 1, 2, 2 | 1, 2, 4 => 6
  | 1, 2, _ => -6
  | 2, 1, 0 | 2, 1, 1 => 0
  | 2, 1, 2 | 2, 1, 3 => 6
  | 2, 1, _ => -6
  | 2, 2, 0 => 4
  | 2, 2, 1 => -4
  | 2, 2, 2 | 2, 2, 5 => 2
  | 2, 2, _ => -2
  | 3, 3, 0 | 3, 3, 3 | 3, 3, 4 => 6
  | 3, 3, _ => -6
  | _, _, _ => 0

theorem correlFast_eq (f h : Fin 4) (p : Fin 6) : correlFast f h p = correlC f h p := by
  fin_cases f <;> fin_cases h <;> fin_cases p <;> decide

/-- Explicit list of `Fin 6` elements (zero `List.finRange` proof overhead). -/
def fin6List : List (Fin 6) := [0, 1, 2, 3, 4, 5]

/-- Compressed relative orbit of `(a, b)` under `S₃ × S₃` weighted by `correlFast`.
    Collapses identical relabeled word pairs before invoking `canonEntry` (10x–17x faster). -/
def relOrbit (f1 f2 g1 g2 : Fin 4) (a b : List Nat) : List ((List Nat × List Nat) × ℤ) :=
  fin6List.foldl (fun acc p =>
    fin6List.foldl (fun acc2 q =>
      let w := correlFast f1 f2 p * correlFast g1 g2 q
      if w = 0 then acc2 else insertAcc (relabelW p q a, relabelW p q b) w acc2) acc) []

private theorem eval_relOrbit (F : List Nat × List Nat → ℝ) (f1 f2 g1 g2 : Fin 4) (a b : List Nat) :
    ((relOrbit f1 f2 g1 g2 a b).map fun x => (x.2 : ℝ) * F x.1).sum =
      ∑ p : Fin 6, ∑ q : Fin 6,
        ((correlC f1 f2 p * correlC g1 g2 q : ℤ) : ℝ) * F (relabelW p q a, relabelW p q b) := by
  have hinner : ∀ (p : Fin 6) (lq : List (Fin 6)) (init : List ((List Nat × List Nat) × ℤ)),
      ((lq.foldl (fun acc2 q =>
        let w := correlFast f1 f2 p * correlFast g1 g2 q
        if w = 0 then acc2 else insertAcc (relabelW p q a, relabelW p q b) w acc2) init).map
          fun x => (x.2 : ℝ) * F x.1).sum =
      (init.map fun x => (x.2 : ℝ) * F x.1).sum +
        (lq.map fun q => ((correlC f1 f2 p * correlC g1 g2 q : ℤ) : ℝ) *
          F (relabelW p q a, relabelW p q b)).sum := by
    intro p lq; induction lq with
    | nil => intro init; simp
    | cons q qs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, correlFast_eq, correlFast_eq]
      by_cases hw : correlC f1 f2 p * correlC g1 g2 q = 0
      · simp [hw]
      · simp only [hw, ↓reduceIte, eval_insertAcc]; ring
  have houter : ∀ (lp : List (Fin 6)) (init : List ((List Nat × List Nat) × ℤ)),
      ((lp.foldl (fun acc p =>
        fin6List.foldl (fun acc2 q =>
          let w := correlFast f1 f2 p * correlFast g1 g2 q
          if w = 0 then acc2 else insertAcc (relabelW p q a, relabelW p q b) w acc2) acc) init).map
            fun x => (x.2 : ℝ) * F x.1).sum =
      (init.map fun x => (x.2 : ℝ) * F x.1).sum +
        (lp.map fun p => ∑ q : Fin 6, ((correlC f1 f2 p * correlC g1 g2 q : ℤ) : ℝ) *
          F (relabelW p q a, relabelW p q b)).sum := by
    intro lp; induction lp with
    | nil => intro init; simp
    | cons p ps ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, hinner]
      have hfin : (fin6List.map fun q => ((correlC f1 f2 p * correlC g1 g2 q : ℤ) : ℝ) *
          F (relabelW p q a, relabelW p q b)).sum =
          ∑ q : Fin 6, ((correlC f1 f2 p * correlC g1 g2 q : ℤ) : ℝ) *
            F (relabelW p q a, relabelW p q b) := rfl
      rw [hfin]; ring
  unfold relOrbit
  rw [houter]; simp only [List.map_nil, List.sum_nil, zero_add]
  rfl

private theorem relOrbit_valid (f1 f2 g1 g2 : Fin 4) (a b : List Nat)
    (ha : validWordA a = true) (hb : validWordB b = true) :
    ∀ x ∈ relOrbit f1 f2 g1 g2 a b, validWordA x.1.1 = true ∧ validWordB x.1.2 = true := by
  let P : List Nat × List Nat → Prop := fun ab => validWordA ab.1 = true ∧ validWordB ab.2 = true
  have hinner : ∀ (p : Fin 6) (lq : List (Fin 6)) (init : List ((List Nat × List Nat) × ℤ)),
      (∀ x ∈ init, P x.1) →
      ∀ x ∈ lq.foldl (fun acc2 q =>
        let w := correlFast f1 f2 p * correlFast g1 g2 q
        if w = 0 then acc2 else insertAcc (relabelW p q a, relabelW p q b) w acc2) init, P x.1 := by
    intro p lq; induction lq with
    | nil => intro init hinit; exact hinit
    | cons q qs ih =>
      intro init hinit
      simp only [List.foldl_cons]
      refine ih _ ?_
      split_ifs
      · exact hinit
      · exact mem_insertAcc ⟨validWordA_relabelW p q a ha, validWordB_relabelW p q b hb⟩ hinit
  have houter : ∀ (lp : List (Fin 6)) (init : List ((List Nat × List Nat) × ℤ)),
      (∀ x ∈ init, P x.1) →
      ∀ x ∈ lp.foldl (fun acc p =>
        fin6List.foldl (fun acc2 q =>
          let w := correlFast f1 f2 p * correlFast g1 g2 q
          if w = 0 then acc2 else insertAcc (relabelW p q a, relabelW p q b) w acc2) acc) init, P x.1 := by
    intro lp; induction lp with
    | nil => intro init hinit; exact hinit
    | cons p ps ih =>
      intro init hinit
      simp only [List.foldl_cons]
      exact ih _ (hinner p fin6List init hinit)
  exact houter fin6List [] (fun _ hx => by simp at hx)

private theorem symEntry_comm {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (u v : Fin 4 × List Nat × List Nat) :
    symEntry U V ψ u v = symEntry U V ψ v u := by
  have hraw : ∀ {d1 d2 : ℕ} (U' : Challenge → Matrix (Reg d1) (Reg d1) ℂ)
      (V' : Challenge → Matrix (Reg d2) (Reg d2) ℂ)
      (_ : ∀ c, U' c ∈ Matrix.unitaryGroup (Reg d1) ℂ)
      (_ : ∀ c, V' c ∈ Matrix.unitaryGroup (Reg d2) ℂ)
      (φ : EuclideanSpace ℂ (Idx d1 d2)) (p q : Fin 6),
      (sign16 (chargeW u.2.2) (chargeW (joinW u.2.1.reverse v.2.1)) : ℝ) *
        rawMom U' V' φ u.1 v.1 (relabelW p q (joinW u.2.1.reverse v.2.1))
          (relabelW p q (joinW u.2.2.reverse v.2.2)) =
      (sign16 (chargeW v.2.2) (chargeW (joinW v.2.1.reverse u.2.1)) : ℝ) *
        rawMom U' V' φ v.1 u.1 (relabelW p q (joinW v.2.1.reverse u.2.1))
          (relabelW p q (joinW v.2.2.reverse u.2.2)) := by
    intro d1 d2 U' V' hU' hV' φ p q
    have h1 := rawMom_inner_word hU' hV' φ u.1 v.1
      (relabelW p q u.2.1) (relabelW p q u.2.2) (relabelW p q v.2.1) (relabelW p q v.2.2)
    have h2 := rawMom_inner_word hU' hV' φ v.1 u.1
      (relabelW p q v.2.1) (relabelW p q v.2.2) (relabelW p q u.2.1) (relabelW p q u.2.2)
    have hconj : (⟪(evalWordA U' (relabelW p q u.2.1) * evalWordB V' (relabelW p q u.2.2)).toEuclideanLin (gVec U' V' φ u.1),
        (evalWordA U' (relabelW p q v.2.1) * evalWordB V' (relabelW p q v.2.2)).toEuclideanLin (gVec U' V' φ v.1)⟫_ℂ).re =
      (⟪(evalWordA U' (relabelW p q v.2.1) * evalWordB V' (relabelW p q v.2.2)).toEuclideanLin (gVec U' V' φ v.1),
        (evalWordA U' (relabelW p q u.2.1) * evalWordB V' (relabelW p q u.2.2)).toEuclideanLin (gVec U' V' φ u.1)⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [← relabelW_reverse, ← relabelW_joinW, ← relabelW_reverse, ← relabelW_joinW,
        chargeW_relabelW, chargeW_relabelW, sign16_relabelMask] at h1 h2
    linarith
  unfold symEntry symMom v4Mom
  rw [mul_left_comm, mul_left_comm (sign16 _ _ : ℝ)]
  apply congrArg ((1 / 36 : ℝ) * ·)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 := hraw U V hU hV ψ p q
  have h2 := hraw (copySwapU U) (copySwapV V) (copySwapU_unitary hU) (copySwapV_unitary hV) (copySwapPsi ψ) p q
  have h3 := hraw (playerSwapU V) (playerSwapV U) (playerSwapU_unitary hV) (playerSwapV_unitary hU) (playerSwapPsi ψ) p q
  have h4 := hraw (copySwapU (playerSwapU V)) (copySwapV (playerSwapV U))
    (copySwapU_unitary (playerSwapU_unitary hV)) (copySwapV_unitary (playerSwapV_unitary hU))
    (copySwapPsi (playerSwapPsi ψ)) p q
  linarith

private theorem symEntry_relabel {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (p q : Fin 6) (u v : Fin 4 × List Nat × List Nat) :
    symEntry U V ψ (u.1, relabelW p q u.2.1, relabelW p q u.2.2)
      (v.1, relabelW p q v.2.1, relabelW p q v.2.2) = symEntry U V ψ u v := by
  unfold symEntry
  rw [← relabelW_reverse, ← relabelW_joinW, ← relabelW_reverse, ← relabelW_joinW,
      chargeW_relabelW, chargeW_relabelW, sign16_relabelMask, symMom_relabel]

private theorem correlC_swap (f1 f2 : Fin 4) (p : Fin 6) :
    correlC f1 f2 p = correlC f2 f1 (inv6 p) := by
  fin_cases f1 <;> fin_cases f2 <;> fin_cases p <;> decide

theorem addTerms_append (tags : Array Tag) (acc acc1 acc2 : Array ℤ) (L1 L2 : List (Tag × ℤ))
    (h1 : addTerms tags acc L1 = some acc1) (h2 : addTerms tags acc1 L2 = some acc2) :
    addTerms tags acc (L1 ++ L2) = some acc2 := by
  induction L1 generalizing acc with
  | nil =>
    simp only [addTerms, Option.some.injEq] at h1
    subst h1; exact h2
  | cons p rest ih =>
    rcases p with ⟨t, c⟩
    simp only [List.cons_append, addTerms] at h1 ⊢
    cases ha : addTerm tags acc t c with
    | none => simp [ha] at h1
    | some acc' =>
      simp only [ha] at h1
      exact ih acc' h1

/-- Terms contributed by a single row `i` (`j ≤ i`) of a certificate block. -/
def blockRowTerms (blk : CertBlock) (i : Fin blk.rows.size) : List (Tag × ℤ) :=
  let n := blk.rows.size
  (List.finRange n).flatMap fun j =>
    if i.val < j.val then []
    else
      let mult : ℤ := if j.val = i.val then 4 else 8
      let d := mult * rowDot (blk.factor.getD i.val #[]) (blk.factor.getD j.val #[])
      if d = 0 then []
      else
        let ri := blk.rows[i]
        let rj := blk.rows[j]
        (relOrbit ri.2.1 rj.2.1 ri.2.2 rj.2.2 rj.1.2.1 rj.1.2.2).filterMap fun entry =>
          let ((aj, bj), w) := entry
          if w = 0 then none
          else
            let (t, s) := canonEntry ri.1 (rj.1.1, aj, bj)
            if s = 0 then none
            else some (t, d * w * s)

/-- Terms contributed by an arbitrary list of rows of a certificate block (for chunked kernel checks). -/
def blockRowsTerms (blk : CertBlock) (idxs : List (Fin blk.rows.size)) : List (Tag × ℤ) :=
  idxs.flatMap (blockRowTerms blk)

theorem blockRowsTerms_append (blk : CertBlock) (r1 r2 : List (Fin blk.rows.size)) :
    blockRowsTerms blk (r1 ++ r2) = blockRowsTerms blk r1 ++ blockRowsTerms blk r2 :=
  List.flatMap_append

/-- Exact terms contributed by one SOS block using `j ≤ i` symmetry and `relOrbit` compression. -/
def blockTerms (blk : CertBlock) : List (Tag × ℤ) :=
  blockRowsTerms blk (List.finRange blk.rows.size)

theorem addTerms_block_of_chunks (tags : Array Tag) (blk : CertBlock)
    (chunks : List (List (Fin blk.rows.size)))
    (hpart : chunks.flatten = List.finRange blk.rows.size)
    (acc0 accF : Array ℤ)
    (hsteps : chunks.foldlM (fun acc r => addTerms tags acc (blockRowsTerms blk r)) acc0 = some accF) :
    addTerms tags acc0 (blockTerms blk) = some accF := by
  have hgen : ∀ (cs : List (List (Fin blk.rows.size))) (a0 aF : Array ℤ),
      cs.foldlM (fun acc r => addTerms tags acc (blockRowsTerms blk r)) a0 = some aF →
      addTerms tags a0 (blockRowsTerms blk cs.flatten) = some aF := by
    intro cs; induction cs with
    | nil =>
      intro a0 aF h
      simp only [List.foldlM_nil, pure, Option.some.injEq] at h
      subst h; rfl
    | cons r rs ih =>
      intro a0 aF h
      simp only [List.foldlM_cons, bind] at h
      cases h1 : addTerms tags a0 (blockRowsTerms blk r) with
      | none => simp [h1] at h
      | some a1 =>
        simp only [h1] at h
        rw [List.flatten_cons, blockRowsTerms_append]
        exact addTerms_append tags a0 a1 aF _ _ h1 (ih a1 aF h)
  rw [blockTerms, ← hpart]
  exact hgen chunks acc0 accF hsteps

private theorem sum_finRange_eq {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n → α) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := rfl

private theorem map_flatMap_sum {α β : Type*} [AddCommMonoid β] (l : List α)
    (g : α → List (Tag × ℤ)) (f : Tag × ℤ → β) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem eval_rowDot_eq {rank : ℕ} (r1 r2 : Array ℤ) (h1 : r1.size = rank) (h2 : r2.size = rank) :
    (rowDot r1 r2 : ℝ) = ∑ c : Fin rank, (r1.getD c.val 0 : ℝ) * (r2.getD c.val 0 : ℝ) := by
  have hfold : ∀ (l : List (Fin r1.size)) (init : ℤ),
      l.foldl (fun acc k => acc + r1[k] * r2.getD k.val 0) init =
      init + (l.map fun k => r1[k] * r2.getD k.val 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  unfold rowDot
  rw [hfold, zero_add, sum_finRange_eq]
  subst h1
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [getD_eq_getElem _ _ _ c.isLt]; rfl

theorem eval_objTerms_eq {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (scale : ℕ) :
    let M : Tag → ℝ := fun t => symMom U V ψ t.1 t.2.1 t.2.2.1 t.2.2.2
    ((objTerms scale).map fun p => (p.2 : ℝ) * M p.1).sum =
      ((scale : ℝ) ^ 2) * ∑ x : Fin 4, ∑ y : Fin 4, symMom U V ψ x y [] [] := by
  intro M
  unfold objTerms
  rw [map_flatMap_sum, sum_finRange_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [List.map_map, sum_finRange_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Function.comp_apply, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_assoc]
  congr 1
  exact (symMom_eq_canonMom hU hV ψ x y [] [] rfl rfl).symm

theorem eval_blockTerms_nonneg {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (blk : CertBlock)
    (hval : blockValid blk = true) :
    let M : Tag → ℝ := fun t => symMom U V ψ t.1 t.2.1 t.2.2.1 t.2.2.2
    0 ≤ ((blockTerms blk).map fun p => (p.2 : ℝ) * M p.1).sum := by
  intro M
  simp only [blockValid, Bool.and_eq_true, decide_eq_true_eq] at hval
  obtain ⟨⟨hsz_eq, hrows_val⟩, hfac_rect⟩ := hval
  have hrow_valid : ∀ i : Fin blk.rows.size,
      validWordA blk.rows[i].1.2.1 = true ∧ validWordB blk.rows[i].1.2.2 = true := by
    intro i
    rw [List.all_eq_true] at hrows_val
    have hmem : blk.rows[i] ∈ blk.rows.toList := by simp
    have h := hrows_val _ hmem
    simpa [Bool.and_eq_true] using h
  -- Determine common column count `rank`
  let rank : ℕ := match blk.factor.toList with | [] => 0 | r0 :: _ => r0.size
  have hfac_sz : ∀ i : Fin blk.rows.size, (blk.factor.getD i.val #[]).size = rank := by
    intro i
    have hi : i.val < blk.factor.size := by omega
    rw [getD_eq_getElem _ _ _ hi]
    cases hfl : blk.factor.toList with
    | nil =>
      have : blk.factor.size = 0 := by rw [← Array.length_toList, hfl]; rfl
      omega
    | cons r0 rs =>
      simp only [hfl, List.all_eq_true, decide_eq_true_eq] at hfac_rect
      have hmem : blk.factor[i.val] ∈ blk.factor.toList := by simp
      rw [hfl] at hmem
      simpa [rank, hfl] using hfac_rect _ hmem
  -- Evaluate `blockTerms blk` into a double sum over `i, j` and `p, q`
  let Sij : Fin blk.rows.size → Fin blk.rows.size → ℝ := fun i j =>
    ∑ p : Fin 6, ∑ q : Fin 6,
      ((correlC blk.rows[i].2.1 blk.rows[j].2.1 p *
        correlC blk.rows[i].2.2 blk.rows[j].2.2 q : ℤ) : ℝ) *
        symEntry U V ψ blk.rows[i].1
          (blk.rows[j].1.1, relabelW p q blk.rows[j].1.2.1, relabelW p q blk.rows[j].1.2.2)
  have hSij_symm : ∀ i j : Fin blk.rows.size, Sij i j = Sij j i := by
    intro i j
    unfold Sij
    let inv6Equiv : Fin 6 ≃ Fin 6 :=
      ⟨inv6, inv6, fun p => by fin_cases p <;> decide, fun p => by fin_cases p <;> decide⟩
    refine (Equiv.sum_comp inv6Equiv (fun p => ∑ q : Fin 6,
      ((correlC blk.rows[i].2.1 blk.rows[j].2.1 p *
        correlC blk.rows[i].2.2 blk.rows[j].2.2 q : ℤ) : ℝ) *
        symEntry U V ψ blk.rows[i].1
          (blk.rows[j].1.1, relabelW p q blk.rows[j].1.2.1, relabelW p q blk.rows[j].1.2.2))).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    refine (Equiv.sum_comp inv6Equiv (fun q =>
      ((correlC blk.rows[i].2.1 blk.rows[j].2.1 (inv6 p) *
        correlC blk.rows[i].2.2 blk.rows[j].2.2 q : ℤ) : ℝ) *
        symEntry U V ψ blk.rows[i].1
          (blk.rows[j].1.1, relabelW (inv6 p) q blk.rows[j].1.2.1, relabelW (inv6 p) q blk.rows[j].1.2.2))).symm.trans ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [inv6Equiv, Equiv.coe_fn_mk]
    rw [correlC_swap blk.rows[j].2.1 blk.rows[i].2.1 p, correlC_swap blk.rows[j].2.2 blk.rows[i].2.2 q]
    apply congrArg (_ * ·)
    rw [← symEntry_relabel U V ψ p q]
    dsimp only
    rw [← relabelW_mul6, ← relabelW_mul6, mul6_inv6_right, mul6_inv6_right,
        relabelW_zero, relabelW_zero, symEntry_comm hU hV]
  let Dval : Fin blk.rows.size → Fin blk.rows.size → ℝ := fun i j =>
    4 * ∑ c : Fin rank,
      ((blk.factor.getD i.val #[]).getD c.val 0 : ℝ) *
      ((blk.factor.getD j.val #[]).getD c.val 0 : ℝ)
  have hDval_symm : ∀ i j : Fin blk.rows.size, Dval i j = Dval j i := by
    intro i j; unfold Dval; apply congrArg (4 * ·)
    refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  have heval : ((blockTerms blk).map fun p => (p.2 : ℝ) * M p.1).sum =
      4 * ∑ c : Fin rank,
        ∑ i : Fin blk.rows.size, ∑ j : Fin blk.rows.size,
          (((blk.factor.getD i.val #[]).getD c.val 0 *
            (blk.factor.getD j.val #[]).getD c.val 0 : ℤ) : ℝ) *
          Sij i j := by
    have htri : ((blockTerms blk).map fun p => (p.2 : ℝ) * M p.1).sum =
        ∑ i : Fin blk.rows.size, ∑ j : Fin blk.rows.size,
          if i.val < j.val then 0
          else (if j.val = i.val then 1 else 2) * (Dval i j * Sij i j) := by
      unfold blockTerms blockRowsTerms blockRowTerms
      rw [map_flatMap_sum, sum_finRange_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_flatMap_sum, sum_finRange_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i.val < j.val
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        set mult : ℤ := if j.val = i.val then 4 else 8
        set d := mult * rowDot (blk.factor.getD i.val #[]) (blk.factor.getD j.val #[])
        have hd_eq : (d : ℝ) = (if j.val = i.val then (1 : ℝ) else 2) * Dval i j := by
          simp only [d, mult, Dval, Int.cast_mul]
          rw [eval_rowDot_eq _ _ (hfac_sz i) (hfac_sz j)]
          split_ifs <;> norm_num <;> ring
        rw [← mul_assoc, ← hd_eq]
        by_cases hd0 : d = 0
        · simp [hd0]
        · simp only [hd0, ↓reduceIte]
          have hfm : ∀ (l : List ((List Nat × List Nat) × ℤ)),
              (∀ e ∈ l, validWordA e.1.1 = true ∧ validWordB e.1.2 = true) →
              ((l.filterMap fun entry =>
                let ((aj, bj), w) := entry
                if w = 0 then none
                else
                  let ts := canonEntry blk.rows[i].1 (blk.rows[j].1.1, aj, bj)
                  if ts.2 = 0 then none
                  else some (ts.1, d * w * ts.2)).map fun x => (x.2 : ℝ) * M x.1).sum =
              (d : ℝ) * (l.map fun entry =>
                (entry.2 : ℝ) * symEntry U V ψ blk.rows[i].1 (blk.rows[j].1.1, entry.1.1, entry.1.2)).sum := by
            intro l; induction l with
            | nil => intro _; simp
            | cons e es ih =>
              intro hval_l
              rcases e with ⟨⟨aj, bj⟩, w⟩
              have he_v := hval_l ((aj, bj), w) (List.mem_cons_self ..)
              have hes_v : ∀ z ∈ es, validWordA z.1.1 = true ∧ validWordB z.1.2 = true :=
                fun z hz => hval_l z (List.mem_cons_of_mem _ hz)
              simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
              by_cases hw0 : w = 0
              · rw [if_pos hw0, ih hes_v, hw0, Int.cast_zero, zero_mul, zero_add]
              · rw [if_neg hw0]
                have hce := symEntry_eq_canonEntry hU hV ψ blk.rows[i].1 (blk.rows[j].1.1, aj, bj)
                  (hrow_valid i).1 (hrow_valid i).2 he_v.1 he_v.2
                set ts := canonEntry blk.rows[i].1 (blk.rows[j].1.1, aj, bj)
                by_cases hs0 : ts.2 = 0
                · rw [if_pos hs0, ih hes_v, hce, hs0, Int.cast_zero, zero_mul, mul_zero, zero_add]
                · rw [if_neg hs0, List.map_cons, List.sum_cons, ih hes_v, hce]
                  push_cast; ring
          rw [hfm _ (relOrbit_valid _ _ _ _ _ _ (hrow_valid j).1 (hrow_valid j).2)]
          rw [eval_relOrbit (fun ab => symEntry U V ψ blk.rows[i].1 (blk.rows[j].1.1, ab.1, ab.2))]
    rw [htri]
    -- Reassemble upper + lower triangle using `Dval i j * Sij i j = Dval j i * Sij j i`
    have hfull : (∑ i : Fin blk.rows.size, ∑ j : Fin blk.rows.size,
        if i.val < j.val then 0
        else (if j.val = i.val then (1 : ℝ) else 2) * (Dval i j * Sij i j)) =
        ∑ i : Fin blk.rows.size, ∑ j : Fin blk.rows.size, Dval i j * Sij i j := by
      have hsplit : ∀ i j : Fin blk.rows.size,
          (if i.val < j.val then (0 : ℝ)
           else (if j.val = i.val then 1 else 2) * (Dval i j * Sij i j)) =
          (if j.val ≤ i.val then Dval i j * Sij i j else 0) +
          (if j.val < i.val then Dval i j * Sij i j else 0) := by
        intro i j
        by_cases h1 : i.val < j.val
        · have h2 : ¬ j.val ≤ i.val := by omega
          have h3 : ¬ j.val < i.val := by omega
          simp [h1, h2, h3]
        · by_cases h2 : j.val = i.val
          · have h3 : j.val ≤ i.val := by omega
            have h4 : ¬ j.val < i.val := by omega
            simp [h1, h2, h3, h4]
          · have h3 : j.val ≤ i.val := by omega
            have h4 : j.val < i.val := by omega
            simp [h1, h2, h3, h4]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap_lt : (∑ i : Fin blk.rows.size, ∑ j : Fin blk.rows.size,
          if j.val < i.val then Dval i j * Sij i j else 0) =
          ∑ i : Fin blk.rows.size, ∑ j : Fin blk.rows.size,
          if i.val < j.val then Dval i j * Sij i j else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hDval_symm j i, hSij_symm j i]
      rw [hswap_lt, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j.val ≤ i.val
      · have h2 : ¬ i.val < j.val := by omega
        simp [h, h2]
      · have h2 : i.val < j.val := by omega
        simp [h, h2]
    rw [hfull]
    have hpull : ∀ i j : Fin blk.rows.size,
        Dval i j * Sij i j =
        4 * ∑ c : Fin rank,
          (((blk.factor.getD i.val #[]).getD c.val 0 *
            (blk.factor.getD j.val #[]).getD c.val 0 : ℤ) : ℝ) * Sij i j := by
      intro i j
      unfold Dval
      rw [mul_assoc, Finset.sum_mul]
      apply congrArg (4 * ·)
      refine Finset.sum_congr rfl fun c _ => by push_cast; ring
    simp_rw [hpull, ← Finset.mul_sum]
    apply congrArg (4 * ·)
    calc ∑ i, ∑ j, ∑ c, _
        = ∑ i, ∑ c, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ c, ∑ i, ∑ j, _ := Finset.sum_comm
  rw [heval]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ => ?_)
  exact symMom_sos_col_nonneg hU hV ψ
    (fun i : Fin blk.rows.size => blk.rows[i].1)
    (fun i => blk.rows[i].2.1) (fun i => blk.rows[i].2.2)
    (fun i => (blk.factor.getD i.val #[]).getD c.val 0)

/-- Run the complete exact integer certificate verifier. -/
def runCert (scale : ℕ) (tags : Array Tag) (blocks : List CertBlock) : Option (Array ℤ) :=
  if !(blocks.all blockValid) then none
  else
    let acc0 := Array.replicate tags.size (0 : ℤ)
    match addTerms tags acc0 (objTerms scale) with
    | none => none
    | some acc1 =>
      blocks.foldlM (fun acc blk => addTerms tags acc (blockTerms blk)) acc1

/-- Residual `ℓ₁` sum over all entries `k ≥ 2` of `finalAcc`. -/
def residualL1 (acc : Array ℤ) : ℤ :=
  (List.finRange acc.size).foldl (fun s k => if 2 ≤ k.val then s + |acc[k]| else s) 0

private theorem residualL1_eq (acc : Array ℤ) :
    (residualL1 acc : ℝ) = ∑ k : Fin acc.size, if 2 ≤ k.val then |(acc[k] : ℝ)| else 0 := by
  have hfold : ∀ (l : List (Fin acc.size)) (init : ℤ),
      l.foldl (fun s k => if 2 ≤ k.val then s + |acc[k]| else s) init =
      init + (l.map fun k => if 2 ≤ k.val then |acc[k]| else 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      split_ifs <;> ring
  unfold residualL1
  rw [hfold, zero_add, sum_finRange_eq]
  push_cast
  refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- **Master Unconditional Upper Bound Theorem on `Clone2.Physical.omega2`**:
    Any kernel-verified integer SOS certificate `(scale, tags, blocks)` with zero rotation
    derivatives proves unconditionally across ALL positive finite local private dimensions
    `dA, dB > 0` that `Clone2.Physical.omega2 ≤ (max a b + rem) / (8 * scale²)`. -/
theorem omega2_le_of_sos_cert
    (scale : ℕ) (hscale : 0 < scale) (tags : Array Tag) (blocks : List CertBlock)
    (finalAcc : Array ℤ) (hrun : runCert scale tags blocks = some finalAcc)
    (hsize : 2 ≤ tags.size)
    (ht0 : tags[0]'(by omega) = (0, 0, [], []))
    (ht1 : tags[1]'(by omega) = (1, 1, [], []))
    (upper : ℝ) (hupper_nn : 0 ≤ upper)
    (hub : ((max (finalAcc.getD 0 0) (finalAcc.getD 1 0) + residualL1 finalAcc : ℤ) : ℝ) /
      (8 * (scale : ℝ) ^ 2) ≤ upper) :
    Clone2.Physical.omega2 ≤ upper := by
  -- Reduce to pure unit states via `omega2_le_iff_gameBound` and `gameBound_iff_pure`
  have hs_eq : (4 + (16 * upper - 4)) / 16 = upper := by ring
  rw [← hs_eq, omega2_le_iff_gameBound, gameBound_iff_pure]
  intro dA dB _ _ U V hU hV ψ hψ
  rw [hs_eq]
  let M : Tag → ℝ := fun t => symMom U V ψ t.1 t.2.1 t.2.2.1 t.2.2.2
  let p : ℝ := (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re
  have hp_nn : 0 ≤ p := by
    change 0 ≤ (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re
    rw [payoff_eq_sum_norm_sq hU hV]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Extract validity and fold evaluation of `runCert`
  unfold runCert at hrun
  have hbv : blocks.all blockValid = true := by
    cases hb : blocks.all blockValid
    · simp [hb] at hrun
    · rfl
  simp only [hbv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
  cases hobj : addTerms tags (Array.replicate tags.size (0 : ℤ)) (objTerms scale) with
  | none => simp [hobj] at hrun
  | some acc1 =>
    simp only [hobj] at hrun
    have hacc1_sz : acc1.size = tags.size := by
      have := addTerms_size tags (Array.replicate tags.size 0) acc1 (objTerms scale) hobj
      simpa using this
    have heval0 : evalArr M tags (Array.replicate tags.size (0 : ℤ)) = 0 := by
      unfold evalArr
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : k.val < (Array.replicate tags.size (0 : ℤ)).size := by simp [k.isLt]
      rw [getD_eq_getElem _ _ _ hk, Array.getElem_replicate]; simp
    have heval1 : evalArr M tags acc1 =
        ((scale : ℝ) ^ 2) * ∑ x : Fin 4, ∑ y : Fin 4, symMom U V ψ x y [] [] := by
      rw [evalArr_addTerms M tags _ acc1 (by simp) _ hobj, heval0, zero_add,
          eval_objTerms_eq hU hV ψ scale]
    have hfold : ∀ (bs : List CertBlock) (acc acc' : Array ℤ),
        bs.all blockValid = true → acc.size = tags.size →
        bs.foldlM (fun a blk => addTerms tags a (blockTerms blk)) acc = some acc' →
        acc'.size = tags.size ∧ evalArr M tags acc ≤ evalArr M tags acc' := by
      intro bs; induction bs with
      | nil =>
        intro acc acc' _ hsz h
        simp only [List.foldlM_nil, pure, Option.some.injEq] at h
        rw [← h]; exact ⟨hsz, le_refl _⟩
      | cons blk rest ih =>
        intro acc acc' hbv_bs hsz h
        simp only [List.all_cons, Bool.and_eq_true] at hbv_bs
        simp only [List.foldlM_cons, bind] at h
        cases ha : addTerms tags acc (blockTerms blk) with
        | none => simp [ha] at h
        | some accNext =>
          simp only [ha] at h
          have hszNext : accNext.size = tags.size :=
            (addTerms_size tags acc accNext _ ha).trans hsz
          obtain ⟨hsz', hle'⟩ := ih accNext acc' hbv_bs.2 hszNext h
          have hstep : evalArr M tags acc ≤ evalArr M tags accNext := by
            rw [evalArr_addTerms M tags acc accNext hsz _ ha]
            linarith [eval_blockTerms_nonneg hU hV ψ blk hbv_bs.1]
          exact ⟨hsz', hstep.trans hle'⟩
    obtain ⟨hfinal_sz, hge⟩ := hfold blocks acc1 finalAcc hbv hacc1_sz hrun
    -- Lower bound: `16 * scale² * p² ≤ evalArr M tags finalAcc`
    have hlb : 16 * (scale : ℝ) ^ 2 * p ^ 2 ≤ evalArr M tags finalAcc := by
      have hcs := symMom_cauchy_schwarz hU hV ψ hψ
      have hsc_nn : (0 : ℝ) ≤ (scale : ℝ) ^ 2 := sq_nonneg _
      have h1 : 16 * (scale : ℝ) ^ 2 * p ^ 2 ≤ evalArr M tags acc1 := by
        rw [heval1]; nlinarith
      exact h1.trans hge
    -- Upper bound: `evalArr M tags finalAcc ≤ (max a b + rem) * (2 * p)`
    set a := finalAcc.getD 0 0
    set b := finalAcc.getD 1 0
    set rem := residualL1 finalAcc
    have hub_eval : evalArr M tags finalAcc ≤
        ((max a b + rem : ℤ) : ℝ) * (symMom U V ψ 0 0 [] [] + symMom U V ψ 1 1 [] []) := by
      let m00 := symMom U V ψ 0 0 [] []
      let m11 := symMom U V ψ 1 1 [] []
      have hm00_nn : 0 ≤ m00 := symMom_00_nonneg U V ψ
      have hm11_nn : 0 ≤ m11 := symMom_11_nonneg U V ψ
      have hsplit : evalArr M tags finalAcc =
          (a : ℝ) * m00 + (b : ℝ) * m11 +
          ∑ k : Fin tags.size, if 2 ≤ k.val then (finalAcc.getD k.val 0 : ℝ) * M tags[k] else 0 := by
        unfold evalArr
        let k0 : Fin tags.size := ⟨0, by omega⟩
        let k1 : Fin tags.size := ⟨1, by omega⟩
        have hne : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
        have hsum_split : (∑ k : Fin tags.size, (finalAcc.getD k.val 0 : ℝ) * M tags[k]) =
            (finalAcc.getD k0.val 0 : ℝ) * M tags[k0] +
            (finalAcc.getD k1.val 0 : ℝ) * M tags[k1] +
            ∑ k : Fin tags.size, if 2 ≤ k.val then (finalAcc.getD k.val 0 : ℝ) * M tags[k] else 0 := by
          have h1 : ∀ k : Fin tags.size,
              (finalAcc.getD k.val 0 : ℝ) * M tags[k] =
              (if k = k0 then (finalAcc.getD k0.val 0 : ℝ) * M tags[k0] else 0) +
              (if k = k1 then (finalAcc.getD k1.val 0 : ℝ) * M tags[k1] else 0) +
              (if 2 ≤ k.val then (finalAcc.getD k.val 0 : ℝ) * M tags[k] else 0) := by
            intro k
            by_cases hk0 : k = k0
            · subst hk0; simp [k0, k1]
            · by_cases hk1 : k = k1
              · subst hk1; simp [k0, k1]
              · have hge2 : 2 ≤ k.val := by
                  have h0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
                  have h1 : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
                  omega
                simp [hk0, hk1, hge2]
          conv_lhs =>
            arg 2; ext k; rw [h1 k]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum_split]
        have hm0 : M tags[k0] = m00 := by simp [M, k0, ht0, m00]
        have hm1 : M tags[k1] = m11 := by simp [M, k1, ht1, m11]
        rw [hm0, hm1]
      have hrem_bound : (∑ k : Fin tags.size,
          if 2 ≤ k.val then (finalAcc.getD k.val 0 : ℝ) * M tags[k] else 0) ≤
          (rem : ℝ) * (m00 + m11) := by
        have hrem_eq : (rem : ℝ) = ∑ k : Fin tags.size,
            if 2 ≤ k.val then |(finalAcc.getD k.val 0 : ℝ)| else 0 := by
          have hr := residualL1_eq finalAcc
          rw [hr]
          let e : Fin tags.size ≃ Fin finalAcc.size := finCongr hfinal_sz.symm
          refine (Equiv.sum_comp e (fun k => if 2 ≤ k.val then |(finalAcc[k] : ℝ)| else 0)).symm.trans ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk : k.val < finalAcc.size := by omega
          simp [e, getD_eq_getElem _ _ _ hk]
        rw [hrem_eq, Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs
        · have habs := symMom_abs_le hU hV ψ tags[k].1 tags[k].2.1 tags[k].2.2.1 tags[k].2.2.2
          calc (finalAcc.getD k.val 0 : ℝ) * M tags[k]
              ≤ |(finalAcc.getD k.val 0 : ℝ) * M tags[k]| := le_abs_self _
            _ = |(finalAcc.getD k.val 0 : ℝ)| * |M tags[k]| := abs_mul _ _
            _ ≤ |(finalAcc.getD k.val 0 : ℝ)| * (m00 + m11) :=
                mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        · simp
      have hab_bound : (a : ℝ) * m00 + (b : ℝ) * m11 ≤ ((max a b : ℤ) : ℝ) * (m00 + m11) := by
        have ha_le : (a : ℝ) ≤ ((max a b : ℤ) : ℝ) := by exact_mod_cast le_max_left a b
        have hb_le : (b : ℝ) ≤ ((max a b : ℤ) : ℝ) := by exact_mod_cast le_max_right a b
        nlinarith
      rw [hsplit, Int.cast_add]
      linarith
    rw [symMom_00_add_11 hU hV ψ] at hub_eval
    have hcomb : 16 * (scale : ℝ) ^ 2 * p ^ 2 ≤
        ((max a b + rem : ℤ) : ℝ) * (2 * p) := hlb.trans hub_eval
    have hsc_pos : (0 : ℝ) < 8 * (scale : ℝ) ^ 2 := by positivity
    by_cases hp0 : p = 0
    · change p ≤ upper; rw [hp0]; exact hupper_nn
    · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
      have hdiv : p ≤ ((max a b + rem : ℤ) : ℝ) / (8 * (scale : ℝ) ^ 2) := by
        rw [le_div_iff₀ hsc_pos]
        nlinarith
      exact hdiv.trans hub

end Clone2.SOS
