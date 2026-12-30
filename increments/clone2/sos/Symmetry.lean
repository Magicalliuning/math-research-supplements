import sos.PauliAlgebra

/-!
# Word Evaluation, `V₄` Strategy Twins, `S₃ × S₃` Averaging, and SOS Positivity

Builds on `sos/PauliAlgebra.lean` to connect arbitrary finite-dimensional unitary
strategies `(dA, dB, U, V, ψ)` directly to the canonical symmetrized real moments
`symMom U V ψ` and exact integer sum-of-squares certificates matching `verify.py`
(with zero rotation derivatives and zero stationarity assumptions).
-/

noncomputable section
namespace Clone2.SOS

open Matrix Clone2.Physical
open scoped ComplexOrder BigOperators InnerProductSpace

/-! ### 1. Computable word combinatorics (`joinW`, `chargeW`, `relabelW`, `copySwapW`, `playerSwapW`) -/

def allowedANat : Nat → Nat
  | 0 => 15
  | 1 => 12
  | 2 => 3
  | _ => 0

def allowedBNat : Nat → Nat
  | 0 => 0
  | 1 => 3
  | 2 => 12
  | 3 => 15
  | _ => 0

def validLetterA (l : Nat) : Bool :=
  decide (l / 16 < 4) && decide (0 < l % 16) && decide (((l % 16) &&& allowedANat (l / 16)) = l % 16)

def validLetterB (l : Nat) : Bool :=
  decide (l / 16 < 4) && decide (0 < l % 16) && decide (((l % 16) &&& allowedBNat (l / 16)) = l % 16)

def validWordA (w : List Nat) : Bool := w.all validLetterA
def validWordB (w : List Nat) : Bool := w.all validLetterB

def letterChal (l : Nat) : Fin 4 := ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩
def letterMask (l : Nat) : Fin 16 := ⟨l % 16, Nat.mod_lt _ (by omega)⟩

def chargeW : List Nat → Fin 16
  | [] => 0
  | l :: ls => xor16 (letterMask l) (chargeW ls)

def joinCons (u : Nat) : List Nat → List Nat
  | [] => [u]
  | v :: rest =>
    if u / 16 = v / 16 then
      let p := (u % 16) ^^^ (v % 16)
      if p = 0 then rest else (16 * (u / 16) + p) :: rest
    else u :: v :: rest

def joinW : List Nat → List Nat → List Nat
  | [], b => b
  | u :: rest, b => joinCons u (joinW rest b)

/-- The 6 axis permutations in `S₃` acting on `{0: I, 1: X, 2: Y, 3: Z}` fixing `0`. -/
def perm3 : Fin 6 → Fin 4 → Fin 4
  | _, 0 => 0
  | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 1 => 1 | 1, 2 => 3 | 1, 3 => 2
  | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 3
  | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 1
  | 4, 1 => 3 | 4, 2 => 1 | 4, 3 => 2
  | 5, 1 => 3 | 5, 2 => 2 | 5, 3 => 1

private theorem toEuclideanLin_mul_apply {K : Type*} [Fintype K] [DecidableEq K]
    (A B : Matrix K K ℂ) (v : EuclideanSpace ℂ K) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Composition in `S₃`: `perm3 (mul6 p q) i = perm3 p (perm3 q i)`. -/
def mul6 : Fin 6 → Fin 6 → Fin 6
  | 0, q => q
  | p, 0 => p
  | 1, 1 => 0 | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 2 | 1, 5 => 3
  | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 5 | 2, 5 => 4
  | 3, 1 => 2 | 3, 2 => 5 | 3, 3 => 4 | 3, 4 => 0 | 3, 5 => 1
  | 4, 1 => 5 | 4, 2 => 1 | 4, 3 => 0 | 4, 4 => 3 | 4, 5 => 2
  | 5, 1 => 4 | 5, 2 => 3 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0
  | _, _ => 0

def inv6 : Fin 6 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5

theorem perm3_mul6 (p q : Fin 6) (i : Fin 4) : perm3 (mul6 p q) i = perm3 p (perm3 q i) := by
  fin_cases p <;> fin_cases q <;> fin_cases i <;> decide

theorem mul6_inv6_left (p : Fin 6) : mul6 (inv6 p) p = 0 := by fin_cases p <;> decide
theorem mul6_inv6_right (p : Fin 6) : mul6 p (inv6 p) = 0 := by fin_cases p <;> decide
theorem mul6_assoc (p q r : Fin 6) : mul6 (mul6 p q) r = mul6 p (mul6 q r) := by
  fin_cases p <;> fin_cases q <;> fin_cases r <;> decide
theorem mul6_zero_left (p : Fin 6) : mul6 0 p = p := by fin_cases p <;> decide
theorem mul6_zero_right (p : Fin 6) : mul6 p 0 = p := by fin_cases p <;> decide

def mul6EquivLeft (p : Fin 6) : Fin 6 ≃ Fin 6 where
  toFun q := mul6 p q
  invFun q := mul6 (inv6 p) q
  left_inv q := by dsimp; rw [← mul6_assoc, mul6_inv6_left, mul6_zero_left]
  right_inv q := by dsimp; rw [← mul6_assoc, mul6_inv6_right, mul6_zero_left]

def mul6EquivRight (p : Fin 6) : Fin 6 ≃ Fin 6 where
  toFun q := mul6 q p
  invFun q := mul6 q (inv6 p)
  left_inv q := by dsimp; rw [mul6_assoc, mul6_inv6_right, mul6_zero_right]
  right_inv q := by dsimp; rw [mul6_assoc, mul6_inv6_left, mul6_zero_right]

theorem pauliXor_perm3 (p : Fin 6) (i j : Fin 4) :
    pauliXor (perm3 p i) (perm3 p j) = perm3 p (pauliXor i j) := by
  fin_cases p <;> fin_cases i <;> fin_cases j <;> decide

theorem pauliSign1_perm3 (p : Fin 6) (i j : Fin 4) :
    pauliSign1 (perm3 p i) (perm3 p j) = pauliSign1 i j := by
  fin_cases p <;> fin_cases i <;> fin_cases j <;> decide

def relabelMask (p q : Fin 6) (m : Fin 16) : Fin 16 :=
  ⟨4 * (perm3 p (slot0 m)).val + (perm3 q (slot1 m)).val, by
    have h0 := (perm3 p (slot0 m)).isLt
    have h1 := (perm3 q (slot1 m)).isLt
    omega⟩

def relabelLetter (p q : Fin 6) (l : Nat) : Nat :=
  16 * (l / 16) + (relabelMask p q (letterMask l)).val

def relabelW (p q : Fin 6) (w : List Nat) : List Nat :=
  w.map (relabelLetter p q)

theorem slot0_relabelMask (p q : Fin 6) (m : Fin 16) :
    slot0 (relabelMask p q m) = perm3 p (slot0 m) := by
  ext; simp only [slot0, relabelMask]
  have h1 := (perm3 q (slot1 m)).isLt
  omega

theorem slot1_relabelMask (p q : Fin 6) (m : Fin 16) :
    slot1 (relabelMask p q m) = perm3 q (slot1 m) := by
  ext; simp only [slot1, relabelMask]
  have h1 := (perm3 q (slot1 m)).isLt
  omega

theorem relabelMask_mul6 (p₁ p₂ q₁ q₂ : Fin 6) (m : Fin 16) :
    relabelMask (mul6 p₁ p₂) (mul6 q₁ q₂) m = relabelMask p₁ q₁ (relabelMask p₂ q₂ m) := by
  ext
  change 4 * (perm3 (mul6 p₁ p₂) (slot0 m)).val + (perm3 (mul6 q₁ q₂) (slot1 m)).val =
    4 * (perm3 p₁ (slot0 (relabelMask p₂ q₂ m))).val + (perm3 q₁ (slot1 (relabelMask p₂ q₂ m))).val
  rw [slot0_relabelMask, slot1_relabelMask, perm3_mul6, perm3_mul6]

theorem relabelMask_zero (m : Fin 16) : relabelMask 0 0 m = m := by
  fin_cases m <;> decide

theorem relabelMask_xor16 (p q : Fin 6) (m n : Fin 16) :
    relabelMask p q (xor16 m n) = xor16 (relabelMask p q m) (relabelMask p q n) := by
  apply Fin.ext
  have h0 : slot0 (relabelMask p q (xor16 m n)) = slot0 (xor16 (relabelMask p q m) (relabelMask p q n)) := by
    rw [slot0_relabelMask, slot0_xor16, slot0_xor16, slot0_relabelMask, slot0_relabelMask, pauliXor_perm3]
  have h1 : slot1 (relabelMask p q (xor16 m n)) = slot1 (xor16 (relabelMask p q m) (relabelMask p q n)) := by
    rw [slot1_relabelMask, slot1_xor16, slot1_xor16, slot1_relabelMask, slot1_relabelMask, pauliXor_perm3]
  have h0v := congrArg Fin.val h0
  have h1v := congrArg Fin.val h1
  simp only [slot0, slot1] at h0v h1v
  omega

theorem sign16_relabelMask (p q : Fin 6) (m n : Fin 16) :
    sign16 (relabelMask p q m) (relabelMask p q n) = sign16 m n := by
  simp only [sign16, slot0_relabelMask, slot1_relabelMask, pauliSign1_perm3]

theorem relabelLetter_mul6 (p₁ p₂ q₁ q₂ : Fin 6) (l : Nat) :
    relabelLetter (mul6 p₁ p₂) (mul6 q₁ q₂) l =
      relabelLetter p₁ q₁ (relabelLetter p₂ q₂ l) := by
  simp only [relabelLetter, letterMask]
  have hlt := (relabelMask p₂ q₂ ⟨l % 16, Nat.mod_lt _ (by omega)⟩).isLt
  have hdiv : (16 * (l / 16) + (relabelMask p₂ q₂ ⟨l % 16, Nat.mod_lt _ (by omega)⟩).val) / 16 = l / 16 := by omega
  have hmod : (16 * (l / 16) + (relabelMask p₂ q₂ ⟨l % 16, Nat.mod_lt _ (by omega)⟩).val) % 16 =
      (relabelMask p₂ q₂ ⟨l % 16, Nat.mod_lt _ (by omega)⟩).val := by omega
  rw [hdiv]
  congr 1
  have hfin : (⟨(16 * (l / 16) + (relabelMask p₂ q₂ ⟨l % 16, Nat.mod_lt _ (by omega)⟩).val) % 16,
      Nat.mod_lt _ (by omega)⟩ : Fin 16) = relabelMask p₂ q₂ ⟨l % 16, Nat.mod_lt _ (by omega)⟩ :=
    Fin.ext hmod
  rw [hfin, relabelMask_mul6]

theorem relabelW_mul6 (p₁ p₂ q₁ q₂ : Fin 6) (w : List Nat) :
    relabelW (mul6 p₁ p₂) (mul6 q₁ q₂) w = relabelW p₁ q₁ (relabelW p₂ q₂ w) := by
  simp only [relabelW, List.map_map]
  refine List.map_congr_left fun l _ => relabelLetter_mul6 p₁ p₂ q₁ q₂ l

theorem relabelW_zero (w : List Nat) : relabelW 0 0 w = w := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    simp only [relabelW, List.map_cons, relabelLetter, relabelMask_zero, letterMask]
    exact congrArg₂ List.cons (by omega) ih

theorem relabelW_reverse (p q : Fin 6) (w : List Nat) :
    relabelW p q w.reverse = (relabelW p q w).reverse :=
  List.map_reverse

theorem chargeW_relabelW (p q : Fin 6) (w : List Nat) :
    chargeW (relabelW p q w) = relabelMask p q (chargeW w) := by
  induction w with
  | nil =>
    change (0 : Fin 16) = relabelMask p q 0
    ext; simp [relabelMask, slot0, slot1, perm3]
  | cons l ls ih =>
    simp only [relabelW, List.map_cons, chargeW, ih, relabelMask_xor16]
    congr 1
    ext
    simp only [letterMask, relabelLetter]
    have hlt := (relabelMask p q ⟨l % 16, Nat.mod_lt _ (by omega)⟩).isLt
    omega

theorem relabelW_joinCons (p q : Fin 6) (u : Nat) (b : List Nat) :
    relabelW p q (joinCons u b) = joinCons (relabelLetter p q u) (relabelW p q b) := by
  cases b with
  | nil => rfl
  | cons v rest =>
    simp only [relabelW, List.map_cons, joinCons]
    have hu_lt := (relabelMask p q (letterMask u)).isLt
    have hv_lt := (relabelMask p q (letterMask v)).isLt
    have hu_div : relabelLetter p q u / 16 = u / 16 := by simp only [relabelLetter]; omega
    have hv_div : relabelLetter p q v / 16 = v / 16 := by simp only [relabelLetter]; omega
    have hu_mod : relabelLetter p q u % 16 = (relabelMask p q (letterMask u)).val := by simp only [relabelLetter]; omega
    have hv_mod : relabelLetter p q v % 16 = (relabelMask p q (letterMask v)).val := by simp only [relabelLetter]; omega
    rw [hu_div, hv_div]
    by_cases hch : u / 16 = v / 16
    · simp only [hch, ↓reduceIte]
      have hxor : ((relabelMask p q (letterMask u)).val ^^^ (relabelMask p q (letterMask v)).val) =
          (relabelMask p q (xor16 (letterMask u) (letterMask v))).val := by
        rw [relabelMask_xor16]; rfl
      rw [hu_mod, hv_mod, hxor]
      have hzero_iff : (relabelMask p q (xor16 (letterMask u) (letterMask v))).val = 0 ↔
          (u % 16) ^^^ (v % 16) = 0 := by
        have h1 : (relabelMask p q (xor16 (letterMask u) (letterMask v)) = 0) ↔
            xor16 (letterMask u) (letterMask v) = 0 := by
          constructor
          · intro hz
            have hinv := congrArg (relabelMask (inv6 p) (inv6 q)) hz
            rw [← relabelMask_mul6, mul6_inv6_left, mul6_inv6_left, relabelMask_zero] at hinv
            have hz0 : relabelMask (inv6 p) (inv6 q) 0 = 0 := by
              ext; simp [relabelMask, slot0, slot1, perm3]
            exact hinv.trans hz0
          · intro hz; rw [hz]; ext; simp [relabelMask, slot0, slot1, perm3]
        constructor
        · intro h
          have : xor16 (letterMask u) (letterMask v) = 0 := h1.mp (Fin.ext h)
          exact congrArg Fin.val this
        · intro h
          have : xor16 (letterMask u) (letterMask v) = 0 := Fin.ext h
          exact congrArg Fin.val (h1.mpr this)
      by_cases hp : (u % 16) ^^^ (v % 16) = 0
      · have hp' : (relabelMask p q (xor16 (letterMask u) (letterMask v))).val = 0 := hzero_iff.mpr hp
        simp [hp, hp']
      · have hp' : (relabelMask p q (xor16 (letterMask u) (letterMask v))).val ≠ 0 :=
          fun h => hp (hzero_iff.mp h)
        simp only [hp, hp', ↓reduceIte, List.map_cons]
        refine congrArg₂ List.cons ?_ rfl
        simp only [relabelLetter, letterMask]
        have hpx : (u % 16) ^^^ (v % 16) < 16 := (xor16 (letterMask u) (letterMask v)).isLt
        have hd : (16 * (v / 16) + ((u % 16) ^^^ (v % 16))) / 16 = v / 16 := by omega
        have hm : (16 * (v / 16) + ((u % 16) ^^^ (v % 16))) % 16 = (u % 16) ^^^ (v % 16) := by omega
        rw [hd]
        exact congrArg (16 * (v / 16) + ·) (congrArg (fun z => (relabelMask p q z).val) (Fin.ext hm))
    · simp [hch]

theorem relabelW_joinW (p q : Fin 6) (a b : List Nat) :
    relabelW p q (joinW a b) = joinW (relabelW p q a) (relabelW p q b) := by
  induction a with
  | nil => rfl
  | cons u rest ih =>
    change relabelW p q (joinCons u (joinW rest b)) = joinCons (relabelLetter p q u) (joinW (relabelW p q rest) (relabelW p q b))
    rw [relabelW_joinCons, ih]

/-- Challenge swap `(0,1) ↔ (1,0)` (i.e. `1 ↔ 2` on `Fin 4`). -/
def swapFin4 : Fin 4 ≃ Fin 4 where
  toFun
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
  invFun
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | 3 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Challenge complement `x ↦ 3 - x` on `Fin 4`. -/
def pswapFin4 : Fin 4 ≃ Fin 4 where
  toFun
    | 0 => 3
    | 1 => 2
    | 2 => 1
    | 3 => 0
  invFun
    | 0 => 3
    | 1 => 2
    | 2 => 1
    | 3 => 0
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

def swapMask (m : Fin 16) : Fin 16 :=
  ⟨4 * (slot1 m).val + (slot0 m).val, by have := (slot0 m).isLt; have := (slot1 m).isLt; omega⟩

def copySwapLetter (l : Nat) : Nat :=
  16 * (swapFin4 (letterChal l)).val + (swapMask (letterMask l)).val

def copySwapW (w : List Nat) : List Nat := w.map copySwapLetter

def playerSwapLetter (l : Nat) : Nat :=
  16 * (pswapFin4 (letterChal l)).val + l % 16

def playerSwapW (w : List Nat) : List Nat := w.map playerSwapLetter

/-! ### 2. Word operator evaluation & raw real moments -/

def evalWordA {dA dB : ℕ} (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ) :
    List Nat → Matrix (Idx dA dB) (Idx dA dB) ℂ
  | [] => 1
  | l :: ls => opA U (letterChal l) (letterMask l) * evalWordA U ls

def evalWordB {dA dB : ℕ} (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    List Nat → Matrix (Idx dA dB) (Idx dA dB) ℂ
  | [] => 1
  | l :: ls => opB V (letterChal l) (letterMask l) * evalWordB V ls

theorem evalWordA_append {dA dB : ℕ} (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (a b : List Nat) :
    (evalWordA U (a ++ b) : Matrix (Idx dA dB) (Idx dA dB) ℂ) = evalWordA U a * evalWordA U b := by
  induction a with
  | nil => simp [evalWordA]
  | cons l ls ih => simp [evalWordA, ih, Matrix.mul_assoc]

theorem evalWordB_append {dA dB : ℕ} (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (a b : List Nat) :
    (evalWordB V (a ++ b) : Matrix (Idx dA dB) (Idx dA dB) ℂ) = evalWordB V a * evalWordB V b := by
  induction a with
  | nil => simp [evalWordB]
  | cons l ls ih => simp [evalWordB, ih, Matrix.mul_assoc]

theorem evalWordA_conjTranspose {dA dB : ℕ} (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (a : List Nat) :
    (evalWordA U a : Matrix (Idx dA dB) (Idx dA dB) ℂ)ᴴ = evalWordA U a.reverse := by
  induction a with
  | nil => simp [evalWordA]
  | cons l ls ih =>
    simp only [evalWordA, List.reverse_cons, evalWordA_append, conjTranspose_mul, opA_herm, ih,
      Matrix.mul_one]

theorem evalWordB_conjTranspose {dA dB : ℕ} (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (b : List Nat) :
    (evalWordB V b : Matrix (Idx dA dB) (Idx dA dB) ℂ)ᴴ = evalWordB V b.reverse := by
  induction b with
  | nil => simp [evalWordB]
  | cons l ls ih =>
    simp only [evalWordB, List.reverse_cons, evalWordB_append, conjTranspose_mul, opB_herm, ih,
      Matrix.mul_one]

theorem evalWordA_unitary {dA dB : ℕ} {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ) (a : List Nat) :
    (evalWordA U a : Matrix (Idx dA dB) (Idx dA dB) ℂ)ᴴ * evalWordA U a = 1 := by
  induction a with
  | nil => simp [evalWordA]
  | cons l ls ih =>
    simp only [evalWordA, conjTranspose_mul, opA_herm]
    have hsq : opA U (letterChal l) (letterMask l) * opA U (letterChal l) (letterMask l) =
        (1 : Matrix (Idx dA dB) (Idx dA dB) ℂ) := by
      rw [opA_mul_same hU]
      have hx : xor16 (letterMask l) (letterMask l) = 0 := by
        generalize letterMask l = m; fin_cases m <;> decide
      rw [hx, opA_zero hU]
    calc (evalWordA U ls)ᴴ * opA U (letterChal l) (letterMask l) *
          (opA U (letterChal l) (letterMask l) * evalWordA U ls)
        = (evalWordA U ls)ᴴ * (opA U (letterChal l) (letterMask l) * opA U (letterChal l) (letterMask l)) *
          evalWordA U ls := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hsq, Matrix.mul_one, ih]

theorem evalWordB_unitary {dA dB : ℕ} {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ) (b : List Nat) :
    (evalWordB V b : Matrix (Idx dA dB) (Idx dA dB) ℂ)ᴴ * evalWordB V b = 1 := by
  induction b with
  | nil => simp [evalWordB]
  | cons l ls ih =>
    simp only [evalWordB, conjTranspose_mul, opB_herm]
    have hsq : opB V (letterChal l) (letterMask l) * opB V (letterChal l) (letterMask l) =
        (1 : Matrix (Idx dA dB) (Idx dA dB) ℂ) := by
      rw [opB_mul_same hV]
      have hx : xor16 (letterMask l) (letterMask l) = 0 := by
        generalize letterMask l = m; fin_cases m <;> decide
      rw [hx, opB_zero hV]
    calc (evalWordB V ls)ᴴ * opB V (letterChal l) (letterMask l) *
          (opB V (letterChal l) (letterMask l) * evalWordB V ls)
        = (evalWordB V ls)ᴴ * (opB V (letterChal l) (letterMask l) * opB V (letterChal l) (letterMask l)) *
          evalWordB V ls := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hsq, Matrix.mul_one, ih]

theorem evalWordA_joinCons {dA dB : ℕ} {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ) (u : Nat) (b : List Nat) :
    (evalWordA U (joinCons u b) : Matrix (Idx dA dB) (Idx dA dB) ℂ) =
      opA U (letterChal u) (letterMask u) * evalWordA U b := by
  cases b with
  | nil => simp [joinCons, evalWordA]
  | cons v rest =>
    simp only [joinCons]
    by_cases hch : u / 16 = v / 16
    · have hchal : letterChal u = letterChal v := Fin.ext (by simp [letterChal, hch])
      simp only [hch, ↓reduceIte]
      by_cases hp : (u % 16) ^^^ (v % 16) = 0
      · simp only [hp, ↓reduceIte, evalWordA, ← Matrix.mul_assoc, hchal, opA_mul_same hU]
        have hx : xor16 (letterMask u) (letterMask v) = 0 := Fin.ext hp
        rw [hx, opA_zero hU, Matrix.one_mul]
      · simp only [hp, ↓reduceIte, evalWordA, ← Matrix.mul_assoc, hchal, opA_mul_same hU]
        have hlt : (u % 16) ^^^ (v % 16) < 16 := (xor16 (letterMask u) (letterMask v)).isLt
        have hc : letterChal (16 * (v / 16) + ((u % 16) ^^^ (v % 16))) = letterChal v :=
          Fin.ext (by simp only [letterChal]; omega)
        have hm : letterMask (16 * (v / 16) + ((u % 16) ^^^ (v % 16))) = xor16 (letterMask u) (letterMask v) :=
          Fin.ext (by simp only [letterMask, xor16]; omega)
        rw [hc, hm]
    · simp [hch, evalWordA]

theorem evalWordB_joinCons {dA dB : ℕ} {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ) (u : Nat) (b : List Nat) :
    (evalWordB V (joinCons u b) : Matrix (Idx dA dB) (Idx dA dB) ℂ) =
      opB V (letterChal u) (letterMask u) * evalWordB V b := by
  cases b with
  | nil => simp [joinCons, evalWordB]
  | cons v rest =>
    simp only [joinCons]
    by_cases hch : u / 16 = v / 16
    · have hchal : letterChal u = letterChal v := Fin.ext (by simp [letterChal, hch])
      simp only [hch, ↓reduceIte]
      by_cases hp : (u % 16) ^^^ (v % 16) = 0
      · simp only [hp, ↓reduceIte, evalWordB, ← Matrix.mul_assoc, hchal, opB_mul_same hV]
        have hx : xor16 (letterMask u) (letterMask v) = 0 := Fin.ext hp
        rw [hx, opB_zero hV, Matrix.one_mul]
      · simp only [hp, ↓reduceIte, evalWordB, ← Matrix.mul_assoc, hchal, opB_mul_same hV]
        have hlt : (u % 16) ^^^ (v % 16) < 16 := (xor16 (letterMask u) (letterMask v)).isLt
        have hc : letterChal (16 * (v / 16) + ((u % 16) ^^^ (v % 16))) = letterChal v :=
          Fin.ext (by simp only [letterChal]; omega)
        have hm : letterMask (16 * (v / 16) + ((u % 16) ^^^ (v % 16))) = xor16 (letterMask u) (letterMask v) :=
          Fin.ext (by simp only [letterMask, xor16]; omega)
        rw [hc, hm]
    · simp [hch, evalWordB]

theorem evalWordA_join {dA dB : ℕ} {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ) (a b : List Nat) :
    (evalWordA U (joinW a b) : Matrix (Idx dA dB) (Idx dA dB) ℂ) = evalWordA U a * evalWordA U b := by
  induction a with
  | nil => simp [joinW, evalWordA]
  | cons u rest ih =>
    simp only [joinW, evalWordA, evalWordA_joinCons hU, ih, Matrix.mul_assoc]

theorem evalWordB_join {dA dB : ℕ} {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ) (a b : List Nat) :
    (evalWordB V (joinW a b) : Matrix (Idx dA dB) (Idx dA dB) ℂ) = evalWordB V a * evalWordB V b := by
  induction a with
  | nil => simp [joinW, evalWordB]
  | cons u rest ih =>
    simp only [joinW, evalWordB, evalWordB_joinCons hV, ih, Matrix.mul_assoc]

private theorem opA_evalWordB_comm {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) (x : Fin 4) (m : Fin 16) (b : List Nat) :
    (opA U x m : Matrix (Idx dA dB) (Idx dA dB) ℂ) * evalWordB V b =
      (sign16 m (chargeW b) : ℂ) • (evalWordB V b * opA U x m) := by
  induction b with
  | nil => simp [evalWordB, chargeW, sign16_zero_right]
  | cons l ls ih =>
    simp only [evalWordB, chargeW, sign16_xor_right, Int.cast_mul]
    calc opA U x m * (opB V (letterChal l) (letterMask l) * evalWordB V ls)
        = (opA U x m * opB V (letterChal l) (letterMask l)) * evalWordB V ls := by rw [Matrix.mul_assoc]
      _ = ((sign16 m (letterMask l) : ℂ) • (opB V (letterChal l) (letterMask l) * opA U x m)) * evalWordB V ls := by
          rw [opA_opB_comm]
      _ = (sign16 m (letterMask l) : ℂ) • (opB V (letterChal l) (letterMask l) * (opA U x m * evalWordB V ls)) := by
          rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [ih, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

theorem evalWordA_evalWordB_comm {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) (a b : List Nat) :
    (evalWordA U a : Matrix (Idx dA dB) (Idx dA dB) ℂ) * evalWordB V b =
      (sign16 (chargeW a) (chargeW b) : ℂ) • (evalWordB V b * evalWordA U a) := by
  induction a with
  | nil => simp [evalWordA, chargeW, sign16_zero_left]
  | cons l ls ih =>
    simp only [evalWordA, chargeW, sign16_xor_left, Int.cast_mul]
    calc opA U (letterChal l) (letterMask l) * evalWordA U ls * evalWordB V b
        = opA U (letterChal l) (letterMask l) * (evalWordA U ls * evalWordB V b) := by rw [Matrix.mul_assoc]
      _ = opA U (letterChal l) (letterMask l) *
          ((sign16 (chargeW ls) (chargeW b) : ℂ) • (evalWordB V b * evalWordA U ls)) := by rw [ih]
      _ = (sign16 (chargeW ls) (chargeW b) : ℂ) •
          ((opA U (letterChal l) (letterMask l) * evalWordB V b) * evalWordA U ls) := by
          rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = _ := by rw [opA_evalWordB_comm, Matrix.smul_mul, smul_smul, mul_comm, Matrix.mul_assoc]

theorem evalWordB_evalWordA_comm {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) (a b : List Nat) :
    (evalWordB V b : Matrix (Idx dA dB) (Idx dA dB) ℂ) * evalWordA U a =
      (sign16 (chargeW a) (chargeW b) : ℂ) • (evalWordA U a * evalWordB V b) := by
  rw [evalWordA_evalWordB_comm, smul_smul, ← Int.cast_mul, sign16_sq]; simp

/-- Bell-accepted vector `g_x = Π_x ψ`. -/
def gVec {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x : Fin 4) : EuclideanSpace ℂ (Idx dA dB) :=
  (bellProj U V x).toEuclideanLin ψ

/-- Raw real moment `Re ⟪g_x, A(a) B(b) g_y⟫`. -/
def rawMom {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) : ℝ :=
  (⟪gVec U V ψ x, (evalWordA U a * evalWordB V b).toEuclideanLin (gVec U V ψ y)⟫_ℂ).re

theorem rawMom_diag_eq_norm_sq {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x : Fin 4) :
    rawMom U V ψ x x [] [] = ‖gVec U V ψ x‖ ^ 2 := by
  unfold rawMom
  simp only [evalWordA, evalWordB, Matrix.mul_one, Matrix.toLpLin_one, LinearMap.id_apply,
    re_inner_self_eq_norm_sq]

theorem rawMom_abs_le {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) :
    |rawMom U V ψ x y a b| ≤ (‖gVec U V ψ x‖ ^ 2 + ‖gVec U V ψ y‖ ^ 2) / 2 := by
  set W := evalWordA U a * evalWordB V b
  have hW_unit : Wᴴ * W = 1 := by
    simp only [W, conjTranspose_mul]
    calc (evalWordB V b)ᴴ * (evalWordA U a)ᴴ * (evalWordA U a * evalWordB V b)
        = (evalWordB V b)ᴴ * ((evalWordA U a)ᴴ * evalWordA U a) * evalWordB V b := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [evalWordA_unitary hU, Matrix.mul_one, evalWordB_unitary hV]
  have hnormW : ‖W.toEuclideanLin (gVec U V ψ y)‖ = ‖gVec U V ψ y‖ := by
    have hsq : ‖W.toEuclideanLin (gVec U V ψ y)‖ ^ 2 = ‖gVec U V ψ y‖ ^ 2 := by
      rw [← re_inner_self_eq_norm_sq, ← re_inner_self_eq_norm_sq]
      apply congrArg Complex.re
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          ← toEuclideanLin_mul_apply, hW_unit, Matrix.toLpLin_one, LinearMap.id_apply]
    nlinarith [norm_nonneg (W.toEuclideanLin (gVec U V ψ y)), norm_nonneg (gVec U V ψ y)]
  have h1 : |rawMom U V ψ x y a b| ≤ ‖⟪gVec U V ψ x, W.toEuclideanLin (gVec U V ψ y)⟫_ℂ‖ :=
    Complex.abs_re_le_norm _
  have h2 : ‖⟪gVec U V ψ x, W.toEuclideanLin (gVec U V ψ y)⟫_ℂ‖ ≤
      ‖gVec U V ψ x‖ * ‖W.toEuclideanLin (gVec U V ψ y)‖ := norm_inner_le_norm _ _
  rw [hnormW] at h2
  nlinarith [sq_nonneg (‖gVec U V ψ x‖ - ‖gVec U V ψ y‖)]

private theorem chargeW_append (w₁ w₂ : List Nat) :
    chargeW (w₁ ++ w₂) = xor16 (chargeW w₁) (chargeW w₂) := by
  induction w₁ with
  | nil =>
    change chargeW w₂ = xor16 0 (chargeW w₂)
    generalize chargeW w₂ = m; fin_cases m <;> decide
  | cons u us ih =>
    simp only [List.cons_append, chargeW, ih]
    ext; simp only [xor16]; exact (Nat.xor_assoc _ _ _).symm

private theorem chargeW_reverse (w : List Nat) : chargeW w.reverse = chargeW w := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    have hsingle : chargeW [l] = letterMask l := by
      change xor16 (letterMask l) 0 = letterMask l
      generalize letterMask l = m; fin_cases m <;> decide
    rw [List.reverse_cons, chargeW_append, ih, hsingle]
    change xor16 (chargeW ls) (letterMask l) = xor16 (letterMask l) (chargeW ls)
    ext; simp only [xor16]; exact Nat.xor_comm _ _

theorem rawMom_rev {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) :
    rawMom U V ψ y x a.reverse b.reverse =
      (sign16 (chargeW a) (chargeW b) : ℝ) * rawMom U V ψ x y a b := by
  unfold rawMom
  have h1 : ⟪gVec U V ψ x, (evalWordA U a * evalWordB V b).toEuclideanLin (gVec U V ψ y)⟫_ℂ =
      ⟪(evalWordA U a * evalWordB V b)ᴴ.toEuclideanLin (gVec U V ψ x), gVec U V ψ y⟫_ℂ := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have h2 : (evalWordA U a * evalWordB V b)ᴴ =
      (sign16 (chargeW a) (chargeW b) : ℂ) • (evalWordA U a.reverse * evalWordB V b.reverse) := by
    rw [conjTranspose_mul, evalWordA_conjTranspose, evalWordB_conjTranspose,
        evalWordB_evalWordA_comm, chargeW_reverse, chargeW_reverse]
  have h3 : (⟪gVec U V ψ x, (evalWordA U a * evalWordB V b).toEuclideanLin (gVec U V ψ y)⟫_ℂ).re =
      (sign16 (chargeW a) (chargeW b) : ℝ) *
      (⟪gVec U V ψ y, (evalWordA U a.reverse * evalWordB V b.reverse).toEuclideanLin (gVec U V ψ x)⟫_ℂ).re := by
    rw [h1, h2, map_smul, LinearMap.smul_apply, inner_smul_left, Complex.mul_re]
    simp only [map_intCast, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
    rw [← inner_conj_symm (gVec U V ψ y), Complex.conj_re]
  rw [h3, ← mul_assoc, ← Int.cast_mul, sign16_sq]; simp

theorem rawMom_inner_word {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b c d : List Nat) :
    (⟪(evalWordA U a * evalWordB V b).toEuclideanLin (gVec U V ψ x),
       (evalWordA U c * evalWordB V d).toEuclideanLin (gVec U V ψ y)⟫_ℂ).re =
      (sign16 (chargeW b) (chargeW (joinW a.reverse c)) : ℝ) *
        rawMom U V ψ x y (joinW a.reverse c) (joinW b.reverse d) := by
  have h1 : ⟪(evalWordA U a * evalWordB V b).toEuclideanLin (gVec U V ψ x),
       (evalWordA U c * evalWordB V d).toEuclideanLin (gVec U V ψ y)⟫_ℂ =
      ⟪gVec U V ψ x,
       ((evalWordA U a * evalWordB V b)ᴴ * (evalWordA U c * evalWordB V d)).toEuclideanLin (gVec U V ψ y)⟫_ℂ := by
    conv_rhs =>
      rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          LinearMap.adjoint_inner_right]
  have h2 : (evalWordA U a * evalWordB V b)ᴴ * (evalWordA U c * evalWordB V d) =
      (sign16 (chargeW b) (chargeW (joinW a.reverse c)) : ℂ) •
        (evalWordA U (joinW a.reverse c) * evalWordB V (joinW b.reverse d)) := by
    rw [conjTranspose_mul, evalWordA_conjTranspose, evalWordB_conjTranspose]
    calc evalWordB V b.reverse * evalWordA U a.reverse * (evalWordA U c * evalWordB V d)
        = evalWordB V b.reverse * (evalWordA U a.reverse * evalWordA U c) * evalWordB V d := by
          simp only [Matrix.mul_assoc]
      _ = (evalWordB V b.reverse * evalWordA U (joinW a.reverse c)) * evalWordB V d := by
          rw [evalWordA_join hU]
      _ = ((sign16 (chargeW (joinW a.reverse c)) (chargeW b.reverse) : ℂ) •
            (evalWordA U (joinW a.reverse c) * evalWordB V b.reverse)) * evalWordB V d := by
          rw [evalWordB_evalWordA_comm]
      _ = (sign16 (chargeW (joinW a.reverse c)) (chargeW b.reverse) : ℂ) •
            (evalWordA U (joinW a.reverse c) * evalWordB V (joinW b.reverse d)) := by
          rw [Matrix.smul_mul, Matrix.mul_assoc, evalWordB_join hV]
      _ = _ := by
          rw [chargeW_reverse, sign16_symm]
  rw [h1, h2, map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re]
  simp [rawMom]

/-! ### 3. Boundary absorption & orthogonality rules on `rawMom` -/

theorem rawMom_strip_headA {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (l : Nat) (a b : List Nat)
    (hl : validLetterA l = true) (hch : l / 16 = x.val) :
    rawMom U V ψ x y (l :: a) b = rawMom U V ψ x y a b := by
  have hchal : letterChal l = x := Fin.ext (by simp only [letterChal, hch]; exact Nat.mod_eq_of_lt x.isLt)
  have hm : (letterMask l).val &&& allowedA x = (letterMask l).val := by
    simp only [validLetterA, Bool.and_eq_true, decide_eq_true_eq] at hl
    have hallow : allowedANat (l / 16) = allowedA x := by rw [hch]; fin_cases x <;> rfl
    rw [← hallow]; exact hl.2
  unfold rawMom gVec
  have h1 : (bellProj U V x)ᴴ * (evalWordA U (l :: a) * evalWordB V b) =
      (bellProj U V x)ᴴ * (evalWordA U a * evalWordB V b) := by
    rw [bellProj_herm, evalWordA, hchal, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        bellProj_opA hU hV x (letterMask l) hm, Matrix.mul_assoc]
  have h2 : ∀ M : Matrix (Idx dA dB) (Idx dA dB) ℂ,
      ⟪(bellProj U V x).toEuclideanLin ψ, M.toEuclideanLin ((bellProj U V y).toEuclideanLin ψ)⟫_ℂ =
      ⟪ψ, ((bellProj U V x)ᴴ * M).toEuclideanLin ((bellProj U V y).toEuclideanLin ψ)⟫_ℂ := by
    intro M
    rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [h2, h2, h1]

theorem rawMom_strip_lastB {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) (l : Nat)
    (hl : validLetterB l = true) (hch : l / 16 = y.val) :
    rawMom U V ψ x y a (b ++ [l]) = rawMom U V ψ x y a b := by
  have hchal : letterChal l = y := Fin.ext (by simp only [letterChal, hch]; exact Nat.mod_eq_of_lt y.isLt)
  have hm : (letterMask l).val &&& allowedB y = (letterMask l).val := by
    simp only [validLetterB, Bool.and_eq_true, decide_eq_true_eq] at hl
    have hallow : allowedBNat (l / 16) = allowedB y := by rw [hch]; fin_cases y <;> rfl
    rw [← hallow]; exact hl.2
  unfold rawMom gVec
  have h1 : evalWordA U a * evalWordB V (b ++ [l]) * bellProj U V y =
      evalWordA U a * evalWordB V b * bellProj U V y := by
    rw [evalWordB_append, evalWordB, evalWordB, Matrix.mul_one, hchal,
        Matrix.mul_assoc (evalWordA U a), Matrix.mul_assoc (evalWordA U a),
        Matrix.mul_assoc (evalWordB V b), opB_bellProj hU hV y (letterMask l) hm,
        ← Matrix.mul_assoc]
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, h1]

theorem rawMom_strip_lastA {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) (l : Nat)
    (hl : validLetterA l = true) (hch : l / 16 = y.val) :
    rawMom U V ψ x y (a ++ [l]) b =
      (sign16 (letterMask l) (chargeW b) : ℝ) * rawMom U V ψ x y a b := by
  have hchal : letterChal l = y := Fin.ext (by simp only [letterChal, hch]; exact Nat.mod_eq_of_lt y.isLt)
  have hm : (letterMask l).val &&& allowedA y = (letterMask l).val := by
    simp only [validLetterA, Bool.and_eq_true, decide_eq_true_eq] at hl
    have hallow : allowedANat (l / 16) = allowedA y := by rw [hch]; fin_cases y <;> rfl
    rw [← hallow]; exact hl.2
  unfold rawMom gVec
  have h1 : evalWordA U (a ++ [l]) * evalWordB V b * bellProj U V y =
      (sign16 (letterMask l) (chargeW b) : ℂ) • (evalWordA U a * evalWordB V b * bellProj U V y) := by
    rw [evalWordA_append, evalWordA, evalWordA, Matrix.mul_one, hchal,
        Matrix.mul_assoc (evalWordA U a), opA_evalWordB_comm,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (evalWordA U a),
        Matrix.mul_assoc (evalWordB V b), opA_bellProj hU hV y (letterMask l) hm,
        ← Matrix.mul_assoc]
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, h1,
      map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re]
  simp

theorem rawMom_strip_headB {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (l : Nat) (a b : List Nat)
    (hl : validLetterB l = true) (hch : l / 16 = x.val) :
    rawMom U V ψ x y a (l :: b) =
      (sign16 (chargeW a) (letterMask l) : ℝ) * rawMom U V ψ x y a b := by
  have hchal : letterChal l = x := Fin.ext (by simp only [letterChal, hch]; exact Nat.mod_eq_of_lt x.isLt)
  have hm : (letterMask l).val &&& allowedB x = (letterMask l).val := by
    simp only [validLetterB, Bool.and_eq_true, decide_eq_true_eq] at hl
    have hallow : allowedBNat (l / 16) = allowedB x := by rw [hch]; fin_cases x <;> rfl
    rw [← hallow]; exact hl.2
  unfold rawMom gVec
  have h2 : ∀ M : Matrix (Idx dA dB) (Idx dA dB) ℂ,
      ⟪(bellProj U V x).toEuclideanLin ψ, M.toEuclideanLin ((bellProj U V y).toEuclideanLin ψ)⟫_ℂ =
      ⟪ψ, ((bellProj U V x)ᴴ * M).toEuclideanLin ((bellProj U V y).toEuclideanLin ψ)⟫_ℂ := by
    intro M
    rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hcomm : evalWordA U a * opB V x (letterMask l) =
      (sign16 (chargeW a) (letterMask l) : ℂ) • (opB V x (letterMask l) * evalWordA U a) := by
    have h := evalWordA_evalWordB_comm U V a [16 * x.val + (letterMask l).val]
    have hsingle : chargeW [16 * x.val + (letterMask l).val] = letterMask l := by
      have hlt := (letterMask l).isLt
      have hf : letterMask (16 * x.val + (letterMask l).val) = letterMask l :=
        Fin.ext (by simp only [letterMask]; omega)
      change xor16 (letterMask (16 * x.val + (letterMask l).val)) 0 = letterMask l
      rw [hf]; generalize letterMask l = m; fin_cases m <;> decide
    have heval : (evalWordB (dA := dA) V [16 * x.val + (letterMask l).val] :
        Matrix (Idx dA dB) (Idx dA dB) ℂ) = opB V x (letterMask l) := by
      simp only [evalWordB, Matrix.mul_one]
      have hlt := (letterMask l).isLt
      have hc : letterChal (16 * x.val + (letterMask l).val) = x :=
        Fin.ext (by simp only [letterChal]; have := x.isLt; omega)
      have hm' : letterMask (16 * x.val + (letterMask l).val) = letterMask l :=
        Fin.ext (by simp only [letterMask]; omega)
      rw [hc, hm']
    rwa [hsingle, heval] at h
  have h1 : (bellProj U V x)ᴴ * (evalWordA U a * evalWordB V (l :: b)) =
      (sign16 (chargeW a) (letterMask l) : ℂ) •
        ((bellProj U V x)ᴴ * (evalWordA U a * evalWordB V b)) := by
    rw [bellProj_herm, evalWordB, hchal, ← Matrix.mul_assoc (evalWordA U a), hcomm,
        Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc (bellProj U V x),
        ← Matrix.mul_assoc (bellProj U V x), bellProj_opB hU hV x (letterMask l) hm,
        Matrix.mul_assoc]
  rw [h2, h2, h1, map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re]
  simp

theorem rawMom_zero_of_antiA {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x : Fin 4) (b : List Nat)
    (hanti : (chargeW b).val &&& allowedA x ≠ 0) :
    rawMom U V ψ x x [] b = 0 := by
  have hex : ∃ m : Fin 16, m.val &&& allowedA x = m.val ∧ sign16 m (chargeW b) = -1 := by
    revert hanti; generalize chargeW b = c
    fin_cases x <;> fin_cases c <;> decide
  obtain ⟨m, hm, hsg⟩ := hex
  have hsame : rawMom U V ψ x x [] b = -rawMom U V ψ x x [] b := by
    unfold rawMom gVec
    have h2 : ∀ M : Matrix (Idx dA dB) (Idx dA dB) ℂ,
        ⟪(bellProj U V x).toEuclideanLin ψ, M.toEuclideanLin ((bellProj U V x).toEuclideanLin ψ)⟫_ℂ =
        ⟪ψ, ((bellProj U V x)ᴴ * M * bellProj U V x).toEuclideanLin ψ⟫_ℂ := by
      intro M
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [h2]
    have hmat : (bellProj U V x)ᴴ * (evalWordA U [] * evalWordB V b) * bellProj U V x =
        (-1 : ℂ) • ((bellProj U V x)ᴴ * (evalWordA U [] * evalWordB V b) * bellProj U V x) := by
      rw [bellProj_herm, evalWordA, Matrix.one_mul]
      calc bellProj U V x * evalWordB V b * bellProj U V x
          = (bellProj U V x * opA U x m) * evalWordB V b * (opA U x m * bellProj U V x) := by
            rw [bellProj_opA hU hV x m hm, opA_bellProj hU hV x m hm]
        _ = bellProj U V x * (opA U x m * evalWordB V b) * opA U x m * bellProj U V x := by
            simp only [Matrix.mul_assoc]
        _ = (sign16 m (chargeW b) : ℂ) •
            (bellProj U V x * evalWordB V b * (opA U x m * opA U x m) * bellProj U V x) := by
            rw [opA_evalWordB_comm, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
            apply congrArg ((sign16 m (chargeW b) : ℂ) • ·)
            simp only [Matrix.mul_assoc]
        _ = (-1 : ℂ) • (bellProj U V x * evalWordB V b * bellProj U V x) := by
            rw [hsg, opA_mul_same hU]
            have hx : xor16 m m = 0 := by fin_cases m <;> decide
            rw [hx, opA_zero hU, Matrix.mul_one]; simp
    conv_lhs => rw [hmat]
    simp [map_smul, LinearMap.smul_apply, inner_smul_right]
  linarith

theorem rawMom_zero_of_antiB {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x : Fin 4) (a : List Nat)
    (hanti : (chargeW a).val &&& allowedB x ≠ 0) :
    rawMom U V ψ x x a [] = 0 := by
  have hex : ∃ m : Fin 16, m.val &&& allowedB x = m.val ∧ sign16 (chargeW a) m = -1 := by
    revert hanti; generalize chargeW a = c
    fin_cases x <;> fin_cases c <;> decide
  obtain ⟨m, hm, hsg⟩ := hex
  have hsame : rawMom U V ψ x x a [] = -rawMom U V ψ x x a [] := by
    unfold rawMom gVec
    have h2 : ∀ M : Matrix (Idx dA dB) (Idx dA dB) ℂ,
        ⟪(bellProj U V x).toEuclideanLin ψ, M.toEuclideanLin ((bellProj U V x).toEuclideanLin ψ)⟫_ℂ =
        ⟪ψ, ((bellProj U V x)ᴴ * M * bellProj U V x).toEuclideanLin ψ⟫_ℂ := by
      intro M
      rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [h2]
    have hcomm : evalWordA U a * opB V x m =
        (sign16 (chargeW a) m : ℂ) • (opB V x m * evalWordA U a) := by
      have h := evalWordA_evalWordB_comm U V a [16 * x.val + m.val]
      have hsingle : chargeW [16 * x.val + m.val] = m := by
        have hlt := m.isLt
        have hf : letterMask (16 * x.val + m.val) = m := Fin.ext (by simp only [letterMask]; omega)
        change xor16 (letterMask (16 * x.val + m.val)) 0 = m
        rw [hf]; fin_cases m <;> decide
      have heval : (evalWordB (dA := dA) V [16 * x.val + m.val] :
          Matrix (Idx dA dB) (Idx dA dB) ℂ) = opB V x m := by
        simp only [evalWordB, Matrix.mul_one]
        have hlt := m.isLt
        have hc : letterChal (16 * x.val + m.val) = x :=
          Fin.ext (by simp only [letterChal]; have := x.isLt; omega)
        have hm' : letterMask (16 * x.val + m.val) = m := Fin.ext (by simp only [letterMask]; omega)
        rw [hc, hm']
      rwa [hsingle, heval] at h
    have hmat : (bellProj U V x)ᴴ * (evalWordA U a * evalWordB V []) * bellProj U V x =
        (-1 : ℂ) • ((bellProj U V x)ᴴ * (evalWordA U a * evalWordB V []) * bellProj U V x) := by
      rw [bellProj_herm, evalWordB, Matrix.mul_one]
      calc bellProj U V x * evalWordA U a * bellProj U V x
          = (bellProj U V x * opB V x m) * evalWordA U a * (opB V x m * bellProj U V x) := by
            rw [bellProj_opB hU hV x m hm, opB_bellProj hU hV x m hm]
        _ = bellProj U V x * opB V x m * (evalWordA U a * opB V x m) * bellProj U V x := by
            simp only [Matrix.mul_assoc]
        _ = (sign16 (chargeW a) m : ℂ) •
            (bellProj U V x * (opB V x m * opB V x m) * evalWordA U a * bellProj U V x) := by
            rw [hcomm, Matrix.mul_smul, Matrix.smul_mul]
            apply congrArg ((sign16 (chargeW a) m : ℂ) • ·)
            simp only [Matrix.mul_assoc]
        _ = (-1 : ℂ) • (bellProj U V x * evalWordA U a * bellProj U V x) := by
            rw [hsg, opB_mul_same hV]
            have hx : xor16 m m = 0 := by fin_cases m <;> decide
            rw [hx, opB_zero hV, Matrix.mul_one]; simp
    conv_lhs => rw [hmat]
    simp [map_smul, LinearMap.smul_apply, inner_smul_right]
  linarith

/-! ### 4. Finite `V₄ = ⟨copySwap, playerSwap⟩` strategy-twin symmetries -/

def swapReg {d : ℕ} : Reg d ≃ Reg d where
  toFun a := (a.2.1, a.1, a.2.2)
  invFun a := (a.2.1, a.1, a.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def swapIdx {dA dB : ℕ} : Idx dA dB ≃ Idx dA dB where
  toFun i := ((i.1.2, i.1.1), swapReg i.2.1, swapReg i.2.2)
  invFun i := ((i.1.2, i.1.1), swapReg i.2.1, swapReg i.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def swapChal : Challenge ≃ Challenge where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv _ := rfl
  right_inv _ := rfl

def copySwapU {dA : ℕ} (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ) :
    Challenge → Matrix (Reg dA) (Reg dA) ℂ :=
  fun c => Matrix.reindex swapReg swapReg (U (swapChal c))

def copySwapV {dB : ℕ} (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    Challenge → Matrix (Reg dB) (Reg dB) ℂ :=
  fun c => Matrix.reindex swapReg swapReg (V (swapChal c))

def copySwapPsi {dA dB : ℕ} (ψ : EuclideanSpace ℂ (Idx dA dB)) : EuclideanSpace ℂ (Idx dA dB) :=
  WithLp.toLp 2 (fun i => ψ (swapIdx.symm i))

def pswapIdx {dA dB : ℕ} : Idx dA dB ≃ Idx dB dA where
  toFun i := (i.1, i.2.2, i.2.1)
  invFun i := (i.1, i.2.2, i.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def pswapChal : Challenge ≃ Challenge where
  toFun c := (1 - c.1, 1 - c.2)
  invFun c := (1 - c.1, 1 - c.2)
  left_inv c := by rcases c with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
  right_inv c := by rcases c with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

def playerSwapU {dB : ℕ} (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    Challenge → Matrix (Reg dB) (Reg dB) ℂ :=
  fun c => V (pswapChal c)

def playerSwapV {dA : ℕ} (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ) :
    Challenge → Matrix (Reg dA) (Reg dA) ℂ :=
  fun c => U (pswapChal c)

def playerSwapPsi {dA dB : ℕ} (ψ : EuclideanSpace ℂ (Idx dA dB)) : EuclideanSpace ℂ (Idx dB dA) :=
  WithLp.toLp 2 (fun i => ψ (pswapIdx.symm i))

theorem copySwapU_unitary {dA : ℕ} {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ) :
    ∀ c, copySwapU U c ∈ Matrix.unitaryGroup (Reg dA) ℂ := by
  intro c
  have hc := hU (swapChal c)
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] at hc ⊢
  unfold copySwapU
  rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, hc]
  ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply]

theorem copySwapV_unitary {dB : ℕ} {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ) :
    ∀ c, copySwapV V c ∈ Matrix.unitaryGroup (Reg dB) ℂ :=
  copySwapU_unitary hV

theorem playerSwapU_unitary {dB : ℕ} {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ) :
    ∀ c, playerSwapU V c ∈ Matrix.unitaryGroup (Reg dB) ℂ :=
  fun c => hV (pswapChal c)

theorem playerSwapV_unitary {dA : ℕ} {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ) :
    ∀ c, playerSwapV U c ∈ Matrix.unitaryGroup (Reg dA) ℂ :=
  fun c => hU (pswapChal c)

private theorem reindex_inner_eq {K L : Type} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
    (e : K ≃ L) (M : Matrix K K ℂ) (ψ φ : EuclideanSpace ℂ K) :
    ⟪WithLp.toLp 2 (fun l => ψ (e.symm l)),
      (Matrix.reindex e e M).toEuclideanLin (WithLp.toLp 2 (fun l => φ (e.symm l)))⟫_ℂ =
    ⟪ψ, M.toEuclideanLin φ⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Pi.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hinner : ∀ l : L, (∑ l' : L, M (e.symm l) (e.symm l') * φ.ofLp (e.symm l')) =
      ∑ j : K, M (e.symm l) j * φ.ofLp j :=
    fun l => Equiv.sum_comp e.symm (fun j => M (e.symm l) j * φ.ofLp j)
  simp_rw [hinner]
  exact Equiv.sum_comp e.symm (fun k => (∑ j : K, M k j * φ.ofLp j) * star (ψ.ofLp k))

private theorem copySwap_chalOfFin (x : Fin 4) :
    swapChal (chalOfFin x) = chalOfFin (swapFin4 x) := by
  fin_cases x <;> rfl

private theorem pswap_chalOfFin (x : Fin 4) :
    pswapChal (chalOfFin x) = chalOfFin (pswapFin4 x) := by
  fin_cases x <;> decide

private theorem reindex_swapIdx_projP {dA dB : ℕ} (x : Fin 4) :
    Matrix.reindex (swapIdx (dA := dA) (dB := dB)) swapIdx (projP (chalOfFin (swapFin4 x))) =
      projP (chalOfFin x) := by
  ext ⟨⟨r1, r2⟩, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩ ⟨⟨r1', r2'⟩, ⟨a1', a2', eA'⟩, ⟨b1', b2', eB'⟩⟩
  fin_cases x <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, swapIdx, swapReg, swapFin4, chalOfFin,
      projP, Fin.prod_univ_two, refBit, playedBit, idleBit, challengeBit, aliceBit, bobBit,
      Fin.forall_fin_two, mul_comm, and_comm]

private theorem reindex_mul {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A B : Matrix α α ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm

private theorem swapIdx_symm_apply {dA dB : ℕ} (i : Idx dA dB) :
    swapIdx.symm i = ((i.1.2, i.1.1), swapReg i.2.1, swapReg i.2.2) := rfl

private theorem swapReg_symm_apply {d : ℕ} (r : Reg d) :
    swapReg.symm r = (r.2.1, r.1, r.2.2) := rfl

private theorem reindex_swapIdx_respOp {dA dB : ℕ}
    (M : Matrix (Reg dA) (Reg dA) ℂ) (N : Matrix (Reg dB) (Reg dB) ℂ) :
    Matrix.reindex swapIdx swapIdx (respOp M N) =
      respOp (Matrix.reindex swapReg swapReg M) (Matrix.reindex swapReg swapReg N) := by
  ext ⟨⟨r1, r2⟩, a, b⟩ ⟨⟨r1', r2'⟩, a', b'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, swapIdx_symm_apply, respOp, Prod.mk.injEq]
  by_cases h1 : r1 = r1' <;> by_cases h2 : r2 = r2' <;> simp [h1, h2]
  all_goals rfl

private theorem reindex_swapIdx_refOp {dA dB : ℕ} (m : Fin 16) :
    Matrix.reindex (swapIdx (dA := dA) (dB := dB)) swapIdx (refOp (swapMask m)) = refOp m := by
  ext ⟨⟨r1, r2⟩, a, b⟩ ⟨⟨r1', r2'⟩, a', b'⟩
  have h0 : slot0 (swapMask m) = slot1 m := by
    ext; simp only [slot0, swapMask]; have := (slot0 m).isLt; omega
  have h1 : slot1 (swapMask m) = slot0 m := by
    ext; simp only [slot1, swapMask]; have := (slot0 m).isLt; omega
  have hsw : ((swapReg a, swapReg b) = (swapReg a', swapReg b')) ↔ ((a, b) = (a', b')) := by
    simp [Prod.mk.injEq, swapReg.apply_eq_iff_eq]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, swapIdx_symm_apply, refOp, h0, h1, hsw]
  ring

private theorem reindex_swapReg_regPauli {d : ℕ} (m : Fin 16) :
    Matrix.reindex (swapReg (d := d)) swapReg (regPauli (swapMask m)) = regPauli m := by
  ext ⟨q1, q2, e⟩ ⟨q1', q2', e'⟩
  have h0 : slot0 (swapMask m) = slot1 m := by
    ext; simp only [slot0, swapMask]; have := (slot0 m).isLt; omega
  have h1 : slot1 (swapMask m) = slot0 m := by
    ext; simp only [slot1, swapMask]; have := (slot0 m).isLt; omega
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, swapReg_symm_apply, regPauli, h0, h1]
  by_cases he : e = e' <;> simp [he, mul_comm]

private theorem reindex_swapIdx_bellProj {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) (x : Fin 4) :
    Matrix.reindex swapIdx swapIdx (bellProj U V (swapFin4 x)) =
      bellProj (copySwapU U) (copySwapV V) x := by
  unfold bellProj copySwapU copySwapV
  rw [reindex_mul, reindex_mul, ← Matrix.conjTranspose_reindex,
      reindex_swapIdx_projP, reindex_swapIdx_respOp, ← copySwap_chalOfFin]

private theorem reindex_swapIdx_opA {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ) (x : Fin 4) (m : Fin 16) :
    Matrix.reindex (swapIdx (dA := dA) (dB := dB)) swapIdx (opA U (swapFin4 x) (swapMask m)) =
      opA (copySwapU U) x m := by
  unfold opA copySwapU
  rw [reindex_mul, reindex_swapIdx_refOp, reindex_swapIdx_respOp]
  congr 2
  · rw [← copySwap_chalOfFin, reindex_mul, reindex_mul, ← Matrix.conjTranspose_reindex,
        reindex_swapReg_regPauli]
  · ext a b; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

private theorem reindex_swapIdx_opB {dA dB : ℕ}
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) (x : Fin 4) (m : Fin 16) :
    Matrix.reindex (swapIdx (dA := dA) (dB := dB)) swapIdx (opB V (swapFin4 x) (swapMask m)) =
      opB (copySwapV V) x m := by
  unfold opB copySwapV
  rw [reindex_mul, reindex_swapIdx_refOp, reindex_swapIdx_respOp]
  congr 2
  · ext a b; simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  · rw [← copySwap_chalOfFin, reindex_mul, reindex_mul, ← Matrix.conjTranspose_reindex,
        reindex_swapReg_regPauli]

theorem rawMom_copySwap {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) :
    rawMom (copySwapU U) (copySwapV V) (copySwapPsi ψ) x y a b =
      rawMom U V ψ (swapFin4 x) (swapFin4 y) (copySwapW a) (copySwapW b) := by
  have hevA : ∀ w : List Nat,
      Matrix.reindex (swapIdx (dA := dA) (dB := dB)) swapIdx (evalWordA U (copySwapW w)) =
        evalWordA (copySwapU U) w := by
    intro w; induction w with
    | nil => ext i j; simp [copySwapW, evalWordA, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    | cons l ls ih =>
      change Matrix.reindex (swapIdx (dA := dA) (dB := dB)) swapIdx
        (opA U (letterChal (copySwapLetter l)) (letterMask (copySwapLetter l)) * evalWordA U (copySwapW ls)) =
        opA (copySwapU U) (letterChal l) (letterMask l) * evalWordA (copySwapU U) ls
      rw [reindex_mul, ih]
      have hlt := (swapMask (letterMask l)).isLt
      have hc : letterChal (copySwapLetter l) = swapFin4 (letterChal l) :=
        Fin.ext (by simp only [copySwapLetter, letterChal]; have := (swapFin4 (letterChal l)).isLt; omega)
      have hm : letterMask (copySwapLetter l) = swapMask (letterMask l) :=
        Fin.ext (by simp only [copySwapLetter, letterMask]; omega)
      rw [hc, hm, reindex_swapIdx_opA]
  have hevB : ∀ w : List Nat,
      Matrix.reindex (swapIdx (dA := dA) (dB := dB)) swapIdx (evalWordB V (copySwapW w)) =
        evalWordB (copySwapV V) w := by
    intro w; induction w with
    | nil => ext i j; simp [copySwapW, evalWordB, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    | cons l ls ih =>
      change Matrix.reindex (swapIdx (dA := dA) (dB := dB)) swapIdx
        (opB V (letterChal (copySwapLetter l)) (letterMask (copySwapLetter l)) * evalWordB V (copySwapW ls)) =
        opB (copySwapV V) (letterChal l) (letterMask l) * evalWordB (copySwapV V) ls
      rw [reindex_mul, ih]
      have hlt := (swapMask (letterMask l)).isLt
      have hc : letterChal (copySwapLetter l) = swapFin4 (letterChal l) :=
        Fin.ext (by simp only [copySwapLetter, letterChal]; have := (swapFin4 (letterChal l)).isLt; omega)
      have hm : letterMask (copySwapLetter l) = swapMask (letterMask l) :=
        Fin.ext (by simp only [copySwapLetter, letterMask]; omega)
      rw [hc, hm, reindex_swapIdx_opB]
  unfold rawMom gVec copySwapPsi
  have hre : ∀ (M : Matrix (Idx dA dB) (Idx dA dB) ℂ) (v : EuclideanSpace ℂ (Idx dA dB)),
      ⟪(bellProj (copySwapU U) (copySwapV V) x).toEuclideanLin v,
        M.toEuclideanLin ((bellProj (copySwapU U) (copySwapV V) y).toEuclideanLin v)⟫_ℂ =
      ⟪v, ((bellProj (copySwapU U) (copySwapV V) x)ᴴ * M *
        bellProj (copySwapU U) (copySwapV V) y).toEuclideanLin v⟫_ℂ := by
    intro M v
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hre2 : ∀ (M : Matrix (Idx dA dB) (Idx dA dB) ℂ) (v : EuclideanSpace ℂ (Idx dA dB)),
      ⟪(bellProj U V (swapFin4 x)).toEuclideanLin v,
        M.toEuclideanLin ((bellProj U V (swapFin4 y)).toEuclideanLin v)⟫_ℂ =
      ⟪v, ((bellProj U V (swapFin4 x))ᴴ * M *
        bellProj U V (swapFin4 y)).toEuclideanLin v⟫_ℂ := by
    intro M v
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hre, hre2]
  have hbig : Matrix.reindex swapIdx swapIdx
      ((bellProj U V (swapFin4 x))ᴴ * (evalWordA U (copySwapW a) * evalWordB V (copySwapW b)) *
        bellProj U V (swapFin4 y)) =
      (bellProj (copySwapU U) (copySwapV V) x)ᴴ * (evalWordA (copySwapU U) a * evalWordB (copySwapV V) b) *
        bellProj (copySwapU U) (copySwapV V) y := by
    rw [reindex_mul, reindex_mul, reindex_mul, ← Matrix.conjTranspose_reindex,
        reindex_swapIdx_bellProj, reindex_swapIdx_bellProj, hevA, hevB]
  rw [← hbig, reindex_inner_eq]

private theorem reindex_pswapIdx_projP {dA dB : ℕ} (x : Fin 4) :
    Matrix.reindex (pswapIdx (dA := dA) (dB := dB)) pswapIdx (projP (chalOfFin (pswapFin4 x))) =
      projP (chalOfFin x) := by
  ext ⟨⟨r1, r2⟩, ⟨b1, b2, eB⟩, ⟨a1, a2, eA⟩⟩ ⟨⟨r1', r2'⟩, ⟨b1', b2', eB'⟩, ⟨a1', a2', eA'⟩⟩
  fin_cases x <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, pswapIdx, pswapFin4, chalOfFin,
      projP, Fin.prod_univ_two, refBit, playedBit, idleBit, challengeBit, aliceBit, bobBit,
      Fin.forall_fin_two, and_comm, and_left_comm]

private theorem reindex_pswapIdx_respOp {dA dB : ℕ}
    (M : Matrix (Reg dA) (Reg dA) ℂ) (N : Matrix (Reg dB) (Reg dB) ℂ) :
    Matrix.reindex pswapIdx pswapIdx (respOp M N) = respOp N M := by
  ext ⟨r, b, a⟩ ⟨r', b', a'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pswapIdx, Equiv.coe_fn_symm_mk,
    respOp]; ring

private theorem reindex_pswapIdx_refOp {dA dB : ℕ} (m : Fin 16) :
    Matrix.reindex (pswapIdx (dA := dA) (dB := dB)) pswapIdx (refOp m) = refOp m := by
  ext ⟨r, b, a⟩ ⟨r', b', a'⟩
  have hsw : ((a, b) = (a', b')) ↔ ((b, a) = (b', a')) := by simp [Prod.mk.injEq, and_comm]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pswapIdx, Equiv.coe_fn_symm_mk,
    refOp, hsw]

private theorem reindex_pswapIdx_bellProj {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) (x : Fin 4) :
    Matrix.reindex pswapIdx pswapIdx (bellProj U V (pswapFin4 x)) =
      bellProj (playerSwapU V) (playerSwapV U) x := by
  unfold bellProj playerSwapU playerSwapV
  rw [reindex_mul, reindex_mul, ← Matrix.conjTranspose_reindex,
      reindex_pswapIdx_projP, reindex_pswapIdx_respOp, ← pswap_chalOfFin]

private theorem reindex_pswapIdx_opB_eq_opA {dA dB : ℕ}
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) (x : Fin 4) (m : Fin 16) :
    Matrix.reindex (pswapIdx (dA := dA) (dB := dB)) pswapIdx (opB V (pswapFin4 x) m) =
      opA (playerSwapU V) x m := by
  unfold opB opA playerSwapU
  rw [reindex_mul, reindex_pswapIdx_refOp, reindex_pswapIdx_respOp, ← pswap_chalOfFin]

private theorem reindex_pswapIdx_opA_eq_opB {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ) (x : Fin 4) (m : Fin 16) :
    Matrix.reindex (pswapIdx (dA := dA) (dB := dB)) pswapIdx (opA U (pswapFin4 x) m) =
      opB (playerSwapV U) x m := by
  unfold opA opB playerSwapV
  rw [reindex_mul, reindex_pswapIdx_refOp, reindex_pswapIdx_respOp, ← pswap_chalOfFin]

theorem rawMom_playerSwap {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) :
    rawMom (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ) x y a b =
      (sign16 (chargeW a) (chargeW b) : ℝ) *
        rawMom U V ψ (pswapFin4 x) (pswapFin4 y) (playerSwapW b) (playerSwapW a) := by
  have hch_ps : ∀ w : List Nat, chargeW (playerSwapW w) = chargeW w := by
    intro w; induction w with
    | nil => rfl
    | cons l ls ih =>
      change xor16 (letterMask (playerSwapLetter l)) (chargeW (playerSwapW ls)) = xor16 (letterMask l) (chargeW ls)
      rw [ih]; congr 1; ext; simp only [letterMask, playerSwapLetter]; omega
  have hevA : ∀ w : List Nat,
      Matrix.reindex (pswapIdx (dA := dA) (dB := dB)) pswapIdx (evalWordB V (playerSwapW w)) =
        evalWordA (playerSwapU V) w := by
    intro w; induction w with
    | nil => ext i j; simp [playerSwapW, evalWordA, evalWordB, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    | cons l ls ih =>
      change Matrix.reindex (pswapIdx (dA := dA) (dB := dB)) pswapIdx
        (opB V (letterChal (playerSwapLetter l)) (letterMask (playerSwapLetter l)) * evalWordB V (playerSwapW ls)) =
        opA (playerSwapU V) (letterChal l) (letterMask l) * evalWordA (playerSwapU V) ls
      rw [reindex_mul, ih]
      have hc : letterChal (playerSwapLetter l) = pswapFin4 (letterChal l) :=
        Fin.ext (by simp only [playerSwapLetter, letterChal]; have := (pswapFin4 (letterChal l)).isLt; omega)
      have hm : letterMask (playerSwapLetter l) = letterMask l :=
        Fin.ext (by simp only [playerSwapLetter, letterMask]; omega)
      rw [hc, hm, reindex_pswapIdx_opB_eq_opA]
  have hevB : ∀ w : List Nat,
      Matrix.reindex (pswapIdx (dA := dA) (dB := dB)) pswapIdx (evalWordA U (playerSwapW w)) =
        evalWordB (playerSwapV U) w := by
    intro w; induction w with
    | nil => ext i j; simp [playerSwapW, evalWordA, evalWordB, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    | cons l ls ih =>
      change Matrix.reindex (pswapIdx (dA := dA) (dB := dB)) pswapIdx
        (opA U (letterChal (playerSwapLetter l)) (letterMask (playerSwapLetter l)) * evalWordA U (playerSwapW ls)) =
        opB (playerSwapV U) (letterChal l) (letterMask l) * evalWordB (playerSwapV U) ls
      rw [reindex_mul, ih]
      have hc : letterChal (playerSwapLetter l) = pswapFin4 (letterChal l) :=
        Fin.ext (by simp only [playerSwapLetter, letterChal]; have := (pswapFin4 (letterChal l)).isLt; omega)
      have hm : letterMask (playerSwapLetter l) = letterMask l :=
        Fin.ext (by simp only [playerSwapLetter, letterMask]; omega)
      rw [hc, hm, reindex_pswapIdx_opA_eq_opB]
  unfold rawMom gVec playerSwapPsi
  have hre : ∀ {d1 d2 : ℕ} (U' : Challenge → Matrix (Reg d1) (Reg d1) ℂ)
      (V' : Challenge → Matrix (Reg d2) (Reg d2) ℂ) (x' y' : Fin 4)
      (M : Matrix (Idx d1 d2) (Idx d1 d2) ℂ) (v : EuclideanSpace ℂ (Idx d1 d2)),
      ⟪(bellProj U' V' x').toEuclideanLin v,
        M.toEuclideanLin ((bellProj U' V' y').toEuclideanLin v)⟫_ℂ =
      ⟪v, ((bellProj U' V' x')ᴴ * M * bellProj U' V' y').toEuclideanLin v⟫_ℂ := by
    intro d1 d2 U' V' x' y' M v
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hre, hre]
  have hbig : Matrix.reindex pswapIdx pswapIdx
      ((sign16 (chargeW a) (chargeW b) : ℂ) •
        ((bellProj U V (pswapFin4 x))ᴴ * (evalWordA U (playerSwapW b) * evalWordB V (playerSwapW a)) *
          bellProj U V (pswapFin4 y))) =
      (bellProj (playerSwapU V) (playerSwapV U) x)ᴴ *
        (evalWordA (playerSwapU V) a * evalWordB (playerSwapV U) b) *
        bellProj (playerSwapU V) (playerSwapV U) y := by
    have hcomm : (sign16 (chargeW a) (chargeW b) : ℂ) •
        (evalWordA U (playerSwapW b) * evalWordB V (playerSwapW a)) =
        evalWordB V (playerSwapW a) * evalWordA U (playerSwapW b) := by
      rw [evalWordB_evalWordA_comm, hch_ps, hch_ps, sign16_symm]
    have hsmul : (sign16 (chargeW a) (chargeW b) : ℂ) •
        ((bellProj U V (pswapFin4 x))ᴴ * (evalWordA U (playerSwapW b) * evalWordB V (playerSwapW a)) *
          bellProj U V (pswapFin4 y)) =
        (bellProj U V (pswapFin4 x))ᴴ * (evalWordB V (playerSwapW a) * evalWordA U (playerSwapW b)) *
          bellProj U V (pswapFin4 y) := by
      rw [← hcomm, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsmul, reindex_mul, reindex_mul, reindex_mul, ← Matrix.conjTranspose_reindex,
        reindex_pswapIdx_bellProj, reindex_pswapIdx_bellProj, hevA, hevB]
  rw [← hbig, reindex_inner_eq, map_smul, LinearMap.smul_apply, inner_smul_right, Complex.mul_re]
  simp

/-! ### 5. Fully symmetrized moment `symMom` (averaged over `V₄ × S₃ × S₃`) -/

/-- `V₄`-averaged raw moment (over `id, copySwap, playerSwap, playerSwap ∘ copySwap`). -/
def v4Mom {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) : ℝ :=
  (1 / 4 : ℝ) *
    (rawMom U V ψ x y a b +
     rawMom (copySwapU U) (copySwapV V) (copySwapPsi ψ) x y a b +
     rawMom (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ) x y a b +
     rawMom (copySwapU (playerSwapU V)) (copySwapV (playerSwapV U))
       (copySwapPsi (playerSwapPsi ψ)) x y a b)

/-- Fully symmetrized real moment averaged over `V₄ × (S₃ × S₃)`. -/
def symMom {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) : ℝ :=
  (1 / 36 : ℝ) * ∑ p : Fin 6, ∑ q : Fin 6,
    v4Mom U V ψ x y (relabelW p q a) (relabelW p q b)

theorem symMom_relabel {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) (p₀ q₀ : Fin 6) :
    symMom U V ψ x y (relabelW p₀ q₀ a) (relabelW p₀ q₀ b) = symMom U V ψ x y a b := by
  unfold symMom
  apply congrArg ((1 / 36 : ℝ) * ·)
  simp_rw [← relabelW_mul6]
  refine (Equiv.sum_comp (mul6EquivRight p₀)
    (fun p => ∑ q : Fin 6, v4Mom U V ψ x y (relabelW p (mul6 q q₀) a) (relabelW p (mul6 q q₀) b))).trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  exact Equiv.sum_comp (mul6EquivRight q₀) (fun q => v4Mom U V ψ x y (relabelW p q a) (relabelW p q b))

theorem symMom_rev {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) :
    symMom U V ψ y x a.reverse b.reverse =
      (sign16 (chargeW a) (chargeW b) : ℝ) * symMom U V ψ x y a b := by
  unfold symMom v4Mom
  rw [mul_left_comm]
  apply congrArg ((1 / 36 : ℝ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [relabelW_reverse, rawMom_rev, chargeW_relabelW, sign16_relabelMask]
  ring

theorem symMom_copySwap {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) :
    symMom U V ψ (swapFin4 x) (swapFin4 y) (copySwapW a) (copySwapW b) =
      symMom U V ψ x y a b := by
  have hrel_cs : ∀ (p q : Fin 6) (w : List Nat),
      relabelW p q (copySwapW w) = copySwapW (relabelW q p w) := by
    intro p q w
    simp only [relabelW, copySwapW, List.map_map]
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply, relabelLetter, copySwapLetter]
    have h1 := (swapMask (letterMask l)).isLt
    have h2 := (relabelMask q p (letterMask l)).isLt
    have h3 := (swapFin4 (letterChal l)).isLt
    have hdiv1 : (16 * (swapFin4 (letterChal l)).val + (swapMask (letterMask l)).val) / 16 =
        (swapFin4 (letterChal l)).val := by omega
    have hchal2 : letterChal (16 * (l / 16) + (relabelMask q p (letterMask l)).val) = letterChal l :=
      Fin.ext (by simp only [letterChal]; omega)
    have hm1 : letterMask (16 * (swapFin4 (letterChal l)).val + (swapMask (letterMask l)).val) =
        swapMask (letterMask l) := Fin.ext (by simp only [letterMask]; omega)
    have hm2 : letterMask (16 * (l / 16) + (relabelMask q p (letterMask l)).val) =
        relabelMask q p (letterMask l) := Fin.ext (by simp only [letterMask]; omega)
    rw [hdiv1, hchal2, hm1, hm2]
    apply congrArg (16 * (swapFin4 (letterChal l)).val + ·)
    apply congrArg Fin.val
    ext
    have hs0 : ∀ m : Fin 16, slot0 (swapMask m) = slot1 m := fun m => by
      ext; simp only [slot0, swapMask]; have := (slot0 m).isLt; omega
    have hs1 : ∀ m : Fin 16, slot1 (swapMask m) = slot0 m := fun m => by
      ext; simp only [slot1, swapMask]; have := (slot0 m).isLt; omega
    change 4 * (perm3 p (slot0 (swapMask (letterMask l)))).val + (perm3 q (slot1 (swapMask (letterMask l)))).val =
      4 * (slot1 (relabelMask q p (letterMask l))).val + (slot0 (relabelMask q p (letterMask l))).val
    rw [hs0, hs1, slot0_relabelMask, slot1_relabelMask]
  unfold symMom
  apply congrArg ((1 / 36 : ℝ) * ·)
  simp_rw [hrel_cs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  unfold v4Mom
  apply congrArg ((1 / 4 : ℝ) * ·)
  have hcs2 : ∀ {d1 d2 : ℕ} (U' : Challenge → Matrix (Reg d1) (Reg d1) ℂ)
      (V' : Challenge → Matrix (Reg d2) (Reg d2) ℂ) (v : EuclideanSpace ℂ (Idx d1 d2))
      (a' b' : List Nat),
      rawMom (copySwapU U') (copySwapV V') (copySwapPsi v) (swapFin4 x) (swapFin4 y)
        (copySwapW a') (copySwapW b') = rawMom U' V' v x y a' b' := by
    intro d1 d2 U' V' v a' b'
    rw [rawMom_copySwap]
    have hx : swapFin4 (swapFin4 x) = x := by fin_cases x <;> rfl
    have hy : swapFin4 (swapFin4 y) = y := by fin_cases y <;> rfl
    have hswM : ∀ m : Fin 16, swapMask (swapMask m) = m := by intro m; fin_cases m <;> decide
    have hlc : ∀ l : Nat, letterChal (copySwapLetter (copySwapLetter l)) = letterChal l := by
      intro l
      have hlt := (swapMask (letterMask l)).isLt
      have hc1 : letterChal (copySwapLetter l) = swapFin4 (letterChal l) :=
        Fin.ext (by simp only [copySwapLetter, letterChal]; have := (swapFin4 (letterChal l)).isLt; omega)
      have hlt2 := (swapMask (letterMask (copySwapLetter l))).isLt
      have hc2 : letterChal (copySwapLetter (copySwapLetter l)) = swapFin4 (letterChal (copySwapLetter l)) :=
        Fin.ext (by simp only [copySwapLetter, letterChal]; have := (swapFin4 (letterChal (copySwapLetter l))).isLt; omega)
      rw [hc2, hc1]; exact swapFin4.left_inv _
    have hlm : ∀ l : Nat, letterMask (copySwapLetter (copySwapLetter l)) = letterMask l := by
      intro l
      have hlt := (swapMask (letterMask l)).isLt
      have hm1 : letterMask (copySwapLetter l) = swapMask (letterMask l) :=
        Fin.ext (by simp only [copySwapLetter, letterMask]; omega)
      have hlt2 := (swapMask (letterMask (copySwapLetter l))).isLt
      have hm2 : letterMask (copySwapLetter (copySwapLetter l)) = swapMask (letterMask (copySwapLetter l)) :=
        Fin.ext (by simp only [copySwapLetter, letterMask]; omega)
      rw [hm2, hm1, hswM]
    have hevA : ∀ w : List Nat,
        (evalWordA U' (copySwapW (copySwapW w)) : Matrix (Idx d1 d2) (Idx d1 d2) ℂ) = evalWordA U' w := by
      intro w; induction w with
      | nil => rfl
      | cons l ls ih =>
        change opA U' (letterChal (copySwapLetter (copySwapLetter l)))
            (letterMask (copySwapLetter (copySwapLetter l))) *
            evalWordA U' (copySwapW (copySwapW ls)) = opA U' (letterChal l) (letterMask l) * evalWordA U' ls
        rw [hlc, hlm, ih]
    have hevB : ∀ w : List Nat,
        (evalWordB V' (copySwapW (copySwapW w)) : Matrix (Idx d1 d2) (Idx d1 d2) ℂ) = evalWordB V' w := by
      intro w; induction w with
      | nil => rfl
      | cons l ls ih =>
        change opB V' (letterChal (copySwapLetter (copySwapLetter l)))
            (letterMask (copySwapLetter (copySwapLetter l))) *
            evalWordB V' (copySwapW (copySwapW ls)) = opB V' (letterChal l) (letterMask l) * evalWordB V' ls
        rw [hlc, hlm, ih]
    simp only [rawMom, hx, hy, hevA, hevB]
  rw [hcs2 U V ψ, hcs2 (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ),
      ← rawMom_copySwap U V ψ, ← rawMom_copySwap (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ)]
  ring

theorem symMom_playerSwap {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) :
    symMom U V ψ (pswapFin4 x) (pswapFin4 y) (playerSwapW b) (playerSwapW a) =
      (sign16 (chargeW a) (chargeW b) : ℝ) * symMom U V ψ x y a b := by
  have hrel_ps : ∀ (p q : Fin 6) (w : List Nat),
      relabelW p q (playerSwapW w) = playerSwapW (relabelW p q w) := by
    intro p q w
    simp only [relabelW, playerSwapW, List.map_map]
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply, relabelLetter, playerSwapLetter]
    have h1 := (relabelMask p q (letterMask l)).isLt
    have h2 := (pswapFin4 (letterChal l)).isLt
    have hd1 : (16 * (pswapFin4 (letterChal l)).val + l % 16) / 16 = (pswapFin4 (letterChal l)).val := by omega
    have hm1 : letterMask (16 * (pswapFin4 (letterChal l)).val + l % 16) = letterMask l :=
      Fin.ext (by simp only [letterMask]; omega)
    have hc2 : letterChal (16 * (l / 16) + (relabelMask p q (letterMask l)).val) = letterChal l :=
      Fin.ext (by simp only [letterChal]; omega)
    have hm2 : (16 * (l / 16) + (relabelMask p q (letterMask l)).val) % 16 =
        (relabelMask p q (letterMask l)).val := by omega
    rw [hd1, hm1, hc2, hm2]
  have hch_ps : ∀ w : List Nat, chargeW (playerSwapW w) = chargeW w := by
    intro w; induction w with
    | nil => rfl
    | cons l ls ih =>
      simp only [playerSwapW, List.map_cons, chargeW, ih]
      congr 1; ext; simp only [letterMask, playerSwapLetter]; omega
  have hps_invol : ∀ {d1 d2 : ℕ} (U' : Challenge → Matrix (Reg d1) (Reg d1) ℂ)
      (V' : Challenge → Matrix (Reg d2) (Reg d2) ℂ) (v : EuclideanSpace ℂ (Idx d1 d2))
      (x' y' : Fin 4) (a' b' : List Nat),
      rawMom (playerSwapU V') (playerSwapV U') (playerSwapPsi v)
        (pswapFin4 x') (pswapFin4 y') (playerSwapW b') (playerSwapW a') =
        (sign16 (chargeW a') (chargeW b') : ℝ) * rawMom U' V' v x' y' a' b' := by
    intro d1 d2 U' V' v x' y' a' b'
    rw [rawMom_playerSwap, hch_ps, hch_ps, sign16_symm]
    have hx : pswapFin4 (pswapFin4 x') = x' := by fin_cases x' <;> rfl
    have hy : pswapFin4 (pswapFin4 y') = y' := by fin_cases y' <;> rfl
    have hlc : ∀ l : Nat, letterChal (playerSwapLetter (playerSwapLetter l)) = letterChal l := by
      intro l
      have hc1 : letterChal (playerSwapLetter l) = pswapFin4 (letterChal l) :=
        Fin.ext (by simp only [playerSwapLetter, letterChal]; have := (pswapFin4 (letterChal l)).isLt; omega)
      have hc2 : letterChal (playerSwapLetter (playerSwapLetter l)) = pswapFin4 (letterChal (playerSwapLetter l)) :=
        Fin.ext (by simp only [playerSwapLetter, letterChal]; have := (pswapFin4 (letterChal (playerSwapLetter l))).isLt; omega)
      rw [hc2, hc1]; exact pswapFin4.left_inv _
    have hlm : ∀ l : Nat, letterMask (playerSwapLetter (playerSwapLetter l)) = letterMask l := by
      intro l; ext; simp only [playerSwapLetter, letterMask]; omega
    have hevA : ∀ w : List Nat,
        (evalWordA U' (playerSwapW (playerSwapW w)) : Matrix (Idx d1 d2) (Idx d1 d2) ℂ) = evalWordA U' w := by
      intro w; induction w with
      | nil => rfl
      | cons l ls ih =>
        change opA U' (letterChal (playerSwapLetter (playerSwapLetter l)))
            (letterMask (playerSwapLetter (playerSwapLetter l))) *
            evalWordA U' (playerSwapW (playerSwapW ls)) = opA U' (letterChal l) (letterMask l) * evalWordA U' ls
        rw [hlc, hlm, ih]
    have hevB : ∀ w : List Nat,
        (evalWordB V' (playerSwapW (playerSwapW w)) : Matrix (Idx d1 d2) (Idx d1 d2) ℂ) = evalWordB V' w := by
      intro w; induction w with
      | nil => rfl
      | cons l ls ih =>
        change opB V' (letterChal (playerSwapLetter (playerSwapLetter l)))
            (letterMask (playerSwapLetter (playerSwapLetter l))) *
            evalWordB V' (playerSwapW (playerSwapW ls)) = opB V' (letterChal l) (letterMask l) * evalWordB V' ls
        rw [hlc, hlm, ih]
    simp only [rawMom, hx, hy, hevA, hevB]
  have hcomm_cp : ∀ (x' y' : Fin 4) (a' b' : List Nat),
      rawMom (copySwapU (playerSwapU V)) (copySwapV (playerSwapV U))
        (copySwapPsi (playerSwapPsi ψ)) x' y' a' b' =
      rawMom (playerSwapU (copySwapV V)) (playerSwapV (copySwapU U))
        (playerSwapPsi (copySwapPsi ψ)) x' y' a' b' := by
    intro x' y' a' b'
    rw [rawMom_copySwap, rawMom_playerSwap, rawMom_playerSwap, rawMom_copySwap]
    have hcs_ps_ch : ∀ z : Fin 4, pswapFin4 (swapFin4 z) = swapFin4 (pswapFin4 z) := by
      intro z; fin_cases z <;> rfl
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
        have h0 : slot0 (swapMask (xor16 m₁ m₂)) = slot0 (xor16 (swapMask m₁) (swapMask m₂)) := by
          have : ∀ m : Fin 16, slot0 (swapMask m) = slot1 m := fun m => by
            ext; simp only [slot0, swapMask]; have := (slot0 m).isLt; omega
          rw [this, slot1_xor16, slot0_xor16, this, this]
        have h1 : slot1 (swapMask (xor16 m₁ m₂)) = slot1 (xor16 (swapMask m₁) (swapMask m₂)) := by
          have : ∀ m : Fin 16, slot1 (swapMask m) = slot0 m := fun m => by
            ext; simp only [slot1, swapMask]; have := (slot0 m).isLt; omega
          rw [this, slot0_xor16, slot1_xor16, this, this]
        have h0v := congrArg Fin.val h0; have h1v := congrArg Fin.val h1
        have hd1 := Nat.div_add_mod (swapMask (xor16 m₁ m₂)).val 4
        have hd2 := Nat.div_add_mod (xor16 (swapMask m₁) (swapMask m₂)).val 4
        simp only [slot0, slot1] at h0v h1v; omega
    have hsg_sw : ∀ m n : Fin 16, sign16 (swapMask m) (swapMask n) = sign16 m n := by
      intro m n
      have h0 : ∀ k : Fin 16, slot0 (swapMask k) = slot1 k := fun k => by
        ext; simp only [slot0, swapMask]; have := (slot0 k).isLt; omega
      have h1 : ∀ k : Fin 16, slot1 (swapMask k) = slot0 k := fun k => by
        ext; simp only [slot1, swapMask]; have := (slot0 k).isLt; omega
      simp only [sign16, h0, h1, mul_comm]
    have hcp_w : ∀ w : List Nat, playerSwapW (copySwapW w) = copySwapW (playerSwapW w) := by
      intro w; simp only [playerSwapW, copySwapW, List.map_map]
      refine List.map_congr_left fun l _ => ?_
      simp only [Function.comp_apply, playerSwapLetter, copySwapLetter, letterChal, letterMask]
      have hlt1 := (swapMask ⟨l % 16, Nat.mod_lt _ (by omega)⟩).isLt
      have hlt2 := (swapFin4 ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩).isLt
      have hlt3 := (pswapFin4 ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩).isLt
      have hd1 : (16 * (swapFin4 ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩).val +
          (swapMask ⟨l % 16, Nat.mod_lt _ (by omega)⟩).val) / 16 % 4 =
          (swapFin4 ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩).val := by omega
      have hm1 : (16 * (swapFin4 ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩).val +
          (swapMask ⟨l % 16, Nat.mod_lt _ (by omega)⟩).val) % 16 =
          (swapMask ⟨l % 16, Nat.mod_lt _ (by omega)⟩).val := by omega
      have hd2 : (16 * (pswapFin4 ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩).val + l % 16) / 16 % 4 =
          (pswapFin4 ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩).val := by omega
      have hm2 : (16 * (pswapFin4 ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩).val + l % 16) % 16 = l % 16 := by omega
      have hf1 : (⟨(16 * (swapFin4 ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩).val +
          (swapMask ⟨l % 16, Nat.mod_lt _ (by omega)⟩).val) / 16 % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
          swapFin4 ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩ := Fin.ext hd1
      have hf2 : (⟨(16 * (pswapFin4 ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩).val + l % 16) / 16 % 4,
          Nat.mod_lt _ (by omega)⟩ : Fin 4) = pswapFin4 ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩ := Fin.ext hd2
      have hf3 : (⟨(16 * (pswapFin4 ⟨(l / 16) % 4, Nat.mod_lt _ (by omega)⟩).val + l % 16) % 16,
          Nat.mod_lt _ (by omega)⟩ : Fin 16) = ⟨l % 16, Nat.mod_lt _ (by omega)⟩ := Fin.ext hm2
      rw [hf1, hf2, hf3, hm1, hcs_ps_ch]
    rw [hch_cs, hch_cs, hsg_sw, hcs_ps_ch, hcs_ps_ch, hcp_w, hcp_w]
  unfold symMom
  rw [mul_left_comm]
  apply congrArg ((1 / 36 : ℝ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [hrel_ps, v4Mom]
  have hsg_pq : sign16 (chargeW (relabelW p q a)) (chargeW (relabelW p q b)) = sign16 (chargeW a) (chargeW b) := by
    rw [chargeW_relabelW, chargeW_relabelW, sign16_relabelMask]
  rw [hcomm_cp (pswapFin4 x) (pswapFin4 y), hcomm_cp x y,
      hps_invol U V ψ x y (relabelW p q a) (relabelW p q b),
      hps_invol (copySwapU U) (copySwapV V) (copySwapPsi ψ) x y (relabelW p q a) (relabelW p q b),
      rawMom_playerSwap U V ψ x y (relabelW p q a) (relabelW p q b),
      rawMom_playerSwap (copySwapU U) (copySwapV V) (copySwapPsi ψ) x y (relabelW p q a) (relabelW p q b),
      hsg_pq]
  have hsq : (sign16 (chargeW a) (chargeW b) : ℝ) * (sign16 (chargeW a) (chargeW b) : ℝ) = 1 := by
    exact_mod_cast sign16_sq (chargeW a) (chargeW b)
  linear_combination
    (1 / 4 : ℝ) * (rawMom U V ψ (pswapFin4 x) (pswapFin4 y) (playerSwapW (relabelW p q b)) (playerSwapW (relabelW p q a)) +
      rawMom (copySwapU U) (copySwapV V) (copySwapPsi ψ) (pswapFin4 x) (pswapFin4 y)
        (playerSwapW (relabelW p q b)) (playerSwapW (relabelW p q a))) * (1 - hsq)

/-! ### 6. Boundary stripping, orthogonality, payoff identity, Cauchy-Schwarz, and `|symMom|` bound -/

private theorem validLetterA_relabel (p q : Fin 6) (l : Nat) (hl : validLetterA l = true) :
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
    have hrel0 : ∀ (r : Fin 6) (i : Fin 4), perm3 r i = 0 ↔ i = 0 := by
      intro r i; fin_cases r <;> fin_cases i <;> decide
    rcases hc with rfl | rfl | rfl | rfl
    · simp only [allowedANat]; generalize relabelMask p q (letterMask l) = z; fin_cases z <;> decide
    · simp only [allowedANat] at hallow ⊢
      have hs1 : slot1 (letterMask l) = 0 := by
        have hlm := (letterMask l).isLt
        have : (letterMask l).val &&& 12 = (letterMask l).val := hallow
        revert this; generalize letterMask l = z; fin_cases z <;> decide
      have hs1' : slot1 (relabelMask p q (letterMask l)) = 0 := by
        rw [slot1_relabelMask, hs1]; rfl
      revert hs1'; generalize relabelMask p q (letterMask l) = z; fin_cases z <;> decide
    · simp only [allowedANat] at hallow ⊢
      have hs0 : slot0 (letterMask l) = 0 := by
        have : (letterMask l).val &&& 3 = (letterMask l).val := hallow
        revert this; generalize letterMask l = z; fin_cases z <;> decide
      have hs0' : slot0 (relabelMask p q (letterMask l)) = 0 := by
        rw [slot0_relabelMask, hs0]; rfl
      revert hs0'; generalize relabelMask p q (letterMask l) = z; fin_cases z <;> decide
    · simp only [allowedANat, Nat.and_zero] at hallow; omega

private theorem validLetterB_relabel (p q : Fin 6) (l : Nat) (hl : validLetterB l = true) :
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
      have hs0' : slot0 (relabelMask p q (letterMask l)) = 0 := by
        rw [slot0_relabelMask, hs0]; rfl
      revert hs0'; generalize relabelMask p q (letterMask l) = z; fin_cases z <;> decide
    · simp only [allowedBNat] at hallow ⊢
      have hs1 : slot1 (letterMask l) = 0 := by
        have : (letterMask l).val &&& 12 = (letterMask l).val := hallow
        revert this; generalize letterMask l = z; fin_cases z <;> decide
      have hs1' : slot1 (relabelMask p q (letterMask l)) = 0 := by
        rw [slot1_relabelMask, hs1]; rfl
      revert hs1'; generalize relabelMask p q (letterMask l) = z; fin_cases z <;> decide
    · simp only [allowedBNat]; generalize relabelMask p q (letterMask l) = z; fin_cases z <;> decide

theorem symMom_strip_headA {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (l : Nat) (a b : List Nat)
    (hl : validLetterA l = true) (hch : l / 16 = x.val) :
    symMom U V ψ x y (l :: a) b = symMom U V ψ x y a b := by
  unfold symMom v4Mom
  apply congrArg ((1 / 36 : ℝ) * ·)
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hl' := validLetterA_relabel p q l hl
  have hch' : relabelLetter p q l / 16 = x.val := by
    simp only [relabelLetter]; have := (relabelMask p q (letterMask l)).isLt; omega
  simp only [relabelW, List.map_cons]
  rw [rawMom_strip_headA hU hV _ _ _ _ _ _ hl' hch',
      rawMom_strip_headA (copySwapU_unitary hU) (copySwapV_unitary hV) _ _ _ _ _ _ hl' hch',
      rawMom_strip_headA (playerSwapU_unitary hV) (playerSwapV_unitary hU) _ _ _ _ _ _ hl' hch',
      rawMom_strip_headA (copySwapU_unitary (playerSwapU_unitary hV))
        (copySwapV_unitary (playerSwapV_unitary hU)) _ _ _ _ _ _ hl' hch']

theorem symMom_strip_lastB {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) (l : Nat)
    (hl : validLetterB l = true) (hch : l / 16 = y.val) :
    symMom U V ψ x y a (b ++ [l]) = symMom U V ψ x y a b := by
  unfold symMom v4Mom
  apply congrArg ((1 / 36 : ℝ) * ·)
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hl' := validLetterB_relabel p q l hl
  have hch' : relabelLetter p q l / 16 = y.val := by
    simp only [relabelLetter]; have := (relabelMask p q (letterMask l)).isLt; omega
  simp only [relabelW, List.map_append, List.map_cons, List.map_nil]
  rw [rawMom_strip_lastB hU hV _ _ _ _ _ _ hl' hch',
      rawMom_strip_lastB (copySwapU_unitary hU) (copySwapV_unitary hV) _ _ _ _ _ _ hl' hch',
      rawMom_strip_lastB (playerSwapU_unitary hV) (playerSwapV_unitary hU) _ _ _ _ _ _ hl' hch',
      rawMom_strip_lastB (copySwapU_unitary (playerSwapU_unitary hV))
        (copySwapV_unitary (playerSwapV_unitary hU)) _ _ _ _ _ _ hl' hch']

theorem symMom_strip_lastA {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) (l : Nat)
    (hl : validLetterA l = true) (hch : l / 16 = y.val) :
    symMom U V ψ x y (a ++ [l]) b =
      (sign16 (letterMask l) (chargeW b) : ℝ) * symMom U V ψ x y a b := by
  unfold symMom v4Mom
  rw [mul_left_comm]
  apply congrArg ((1 / 36 : ℝ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
  have hl' := validLetterA_relabel p q l hl
  have hch' : relabelLetter p q l / 16 = y.val := by
    simp only [relabelLetter]; have := (relabelMask p q (letterMask l)).isLt; omega
  have hlm' : letterMask (relabelLetter p q l) = relabelMask p q (letterMask l) := by
    ext; simp only [relabelLetter, letterMask]; have := (relabelMask p q (letterMask l)).isLt; omega
  have hsg : sign16 (letterMask (relabelLetter p q l)) (chargeW (relabelW p q b)) =
      sign16 (letterMask l) (chargeW b) := by
    rw [hlm', chargeW_relabelW, sign16_relabelMask]
  simp only [relabelW, List.map_append, List.map_cons, List.map_nil]
  rw [rawMom_strip_lastA hU hV _ _ _ _ _ _ hl' hch',
      rawMom_strip_lastA (copySwapU_unitary hU) (copySwapV_unitary hV) _ _ _ _ _ _ hl' hch',
      rawMom_strip_lastA (playerSwapU_unitary hV) (playerSwapV_unitary hU) _ _ _ _ _ _ hl' hch',
      rawMom_strip_lastA (copySwapU_unitary (playerSwapU_unitary hV))
        (copySwapV_unitary (playerSwapV_unitary hU)) _ _ _ _ _ _ hl' hch']
  change (1 / 4 : ℝ) * (_ * _ + _ * _ + _ * _ + _ * _) = _
  simp only [show ∀ w : List Nat, List.map (relabelLetter p q) w = relabelW p q w from fun _ => rfl, hsg]
  ring

theorem symMom_strip_headB {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (l : Nat) (a b : List Nat)
    (hl : validLetterB l = true) (hch : l / 16 = x.val) :
    symMom U V ψ x y a (l :: b) =
      (sign16 (chargeW a) (letterMask l) : ℝ) * symMom U V ψ x y a b := by
  unfold symMom v4Mom
  rw [mul_left_comm]
  apply congrArg ((1 / 36 : ℝ) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
  have hl' := validLetterB_relabel p q l hl
  have hch' : relabelLetter p q l / 16 = x.val := by
    simp only [relabelLetter]; have := (relabelMask p q (letterMask l)).isLt; omega
  have hlm' : letterMask (relabelLetter p q l) = relabelMask p q (letterMask l) := by
    ext; simp only [relabelLetter, letterMask]; have := (relabelMask p q (letterMask l)).isLt; omega
  have hsg : sign16 (chargeW (relabelW p q a)) (letterMask (relabelLetter p q l)) =
      sign16 (chargeW a) (letterMask l) := by
    rw [hlm', chargeW_relabelW, sign16_relabelMask]
  simp only [relabelW, List.map_cons]
  rw [rawMom_strip_headB hU hV _ _ _ _ _ _ hl' hch',
      rawMom_strip_headB (copySwapU_unitary hU) (copySwapV_unitary hV) _ _ _ _ _ _ hl' hch',
      rawMom_strip_headB (playerSwapU_unitary hV) (playerSwapV_unitary hU) _ _ _ _ _ _ hl' hch',
      rawMom_strip_headB (copySwapU_unitary (playerSwapU_unitary hV))
        (copySwapV_unitary (playerSwapV_unitary hU)) _ _ _ _ _ _ hl' hch']
  change (1 / 4 : ℝ) * (_ * _ + _ * _ + _ * _ + _ * _) = _
  simp only [show ∀ w : List Nat, List.map (relabelLetter p q) w = relabelW p q w from fun _ => rfl, hsg]
  ring

theorem symMom_zero_of_antiA {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x : Fin 4) (b : List Nat)
    (hanti : (chargeW b).val &&& allowedA x ≠ 0) :
    symMom U V ψ x x [] b = 0 := by
  unfold symMom v4Mom
  have hzero : ∀ p q : Fin 6, (chargeW (relabelW p q b)).val &&& allowedA x ≠ 0 := by
    intro p q; rw [chargeW_relabelW]
    have h0 : ∀ (r : Fin 6) (i : Fin 4), perm3 r i = 0 ↔ i = 0 := by
      intro r i; fin_cases r <;> fin_cases i <;> decide
    revert hanti; generalize chargeW b = c; intro hanti
    fin_cases x
    · simp only [allowedA] at hanti ⊢
      intro hz; apply hanti
      have hc0 : relabelMask p q c = 0 := by
        revert hz; generalize relabelMask p q c = z; fin_cases z <;> decide
      have hinv := congrArg (relabelMask (inv6 p) (inv6 q)) hc0
      rw [← relabelMask_mul6, mul6_inv6_left, mul6_inv6_left, relabelMask_zero] at hinv
      have hz0 : relabelMask (inv6 p) (inv6 q) 0 = 0 := by ext; simp [relabelMask, slot0, slot1, perm3]
      have : c = 0 := hinv.trans hz0
      rw [this]; decide
    · simp only [allowedA] at hanti ⊢
      intro hz; apply hanti
      have hs0' : slot0 (relabelMask p q c) = 0 := by
        revert hz; generalize relabelMask p q c = z; fin_cases z <;> decide
      rw [slot0_relabelMask, h0] at hs0'
      revert hs0'; fin_cases c <;> decide
    · simp only [allowedA] at hanti ⊢
      intro hz; apply hanti
      have hs1' : slot1 (relabelMask p q c) = 0 := by
        revert hz; generalize relabelMask p q c = z; fin_cases z <;> decide
      rw [slot1_relabelMask, h0] at hs1'
      revert hs1'; fin_cases c <;> decide
    · simp [allowedA] at hanti
  have hsum : ∀ p q : Fin 6,
      rawMom U V ψ x x (relabelW p q []) (relabelW p q b) +
      rawMom (copySwapU U) (copySwapV V) (copySwapPsi ψ) x x (relabelW p q []) (relabelW p q b) +
      rawMom (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ) x x (relabelW p q []) (relabelW p q b) +
      rawMom (copySwapU (playerSwapU V)) (copySwapV (playerSwapV U))
        (copySwapPsi (playerSwapPsi ψ)) x x (relabelW p q []) (relabelW p q b) = 0 := by
    intro p q
    have hnil : relabelW p q [] = [] := rfl
    rw [hnil,
        rawMom_zero_of_antiA hU hV _ _ _ (hzero p q),
        rawMom_zero_of_antiA (copySwapU_unitary hU) (copySwapV_unitary hV) _ _ _ (hzero p q),
        rawMom_zero_of_antiA (playerSwapU_unitary hV) (playerSwapV_unitary hU) _ _ _ (hzero p q),
        rawMom_zero_of_antiA (copySwapU_unitary (playerSwapU_unitary hV))
          (copySwapV_unitary (playerSwapV_unitary hU)) _ _ _ (hzero p q)]
    ring
  simp [hsum]

theorem symMom_zero_of_antiB {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x : Fin 4) (a : List Nat)
    (hanti : (chargeW a).val &&& allowedB x ≠ 0) :
    symMom U V ψ x x a [] = 0 := by
  have hps := symMom_playerSwap U V ψ x x a []
  have hch : chargeW [] = 0 := rfl
  have hnil : playerSwapW [] = [] := rfl
  rw [hch, sign16_zero_right, hnil, Int.cast_one, one_mul] at hps
  have hch_ps : ∀ w : List Nat, chargeW (playerSwapW w) = chargeW w := by
    intro w; induction w with
    | nil => rfl
    | cons l ls ih =>
      simp only [playerSwapW, List.map_cons, chargeW, ih]
      congr 1; ext; simp only [letterMask, playerSwapLetter]; omega
  have hanti' : (chargeW (playerSwapW a)).val &&& allowedA (pswapFin4 x) ≠ 0 := by
    rw [hch_ps]
    have ha : allowedA (pswapFin4 x) = allowedB x := by fin_cases x <;> rfl
    rwa [ha]
  have hz := symMom_zero_of_antiA hU hV ψ (pswapFin4 x) (playerSwapW a) hanti'
  linarith

theorem payoff_eq_sum_norm_sq {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) :
    (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re =
      (1 / 4 : ℝ) * ∑ x : Fin 4, ‖gVec U V ψ x‖ ^ 2 := by
  have hsum : (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re =
      (1 / 4 : ℝ) * ∑ c : Challenge,
        (⟪ψ, ((respOp (U c) (V c))ᴴ * projP c * respOp (U c) (V c)).toEuclideanLin ψ⟫_ℂ).re := by
    unfold payoffOp
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      inner_smul_right, inner_sum, Complex.mul_re, Complex.re_sum]
    norm_num
  rw [hsum]
  congr 1
  refine (Equiv.sum_comp chalOfFin _).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  change (⟪ψ, (bellProj U V x).toEuclideanLin ψ⟫_ℂ).re = ‖gVec U V ψ x‖ ^ 2
  rw [← re_inner_self_eq_norm_sq]
  unfold gVec
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      bellProj_herm, ← toEuclideanLin_mul_apply, bellProj_mul_self hU hV]

private theorem symMom_nil_eq_v4 {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) :
    symMom U V ψ x y [] [] = v4Mom U V ψ x y [] [] := by
  unfold symMom
  simp only [relabelW, List.map_nil, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem norm_sq_copySwap {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x : Fin 4) :
    ‖gVec (copySwapU U) (copySwapV V) (copySwapPsi ψ) x‖ ^ 2 = ‖gVec U V ψ (swapFin4 x)‖ ^ 2 := by
  rw [← rawMom_diag_eq_norm_sq, ← rawMom_diag_eq_norm_sq, rawMom_copySwap]; rfl

private theorem norm_sq_playerSwap {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x : Fin 4) :
    ‖gVec (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ) x‖ ^ 2 = ‖gVec U V ψ (pswapFin4 x)‖ ^ 2 := by
  rw [← rawMom_diag_eq_norm_sq, ← rawMom_diag_eq_norm_sq, rawMom_playerSwap]
  simp [chargeW, sign16_zero_left, playerSwapW]

theorem symMom_00_eq {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) :
    symMom U V ψ 0 0 [] [] = (‖gVec U V ψ 0‖ ^ 2 + ‖gVec U V ψ 3‖ ^ 2) / 2 := by
  rw [symMom_nil_eq_v4]
  unfold v4Mom
  simp only [rawMom_diag_eq_norm_sq, norm_sq_copySwap, norm_sq_playerSwap]
  change (1 / 4 : ℝ) * (‖gVec U V ψ 0‖ ^ 2 + ‖gVec U V ψ 0‖ ^ 2 +
    ‖gVec U V ψ 3‖ ^ 2 + ‖gVec U V ψ 3‖ ^ 2) = _
  ring

theorem symMom_11_eq {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) :
    symMom U V ψ 1 1 [] [] = (‖gVec U V ψ 1‖ ^ 2 + ‖gVec U V ψ 2‖ ^ 2) / 2 := by
  rw [symMom_nil_eq_v4]
  unfold v4Mom
  simp only [rawMom_diag_eq_norm_sq, norm_sq_copySwap, norm_sq_playerSwap]
  change (1 / 4 : ℝ) * (‖gVec U V ψ 1‖ ^ 2 + ‖gVec U V ψ 2‖ ^ 2 +
    ‖gVec U V ψ 2‖ ^ 2 + ‖gVec U V ψ 1‖ ^ 2) = _
  ring

theorem symMom_00_nonneg {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) :
    0 ≤ symMom U V ψ 0 0 [] [] := by
  rw [symMom_00_eq]; positivity

theorem symMom_11_nonneg {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) :
    0 ≤ symMom U V ψ 1 1 [] [] := by
  rw [symMom_11_eq]; positivity

theorem symMom_00_add_11 {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) :
    symMom U V ψ 0 0 [] [] + symMom U V ψ 1 1 [] [] =
      2 * (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re := by
  rw [symMom_00_eq, symMom_11_eq, payoff_eq_sum_norm_sq hU hV, Fin.sum_univ_four]
  ring

theorem symMom_abs_le {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (x y : Fin 4) (a b : List Nat) :
    |symMom U V ψ x y a b| ≤ symMom U V ψ 0 0 [] [] + symMom U V ψ 1 1 [] [] := by
  have hv4 : ∀ a' b' : List Nat,
      |v4Mom U V ψ x y a' b'| ≤ symMom U V ψ 0 0 [] [] + symMom U V ψ 1 1 [] [] := by
    intro a' b'
    have h1 := rawMom_abs_le hU hV ψ x y a' b'
    have h2 := rawMom_abs_le (copySwapU_unitary hU) (copySwapV_unitary hV) (copySwapPsi ψ) x y a' b'
    have h3 := rawMom_abs_le (playerSwapU_unitary hV) (playerSwapV_unitary hU) (playerSwapPsi ψ) x y a' b'
    have h4 := rawMom_abs_le (copySwapU_unitary (playerSwapU_unitary hV))
      (copySwapV_unitary (playerSwapV_unitary hU)) (copySwapPsi (playerSwapPsi ψ)) x y a' b'
    simp only [norm_sq_copySwap, norm_sq_playerSwap] at h2 h3 h4
    have hbound : (1 / 4 : ℝ) *
        ((‖gVec U V ψ x‖ ^ 2 + ‖gVec U V ψ y‖ ^ 2) / 2 +
         (‖gVec U V ψ (swapFin4 x)‖ ^ 2 + ‖gVec U V ψ (swapFin4 y)‖ ^ 2) / 2 +
         (‖gVec U V ψ (pswapFin4 x)‖ ^ 2 + ‖gVec U V ψ (pswapFin4 y)‖ ^ 2) / 2 +
         (‖gVec U V ψ (pswapFin4 (swapFin4 x))‖ ^ 2 + ‖gVec U V ψ (pswapFin4 (swapFin4 y))‖ ^ 2) / 2) ≤
        symMom U V ψ 0 0 [] [] + symMom U V ψ 1 1 [] [] := by
      have havg : ∀ z : Fin 4,
          (‖gVec U V ψ z‖ ^ 2 + ‖gVec U V ψ (swapFin4 z)‖ ^ 2 +
           ‖gVec U V ψ (pswapFin4 z)‖ ^ 2 + ‖gVec U V ψ (pswapFin4 (swapFin4 z))‖ ^ 2) / 4 ≤
          symMom U V ψ 0 0 [] [] + symMom U V ψ 1 1 [] [] := by
        intro z
        rw [symMom_00_eq, symMom_11_eq]
        fin_cases z <;> dsimp [swapFin4, pswapFin4] <;>
          linarith [sq_nonneg ‖gVec U V ψ 0‖, sq_nonneg ‖gVec U V ψ 1‖,
            sq_nonneg ‖gVec U V ψ 2‖, sq_nonneg ‖gVec U V ψ 3‖]
      linarith [havg x, havg y]
    unfold v4Mom
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have htri : |rawMom U V ψ x y a' b' +
        rawMom (copySwapU U) (copySwapV V) (copySwapPsi ψ) x y a' b' +
        rawMom (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ) x y a' b' +
        rawMom (copySwapU (playerSwapU V)) (copySwapV (playerSwapV U))
          (copySwapPsi (playerSwapPsi ψ)) x y a' b'| ≤
        |rawMom U V ψ x y a' b'| +
        |rawMom (copySwapU U) (copySwapV V) (copySwapPsi ψ) x y a' b'| +
        |rawMom (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ) x y a' b'| +
        |rawMom (copySwapU (playerSwapU V)) (copySwapV (playerSwapV U))
          (copySwapPsi (playerSwapPsi ψ)) x y a' b'| := by
      linarith [abs_add_le (rawMom U V ψ x y a' b' +
          rawMom (copySwapU U) (copySwapV V) (copySwapPsi ψ) x y a' b' +
          rawMom (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ) x y a' b')
          (rawMom (copySwapU (playerSwapU V)) (copySwapV (playerSwapV U))
            (copySwapPsi (playerSwapPsi ψ)) x y a' b'),
        abs_add_le (rawMom U V ψ x y a' b' +
          rawMom (copySwapU U) (copySwapV V) (copySwapPsi ψ) x y a' b')
          (rawMom (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ) x y a' b'),
        abs_add_le (rawMom U V ψ x y a' b')
          (rawMom (copySwapU U) (copySwapV V) (copySwapPsi ψ) x y a' b')]
    linarith
  conv_lhs => unfold symMom
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 36)]
  have hs : |∑ p : Fin 6, ∑ q : Fin 6, v4Mom U V ψ x y (relabelW p q a) (relabelW p q b)| ≤
      ∑ p : Fin 6, ∑ q : Fin 6, (symMom U V ψ 0 0 [] [] + symMom U V ψ 1 1 [] []) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun q _ => hv4 _ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num at hs
  linarith

private theorem rawMom_cauchy_schwarz {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (hψ : ‖ψ‖ = 1) :
    (∑ x : Fin 4, ‖gVec U V ψ x‖ ^ 2) ^ 2 ≤
      ∑ x : Fin 4, ∑ y : Fin 4, rawMom U V ψ x y [] [] := by
  let S : EuclideanSpace ℂ (Idx dA dB) := ∑ x : Fin 4, gVec U V ψ x
  have hS_norm : ‖S‖ ^ 2 = ∑ x : Fin 4, ∑ y : Fin 4, rawMom U V ψ x y [] [] := by
    rw [← re_inner_self_eq_norm_sq]
    simp only [S, inner_sum, sum_inner, Complex.re_sum, rawMom, evalWordA, evalWordB,
      Matrix.mul_one, Matrix.toLpLin_one, LinearMap.id_apply]
    exact Finset.sum_comm
  have hinner : (⟪ψ, S⟫_ℂ).re = ∑ x : Fin 4, ‖gVec U V ψ x‖ ^ 2 := by
    simp only [S, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← re_inner_self_eq_norm_sq]
    unfold gVec
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        bellProj_herm, ← toEuclideanLin_mul_apply, bellProj_mul_self hU hV]
  have hcs : |(⟪ψ, S⟫_ℂ).re| ≤ ‖ψ‖ * ‖S‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm ψ S)
  rw [hinner, hψ, one_mul] at hcs
  have hnn : 0 ≤ ∑ x : Fin 4, ‖gVec U V ψ x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg hnn] at hcs
  rw [← hS_norm]
  nlinarith [norm_nonneg S]

theorem symMom_cauchy_schwarz {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (hψ : ‖ψ‖ = 1) :
    16 * ((⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re) ^ 2 ≤
      ∑ x : Fin 4, ∑ y : Fin 4, symMom U V ψ x y [] [] := by
  have hnorm_cs : ∀ {K L : Type} [Fintype K] [Fintype L] (e : K ≃ L) (v : EuclideanSpace ℂ K),
      ‖WithLp.toLp 2 (fun l => v (e.symm l))‖ = ‖v‖ := by
    intro K L _ _ e v
    have hsq : ‖WithLp.toLp 2 (fun l => v (e.symm l))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← re_inner_self_eq_norm_sq, ← re_inner_self_eq_norm_sq]
      apply congrArg Complex.re
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
      exact Equiv.sum_comp e.symm (fun k => v k * star (v k))
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun l => v (e.symm l))), norm_nonneg v]
  have hp_eq : 4 * (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re = ∑ x : Fin 4, ‖gVec U V ψ x‖ ^ 2 := by
    rw [payoff_eq_sum_norm_sq hU hV]; ring
  have hsum_cs : ∑ x : Fin 4, ‖gVec (copySwapU U) (copySwapV V) (copySwapPsi ψ) x‖ ^ 2 =
      ∑ x : Fin 4, ‖gVec U V ψ x‖ ^ 2 := by
    simp_rw [norm_sq_copySwap]
    exact Equiv.sum_comp swapFin4 (fun z => ‖gVec U V ψ z‖ ^ 2)
  have hsum_ps : ∑ x : Fin 4, ‖gVec (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ) x‖ ^ 2 =
      ∑ x : Fin 4, ‖gVec U V ψ x‖ ^ 2 := by
    simp_rw [norm_sq_playerSwap]
    exact Equiv.sum_comp pswapFin4 (fun z => ‖gVec U V ψ z‖ ^ 2)
  have hsum_cp : ∑ x : Fin 4, ‖gVec (copySwapU (playerSwapU V)) (copySwapV (playerSwapV U))
      (copySwapPsi (playerSwapPsi ψ)) x‖ ^ 2 = ∑ x : Fin 4, ‖gVec U V ψ x‖ ^ 2 := by
    simp_rw [norm_sq_copySwap]
    rw [Equiv.sum_comp swapFin4 (fun z => ‖gVec (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ) z‖ ^ 2)]
    exact hsum_ps
  have h1 := rawMom_cauchy_schwarz hU hV ψ hψ
  have h2_n : ‖copySwapPsi ψ‖ = 1 := (hnorm_cs swapIdx ψ).trans hψ
  have h3_n : ‖playerSwapPsi ψ‖ = 1 := (hnorm_cs pswapIdx ψ).trans hψ
  have h4_n : ‖copySwapPsi (playerSwapPsi ψ)‖ = 1 := (hnorm_cs swapIdx (playerSwapPsi ψ)).trans h3_n
  have h2 := rawMom_cauchy_schwarz (copySwapU_unitary hU) (copySwapV_unitary hV) (copySwapPsi ψ) h2_n
  have h3 := rawMom_cauchy_schwarz (playerSwapU_unitary hV) (playerSwapV_unitary hU) (playerSwapPsi ψ) h3_n
  have h4 := rawMom_cauchy_schwarz (copySwapU_unitary (playerSwapU_unitary hV))
    (copySwapV_unitary (playerSwapV_unitary hU)) (copySwapPsi (playerSwapPsi ψ)) h4_n
  rw [hsum_cs] at h2; rw [hsum_ps] at h3; rw [hsum_cp] at h4
  have hsym : ∑ x : Fin 4, ∑ y : Fin 4, symMom U V ψ x y [] [] =
      (1 / 4 : ℝ) *
        ((∑ x : Fin 4, ∑ y : Fin 4, rawMom U V ψ x y [] []) +
         (∑ x : Fin 4, ∑ y : Fin 4, rawMom (copySwapU U) (copySwapV V) (copySwapPsi ψ) x y [] []) +
         (∑ x : Fin 4, ∑ y : Fin 4, rawMom (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ) x y [] []) +
         (∑ x : Fin 4, ∑ y : Fin 4, rawMom (copySwapU (playerSwapU V)) (copySwapV (playerSwapV U))
           (copySwapPsi (playerSwapPsi ψ)) x y [] [])) := by
    simp_rw [symMom_nil_eq_v4, v4Mom, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsym]
  have hsq : 16 * ((⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re) ^ 2 =
      (∑ x : Fin 4, ‖gVec U V ψ x‖ ^ 2) ^ 2 := by rw [← hp_eq]; ring
  linarith

/-! ### 7. Exact `verify.py` `S₃ × S₃` irrep weights, correlation, and SOS positivity -/

/-- Exact `verify.py` irrep weight function on `Fin 6` (matching `AXES` order!). -/
def weightC : Fin 4 → Fin 6 → ℤ
  | 0, _ => 1
  | 1, p => 3 * (if perm3 p 1 = 1 then 1 else 0) - 1
  | 2, p => (if perm3 p 2 = 1 then 1 else 0) - (if perm3 p 3 = 1 then 1 else 0)
  | 3, p =>
    match p with
    | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1 | 4 => 1 | 5 => -1

/-- Exact `verify.py` `correl(f, h)[p] = ∑_q weight(f, q) * weight(h, q ∘ p)`. -/
def correlC (f h : Fin 4) (p : Fin 6) : ℤ :=
  ∑ q : Fin 6, weightC f q * weightC h (mul6 q p)

/-- Symmetrized Gram matrix entry matching `verify.py`'s `entry(left, right)`. -/
def symEntry {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB))
    (u v : Fin 4 × List Nat × List Nat) : ℝ :=
  (sign16 (chargeW u.2.2) (chargeW (joinW u.2.1.reverse v.2.1)) : ℝ) *
    symMom U V ψ u.1 v.1 (joinW u.2.1.reverse v.2.1) (joinW u.2.2.reverse v.2.2)

/-- Positivity of one rank-1 column of an `S₃ × S₃`-symmetrized SOS block:
    directly equals `(1 / 144) * ∑_{twins, a, b} ‖v_{a,b}‖² ≥ 0`. -/
theorem symMom_sos_col_nonneg {dA dB : ℕ} {ι : Type*} [Fintype ι]
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB))
    (row : ι → Fin 4 × List Nat × List Nat)
    (f g : ι → Fin 4) (c : ι → ℤ) :
    0 ≤ ∑ i : ι, ∑ j : ι, ((c i * c j : ℤ) : ℝ) *
      ∑ p : Fin 6, ∑ q : Fin 6,
        ((correlC (f i) (f j) p * correlC (g i) (g j) q : ℤ) : ℝ) *
          symEntry U V ψ (row i)
            ((row j).1, relabelW p q (row j).2.1, relabelW p q (row j).2.2) := by
  -- Helper: single fixed strategy `(U', V', ψ')` averaged over `(a, b) ∈ Fin 6 × Fin 6` is ≥ 0!
  have hsingle : ∀ {d1 d2 : ℕ}
      (U' : Challenge → Matrix (Reg d1) (Reg d1) ℂ)
      (V' : Challenge → Matrix (Reg d2) (Reg d2) ℂ)
      (_ : ∀ x, U' x ∈ Matrix.unitaryGroup (Reg d1) ℂ)
      (_ : ∀ x, V' x ∈ Matrix.unitaryGroup (Reg d2) ℂ)
      (φ : EuclideanSpace ℂ (Idx d1 d2)),
      0 ≤ ∑ i : ι, ∑ j : ι, ((c i * c j : ℤ) : ℝ) *
        ∑ p : Fin 6, ∑ q : Fin 6,
          ((correlC (f i) (f j) p * correlC (g i) (g j) q : ℤ) : ℝ) *
            ((sign16 (chargeW (row i).2.2) (chargeW (joinW (row i).2.1.reverse (relabelW p q (row j).2.1))) : ℝ) *
              ∑ a : Fin 6, ∑ b : Fin 6,
                rawMom U' V' φ (row i).1 (row j).1
                  (relabelW a b (joinW (row i).2.1.reverse (relabelW p q (row j).2.1)))
                  (relabelW a b (joinW (row i).2.2.reverse (relabelW p q (row j).2.2)))) := by
    intro d1 d2 U' V' hU' hV' φ
    let vec : Fin 6 → Fin 6 → EuclideanSpace ℂ (Idx d1 d2) := fun a b =>
      ∑ i : ι, (c i : ℂ) • ∑ r1 : Fin 6, ∑ r2 : Fin 6,
        ((weightC (f i) r1 * weightC (g i) r2 : ℤ) : ℂ) •
          (evalWordA U' (relabelW (mul6 a r1) (mul6 b r2) (row i).2.1) *
           evalWordB V' (relabelW (mul6 a r1) (mul6 b r2) (row i).2.2)).toEuclideanLin
            (gVec U' V' φ (row i).1)
    have hnn : 0 ≤ ∑ a : Fin 6, ∑ b : Fin 6, ‖vec a b‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ a : Fin 6, ∑ b : Fin 6, ‖vec a b‖ ^ 2) =
        ∑ i : ι, ∑ j : ι, ((c i * c j : ℤ) : ℝ) *
          ∑ p : Fin 6, ∑ q : Fin 6,
            ((correlC (f i) (f j) p * correlC (g i) (g j) q : ℤ) : ℝ) *
              ((sign16 (chargeW (row i).2.2)
                  (chargeW (joinW (row i).2.1.reverse (relabelW p q (row j).2.1))) : ℝ) *
                ∑ a : Fin 6, ∑ b : Fin 6,
                  rawMom U' V' φ (row i).1 (row j).1
                    (relabelW a b (joinW (row i).2.1.reverse (relabelW p q (row j).2.1)))
                    (relabelW a b (joinW (row i).2.2.reverse (relabelW p q (row j).2.2)))) := by
      -- Expand `‖vec a b‖² = Re ⟪vec a b, vec a b⟫`
      have hterm : ∀ a b : Fin 6, ‖vec a b‖ ^ 2 =
          ∑ i : ι, ∑ j : ι, ((c i * c j : ℤ) : ℝ) *
            ∑ r1 : Fin 6, ∑ r2 : Fin 6, ∑ s1 : Fin 6, ∑ s2 : Fin 6,
              ((weightC (f i) r1 * weightC (g i) r2 * (weightC (f j) s1 * weightC (g j) s2) : ℤ) : ℝ) *
                ((sign16 (chargeW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.2))
                    (chargeW (joinW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.1).reverse
                      (relabelW (mul6 a s1) (mul6 b s2) (row j).2.1))) : ℝ) *
                  rawMom U' V' φ (row i).1 (row j).1
                    (joinW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.1).reverse
                      (relabelW (mul6 a s1) (mul6 b s2) (row j).2.1))
                    (joinW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.2).reverse
                      (relabelW (mul6 a s1) (mul6 b s2) (row j).2.2))) := by
        intro a b
        rw [← re_inner_self_eq_norm_sq]
        have hinner_ab : ⟪vec a b, vec a b⟫_ℂ =
            ∑ i : ι, ∑ j : ι, ((c i * c j : ℤ) : ℂ) *
              ∑ r1 : Fin 6, ∑ r2 : Fin 6, ∑ s1 : Fin 6, ∑ s2 : Fin 6,
                ((weightC (f i) r1 * weightC (g i) r2 * (weightC (f j) s1 * weightC (g j) s2) : ℤ) : ℂ) *
                  ⟪(evalWordA U' (relabelW (mul6 a r1) (mul6 b r2) (row i).2.1) *
                    evalWordB V' (relabelW (mul6 a r1) (mul6 b r2) (row i).2.2)).toEuclideanLin
                      (gVec U' V' φ (row i).1),
                   (evalWordA U' (relabelW (mul6 a s1) (mul6 b s2) (row j).2.1) *
                    evalWordB V' (relabelW (mul6 a s1) (mul6 b s2) (row j).2.2)).toEuclideanLin
                      (gVec U' V' φ (row j).1)⟫_ℂ := by
          unfold vec
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inner_smul_left, inner_smul_right, map_intCast, ← mul_assoc, Int.cast_mul]
          apply congrArg (((c i : ℂ) * (c j : ℂ)) * ·)
          rw [sum_inner]
          refine Finset.sum_congr rfl fun r1 _ => ?_
          rw [sum_inner]
          refine Finset.sum_congr rfl fun r2 _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun s1 _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun s2 _ => ?_
          rw [inner_smul_left, inner_smul_right, map_intCast, ← mul_assoc]
          push_cast; ring
        rw [hinner_ab]
        simp only [Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
          zero_mul, sub_zero]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        apply congrArg (((c i * c j : ℤ) : ℝ) * ·)
        refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ =>
          Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => ?_
        rw [rawMom_inner_word hU' hV']
      simp_rw [hterm]
      -- Swap outer `(a, b)` sums inside `(i, j)`
      trans (∑ i : ι, ∑ j : ι, ((c i * c j : ℤ) : ℝ) *
        ∑ a : Fin 6, ∑ b : Fin 6, ∑ r1 : Fin 6, ∑ r2 : Fin 6, ∑ s1 : Fin 6, ∑ s2 : Fin 6,
          ((weightC (f i) r1 * weightC (g i) r2 * (weightC (f j) s1 * weightC (g j) s2) : ℤ) : ℝ) *
            ((sign16 (chargeW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.2))
                (chargeW (joinW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.1).reverse
                  (relabelW (mul6 a s1) (mul6 b s2) (row j).2.1))) : ℝ) *
              rawMom U' V' φ (row i).1 (row j).1
                (joinW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.1).reverse
                  (relabelW (mul6 a s1) (mul6 b s2) (row j).2.1))
                (joinW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.2).reverse
                  (relabelW (mul6 a s1) (mul6 b s2) (row j).2.2))))
      · have hsw4 : ∀ (F : Fin 6 → Fin 6 → ι → ι → ℝ),
            (∑ a : Fin 6, ∑ b : Fin 6, ∑ i : ι, ∑ j : ι, F a b i j) =
            ∑ i : ι, ∑ j : ι, ∑ a : Fin 6, ∑ b : Fin 6, F a b i j := by
          intro F
          calc ∑ a, ∑ b, ∑ i, ∑ j, F a b i j
              = ∑ a, ∑ i, ∑ b, ∑ j, F a b i j := Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ i, ∑ a, ∑ b, ∑ j, F a b i j := Finset.sum_comm
            _ = ∑ i, ∑ a, ∑ j, ∑ b, F a b i j :=
                Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [hsw4]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← Finset.mul_sum]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        -- Reindex `(s1, s2)` via `s1 = mul6 r1 p`, `s2 = mul6 r2 q`, and `(a, b)` via `a' = mul6 a r1`, `b' = mul6 b r2`!
        have hreidx : ∀ r1 r2 : Fin 6,
            (∑ a : Fin 6, ∑ b : Fin 6, ∑ s1 : Fin 6, ∑ s2 : Fin 6,
              ((weightC (f i) r1 * weightC (g i) r2 * (weightC (f j) s1 * weightC (g j) s2) : ℤ) : ℝ) *
                ((sign16 (chargeW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.2))
                    (chargeW (joinW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.1).reverse
                      (relabelW (mul6 a s1) (mul6 b s2) (row j).2.1))) : ℝ) *
                  rawMom U' V' φ (row i).1 (row j).1
                    (joinW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.1).reverse
                      (relabelW (mul6 a s1) (mul6 b s2) (row j).2.1))
                    (joinW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.2).reverse
                      (relabelW (mul6 a s1) (mul6 b s2) (row j).2.2)))) =
            ∑ p : Fin 6, ∑ q : Fin 6,
              ((weightC (f i) r1 * weightC (f j) (mul6 r1 p) *
                (weightC (g i) r2 * weightC (g j) (mul6 r2 q)) : ℤ) : ℝ) *
                ((sign16 (chargeW (row i).2.2)
                    (chargeW (joinW (row i).2.1.reverse (relabelW p q (row j).2.1))) : ℝ) *
                  ∑ a' : Fin 6, ∑ b' : Fin 6,
                    rawMom U' V' φ (row i).1 (row j).1
                      (relabelW a' b' (joinW (row i).2.1.reverse (relabelW p q (row j).2.1)))
                      (relabelW a' b' (joinW (row i).2.2.reverse (relabelW p q (row j).2.2)))) := by
          intro r1 r2
          trans (∑ a : Fin 6, ∑ b : Fin 6, ∑ p : Fin 6, ∑ q : Fin 6,
            ((weightC (f i) r1 * weightC (f j) (mul6 r1 p) *
              (weightC (g i) r2 * weightC (g j) (mul6 r2 q)) : ℤ) : ℝ) *
              ((sign16 (chargeW (row i).2.2)
                  (chargeW (joinW (row i).2.1.reverse (relabelW p q (row j).2.1))) : ℝ) *
                rawMom U' V' φ (row i).1 (row j).1
                  (relabelW (mul6 a r1) (mul6 b r2) (joinW (row i).2.1.reverse (relabelW p q (row j).2.1)))
                  (relabelW (mul6 a r1) (mul6 b r2) (joinW (row i).2.2.reverse (relabelW p q (row j).2.2)))))
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            refine (Equiv.sum_comp (mul6EquivLeft r1) _).symm.trans ?_
            refine Finset.sum_congr rfl fun p _ => ?_
            refine (Equiv.sum_comp (mul6EquivLeft r2) _).symm.trans ?_
            refine Finset.sum_congr rfl fun q _ => ?_
            dsimp only [mul6EquivLeft, Equiv.coe_fn_mk]
            have hA : joinW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.1).reverse
                (relabelW (mul6 a (mul6 r1 p)) (mul6 b (mul6 r2 q)) (row j).2.1) =
                relabelW (mul6 a r1) (mul6 b r2)
                  (joinW (row i).2.1.reverse (relabelW p q (row j).2.1)) := by
              rw [← mul6_assoc a r1 p, ← mul6_assoc b r2 q,
                  relabelW_mul6 (mul6 a r1) p (mul6 b r2) q,
                  ← relabelW_reverse (mul6 a r1) (mul6 b r2),
                  ← relabelW_joinW (mul6 a r1) (mul6 b r2)]
            have hB : joinW (relabelW (mul6 a r1) (mul6 b r2) (row i).2.2).reverse
                (relabelW (mul6 a (mul6 r1 p)) (mul6 b (mul6 r2 q)) (row j).2.2) =
                relabelW (mul6 a r1) (mul6 b r2)
                  (joinW (row i).2.2.reverse (relabelW p q (row j).2.2)) := by
              rw [← mul6_assoc a r1 p, ← mul6_assoc b r2 q,
                  relabelW_mul6 (mul6 a r1) p (mul6 b r2) q,
                  ← relabelW_reverse (mul6 a r1) (mul6 b r2),
                  ← relabelW_joinW (mul6 a r1) (mul6 b r2)]
            rw [hA, hB, chargeW_relabelW, chargeW_relabelW, sign16_relabelMask]
            push_cast; ring
          · -- Move `(p, q)` outside `(a, b)` and reindex `(a, b)` by `(mul6EquivRight r1, mul6EquivRight r2)`
            have hswap : ∀ (F : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ),
                (∑ a : Fin 6, ∑ b : Fin 6, ∑ p : Fin 6, ∑ q : Fin 6, F a b p q) =
                ∑ p : Fin 6, ∑ q : Fin 6, ∑ a : Fin 6, ∑ b : Fin 6, F a b p q := by
              intro F
              calc ∑ a, ∑ b, ∑ p, ∑ q, F a b p q
                  = ∑ a, ∑ p, ∑ b, ∑ q, F a b p q :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_comm
                _ = ∑ p, ∑ a, ∑ b, ∑ q, F a b p q := Finset.sum_comm
                _ = ∑ p, ∑ a, ∑ q, ∑ b, F a b p q :=
                    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
                _ = ∑ p, ∑ q, ∑ a, ∑ b, F a b p q :=
                    Finset.sum_congr rfl fun p _ => Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            simp_rw [← Finset.mul_sum]
            apply congrArg (_ * ·)
            apply congrArg (_ * ·)
            refine (Equiv.sum_comp (mul6EquivRight r1) (fun a' => ∑ b : Fin 6,
              rawMom U' V' φ (row i).1 (row j).1
                (relabelW a' (mul6 b r2) (joinW (row i).2.1.reverse (relabelW p q (row j).2.1)))
                (relabelW a' (mul6 b r2) (joinW (row i).2.2.reverse (relabelW p q (row j).2.2))))).trans ?_
            refine Finset.sum_congr rfl fun a' _ => ?_
            exact Equiv.sum_comp (mul6EquivRight r2) (fun b' =>
              rawMom U' V' φ (row i).1 (row j).1
                (relabelW a' b' (joinW (row i).2.1.reverse (relabelW p q (row j).2.1)))
                (relabelW a' b' (joinW (row i).2.2.reverse (relabelW p q (row j).2.2))))
        have hswap_ab_r : ∀ (F : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ),
            (∑ a : Fin 6, ∑ b : Fin 6, ∑ r1 : Fin 6, ∑ r2 : Fin 6, F a b r1 r2) =
            ∑ r1 : Fin 6, ∑ r2 : Fin 6, ∑ a : Fin 6, ∑ b : Fin 6, F a b r1 r2 := by
          intro F
          calc ∑ a, ∑ b, ∑ r1, ∑ r2, F a b r1 r2
              = ∑ a, ∑ r1, ∑ b, ∑ r2, F a b r1 r2 := Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ r1, ∑ a, ∑ b, ∑ r2, F a b r1 r2 := Finset.sum_comm
            _ = ∑ r1, ∑ a, ∑ r2, ∑ b, F a b r1 r2 :=
                Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ r1, ∑ r2, ∑ a, ∑ b, F a b r1 r2 := Finset.sum_congr rfl fun r1 _ => Finset.sum_comm
        rw [hswap_ab_r]
        simp_rw [hreidx]
        rw [hswap_ab_r]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        simp_rw [← Finset.sum_mul]
        apply congrArg (· * _)
        simp only [correlC, Int.cast_mul, Int.cast_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
    linarith
  -- Average `hsingle` over the 4 `V₄` strategy twins and divide by 144 = 4 * 36!
  have h1 := hsingle U V hU hV ψ
  have h2 := hsingle (copySwapU U) (copySwapV V) (copySwapU_unitary hU) (copySwapV_unitary hV) (copySwapPsi ψ)
  have h3 := hsingle (playerSwapU V) (playerSwapV U) (playerSwapU_unitary hV) (playerSwapV_unitary hU) (playerSwapPsi ψ)
  have h4 := hsingle (copySwapU (playerSwapU V)) (copySwapV (playerSwapV U))
    (copySwapU_unitary (playerSwapU_unitary hV)) (copySwapV_unitary (playerSwapV_unitary hU))
    (copySwapPsi (playerSwapPsi ψ))
  have htot : 0 ≤ (1 / 144 : ℝ) *
      ((∑ i : ι, ∑ j : ι, ((c i * c j : ℤ) : ℝ) *
        ∑ p : Fin 6, ∑ q : Fin 6,
          ((correlC (f i) (f j) p * correlC (g i) (g j) q : ℤ) : ℝ) *
            ((sign16 (chargeW (row i).2.2) (chargeW (joinW (row i).2.1.reverse (relabelW p q (row j).2.1))) : ℝ) *
              ∑ a : Fin 6, ∑ b : Fin 6,
                rawMom U V ψ (row i).1 (row j).1
                  (relabelW a b (joinW (row i).2.1.reverse (relabelW p q (row j).2.1)))
                  (relabelW a b (joinW (row i).2.2.reverse (relabelW p q (row j).2.2))))) +
       (∑ i : ι, ∑ j : ι, ((c i * c j : ℤ) : ℝ) *
        ∑ p : Fin 6, ∑ q : Fin 6,
          ((correlC (f i) (f j) p * correlC (g i) (g j) q : ℤ) : ℝ) *
            ((sign16 (chargeW (row i).2.2) (chargeW (joinW (row i).2.1.reverse (relabelW p q (row j).2.1))) : ℝ) *
              ∑ a : Fin 6, ∑ b : Fin 6,
                rawMom (copySwapU U) (copySwapV V) (copySwapPsi ψ) (row i).1 (row j).1
                  (relabelW a b (joinW (row i).2.1.reverse (relabelW p q (row j).2.1)))
                  (relabelW a b (joinW (row i).2.2.reverse (relabelW p q (row j).2.2))))) +
       (∑ i : ι, ∑ j : ι, ((c i * c j : ℤ) : ℝ) *
        ∑ p : Fin 6, ∑ q : Fin 6,
          ((correlC (f i) (f j) p * correlC (g i) (g j) q : ℤ) : ℝ) *
            ((sign16 (chargeW (row i).2.2) (chargeW (joinW (row i).2.1.reverse (relabelW p q (row j).2.1))) : ℝ) *
              ∑ a : Fin 6, ∑ b : Fin 6,
                rawMom (playerSwapU V) (playerSwapV U) (playerSwapPsi ψ) (row i).1 (row j).1
                  (relabelW a b (joinW (row i).2.1.reverse (relabelW p q (row j).2.1)))
                  (relabelW a b (joinW (row i).2.2.reverse (relabelW p q (row j).2.2))))) +
       (∑ i : ι, ∑ j : ι, ((c i * c j : ℤ) : ℝ) *
        ∑ p : Fin 6, ∑ q : Fin 6,
          ((correlC (f i) (f j) p * correlC (g i) (g j) q : ℤ) : ℝ) *
            ((sign16 (chargeW (row i).2.2) (chargeW (joinW (row i).2.1.reverse (relabelW p q (row j).2.1))) : ℝ) *
              ∑ a : Fin 6, ∑ b : Fin 6,
                rawMom (copySwapU (playerSwapU V)) (copySwapV (playerSwapV U))
                  (copySwapPsi (playerSwapPsi ψ)) (row i).1 (row j).1
                  (relabelW a b (joinW (row i).2.1.reverse (relabelW p q (row j).2.1)))
                  (relabelW a b (joinW (row i).2.2.reverse (relabelW p q (row j).2.2)))))) := by
    linarith
  refine htot.trans_eq ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, ← mul_add, ← mul_add, mul_left_comm]
  apply congrArg (((c i * c j : ℤ) : ℝ) * ·)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_add, ← mul_add, ← mul_add, mul_left_comm]
  apply congrArg (((correlC (f i) (f j) p * correlC (g i) (g j) q : ℤ) : ℝ) * ·)
  rw [← mul_add, ← mul_add, ← mul_add, mul_left_comm]
  unfold symEntry
  apply congrArg ((sign16 (chargeW (row i).2.2) (chargeW (joinW (row i).2.1.reverse (relabelW p q (row j).2.1))) : ℝ) * ·)
  unfold symMom v4Mom
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end Clone2.SOS
