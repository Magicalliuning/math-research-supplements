import physical.Game
import physical.Schur

/-!
# Dressed Pauli-Word Operator Algebra on `Clone2.Physical`

Constructs the exact finite-dimensional dressed Pauli algebra `A_x(m)`, `B_x(m)`
directly on `Idx dA dB` for arbitrary positive finite private dimensions `dA dB : ℕ`,
arbitrary unitary strategies `U, V`, and arbitrary pure states `ψ`.

Establishes unconditionally (with zero stationarity or rotation-derivative hypotheses):
1. Self-adjointness, unitarity, exact phase-cancelling same-challenge fusion
   (`A_x(m₁) A_x(m₂) = A_x(m₁ ⊕ m₂)`), and exact Alice–Bob signed commutation
   (`A_x(m) B_y(n) = sign16(m, n) • B_y(n) A_x(m)`).
2. Bell-stabilizer absorption on the accepted subspaces (`opA U x m * bellProj U V x = bellProj U V x`
   whenever `m` is allowed on Alice for challenge `x`, and symmetrically for Bob).
3. Exact finite `V₄ = ⟨copySwap, playerSwap⟩` strategy-twin symmetries preserving `gameValue`,
   and discrete `S₃ × S₃` Pauli-axis relabeling averaging without modifying `(U, V, ψ)`.
-/

noncomputable section
namespace Clone2.SOS

open Matrix Clone2.Physical
open scoped ComplexOrder BigOperators InnerProductSpace

/-! ### 1. Challenge numbering and 1-qubit Pauli matrices -/

/-- Bijection between `Fin 4` (`0,1,2,3`) and `Challenge = Fin 2 × Fin 2`. -/
def chalOfFin : Fin 4 ≃ Challenge where
  toFun
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (1, 0)
    | 3 => (1, 1)
  invFun
    | (0, 0) => 0
    | (0, 1) => 1
    | (1, 0) => 2
    | (1, 1) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

/-- Allowed 4-bit Pauli mask for Alice (`player = 0`) and Bob (`player = 1`). -/
def allowedA : Fin 4 → Nat
  | 0 => 15
  | 1 => 12
  | 2 => 3
  | 3 => 0

def allowedB : Fin 4 → Nat
  | 0 => 0
  | 1 => 3
  | 2 => 12
  | 3 => 15

/-- Single-qubit Pauli matrices `σ₀ = I, σ₁ = X, σ₂ = Y, σ₃ = Z`. -/
def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Entrywise complex conjugate `σ_p*` (`I, X, -Y, Z`). -/
def pauli1Conj (p : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (pauli1 p).map star

/-- Bitwise XOR on `Fin 4`. -/
def pauliXor (p q : Fin 4) : Fin 4 :=
  ⟨p.val ^^^ q.val, by fin_cases p <;> fin_cases q <;> decide⟩

/-- Phase `c(p, q) ∈ {±1, ±i}` such that `σ_p σ_q = c(p, q) σ_{p ⊕ q}`. -/
def pauliPhase : Fin 4 → Fin 4 → ℂ
  | 0, _ => 1
  | _, 0 => 1
  | 1, 1 => 1
  | 1, 2 => Complex.I
  | 1, 3 => -Complex.I
  | 2, 1 => -Complex.I
  | 2, 2 => 1
  | 2, 3 => Complex.I
  | 3, 1 => Complex.I
  | 3, 2 => -Complex.I
  | 3, 3 => 1
  | _, _ => 1

/-- Single-qubit Pauli commutation sign (`-1` iff `p, q ≠ 0` and `p ≠ q`). -/
def pauliSign1 (p q : Fin 4) : ℤ :=
  if p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q then -1 else 1

theorem pauli1_herm (p : Fin 4) : (pauli1 p)ᴴ = pauli1 p := by
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli1]

theorem pauli1Conj_herm (p : Fin 4) : (pauli1Conj p)ᴴ = pauli1Conj p := by
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli1Conj, pauli1]

theorem pauli1_mul (p q : Fin 4) :
    pauli1 p * pauli1 q = pauliPhase p q • pauli1 (pauliXor p q) := by
  fin_cases p <;> fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauliPhase, pauliXor, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli1Conj_mul (p q : Fin 4) :
    pauli1Conj p * pauli1Conj q = star (pauliPhase p q) • pauli1Conj (pauliXor p q) := by
  fin_cases p <;> fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1Conj, pauli1, pauliPhase, pauliXor, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliPhase_mul_star (p q : Fin 4) :
    pauliPhase p q * star (pauliPhase p q) = 1 := by
  fin_cases p <;> fin_cases q <;> simp [pauliPhase]

theorem pauli1Conj_comm (p q : Fin 4) :
    pauli1Conj p * pauli1Conj q = (pauliSign1 p q : ℂ) • (pauli1Conj q * pauli1Conj p) := by
  fin_cases p <;> fin_cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1Conj, pauli1, pauliSign1, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli1_zero : pauli1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1]

theorem pauli1Conj_zero : pauli1Conj 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1Conj, pauli1]

theorem pauli_bell_stab (p : Fin 4) (r q r' q' : Fin 2) :
    ∑ a : Fin 2, ∑ b : Fin 2, pauli1Conj p r a * pauli1 p q b * phiPlus a b r' q' =
      phiPlus r q r' q' := by
  fin_cases p <;> fin_cases r <;> fin_cases q <;> fin_cases r' <;> fin_cases q' <;>
    simp [pauli1, pauli1Conj, phiPlus, Fin.sum_univ_two]

/-! ### 2. Two-qubit masks `Fin 16` and dressed operators `opA`, `opB` -/

def slot0 (m : Fin 16) : Fin 4 := ⟨m.val / 4, by omega⟩
def slot1 (m : Fin 16) : Fin 4 := ⟨m.val % 4, by omega⟩

def xor16 (m n : Fin 16) : Fin 16 :=
  ⟨m.val ^^^ n.val, by fin_cases m <;> fin_cases n <;> decide⟩

def sign16 (m n : Fin 16) : ℤ :=
  pauliSign1 (slot0 m) (slot0 n) * pauliSign1 (slot1 m) (slot1 n)

theorem slot0_xor16 (m n : Fin 16) : slot0 (xor16 m n) = pauliXor (slot0 m) (slot0 n) := by
  fin_cases m <;> fin_cases n <;> decide

theorem slot1_xor16 (m n : Fin 16) : slot1 (xor16 m n) = pauliXor (slot1 m) (slot1 n) := by
  fin_cases m <;> fin_cases n <;> decide

private theorem pauliSign1_symm (p q : Fin 4) : pauliSign1 p q = pauliSign1 q p := by
  fin_cases p <;> fin_cases q <;> decide
private theorem pauliSign1_sq (p q : Fin 4) : pauliSign1 p q * pauliSign1 p q = 1 := by
  fin_cases p <;> fin_cases q <;> decide
private theorem pauliSign1_zero_left (q : Fin 4) : pauliSign1 0 q = 1 := by fin_cases q <;> decide
private theorem pauliSign1_zero_right (p : Fin 4) : pauliSign1 p 0 = 1 := by fin_cases p <;> decide
private theorem pauliSign1_xor_left (p₁ p₂ q : Fin 4) :
    pauliSign1 (pauliXor p₁ p₂) q = pauliSign1 p₁ q * pauliSign1 p₂ q := by
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q <;> decide
private theorem pauliSign1_xor_right (p q₁ q₂ : Fin 4) :
    pauliSign1 p (pauliXor q₁ q₂) = pauliSign1 p q₁ * pauliSign1 p q₂ := by
  fin_cases p <;> fin_cases q₁ <;> fin_cases q₂ <;> decide

theorem sign16_symm (m n : Fin 16) : sign16 m n = sign16 n m := by
  simp only [sign16, pauliSign1_symm]

theorem sign16_sq (m n : Fin 16) : sign16 m n * sign16 m n = 1 := by
  simp only [sign16]
  calc pauliSign1 (slot0 m) (slot0 n) * pauliSign1 (slot1 m) (slot1 n) *
        (pauliSign1 (slot0 m) (slot0 n) * pauliSign1 (slot1 m) (slot1 n))
      = (pauliSign1 (slot0 m) (slot0 n) * pauliSign1 (slot0 m) (slot0 n)) *
        (pauliSign1 (slot1 m) (slot1 n) * pauliSign1 (slot1 m) (slot1 n)) := by ring
    _ = 1 := by rw [pauliSign1_sq, pauliSign1_sq, mul_one]

theorem sign16_zero_left (n : Fin 16) : sign16 0 n = 1 := by
  simp only [sign16, show slot0 0 = 0 from rfl, show slot1 0 = 0 from rfl, pauliSign1_zero_left, mul_one]

theorem sign16_zero_right (m : Fin 16) : sign16 m 0 = 1 := by
  simp only [sign16, show slot0 0 = 0 from rfl, show slot1 0 = 0 from rfl, pauliSign1_zero_right, mul_one]

theorem sign16_xor_left (m₁ m₂ n : Fin 16) :
    sign16 (xor16 m₁ m₂) n = sign16 m₁ n * sign16 m₂ n := by
  simp only [sign16, slot0_xor16, slot1_xor16, pauliSign1_xor_left]; ring

theorem sign16_xor_right (m n₁ n₂ : Fin 16) :
    sign16 m (xor16 n₁ n₂) = sign16 m n₁ * sign16 m n₂ := by
  simp only [sign16, slot0_xor16, slot1_xor16, pauliSign1_xor_right]; ring

/-- Referee 2-qubit conjugate Pauli operator `(σ_{m₀}* ⊗ σ_{m₁}*) ⊗ I_A ⊗ I_B`. -/
def refOp {dA dB : ℕ} (m : Fin 16) : Matrix (Idx dA dB) (Idx dA dB) ℂ :=
  fun i k =>
    pauli1Conj (slot0 m) i.1.1 k.1.1 * pauli1Conj (slot1 m) i.1.2 k.1.2 *
      (if i.2 = k.2 then 1 else 0)

/-- Undressed player 2-qubit Pauli operator `σ_{m₀} ⊗ σ_{m₁} ⊗ I_d` on `Reg d`. -/
def regPauli {d : ℕ} (m : Fin 16) : Matrix (Reg d) (Reg d) ℂ :=
  fun a b =>
    pauli1 (slot0 m) a.1 b.1 * pauli1 (slot1 m) a.2.1 b.2.1 *
      (if a.2.2 = b.2.2 then 1 else 0)

theorem refOp_zero {dA dB : ℕ} : (refOp 0 : Matrix (Idx dA dB) (Idx dA dB) ℂ) = 1 := by
  ext ⟨⟨r1, r2⟩, ab⟩ ⟨⟨r1', r2'⟩, ab'⟩
  simp only [refOp, slot0, slot1, Matrix.one_apply, Prod.mk.injEq]
  have h0 : pauli1Conj 0 r1 r1' = if r1 = r1' then 1 else 0 := by
    rw [pauli1Conj_zero, Matrix.one_apply]
  have h1 : pauli1Conj 0 r2 r2' = if r2 = r2' then 1 else 0 := by
    rw [pauli1Conj_zero, Matrix.one_apply]
  change pauli1Conj 0 r1 r1' * pauli1Conj 0 r2 r2' * (if ab = ab' then 1 else 0) = _
  rw [h0, h1]
  by_cases c1 : r1 = r1' <;> by_cases c2 : r2 = r2' <;> by_cases c3 : ab = ab' <;> simp [c1, c2, c3]

theorem regPauli_zero {d : ℕ} : (regPauli 0 : Matrix (Reg d) (Reg d) ℂ) = 1 := by
  ext ⟨q1, q2, e⟩ ⟨q1', q2', e'⟩
  simp only [regPauli, slot0, slot1, Matrix.one_apply, Prod.mk.injEq]
  have h0 : pauli1 0 q1 q1' = if q1 = q1' then 1 else 0 := by rw [pauli1_zero, Matrix.one_apply]
  have h1 : pauli1 0 q2 q2' = if q2 = q2' then 1 else 0 := by rw [pauli1_zero, Matrix.one_apply]
  change pauli1 0 q1 q1' * pauli1 0 q2 q2' * (if e = e' then 1 else 0) = _
  rw [h0, h1]
  by_cases c1 : q1 = q1' <;> by_cases c2 : q2 = q2' <;> by_cases c3 : e = e' <;> simp [c1, c2, c3]

theorem refOp_herm {dA dB : ℕ} (m : Fin 16) :
    (refOp m : Matrix (Idx dA dB) (Idx dA dB) ℂ)ᴴ = refOp m := by
  ext ⟨⟨r1, r2⟩, ab⟩ ⟨⟨r1', r2'⟩, ab'⟩
  simp only [conjTranspose_apply, refOp, star_mul', apply_ite star, star_one, star_zero]
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M r1 r1') (pauli1Conj_herm (slot0 m))
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M r2 r2') (pauli1Conj_herm (slot1 m))
  simp only [conjTranspose_apply] at h0 h1
  rw [h0, h1]
  by_cases hab : ab = ab' <;> simp [hab, eq_comm]

theorem regPauli_herm {d : ℕ} (m : Fin 16) :
    (regPauli m : Matrix (Reg d) (Reg d) ℂ)ᴴ = regPauli m := by
  ext ⟨q1, q2, e⟩ ⟨q1', q2', e'⟩
  simp only [conjTranspose_apply, regPauli, star_mul', apply_ite star, star_one, star_zero]
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M q1 q1') (pauli1_herm (slot0 m))
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M q2 q2') (pauli1_herm (slot1 m))
  simp only [conjTranspose_apply] at h0 h1
  rw [h0, h1]
  by_cases he : e = e' <;> simp [he, eq_comm]

theorem refOp_mul {dA dB : ℕ} (m n : Fin 16) :
    (refOp m : Matrix (Idx dA dB) (Idx dA dB) ℂ) * refOp n =
      (star (pauliPhase (slot0 m) (slot0 n)) * star (pauliPhase (slot1 m) (slot1 n))) •
        refOp (xor16 m n) := by
  ext ⟨⟨r1, r2⟩, ab⟩ ⟨⟨r1', r2'⟩, ab'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ s : Fin 2 × Fin 2,
      (∑ p : Reg dA × Reg dB, refOp m ((r1, r2), ab) (s, p) * refOp n (s, p) ((r1', r2'), ab')) =
      (pauli1Conj (slot0 m) r1 s.1 * pauli1Conj (slot0 n) s.1 r1') *
      (pauli1Conj (slot1 m) r2 s.2 * pauli1Conj (slot1 n) s.2 r2') *
      (if ab = ab' then 1 else 0) := by
    intro s
    rw [Finset.sum_eq_single ab]
    · simp only [refOp, ↓reduceIte, mul_one]; ring
    · intro p _ hp; simp [refOp, Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ ab) h
  simp_rw [hinner, ← Finset.sum_mul, Fintype.sum_prod_type]
  have hfact : (∑ s1 : Fin 2, ∑ s2 : Fin 2,
      (pauli1Conj (slot0 m) r1 s1 * pauli1Conj (slot0 n) s1 r1') *
      (pauli1Conj (slot1 m) r2 s2 * pauli1Conj (slot1 n) s2 r2')) =
      ((pauli1Conj (slot0 m) * pauli1Conj (slot0 n)) r1 r1') *
      ((pauli1Conj (slot1 m) * pauli1Conj (slot1 n)) r2 r2') := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [hfact, pauli1Conj_mul, pauli1Conj_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, refOp, slot0_xor16, slot1_xor16]
  ring

theorem regPauli_mul {d : ℕ} (m n : Fin 16) :
    (regPauli m : Matrix (Reg d) (Reg d) ℂ) * regPauli n =
      (pauliPhase (slot0 m) (slot0 n) * pauliPhase (slot1 m) (slot1 n)) •
        regPauli (xor16 m n) := by
  ext ⟨q1, q2, e⟩ ⟨q1', q2', e'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ s1 : Fin 2,
      (∑ p : Fin 2 × Fin d, regPauli m (q1, q2, e) (s1, p) * regPauli n (s1, p) (q1', q2', e')) =
      (pauli1 (slot0 m) q1 s1 * pauli1 (slot0 n) s1 q1') *
      ((pauli1 (slot1 m) * pauli1 (slot1 n)) q2 q2') *
      (if e = e' then 1 else 0) := by
    intro s1
    rw [Fintype.sum_prod_type]
    have h2 : ∀ s2 : Fin 2,
        (∑ e2 : Fin d, regPauli m (q1, q2, e) (s1, s2, e2) * regPauli n (s1, s2, e2) (q1', q2', e')) =
        (pauli1 (slot0 m) q1 s1 * pauli1 (slot0 n) s1 q1') *
        (pauli1 (slot1 m) q2 s2 * pauli1 (slot1 n) s2 q2') *
        (if e = e' then 1 else 0) := by
      intro s2
      rw [Finset.sum_eq_single e]
      · simp only [regPauli, ↓reduceIte, mul_one]; ring
      · intro e2 _ he2; simp [regPauli, Ne.symm he2]
      · intro h; exact absurd (Finset.mem_univ e) h
    simp_rw [h2, ← Finset.sum_mul, ← Finset.mul_sum, Matrix.mul_apply]
  simp_rw [hinner, ← Finset.sum_mul]
  change ((pauli1 (slot0 m) * pauli1 (slot0 n)) q1 q1') *
      ((pauli1 (slot1 m) * pauli1 (slot1 n)) q2 q2') * (if e = e' then 1 else 0) = _
  rw [pauli1_mul, pauli1_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, regPauli, slot0_xor16, slot1_xor16]
  ring

theorem refOp_comm {dA dB : ℕ} (m n : Fin 16) :
    (refOp m : Matrix (Idx dA dB) (Idx dA dB) ℂ) * refOp n =
      (sign16 m n : ℂ) • (refOp n * refOp m) := by
  rw [refOp_mul, refOp_mul]
  have hx : xor16 m n = xor16 n m := by fin_cases m <;> fin_cases n <;> decide
  rw [hx, smul_smul]
  congr 1
  have h0 : star (pauliPhase (slot0 m) (slot0 n)) =
      (pauliSign1 (slot0 m) (slot0 n) : ℂ) * star (pauliPhase (slot0 n) (slot0 m)) := by
    generalize slot0 m = p; generalize slot0 n = q
    fin_cases p <;> fin_cases q <;> simp [pauliPhase, pauliSign1]
  have h1 : star (pauliPhase (slot1 m) (slot1 n)) =
      (pauliSign1 (slot1 m) (slot1 n) : ℂ) * star (pauliPhase (slot1 n) (slot1 m)) := by
    generalize slot1 m = p; generalize slot1 n = q
    fin_cases p <;> fin_cases q <;> simp [pauliPhase, pauliSign1]
  rw [h0, h1, sign16, Int.cast_mul]; ring

theorem refOp_mul_respOp_comm {dA dB : ℕ} (m : Fin 16)
    (M : Matrix (Reg dA) (Reg dA) ℂ) (N : Matrix (Reg dB) (Reg dB) ℂ) :
    refOp m * respOp M N = respOp M N * refOp m := by
  ext ⟨r, a, b⟩ ⟨r', a', b'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r']
  · rw [Finset.sum_eq_single (a, b)]
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single (a', b')]
        · simp only [refOp, respOp, ↓reduceIte, one_mul, mul_one]; ring
        · intro p _ hp; simp [refOp, hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hs; refine Finset.sum_eq_zero fun p _ => ?_; simp [respOp, Ne.symm hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp; simp [refOp, Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s _ hs; refine Finset.sum_eq_zero fun p _ => ?_; simp [respOp, hs]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Dressed Alice Pauli operator for challenge `x` and mask `m`. -/
def opA {dA dB : ℕ} (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ) (x : Fin 4) (m : Fin 16) :
    Matrix (Idx dA dB) (Idx dA dB) ℂ :=
  refOp m * respOp ((U (chalOfFin x))ᴴ * regPauli m * U (chalOfFin x)) 1

/-- Dressed Bob Pauli operator for challenge `x` and mask `m`. -/
def opB {dA dB : ℕ} (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) (x : Fin 4) (m : Fin 16) :
    Matrix (Idx dA dB) (Idx dA dB) ℂ :=
  refOp m * respOp 1 ((V (chalOfFin x))ᴴ * regPauli m * V (chalOfFin x))

/-- Challenge Bell projector `Π_x = W_xᴴ P_x W_x`. -/
def bellProj {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) (x : Fin 4) :
    Matrix (Idx dA dB) (Idx dA dB) ℂ :=
  (respOp (U (chalOfFin x)) (V (chalOfFin x)))ᴴ * projP (chalOfFin x) *
    respOp (U (chalOfFin x)) (V (chalOfFin x))

theorem opA_herm {dA dB : ℕ} (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ) (x : Fin 4) (m : Fin 16) :
    (opA U x m : Matrix (Idx dA dB) (Idx dA dB) ℂ)ᴴ = opA U x m := by
  unfold opA
  rw [conjTranspose_mul, refOp_herm, respOp_conjTranspose, conjTranspose_one,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, regPauli_herm,
      Matrix.mul_assoc, ← refOp_mul_respOp_comm]

theorem opB_herm {dA dB : ℕ} (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) (x : Fin 4) (m : Fin 16) :
    (opB V x m : Matrix (Idx dA dB) (Idx dA dB) ℂ)ᴴ = opB V x m := by
  unfold opB
  rw [conjTranspose_mul, refOp_herm, respOp_conjTranspose, conjTranspose_one,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, regPauli_herm,
      Matrix.mul_assoc, ← refOp_mul_respOp_comm]

theorem opA_zero {dA dB : ℕ} {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ) (x : Fin 4) :
    (opA U x 0 : Matrix (Idx dA dB) (Idx dA dB) ℂ) = 1 := by
  have hu : (U (chalOfFin x))ᴴ * U (chalOfFin x) = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp (hU (chalOfFin x))
    rwa [star_eq_conjTranspose] at this
  simp [opA, refOp_zero, regPauli_zero, hu, respOp_one]

theorem opB_zero {dA dB : ℕ} {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ) (x : Fin 4) :
    (opB V x 0 : Matrix (Idx dA dB) (Idx dA dB) ℂ) = 1 := by
  have hv : (V (chalOfFin x))ᴴ * V (chalOfFin x) = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp (hV (chalOfFin x))
    rwa [star_eq_conjTranspose] at this
  simp [opB, refOp_zero, regPauli_zero, hv, respOp_one]

theorem opA_mul_same {dA dB : ℕ} {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ) (x : Fin 4) (m n : Fin 16) :
    (opA U x m : Matrix (Idx dA dB) (Idx dA dB) ℂ) * opA U x n = opA U x (xor16 m n) := by
  have hu : U (chalOfFin x) * (U (chalOfFin x))ᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp (hU (chalOfFin x))
    rwa [star_eq_conjTranspose] at this
  unfold opA
  calc refOp m * respOp ((U (chalOfFin x))ᴴ * regPauli m * U (chalOfFin x)) 1 *
        (refOp n * respOp ((U (chalOfFin x))ᴴ * regPauli n * U (chalOfFin x)) 1)
      = (refOp m * refOp n) *
        (respOp ((U (chalOfFin x))ᴴ * regPauli m * U (chalOfFin x)) 1 *
         respOp ((U (chalOfFin x))ᴴ * regPauli n * U (chalOfFin x)) 1) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (respOp _ _) (refOp n),
            ← refOp_mul_respOp_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (refOp m)]
    _ = (refOp m * refOp n) *
        respOp ((U (chalOfFin x))ᴴ * (regPauli m * regPauli n) * U (chalOfFin x)) 1 := by
        rw [respOp_mul, Matrix.mul_one]
        congr 2
        calc (U (chalOfFin x))ᴴ * regPauli m * U (chalOfFin x) *
              ((U (chalOfFin x))ᴴ * regPauli n * U (chalOfFin x))
            = (U (chalOfFin x))ᴴ * regPauli m * (U (chalOfFin x) * (U (chalOfFin x))ᴴ) *
              regPauli n * U (chalOfFin x) := by simp only [Matrix.mul_assoc]
          _ = (U (chalOfFin x))ᴴ * (regPauli m * regPauli n) * U (chalOfFin x) := by
              rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = opA U x (xor16 m n) := by
        rw [refOp_mul, regPauli_mul]
        have hresp_smul : ∀ (c : ℂ) (M : Matrix (Reg dA) (Reg dA) ℂ),
            respOp (c • M) (1 : Matrix (Reg dB) (Reg dB) ℂ) = c • respOp M 1 := by
          intro c M; ext i j; simp [respOp]; ring
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hresp_smul, Matrix.mul_smul,
            smul_smul]
        have hph : (pauliPhase (slot0 m) (slot0 n) * pauliPhase (slot1 m) (slot1 n)) *
            (star (pauliPhase (slot0 m) (slot0 n)) * star (pauliPhase (slot1 m) (slot1 n))) = 1 := by
          calc _ = (pauliPhase (slot0 m) (slot0 n) * star (pauliPhase (slot0 m) (slot0 n))) *
                   (pauliPhase (slot1 m) (slot1 n) * star (pauliPhase (slot1 m) (slot1 n))) := by ring
            _ = 1 := by rw [pauliPhase_mul_star, pauliPhase_mul_star, mul_one]
        rw [mul_comm, hph, one_smul]; rfl

theorem opB_mul_same {dA dB : ℕ} {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ) (x : Fin 4) (m n : Fin 16) :
    (opB V x m : Matrix (Idx dA dB) (Idx dA dB) ℂ) * opB V x n = opB V x (xor16 m n) := by
  have hv : V (chalOfFin x) * (V (chalOfFin x))ᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp (hV (chalOfFin x))
    rwa [star_eq_conjTranspose] at this
  unfold opB
  calc refOp m * respOp 1 ((V (chalOfFin x))ᴴ * regPauli m * V (chalOfFin x)) *
        (refOp n * respOp 1 ((V (chalOfFin x))ᴴ * regPauli n * V (chalOfFin x)))
      = (refOp m * refOp n) *
        (respOp 1 ((V (chalOfFin x))ᴴ * regPauli m * V (chalOfFin x)) *
         respOp 1 ((V (chalOfFin x))ᴴ * regPauli n * V (chalOfFin x))) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (respOp _ _) (refOp n),
            ← refOp_mul_respOp_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (refOp m)]
    _ = (refOp m * refOp n) *
        respOp 1 ((V (chalOfFin x))ᴴ * (regPauli m * regPauli n) * V (chalOfFin x)) := by
        rw [respOp_mul, Matrix.mul_one]
        congr 2
        calc (V (chalOfFin x))ᴴ * regPauli m * V (chalOfFin x) *
              ((V (chalOfFin x))ᴴ * regPauli n * V (chalOfFin x))
            = (V (chalOfFin x))ᴴ * regPauli m * (V (chalOfFin x) * (V (chalOfFin x))ᴴ) *
              regPauli n * V (chalOfFin x) := by simp only [Matrix.mul_assoc]
          _ = (V (chalOfFin x))ᴴ * (regPauli m * regPauli n) * V (chalOfFin x) := by
              rw [hv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = opB V x (xor16 m n) := by
        rw [refOp_mul, regPauli_mul]
        have hresp_smul : ∀ (c : ℂ) (N : Matrix (Reg dB) (Reg dB) ℂ),
            respOp (1 : Matrix (Reg dA) (Reg dA) ℂ) (c • N) = c • respOp 1 N := by
          intro c N; ext i j; simp [respOp]; ring
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hresp_smul, Matrix.mul_smul,
            smul_smul]
        have hph : (pauliPhase (slot0 m) (slot0 n) * pauliPhase (slot1 m) (slot1 n)) *
            (star (pauliPhase (slot0 m) (slot0 n)) * star (pauliPhase (slot1 m) (slot1 n))) = 1 := by
          calc _ = (pauliPhase (slot0 m) (slot0 n) * star (pauliPhase (slot0 m) (slot0 n))) *
                   (pauliPhase (slot1 m) (slot1 n) * star (pauliPhase (slot1 m) (slot1 n))) := by ring
            _ = 1 := by rw [pauliPhase_mul_star, pauliPhase_mul_star, mul_one]
        rw [mul_comm, hph, one_smul]; rfl

theorem opA_opB_comm {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) (x y : Fin 4) (m n : Fin 16) :
    (opA U x m : Matrix (Idx dA dB) (Idx dA dB) ℂ) * opB V y n =
      (sign16 m n : ℂ) • (opB V y n * opA U x m) := by
  unfold opA opB
  set MA := (U (chalOfFin x))ᴴ * regPauli m * U (chalOfFin x)
  set NB := (V (chalOfFin y))ᴴ * regPauli n * V (chalOfFin y)
  have hAB : respOp MA (1 : Matrix (Reg dB) (Reg dB) ℂ) * respOp 1 NB =
      respOp 1 NB * respOp MA 1 := by
    rw [respOp_mul, respOp_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  calc refOp m * respOp MA 1 * (refOp n * respOp 1 NB)
      = (refOp m * refOp n) * (respOp MA 1 * respOp 1 NB) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (respOp MA 1) (refOp n),
            ← refOp_mul_respOp_comm, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = ((sign16 m n : ℂ) • (refOp n * refOp m)) * (respOp 1 NB * respOp MA 1) := by
        rw [refOp_comm, hAB]
    _ = (sign16 m n : ℂ) • (refOp n * respOp 1 NB * (refOp m * respOp MA 1)) := by
        rw [Matrix.smul_mul]
        congr 1
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (refOp m) (respOp 1 NB),
            refOp_mul_respOp_comm, Matrix.mul_assoc, Matrix.mul_assoc]

/-! ### 3. Bell-stabilizer absorption on `projP` and `bellProj` -/

private theorem rawA_projP {dA dB : ℕ} (x : Fin 4) (m : Fin 16)
    (hm : m.val &&& allowedA x = m.val) :
    (refOp m : Matrix (Idx dA dB) (Idx dA dB) ℂ) * respOp (regPauli m) 1 * projP (chalOfFin x) =
      projP (chalOfFin x) := by
  have hslot0 : (chalOfFin x).1 = 1 → slot0 m = 0 := by
    fin_cases x <;> fin_cases m <;> simp_all [chalOfFin, allowedA, slot0]
  have hslot1 : (chalOfFin x).2 = 1 → slot1 m = 0 := by
    fin_cases x <;> fin_cases m <;> simp_all [chalOfFin, allowedA, slot1]
  let P : Matrix (Idx dA dB) (Idx dA dB) ℂ := fun i k =>
    pauli1Conj (slot0 m) i.1.1 k.1.1 * pauli1Conj (slot1 m) i.1.2 k.1.2 *
    pauli1 (slot0 m) i.2.1.1 k.2.1.1 * pauli1 (slot1 m) i.2.1.2.1 k.2.1.2.1 *
    (if i.2.1.2.2 = k.2.1.2.2 ∧ i.2.2 = k.2.2 then 1 else 0)
  have hprod : (refOp m : Matrix (Idx dA dB) (Idx dA dB) ℂ) * respOp (regPauli m) 1 = P := by
    ext ⟨⟨r1, r2⟩, ⟨a1, a2, eA⟩, b⟩ ⟨⟨r1', r2'⟩, ⟨a1', a2', eA'⟩, b'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (r1', r2')]
    · rw [Finset.sum_eq_single ((a1, a2, eA), b)]
      · simp only [P, refOp, respOp, regPauli, Matrix.one_apply, ↓reduceIte, mul_one, one_mul]
        by_cases he : eA = eA' <;> by_cases hb : b = b' <;> simp [he, hb] <;> ring
      · intro p _ hp; simp [refOp, Ne.symm hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; refine Finset.sum_eq_zero fun p _ => ?_; simp [respOp, hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hprod]
  ext ⟨⟨r1, r2⟩, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩ ⟨⟨r1', r2'⟩, ⟨a1', a2', eA'⟩, ⟨b1', b2', eB'⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ s : Fin 2 × Fin 2,
      (∑ p : Reg dA × Reg dB,
        P ((r1, r2), (a1, a2, eA), (b1, b2, eB)) (s, p) *
        projP (chalOfFin x) (s, p) ((r1', r2'), (a1', a2', eA'), (b1', b2', eB'))) =
      ∑ qa1 : Fin 2, ∑ qa2 : Fin 2,
        (pauli1Conj (slot0 m) r1 s.1 * pauli1Conj (slot1 m) r2 s.2 *
         pauli1 (slot0 m) a1 qa1 * pauli1 (slot1 m) a2 qa2) *
        projP (chalOfFin x) (s, (qa1, qa2, eA), (b1, b2, eB))
          ((r1', r2'), (a1', a2', eA'), (b1', b2', eB')) := by
    intro s
    simp only [P]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (b1, b2, eB)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun qa1 _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun qa2 _ => ?_
      rw [Finset.sum_eq_single eA]
      · simp
      · intro e2 _ he2; simp [Ne.symm he2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p2 _ hp2
      refine Finset.sum_eq_zero fun p1 _ => ?_; simp [Ne.symm hp2]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Fintype.sum_prod_type]
  have hc0 : chalOfFin ⟨0, by decide⟩ = (0, 0) := rfl
  have hc1 : chalOfFin ⟨1, by decide⟩ = (0, 1) := rfl
  have hc2 : chalOfFin ⟨2, by decide⟩ = (1, 0) := rfl
  have hc3 : chalOfFin ⟨3, by decide⟩ = (1, 1) := rfl
  fin_cases x
  · -- x = 0: (0, 0), Alice plays both qubits 0 and 1
    rw [hc0]
    simp only [projP, Fin.prod_univ_two, refBit, playedBit, idleBit,
      challengeBit, aliceBit, bobBit, Fin.forall_fin_two, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide]
    rw [← pauli_bell_stab (slot0 m) r1 a1 r1' a1', ← pauli_bell_stab (slot1 m) r2 a2 r2' a2']
    simp only [Fin.sum_univ_two]; ring
  · -- x = 1: (0, 1), Alice plays qubit 0, Bob plays qubit 1; slot1 m = 0
    have hs1 : slot1 m = 0 := hslot1 rfl
    rw [hc1, hs1]
    simp only [projP, Fin.prod_univ_two, refBit, playedBit, idleBit,
      challengeBit, aliceBit, bobBit, Fin.forall_fin_two, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, pauli1_zero, pauli1Conj_zero, Matrix.one_apply]
    rw [← pauli_bell_stab (slot0 m) r1 a1 r1' a1']
    fin_cases r2 <;> fin_cases a2 <;>
      simp [Fin.sum_univ_two] <;> ring
  · -- x = 2: (1, 0), Bob plays qubit 0, Alice plays qubit 1; slot0 m = 0
    have hs0 : slot0 m = 0 := hslot0 rfl
    rw [hc2, hs0]
    simp only [projP, Fin.prod_univ_two, refBit, playedBit, idleBit,
      challengeBit, aliceBit, bobBit, Fin.forall_fin_two, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, pauli1_zero, pauli1Conj_zero, Matrix.one_apply]
    rw [← pauli_bell_stab (slot1 m) r2 a2 r2' a2']
    fin_cases r1 <;> fin_cases a1 <;>
      simp [Fin.sum_univ_two] <;> ring
  · -- x = 3: (1, 1), Bob plays both qubits; slot0 m = slot1 m = 0
    have hs0 : slot0 m = 0 := hslot0 rfl
    have hs1 : slot1 m = 0 := hslot1 rfl
    rw [hc3, hs0, hs1]
    simp only [projP, Fin.prod_univ_two, refBit, playedBit, idleBit,
      challengeBit, aliceBit, bobBit, Fin.forall_fin_two, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, pauli1_zero, pauli1Conj_zero, Matrix.one_apply]
    fin_cases r1 <;> fin_cases r2 <;> fin_cases a1 <;> fin_cases a2 <;>
      simp [Fin.sum_univ_two]

private theorem rawB_projP {dA dB : ℕ} (x : Fin 4) (m : Fin 16)
    (hm : m.val &&& allowedB x = m.val) :
    (refOp m : Matrix (Idx dA dB) (Idx dA dB) ℂ) * respOp 1 (regPauli m) * projP (chalOfFin x) =
      projP (chalOfFin x) := by
  have hslot0 : (chalOfFin x).1 = 0 → slot0 m = 0 := by
    fin_cases x <;> fin_cases m <;> simp_all [chalOfFin, allowedB, slot0]
  have hslot1 : (chalOfFin x).2 = 0 → slot1 m = 0 := by
    fin_cases x <;> fin_cases m <;> simp_all [chalOfFin, allowedB, slot1]
  let P : Matrix (Idx dA dB) (Idx dA dB) ℂ := fun i k =>
    pauli1Conj (slot0 m) i.1.1 k.1.1 * pauli1Conj (slot1 m) i.1.2 k.1.2 *
    pauli1 (slot0 m) i.2.2.1 k.2.2.1 * pauli1 (slot1 m) i.2.2.2.1 k.2.2.2.1 *
    (if i.2.1 = k.2.1 ∧ i.2.2.2.2 = k.2.2.2.2 then 1 else 0)
  have hprod : (refOp m : Matrix (Idx dA dB) (Idx dA dB) ℂ) * respOp 1 (regPauli m) = P := by
    ext ⟨⟨r1, r2⟩, a, ⟨b1, b2, eB⟩⟩ ⟨⟨r1', r2'⟩, a', ⟨b1', b2', eB'⟩⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (r1', r2')]
    · rw [Finset.sum_eq_single (a, (b1, b2, eB))]
      · simp only [P, refOp, respOp, regPauli, Matrix.one_apply, ↓reduceIte, mul_one, one_mul]
        by_cases ha : a = a' <;> by_cases he : eB = eB' <;> simp [ha, he] <;> ring
      · intro p _ hp; simp [refOp, Ne.symm hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; refine Finset.sum_eq_zero fun p _ => ?_; simp [respOp, hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hprod]
  ext ⟨⟨r1, r2⟩, ⟨a1, a2, eA⟩, ⟨b1, b2, eB⟩⟩ ⟨⟨r1', r2'⟩, ⟨a1', a2', eA'⟩, ⟨b1', b2', eB'⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ s : Fin 2 × Fin 2,
      (∑ p : Reg dA × Reg dB,
        P ((r1, r2), (a1, a2, eA), (b1, b2, eB)) (s, p) *
        projP (chalOfFin x) (s, p) ((r1', r2'), (a1', a2', eA'), (b1', b2', eB'))) =
      ∑ qb1 : Fin 2, ∑ qb2 : Fin 2,
        (pauli1Conj (slot0 m) r1 s.1 * pauli1Conj (slot1 m) r2 s.2 *
         pauli1 (slot0 m) b1 qb1 * pauli1 (slot1 m) b2 qb2) *
        projP (chalOfFin x) (s, (a1, a2, eA), (qb1, qb2, eB))
          ((r1', r2'), (a1', a2', eA'), (b1', b2', eB')) := by
    intro s
    simp only [P]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (a1, a2, eA)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun qb1 _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun qb2 _ => ?_
      rw [Finset.sum_eq_single eB]
      · simp
      · intro e2 _ he2; simp [Ne.symm he2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p1 _ hp1
      refine Finset.sum_eq_zero fun p2 _ => ?_; simp [Ne.symm hp1]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Fintype.sum_prod_type]
  have hc0 : chalOfFin ⟨0, by decide⟩ = (0, 0) := rfl
  have hc1 : chalOfFin ⟨1, by decide⟩ = (0, 1) := rfl
  have hc2 : chalOfFin ⟨2, by decide⟩ = (1, 0) := rfl
  have hc3 : chalOfFin ⟨3, by decide⟩ = (1, 1) := rfl
  fin_cases x
  · -- x = 0: (0, 0), slot0 m = slot1 m = 0
    have hs0 : slot0 m = 0 := hslot0 rfl
    have hs1 : slot1 m = 0 := hslot1 rfl
    rw [hc0, hs0, hs1]
    simp only [projP, Fin.prod_univ_two, refBit, playedBit, idleBit,
      challengeBit, aliceBit, bobBit, Fin.forall_fin_two, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, pauli1_zero, pauli1Conj_zero, Matrix.one_apply]
    fin_cases r1 <;> fin_cases r2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [Fin.sum_univ_two]
  · -- x = 1: (0, 1), Bob plays qubit 1; slot0 m = 0
    have hs0 : slot0 m = 0 := hslot0 rfl
    rw [hc1, hs0]
    simp only [projP, Fin.prod_univ_two, refBit, playedBit, idleBit,
      challengeBit, aliceBit, bobBit, Fin.forall_fin_two, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, pauli1_zero, pauli1Conj_zero, Matrix.one_apply]
    rw [← pauli_bell_stab (slot1 m) r2 b2 r2' b2']
    fin_cases r1 <;> fin_cases b1 <;>
      simp [Fin.sum_univ_two] <;> ring
  · -- x = 2: (1, 0), Bob plays qubit 0; slot1 m = 0
    have hs1 : slot1 m = 0 := hslot1 rfl
    rw [hc2, hs1]
    simp only [projP, Fin.prod_univ_two, refBit, playedBit, idleBit,
      challengeBit, aliceBit, bobBit, Fin.forall_fin_two, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, pauli1_zero, pauli1Conj_zero, Matrix.one_apply]
    rw [← pauli_bell_stab (slot0 m) r1 b1 r1' b1']
    fin_cases r2 <;> fin_cases b2 <;>
      simp [Fin.sum_univ_two] <;> ring
  · -- x = 3: (1, 1), Bob plays both qubits
    rw [hc3]
    simp only [projP, Fin.prod_univ_two, refBit, playedBit, idleBit,
      challengeBit, aliceBit, bobBit, Fin.forall_fin_two, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide]
    rw [← pauli_bell_stab (slot0 m) r1 b1 r1' b1', ← pauli_bell_stab (slot1 m) r2 b2 r2' b2']
    simp only [Fin.sum_univ_two]; ring

theorem opA_bellProj {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (x : Fin 4) (m : Fin 16) (hm : m.val &&& allowedA x = m.val) :
    opA U x m * bellProj U V x = bellProj U V x := by
  have hu : U (chalOfFin x) * (U (chalOfFin x))ᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp (hU (chalOfFin x))
    rwa [star_eq_conjTranspose] at this
  have hv : (V (chalOfFin x))ᴴ * V (chalOfFin x) = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp (hV (chalOfFin x))
    rwa [star_eq_conjTranspose] at this
  unfold opA bellProj
  set Ux := U (chalOfFin x)
  set Vx := V (chalOfFin x)
  calc refOp m * respOp (Uxᴴ * regPauli m * Ux) 1 * ((respOp Ux Vx)ᴴ * projP (chalOfFin x) * respOp Ux Vx)
      = refOp m * (respOp (Uxᴴ * regPauli m * Ux) 1 * respOp Uxᴴ Vxᴴ) * projP (chalOfFin x) * respOp Ux Vx := by
        rw [respOp_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = refOp m * (respOp Uxᴴ Vxᴴ * respOp (regPauli m) 1) * projP (chalOfFin x) * respOp Ux Vx := by
        rw [respOp_mul, respOp_mul, Matrix.one_mul, Matrix.mul_one]
        congr 4
        calc Uxᴴ * regPauli m * Ux * Uxᴴ = Uxᴴ * regPauli m * (Ux * Uxᴴ) := by simp only [Matrix.mul_assoc]
          _ = Uxᴴ * regPauli m := by rw [hu, Matrix.mul_one]
    _ = respOp Uxᴴ Vxᴴ * (refOp m * respOp (regPauli m) 1 * projP (chalOfFin x)) * respOp Ux Vx := by
        rw [← Matrix.mul_assoc (refOp m), refOp_mul_respOp_comm]; simp only [Matrix.mul_assoc]
    _ = (respOp Ux Vx)ᴴ * projP (chalOfFin x) * respOp Ux Vx := by
        rw [rawA_projP x m hm, respOp_conjTranspose]

theorem opB_bellProj {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (x : Fin 4) (m : Fin 16) (hm : m.val &&& allowedB x = m.val) :
    opB V x m * bellProj U V x = bellProj U V x := by
  have hv : V (chalOfFin x) * (V (chalOfFin x))ᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp (hV (chalOfFin x))
    rwa [star_eq_conjTranspose] at this
  unfold opB bellProj
  set Ux := U (chalOfFin x)
  set Vx := V (chalOfFin x)
  calc refOp m * respOp 1 (Vxᴴ * regPauli m * Vx) * ((respOp Ux Vx)ᴴ * projP (chalOfFin x) * respOp Ux Vx)
      = refOp m * (respOp 1 (Vxᴴ * regPauli m * Vx) * respOp Uxᴴ Vxᴴ) * projP (chalOfFin x) * respOp Ux Vx := by
        rw [respOp_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = refOp m * (respOp Uxᴴ Vxᴴ * respOp 1 (regPauli m)) * projP (chalOfFin x) * respOp Ux Vx := by
        rw [respOp_mul, respOp_mul, Matrix.one_mul, Matrix.mul_one]
        congr 4
        calc Vxᴴ * regPauli m * Vx * Vxᴴ = Vxᴴ * regPauli m * (Vx * Vxᴴ) := by simp only [Matrix.mul_assoc]
          _ = Vxᴴ * regPauli m := by rw [hv, Matrix.mul_one]
    _ = respOp Uxᴴ Vxᴴ * (refOp m * respOp 1 (regPauli m) * projP (chalOfFin x)) * respOp Ux Vx := by
        rw [← Matrix.mul_assoc (refOp m), refOp_mul_respOp_comm]; simp only [Matrix.mul_assoc]
    _ = (respOp Ux Vx)ᴴ * projP (chalOfFin x) * respOp Ux Vx := by
        rw [rawB_projP x m hm, respOp_conjTranspose]

theorem bellProj_herm {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) (x : Fin 4) :
    (bellProj U V x)ᴴ = bellProj U V x := by
  simp only [bellProj, conjTranspose_mul, conjTranspose_conjTranspose,
    (projP_isHermitian (chalOfFin x)).eq, Matrix.mul_assoc]

theorem bellProj_mul_self {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ) (x : Fin 4) :
    bellProj U V x * bellProj U V x = bellProj U V x := by
  have hW : respOp (U (chalOfFin x)) (V (chalOfFin x)) *
      (respOp (U (chalOfFin x)) (V (chalOfFin x)))ᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp (respOp_mem_unitary (hU (chalOfFin x)) (hV (chalOfFin x)))
    rwa [star_eq_conjTranspose] at this
  unfold bellProj
  calc (respOp (U (chalOfFin x)) (V (chalOfFin x)))ᴴ * projP (chalOfFin x) *
        respOp (U (chalOfFin x)) (V (chalOfFin x)) *
        ((respOp (U (chalOfFin x)) (V (chalOfFin x)))ᴴ * projP (chalOfFin x) *
          respOp (U (chalOfFin x)) (V (chalOfFin x)))
      = (respOp (U (chalOfFin x)) (V (chalOfFin x)))ᴴ * projP (chalOfFin x) *
        (respOp (U (chalOfFin x)) (V (chalOfFin x)) * (respOp (U (chalOfFin x)) (V (chalOfFin x)))ᴴ) *
        projP (chalOfFin x) * respOp (U (chalOfFin x)) (V (chalOfFin x)) := by
        simp only [Matrix.mul_assoc]
    _ = (respOp (U (chalOfFin x)) (V (chalOfFin x)))ᴴ * (projP (chalOfFin x) * projP (chalOfFin x)) *
        respOp (U (chalOfFin x)) (V (chalOfFin x)) := by
        rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [projP_mul_self]

theorem bellProj_opA {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (x : Fin 4) (m : Fin 16) (hm : m.val &&& allowedA x = m.val) :
    bellProj U V x * opA U x m = bellProj U V x := by
  have h := congrArg conjTranspose (opA_bellProj hU hV x m hm)
  simpa [conjTranspose_mul, opA_herm, bellProj_herm] using h

theorem bellProj_opB {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (x : Fin 4) (m : Fin 16) (hm : m.val &&& allowedB x = m.val) :
    bellProj U V x * opB V x m = bellProj U V x := by
  have h := congrArg conjTranspose (opB_bellProj hU hV x m hm)
  simpa [conjTranspose_mul, opB_herm, bellProj_herm] using h

end Clone2.SOS
