import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unrestricted Two-Copy Quantum Cloning Game (Unitary Model)

Exact finite-dimensional unitary model matching
`OMA.S_exact_two_copy_quantum_cloning_game` (and arXiv:2608.00930):
arbitrary positive finite private dimensions `dA dB : ℕ`, density matrix `ρ`,
local unitaries `U_x`, `V_x`, Bell projectors `P_x`, and `gameValue`.

Uses the uniform non-dependent free register type
`FreeIdx dA dB := Fin 2 × Fin 2 × Fin dA × Fin dB` for all four challenges.
-/

noncomputable section
namespace Clone2.Physical

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators InnerProductSpace

/-- Challenge pair `x = (x₁, x₂) ∈ {0,1}²`. -/
abbrev Challenge := Fin 2 × Fin 2

/-- Basis index of a player register `(Q₁, Q₂, E)` with private dimension `d`. -/
abbrev Reg (d : ℕ) := Fin 2 × Fin 2 × Fin d

/-- Basis index of the joint system `R₁ R₂`, `A₁ A₂ E_A`, `B₁ B₂ E_B`. -/
abbrev Idx (dA dB : ℕ) := (Fin 2 × Fin 2) × Reg dA × Reg dB

/-- Uniform basis index for the idle qubits and private registers `(q₁, q₂, eA, eB)`
    at every challenge `x ∈ {0, 1}²`. -/
abbrev FreeIdx (dA dB : ℕ) := Fin 2 × Fin 2 × Fin dA × Fin dB

/-- Referee qubit `R_j` (`j = 0` is `R₁`, `j = 1` is `R₂`). -/
def refBit {dA dB : ℕ} (j : Fin 2) (i : Idx dA dB) : Fin 2 :=
  if j = 0 then i.1.1 else i.1.2

/-- Alice qubit `A_j`. -/
def aliceBit {dA dB : ℕ} (j : Fin 2) (i : Idx dA dB) : Fin 2 :=
  if j = 0 then i.2.1.1 else i.2.1.2.1

/-- Bob qubit `B_j`. -/
def bobBit {dA dB : ℕ} (j : Fin 2) (i : Idx dA dB) : Fin 2 :=
  if j = 0 then i.2.2.1 else i.2.2.2.1

/-- Challenge bit `x_j`. -/
def challengeBit (x : Challenge) (j : Fin 2) : Fin 2 :=
  if j = 0 then x.1 else x.2

/-- Tested qubit `Q_{x_j, j}`. -/
def playedBit {dA dB : ℕ} (x : Challenge) (j : Fin 2) (i : Idx dA dB) : Fin 2 :=
  if challengeBit x j = 0 then aliceBit j i else bobBit j i

/-- Untested qubit `Q_{1 - x_j, j}`. -/
def idleBit {dA dB : ℕ} (x : Challenge) (j : Fin 2) (i : Idx dA dB) : Fin 2 :=
  if challengeBit x j = 0 then bobBit j i else aliceBit j i

/-- Entry of `|Φ+⟩⟨Φ+|` at `((r, q), (r', q'))`. -/
def phiPlus (r q r' q' : Fin 2) : ℂ :=
  if r = q ∧ r' = q' then 1 / 2 else 0

/-- Bell projector `P_x` matching `OMA.S_exact_two_copy_quantum_cloning_game.projP`. -/
def projP {dA dB : ℕ} (x : Challenge) : Matrix (Idx dA dB) (Idx dA dB) ℂ :=
  fun i k =>
    (∏ j : Fin 2, phiPlus (refBit j i) (playedBit x j i) (refBit j k) (playedBit x j k)) *
      (if (∀ j : Fin 2, idleBit x j i = idleBit x j k) ∧ i.2.1.2.2 = k.2.1.2.2 ∧
          i.2.2.2.2 = k.2.2.2.2 then 1 else 0)

/-- Response operator `I_{R₁ R₂} ⊗ U ⊗ V`. -/
def respOp {dA dB : ℕ} (U : Matrix (Reg dA) (Reg dA) ℂ)
    (V : Matrix (Reg dB) (Reg dB) ℂ) : Matrix (Idx dA dB) (Idx dA dB) ℂ :=
  fun i k => (if i.1 = k.1 then 1 else 0) * U i.2.1 k.2.1 * V i.2.2 k.2.2

/-- Winning probability averaged over the four challenges. -/
def gameValue {dA dB : ℕ} (ρ : Matrix (Idx dA dB) (Idx dA dB) ℂ)
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) : ℂ :=
  (1 / 4) * ∑ x : Challenge,
    (projP x * respOp (U x) (V x) * ρ * (respOp (U x) (V x))ᴴ).trace

/-- Payoff observable `∑_x W_xᴴ P_x W_x / 4`. -/
def payoffOp {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) : Matrix (Idx dA dB) (Idx dA dB) ℂ :=
  (1 / 4 : ℂ) • ∑ x : Challenge, (respOp (U x) (V x))ᴴ * projP x * respOp (U x) (V x)

/-- Rank-one density matrix `|ψ⟩⟨ψ|` associated to a vector `ψ`. -/
def pureMat {K : Type*} (ψ : EuclideanSpace ℂ K) : Matrix K K ℂ :=
  fun i j => ψ i * star (ψ j)

/-- Set of all real winning probabilities attained by finite-dimensional unitary strategies. -/
def gameScores : Set ℝ :=
  { p | ∃ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
          (ρ : Matrix (Idx dA dB) (Idx dA dB) ℂ) (_ : ρ.PosSemidef) (_ : ρ.trace = 1)
          (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
          (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
          (_ : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
          (_ : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ),
          p = (gameValue ρ U V).re }

/-- Exact supremum value `ω₂` of the unrestricted two-copy cloning game. -/
def omega2 : ℝ := sSup gameScores

/-- Universal upper bound assertion `ω₂ ≤ (4 + s) / 16` in strategy form. -/
def gameBound (s : ℝ) : Prop :=
  ∀ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
    (ρ : Matrix (Idx dA dB) (Idx dA dB) ℂ) (_ : ρ.PosSemidef) (_ : ρ.trace = 1)
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (_ : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (_ : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ),
    (gameValue ρ U V).re ≤ (4 + s) / 16

/-! ### Basic properties of `respOp` -/

theorem respOp_one {dA dB : ℕ} :
    respOp (1 : Matrix (Reg dA) (Reg dA) ℂ) (1 : Matrix (Reg dB) (Reg dB) ℂ) = 1 := by
  ext ⟨r, a, b⟩ ⟨r', a', b'⟩
  simp only [respOp, Matrix.one_apply, Prod.mk.injEq]
  by_cases hr : r = r' <;> by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [hr, ha, hb]

theorem respOp_conjTranspose {dA dB : ℕ}
    (U : Matrix (Reg dA) (Reg dA) ℂ) (V : Matrix (Reg dB) (Reg dB) ℂ) :
    (respOp U V)ᴴ = respOp Uᴴ Vᴴ := by
  ext ⟨r, a, b⟩ ⟨r', a', b'⟩
  simp only [respOp, conjTranspose_apply, star_mul', apply_ite star, star_one, star_zero]
  by_cases hr : r = r' <;> simp [hr, eq_comm]

theorem respOp_mul {dA dB : ℕ}
    (U₁ U₂ : Matrix (Reg dA) (Reg dA) ℂ) (V₁ V₂ : Matrix (Reg dB) (Reg dB) ℂ) :
    respOp U₁ V₁ * respOp U₂ V₂ = respOp (U₁ * U₂) (V₁ * V₂) := by
  ext ⟨r, a, b⟩ ⟨r', a', b'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hr : ∀ s : Fin 2 × Fin 2,
      (∑ p : Reg dA × Reg dB,
        respOp U₁ V₁ (r, a, b) (s, p) * respOp U₂ V₂ (s, p) (r', a', b')) =
      (if r = s ∧ s = r' then (1 : ℂ) else 0) * ((U₁ * U₂) a a' * (V₁ * V₂) b b') := by
    intro s
    rw [Fintype.sum_prod_type]
    by_cases h1 : r = s <;> by_cases h2 : s = r'
    · subst h1; subst h2
      simp only [respOp, Matrix.mul_apply, ↓reduceIte, one_mul, and_self]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    · simp only [respOp, h1, h2, ↓reduceIte, zero_mul, mul_zero, and_false, Finset.sum_const_zero]
    · subst h2; simp only [respOp, h1, ↓reduceIte, zero_mul, false_and, Finset.sum_const_zero]
    · simp only [respOp, h1, h2, ↓reduceIte, zero_mul, mul_zero, and_false, Finset.sum_const_zero]
  simp_rw [hr, ← Finset.sum_mul]
  have hsum : (∑ s : Fin 2 × Fin 2, if r = s ∧ s = r' then (1 : ℂ) else 0) =
      if r = r' then 1 else 0 := by
    by_cases h : r = r'
    · subst h
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hs; simp [hs]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : r = s
      · subst h1; simp [h]
      · simp [h1]
  rw [hsum, respOp]; ring

theorem respOp_mem_unitary {dA dB : ℕ}
    {U : Matrix (Reg dA) (Reg dA) ℂ} {V : Matrix (Reg dB) (Reg dB) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Reg dA) ℂ) (hV : V ∈ Matrix.unitaryGroup (Reg dB) ℂ) :
    respOp U V ∈ Matrix.unitaryGroup (Idx dA dB) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU hV ⊢
  rw [star_eq_conjTranspose] at hU hV ⊢
  rw [respOp_conjTranspose, respOp_mul, hU, hV, respOp_one]

/-! ### Unnormalized Bell-insertion matrices `K x` and `C_mat U V x` -/

/-- Bell-pair insertion embedding `(x, (r₁, r₂), (q₁, q₂, eA, eB)) ↦ joint index`.
    Convention for `(q₁, q₂)`:
    - `(0, 0)`: `(b₁, b₂)` (both idle qubits on Bob)
    - `(1, 1)`: `(a₁, a₂)` (both idle qubits on Alice)
    - `(0, 1)`: `(a₂, b₁)` (Alice's idle `A₂`, Bob's idle `B₁`)
    - `(1, 0)`: `(a₁, b₂)` (Alice's idle `A₁`, Bob's idle `B₂`) -/
def insEmb {dA dB : ℕ} (x : Challenge) (r : Fin 2 × Fin 2) (f : FreeIdx dA dB) : Idx dA dB :=
  let (r₁, r₂) := r
  let (q₁, q₂, eA, eB) := f
  if x.1 = 0 then
    if x.2 = 0 then ((r₁, r₂), (r₁, r₂, eA), (q₁, q₂, eB))
    else ((r₁, r₂), (r₁, q₁, eA), (q₂, r₂, eB))
  else
    if x.2 = 0 then ((r₁, r₂), (q₁, r₂, eA), (r₁, q₂, eB))
    else ((r₁, r₂), (q₁, q₂, eA), (r₁, r₂, eB))

/-- Extract `(idle₁, idle₂, eA, eB)` from a joint index. -/
def insProj {dA dB : ℕ} (x : Challenge) (i : Idx dA dB) : FreeIdx dA dB :=
  if x.1 = 0 then
    if x.2 = 0 then (i.2.2.1, i.2.2.2.1, i.2.1.2.2, i.2.2.2.2)
    else (i.2.1.2.1, i.2.2.1, i.2.1.2.2, i.2.2.2.2)
  else
    if x.2 = 0 then (i.2.1.1, i.2.2.2.1, i.2.1.2.2, i.2.2.2.2)
    else (i.2.1.1, i.2.1.2.1, i.2.1.2.2, i.2.2.2.2)

/-- Whether both referee qubits agree with the tested player qubits. -/
def bellMatch {dA dB : ℕ} (x : Challenge) (i : Idx dA dB) : Prop :=
  ∀ j : Fin 2, refBit j i = playedBit x j i

instance instDecidableBellMatch {dA dB : ℕ} (x : Challenge) (i : Idx dA dB) :
    Decidable (bellMatch x i) := by unfold bellMatch; infer_instance

/-- Unnormalized double Bell-insertion matrix `K x`. -/
def insK {dA dB : ℕ} (x : Challenge) : Matrix (Idx dA dB) (FreeIdx dA dB) ℂ :=
  fun i f => if i = insEmb x i.1 f then 1 else 0

theorem insEmb_fst {dA dB : ℕ} (x : Challenge) (r : Fin 2 × Fin 2) (f : FreeIdx dA dB) :
    (insEmb x r f).1 = r := by
  rcases r with ⟨r₁, r₂⟩; rcases f with ⟨q₁, q₂, eA, eB⟩
  unfold insEmb; split_ifs <;> rfl

theorem insEmb_inj {dA dB : ℕ} (x : Challenge) (r : Fin 2 × Fin 2) :
    Function.Injective (insEmb (dA := dA) (dB := dB) x r) := by
  rintro ⟨q₁, q₂, eA, eB⟩ ⟨q₁', q₂', eA', eB'⟩ h
  rcases x with ⟨x1, x2⟩; rcases r with ⟨r₁, r₂⟩
  fin_cases x1 <;> fin_cases x2 <;> simp only [insEmb, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    ↓reduceIte, one_ne_zero, Prod.mk.injEq] at h ⊢ <;> tauto

theorem insK_eq_indicator {dA dB : ℕ} (x : Challenge) (i : Idx dA dB) (f : FreeIdx dA dB) :
    insK x i f = if bellMatch x i ∧ insProj x i = f then 1 else 0 := by
  rcases x with ⟨x1, x2⟩
  rcases i with ⟨⟨r₁, r₂⟩, ⟨a₁, a₂, eA⟩, ⟨b₁, b₂, eB⟩⟩
  rcases f with ⟨q₁, q₂, eA', eB'⟩
  fin_cases x1 <;> fin_cases x2 <;>
    (simp only [insK, insEmb, bellMatch, insProj, Fin.forall_fin_two, refBit, playedBit,
      challengeBit, aliceBit, bobBit, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, one_ne_zero, Prod.mk.injEq, true_and];
     congr 1; exact propext (by tauto))

theorem insK_conjTranspose_mul {dA dB : ℕ} (x : Challenge) :
    (insK (dA := dA) (dB := dB) x)ᴴ * insK x =
      (4 : ℂ) • (1 : Matrix (FreeIdx dA dB) (FreeIdx dA dB) ℂ) := by
  ext f g
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hrow : ∀ r : Fin 2 × Fin 2,
      (∑ p : Reg dA × Reg dB, (insK x)ᴴ f (r, p) * insK x (r, p) g) =
      if f = g then 1 else 0 := by
    intro r
    rw [Finset.sum_eq_single (insEmb x r f).2]
    · have heq : (r, (insEmb x r f).2) = insEmb x r f := Prod.ext (insEmb_fst x r f).symm rfl
      simp only [conjTranspose_apply, insK, star_one, heq, insEmb_fst,
        ↓reduceIte, one_mul, (insEmb_inj x r).eq_iff]
    · intro p _ hp
      have hne : (r, p) ≠ insEmb x r f := fun h => hp (congrArg Prod.snd h)
      simp [conjTranspose_apply, insK, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hrow]
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  by_cases hfg : f = g <;> simp [hfg]

theorem insK_mul_conjTranspose {dA dB : ℕ} (x : Challenge) :
    insK (dA := dA) (dB := dB) x * (insK x)ᴴ = (4 : ℂ) • projP x := by
  ext i k
  rw [Matrix.mul_apply]
  have hrewrite : ∀ f : FreeIdx dA dB,
      insK x i f * (insK x)ᴴ f k =
      (if bellMatch x i ∧ insProj x i = f then (1 : ℂ) else 0) *
      (if bellMatch x k ∧ insProj x k = f then 1 else 0) := fun f => by
    rw [conjTranspose_apply, insK_eq_indicator, insK_eq_indicator, apply_ite star, star_one, star_zero]
  simp_rw [hrewrite]
  rw [Finset.sum_eq_single (insProj x i)]
  · have hproj_eq :
        ((∀ j : Fin 2, idleBit x j i = idleBit x j k) ∧ i.2.1.2.2 = k.2.1.2.2 ∧
          i.2.2.2.2 = k.2.2.2.2) ↔ insProj x i = insProj x k := by
      rcases x with ⟨x1, x2⟩
      rcases i with ⟨⟨r₁, r₂⟩, ⟨a₁, a₂, eA⟩, ⟨b₁, b₂, eB⟩⟩
      rcases k with ⟨⟨r₁', r₂'⟩, ⟨a₁', a₂', eA'⟩, ⟨b₁', b₂', eB'⟩⟩
      fin_cases x1 <;> fin_cases x2 <;>
        (simp [insProj, idleBit, challengeBit, aliceBit, bobBit, Fin.forall_fin_two, and_assoc];
         try tauto)
    have hprod_eq : (4 : ℂ) * projP x i k =
        if bellMatch x i ∧ bellMatch x k ∧ insProj x i = insProj x k then 1 else 0 := by
      simp only [projP, Fin.prod_univ_two, phiPlus, hproj_eq]
      by_cases hi0 : refBit 0 i = playedBit x 0 i <;>
        by_cases hi1 : refBit 1 i = playedBit x 1 i <;>
        by_cases hk0 : refBit 0 k = playedBit x 0 k <;>
        by_cases hk1 : refBit 1 k = playedBit x 1 k <;>
        by_cases hp : insProj x i = insProj x k <;>
        simp [bellMatch, Fin.forall_fin_two, hi0, hi1, hk0, hk1, hp] <;> norm_num
    rw [Matrix.smul_apply, smul_eq_mul, hprod_eq]
    by_cases hi : bellMatch x i <;> by_cases hk : bellMatch x k <;>
      by_cases hp : insProj x i = insProj x k <;> simp [hi, hk, hp, eq_comm]
  · intro f _ hf; rw [if_neg (fun h => hf h.2.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem projP_isHermitian {dA dB : ℕ} (x : Challenge) :
    (projP (dA := dA) (dB := dB) x).IsHermitian := by
  have h := congrArg conjTranspose (insK_mul_conjTranspose (dA := dA) (dB := dB) x)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
      show star (4 : ℂ) = 4 by norm_num] at h
  exact smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0) (h.symm.trans (insK_mul_conjTranspose x))

theorem projP_mul_self {dA dB : ℕ} (x : Challenge) :
    projP (dA := dA) (dB := dB) x * projP x = projP x := by
  have h1 := insK_mul_conjTranspose (dA := dA) (dB := dB) x
  have h2 := insK_conjTranspose_mul (dA := dA) (dB := dB) x
  have h3 : ((4 : ℂ) • projP (dA := dA) (dB := dB) x) * ((4 : ℂ) • projP x) =
      (16 : ℂ) • projP x := by
    rw [← h1]
    calc insK x * (insK x)ᴴ * (insK x * (insK x)ᴴ)
        = insK x * ((insK x)ᴴ * insK x) * (insK x)ᴴ := by simp only [Matrix.mul_assoc]
      _ = insK x * ((4 : ℂ) • (1 : Matrix (FreeIdx dA dB) (FreeIdx dA dB) ℂ)) * (insK x)ᴴ := by rw [h2]
      _ = (4 : ℂ) • (insK x * (insK x)ᴴ) := by simp
      _ = (16 : ℂ) • projP x := by rw [h1, smul_smul]; norm_num
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h3
  exact smul_right_injective _ (by norm_num : (16 : ℂ) ≠ 0)
    (by simpa [show (4 : ℂ) * 4 = 16 by norm_num] using h3)

/-- Pulled-back unnormalized Bell insertion `C_x = W_xᴴ K_x`. -/
def Cmat {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (x : Challenge) : Matrix (Idx dA dB) (FreeIdx dA dB) ℂ :=
  (respOp (U x) (V x))ᴴ * insK x

theorem Cmat_conjTranspose_mul_self {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (x : Challenge) :
    (Cmat U V x)ᴴ * Cmat U V x =
      (4 : ℂ) • (1 : Matrix (FreeIdx dA dB) (FreeIdx dA dB) ℂ) := by
  unfold Cmat
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hW : respOp (U x) (V x) * (respOp (U x) (V x))ᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp (respOp_mem_unitary (hU x) (hV x))
    rwa [star_eq_conjTranspose] at this
  have hassoc : (insK x)ᴴ * respOp (U x) (V x) * ((respOp (U x) (V x))ᴴ * insK x) =
      (insK x)ᴴ * (respOp (U x) (V x) * (respOp (U x) (V x))ᴴ) * insK x := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hW, Matrix.mul_one]
  exact insK_conjTranspose_mul x

theorem Cmat_mul_conjTranspose_self {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (x : Challenge) :
    Cmat U V x * (Cmat U V x)ᴴ =
      (4 : ℂ) • ((respOp (U x) (V x))ᴴ * projP x * respOp (U x) (V x)) := by
  unfold Cmat
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hassoc : (respOp (U x) (V x))ᴴ * insK (dA := dA) (dB := dB) x *
        ((insK (dA := dA) (dB := dB) x)ᴴ * respOp (U x) (V x)) =
      (respOp (U x) (V x))ᴴ * (insK (dA := dA) (dB := dB) x *
        (insK (dA := dA) (dB := dB) x)ᴴ) * respOp (U x) (V x) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, insK_mul_conjTranspose]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

theorem sum_Cmat_outer {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    ∑ x : Challenge, Cmat U V x * (Cmat U V x)ᴴ = (16 : ℂ) • payoffOp U V := by
  simp_rw [Cmat_mul_conjTranspose_self, ← Finset.smul_sum, payoffOp, smul_smul]; norm_num

private theorem trace_conj_mul {K : Type*} [Fintype K] [DecidableEq K]
    (P W ρ : Matrix K K ℂ) :
    (P * W * ρ * Wᴴ).trace = (ρ * (Wᴴ * P * W)).trace := by
  rw [Matrix.trace_mul_comm (P * W * ρ) Wᴴ]
  have h : Wᴴ * (P * W * ρ) = (Wᴴ * P * W) * ρ := by simp only [Matrix.mul_assoc]
  rw [h]
  exact Matrix.trace_mul_comm (Wᴴ * P * W) ρ

theorem gameValue_eq_trace_payoff {dA dB : ℕ}
    (ρ : Matrix (Idx dA dB) (Idx dA dB) ℂ)
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    gameValue ρ U V = (ρ * payoffOp U V).trace := by
  unfold gameValue payoffOp
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
  exact congrArg ((1 / 4 : ℂ) * ·)
    (Finset.sum_congr rfl fun x _ => trace_conj_mul (projP x) (respOp (U x) (V x)) ρ)

theorem payoffOp_isHermitian {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    (payoffOp U V).IsHermitian := by
  unfold payoffOp Matrix.IsHermitian
  rw [conjTranspose_smul, show star (1 / 4 : ℂ) = 1 / 4 by norm_num, conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (projP_isHermitian x).eq, Matrix.mul_assoc]

theorem payoffOp_posSemidef {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    (payoffOp U V).PosSemidef := by
  have h : (16 : ℂ) • payoffOp U V = ∑ x : Challenge, Cmat U V x * (Cmat U V x)ᴴ :=
    (sum_Cmat_outer U V).symm
  have hps : ((16 : ℂ) • payoffOp U V).PosSemidef := by
    rw [h]
    exact Finset.sum_induction _ _ (fun _ _ => Matrix.PosSemidef.add) Matrix.PosSemidef.zero
      fun x _ => posSemidef_self_mul_conjTranspose (Cmat U V x)
  have h16 : ((1 / 16 : ℝ) • ((16 : ℂ) • payoffOp U V)).PosSemidef :=
    hps.smul (by norm_num : (0 : ℝ) ≤ 1 / 16)
  convert h16 using 1
  ext i j; simp [Complex.real_smul]

theorem gameValue_pure {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Idx dA dB))
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    (gameValue (pureMat ψ) U V).re = (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re := by
  rw [gameValue_eq_trace_payoff]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureMat,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
    Matrix.mulVec, Finset.sum_mul, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem gameScores_nonempty : gameScores.Nonempty := by
  refine ⟨(gameValue (pureMat (EuclideanSpace.single (((0, 0), (0, 0, 0), (0, 0, 0)) : Idx 1 1) 1))
    (fun _ => 1) (fun _ => 1)).re,
    1, 1, by norm_num, by norm_num, _, ?_, ?_, fun _ => 1, fun _ => 1,
    fun _ => one_mem _, fun _ => one_mem _, rfl⟩
  · let M : Matrix (Idx 1 1) Unit ℂ := fun i _ =>
      EuclideanSpace.single (((0, 0), (0, 0, 0), (0, 0, 0)) : Idx 1 1) (1 : ℂ) i
    have hM : pureMat (EuclideanSpace.single (((0, 0), (0, 0, 0), (0, 0, 0)) : Idx 1 1) (1 : ℂ)) =
        M * Mᴴ := by
      ext i j; rw [Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply]; rfl
    rw [hM]; exact posSemidef_self_mul_conjTranspose M
  · simp [Matrix.trace, Matrix.diag, pureMat]

theorem payoffOp_le_one {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) :
    (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re ≤ ‖ψ‖ ^ 2 := by
  have hterm : ∀ x : Challenge,
      (⟪ψ, ((respOp (U x) (V x))ᴴ * projP x * respOp (U x) (V x)).toEuclideanLin ψ⟫_ℂ).re ≤
        ‖ψ‖ ^ 2 := by
    intro x
    let Q : Matrix (Idx dA dB) (Idx dA dB) ℂ :=
      (respOp (U x) (V x))ᴴ * projP x * respOp (U x) (V x)
    have hQh : Qᴴ = Q := by
      simp only [Q, conjTranspose_mul, conjTranspose_conjTranspose,
        (projP_isHermitian x).eq, Matrix.mul_assoc]
    have hW : respOp (U x) (V x) * (respOp (U x) (V x))ᴴ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp (respOp_mem_unitary (hU x) (hV x))
      rwa [star_eq_conjTranspose] at this
    have hQ2 : Q * Q = Q := by
      simp only [Q]
      calc (respOp (U x) (V x))ᴴ * projP x * respOp (U x) (V x) *
            ((respOp (U x) (V x))ᴴ * projP x * respOp (U x) (V x))
          = (respOp (U x) (V x))ᴴ * projP x *
            (respOp (U x) (V x) * (respOp (U x) (V x))ᴴ) * projP x * respOp (U x) (V x) := by
            simp only [Matrix.mul_assoc]
        _ = (respOp (U x) (V x))ᴴ * (projP x * projP x) * respOp (U x) (V x) := by
            rw [hW]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Q := by rw [projP_mul_self]
    have h1Q : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
      rw [conjTranspose_sub, conjTranspose_one, hQh, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQ2, Matrix.one_mul, sub_self, sub_zero]
    have hps : (1 - Q).PosSemidef := by
      rw [← h1Q]; exact posSemidef_conjTranspose_mul_self (1 - Q)
    have hnn : 0 ≤ (⟪ψ, (1 - Q).toEuclideanLin ψ⟫_ℂ).re := by
      have h1 := Complex.re_le_re (hps.dotProduct_mulVec_nonneg ψ.ofLp)
      rw [dotProduct_comm] at h1
      simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
        Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] using h1
    have hsub : (⟪ψ, (1 - Q).toEuclideanLin ψ⟫_ℂ).re =
        ‖ψ‖ ^ 2 - (⟪ψ, Q.toEuclideanLin ψ⟫_ℂ).re := by
      rw [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right,
          Complex.sub_re, inner_self_eq_norm_sq_to_K]
      norm_cast
    linarith
  have hsum : (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re =
      (1 / 4 : ℝ) * ∑ x : Challenge,
        (⟪ψ, ((respOp (U x) (V x))ᴴ * projP x * respOp (U x) (V x)).toEuclideanLin ψ⟫_ℂ).re := by
    unfold payoffOp
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      inner_smul_right, inner_sum, Complex.mul_re, Complex.re_sum]
    norm_num
  rw [hsum]
  have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul] at hs
  push_cast at hs
  linarith

theorem pureMat_posSemidef {K : Type*} [Fintype K] (ψ : EuclideanSpace ℂ K) :
    (pureMat ψ).PosSemidef := by
  let M : Matrix K Unit ℂ := fun i _ => ψ i
  have hM : pureMat ψ = M * Mᴴ := by
    ext i j; rw [Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply]; rfl
  rw [hM]; exact posSemidef_self_mul_conjTranspose M

theorem pureMat_trace {K : Type*} [Fintype K] (ψ : EuclideanSpace ℂ K) :
    (pureMat ψ).trace = (‖ψ‖ ^ 2 : ℂ) := by
  have h1 : (‖ψ‖ ^ 2 : ℂ) = ⟪ψ, ψ⟫_ℂ := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, pureMat, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Pi.star_apply, mul_comm]

/-- Pure-state reduction: a bound on all density matrices is equivalent to the same
    bound on all unit pure states. -/
theorem gameBound_iff_pure (s : ℝ) :
    gameBound s ↔
      ∀ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
        (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
        (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
        (_ : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
        (_ : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
        (ψ : EuclideanSpace ℂ (Idx dA dB)), ‖ψ‖ = 1 →
        (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re ≤ (4 + s) / 16 := by
  constructor
  · intro h dA dB hdA hdB U V hU hV ψ hψ
    have h1 := h dA dB hdA hdB (pureMat ψ) (pureMat_posSemidef ψ)
      (by rw [pureMat_trace, hψ]; norm_num) U V hU hV
    rwa [gameValue_pure] at h1
  · intro h dA dB hdA hdB ρ hρ htr U V hU hV
    have hspec := hρ.isHermitian.spectral_theorem
    let b := hρ.isHermitian.eigenvectorBasis
    let lam := hρ.isHermitian.eigenvalues
    have hlam_nn : ∀ i, 0 ≤ lam i := fun i => hρ.eigenvalues_nonneg i
    have htr_re : ∑ i : Idx dA dB, lam i = 1 := by
      have h1 := hρ.isHermitian.trace_eq_sum_eigenvalues
      rw [htr] at h1
      simpa using (congrArg Complex.re h1).symm
    have hgv : (gameValue ρ U V).re =
        ∑ i : Idx dA dB, lam i * (⟪b i, (payoffOp U V).toEuclideanLin (b i)⟫_ℂ).re := by
      rw [gameValue_eq_trace_payoff]
      have hρ_eq : ρ = ∑ i : Idx dA dB, (lam i : ℝ) • pureMat (b i) := by
        ext p q
        have := congrArg (fun M : Matrix (Idx dA dB) (Idx dA dB) ℂ => M p q) hspec
        simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, pureMat]
        rw [this]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply,
          Unitary.conjStarAlgAut_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
          Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        refine Finset.sum_congr rfl fun i _ => by simp only [b, lam]; ring
      rw [hρ_eq, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have := gameValue_pure (b i) U V
      rwa [gameValue_eq_trace_payoff] at this
    rw [hgv]
    calc ∑ i : Idx dA dB, lam i * (⟪b i, (payoffOp U V).toEuclideanLin (b i)⟫_ℂ).re
        ≤ ∑ i : Idx dA dB, lam i * ((4 + s) / 16) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left
              (h dA dB hdA hdB U V hU hV (b i) (b.orthonormal.1 i)) (hlam_nn i)
      _ = (∑ i : Idx dA dB, lam i) * ((4 + s) / 16) := (Finset.sum_mul _ _ _).symm
      _ = (4 + s) / 16 := by rw [htr_re, one_mul]

theorem gameScores_bddAbove : BddAbove gameScores := by
  refine ⟨1, ?_⟩
  rintro _ ⟨dA, dB, hdA, hdB, ρ, hρ, htr, U, V, hU, hV, rfl⟩
  have := (gameBound_iff_pure 12).mpr (fun dA' dB' _ _ U' V' hU' hV' ψ hψ => by
    have := payoffOp_le_one hU' hV' ψ
    rw [hψ] at this; norm_num at this ⊢; exact this)
    dA dB hdA hdB ρ hρ htr U V hU hV
  norm_num at this; exact this

theorem omega2_le_iff_gameBound (s : ℝ) : omega2 ≤ (4 + s) / 16 ↔ gameBound s := by
  constructor
  · intro h dA dB hdA hdB ρ hρ htr U V hU hV
    have hm : (gameValue ρ U V).re ∈ gameScores :=
      ⟨dA, dB, hdA, hdB, ρ, hρ, htr, U, V, hU, hV, rfl⟩
    exact (le_csSup gameScores_bddAbove hm).trans h
  · intro h
    refine csSup_le gameScores_nonempty ?_
    rintro _ ⟨dA, dB, hdA, hdB, ρ, hρ, htr, U, V, hU, hV, rfl⟩
    exact h dA dB hdA hdB ρ hρ htr U V hU hV

/-! ### Block decomposition `G - 4 I = [[E, Bᴴ], [B, M]]` -/

abbrev EndIdx (dA dB : ℕ) := FreeIdx dA dB ⊕ FreeIdx dA dB
abbrev MixIdx (dA dB : ℕ) := FreeIdx dA dB ⊕ FreeIdx dA dB
abbrev TotIdx (dA dB : ℕ) := EndIdx dA dB ⊕ MixIdx dA dB

instance instDecidableEqFreeIdx (dA dB : ℕ) : DecidableEq (FreeIdx dA dB) := inferInstance
instance instDecidableEqEndIdx (dA dB : ℕ) : DecidableEq (EndIdx dA dB) := inferInstance
instance instDecidableEqTotIdx (dA dB : ℕ) : DecidableEq (TotIdx dA dB) := inferInstance

abbrev EndSpace (dA dB : ℕ) := EuclideanSpace ℂ (EndIdx dA dB)
abbrev MixSpace (dA dB : ℕ) := EuclideanSpace ℂ (MixIdx dA dB)

/-- Block column operator `T = [C₀₀, C₁₁, C₀₁, C₁₀]`. -/
def Tmat {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    Matrix (Idx dA dB) (TotIdx dA dB) ℂ
  | i, .inl (.inl f) => Cmat U V (0, 0) i f
  | i, .inl (.inr f) => Cmat U V (1, 1) i f
  | i, .inr (.inl f) => Cmat U V (0, 1) i f
  | i, .inr (.inr f) => Cmat U V (1, 0) i f

/-- Endpoint exchange block `E = [[0, C₀₀ᴴ C₁₁], [C₁₁ᴴ C₀₀, 0]]`. -/
def Emat {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    Matrix (EndIdx dA dB) (EndIdx dA dB) ℂ :=
  Matrix.fromBlocks 0 ((Cmat U V (0, 0))ᴴ * Cmat U V (1, 1))
    ((Cmat U V (1, 1))ᴴ * Cmat U V (0, 0)) 0

/-- Mixed-endpoint off-diagonal block `B = [[C₀₁ᴴ C₀₀, C₀₁ᴴ C₁₁], [C₁₀ᴴ C₀₀, C₁₀ᴴ C₁₁]]`. -/
def Bmat {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    Matrix (MixIdx dA dB) (EndIdx dA dB) ℂ :=
  Matrix.fromBlocks ((Cmat U V (0, 1))ᴴ * Cmat U V (0, 0)) ((Cmat U V (0, 1))ᴴ * Cmat U V (1, 1))
    ((Cmat U V (1, 0))ᴴ * Cmat U V (0, 0)) ((Cmat U V (1, 0))ᴴ * Cmat U V (1, 1))

/-- Mixed block `M = [[0, C₀₁ᴴ C₁₀], [C₁₀ᴴ C₀₁, 0]]`. -/
def Mmat {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    Matrix (MixIdx dA dB) (MixIdx dA dB) ℂ :=
  Matrix.fromBlocks 0 ((Cmat U V (0, 1))ᴴ * Cmat U V (1, 0))
    ((Cmat U V (1, 0))ᴴ * Cmat U V (0, 1)) 0

/-- Gram matrix `G = Tᴴ T`. -/
def Gmat {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    Matrix (TotIdx dA dB) (TotIdx dA dB) ℂ :=
  (Tmat U V)ᴴ * Tmat U V

theorem Tmat_mul_conjTranspose {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    Tmat U V * (Tmat U V)ᴴ = (16 : ℂ) • payoffOp U V := by
  rw [← sum_Cmat_outer]
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, Fintype.sum_sum_type,
    Tmat, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem Gmat_sub_four {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ) :
    Gmat U V - (4 : ℂ) • (1 : Matrix (TotIdx dA dB) (TotIdx dA dB) ℂ) =
      Matrix.fromBlocks (Emat U V) (Bmat U V)ᴴ (Bmat U V) (Mmat U V) := by
  have hd : ∀ x, (Cmat U V x)ᴴ * Cmat U V x =
      (4 : ℂ) • (1 : Matrix (FreeIdx dA dB) (FreeIdx dA dB) ℂ) :=
    Cmat_conjTranspose_mul_self hU hV
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j)
  · have := congrArg (fun X => X i j) (hd (0, 0))
    simpa [Gmat, Tmat, Emat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using sub_eq_zero.mpr this
  · simp [Gmat, Tmat, Emat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
  · simp [Gmat, Tmat, Bmat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, mul_comm]
  · simp [Gmat, Tmat, Bmat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, mul_comm]
  · simp [Gmat, Tmat, Emat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
  · have := congrArg (fun X => X i j) (hd (1, 1))
    simpa [Gmat, Tmat, Emat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using sub_eq_zero.mpr this
  · simp [Gmat, Tmat, Bmat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, mul_comm]
  · simp [Gmat, Tmat, Bmat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, mul_comm]
  · simp [Gmat, Tmat, Bmat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
  · simp [Gmat, Tmat, Bmat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
  · have := congrArg (fun X => X i j) (hd (0, 1))
    simpa [Gmat, Tmat, Mmat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using sub_eq_zero.mpr this
  · simp [Gmat, Tmat, Mmat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
  · simp [Gmat, Tmat, Bmat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
  · simp [Gmat, Tmat, Bmat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
  · simp [Gmat, Tmat, Mmat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
  · have := congrArg (fun X => X i j) (hd (1, 0))
    simpa [Gmat, Tmat, Mmat, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using sub_eq_zero.mpr this

theorem Emat_isHermitian {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    (Emat U V).IsHermitian := by
  unfold Matrix.IsHermitian Emat
  rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose]

theorem Mmat_isHermitian {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    (Mmat U V).IsHermitian := by
  unfold Matrix.IsHermitian Mmat
  rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose]

end Clone2.Physical
