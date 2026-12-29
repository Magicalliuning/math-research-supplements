import Support

/-! Eliminating the projective measurements by three lists of pairwise orthogonal supports. -/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder

variable {H K I : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Fintype I]

theorem supported_sep {P B : I → Op H} (h : PVM P) (hf : ∀ i, P i * B i = B i) :
    separated B := by
  intro i j hij
  rw [← hf i, ← hf j, conjTranspose_mul, h.herm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (P i), h.orth i j hij, Matrix.zero_mul, Matrix.mul_zero]

theorem forget_test (P A : Op H) (hp : Pᴴ = P) (ha : P * A = A)
    (R : I → Op H) : benefit P A R = benefit 1 A R := by
  have eq : Aᴴ * P = Aᴴ := by
    simpa only [conjTranspose_mul, hp] using congrArg conjTranspose ha
  simp only [benefit, fidelity, Matrix.mul_one, eq]

theorem supported_upper (P : Op H) (hi : P * P = P) (hp : Pᴴ = P)
    (X : I → Matrix H K ℂ) :
    ∃ A : Op H, A.PosSemidef ∧ P * A = A ∧
      mass (∑ i, P * X i) ≤ benefit 1 A (fun i => X i * (X i)ᴴ) := by
  let S := ∑ i, P * X i
  let A := root (S * Sᴴ)
  have h : A * Aᴴ = S * Sᴴ := root_gram (posSemidef_self_mul_conjTranspose S)
  have hs : P * S = S := by simp only [S, Matrix.mul_sum, ← Matrix.mul_assoc, hi]
  have ha : P * A = A := by
    rw [← sub_eq_zero, show P * A - A = (P - 1) * A by rw [Matrix.sub_mul, Matrix.one_mul]]
    apply (mul_self_mul_conjTranspose_eq_zero A _).mp
    rw [h, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, hs, sub_self]
  refine ⟨A, root_pos _, ha, ?_⟩
  have hb : mass S ≤ ∑ i, fidelity P A (X i * (X i)ᴴ) := by
    rw [← pairing_self, show pairing S S = ∑ i, pairing S (P * X i) by
      unfold pairing
      conv_lhs => arg 1; arg 1; arg 2; unfold S
      rw [Matrix.mul_sum, trace_sum, Complex.re_sum]]
    exact Finset.sum_le_sum fun i _ => overlap_bound P A S (X i) h
  have he : mass A = mass S := by rw [mass, mass, h]
  change mass S ≤ _
  rw [← forget_test P A hp ha, benefit, he]
  linarith only [hb]

def solo (A R : Op H) : ℝ := benefit 1 A (fun _ : Unit => R)

theorem solo_lower (P A B : Op H) (hp : Pᴴ = P) (ha : P * A = A) :
    solo A (B * Bᴴ) ≤ mass (P * B) := by
  obtain ⟨U, hu, h⟩ := lower_list P A (fun _ : Unit => B)
  rw [forget_test P A hp ha] at h
  simp only [Fintype.sum_unique, ← Matrix.mul_assoc, mass,
    marg_right (P * B) (U default) (hu default)] at h
  exact h

/-- A list on the 16 singletons and the three families from the array. -/
structure Hubs (H : Type) where
  single : Cell → Op H
  sums : Factors H

def Hubs.valid (Z : Hubs H) : Prop :=
  (∀ x, (Z.single x).PosSemidef) ∧ Z.sums.positive ∧
    separated Z.single ∧ separated Z.sums.row ∧ separated Z.sums.col

def payoff (R : Cell → Op H) (Z : Hubs H) : ℝ :=
  (∑ x, solo (Z.single x) (R x)) +
  benefit 1 Z.sums.whole R / 16 +
  (∑ i, benefit 1 (Z.sums.row i) (fun j => R (i,j))) / 4 +
  (∑ j, benefit 1 (Z.sums.col j) (fun i => R (i,j))) / 4

theorem extract_hubs (T : Tests H) (ht : T.valid) (X : Cell → Matrix H K ℂ)
    (U : Rotations K) :
    ∃ Z : Hubs H, Z.valid ∧ score T X U ≤ payoff (marg X) Z := by
  obtain ⟨hj, hr, hc⟩ := ht
  choose a ha fa ea using fun x => supported_upper (T.joint x) (hj.idem x) (hj.herm x)
    (fun _ : Unit => X x)
  obtain ⟨b, hb, eb⟩ := upper_list (1 : Op H) (fun x => X x * U.globalU x)
  choose c hcp fc ec using fun i => supported_upper (T.row i) (hr.idem i) (hr.herm i)
    (fun j => X (i,j) * U.rowU (i,j))
  choose d hdp fd ed using fun j => supported_upper (T.col j) (hc.idem j) (hc.herm j)
    (fun i => X (i,j) * U.colU (i,j))
  refine ⟨⟨a, ⟨b,c,d⟩⟩, ⟨ha, ⟨hb,hcp,hdp⟩, supported_sep hj fa,
    supported_sep hr fc, supported_sep hc fd⟩, ?_⟩
  simp only [score, payoff, marg]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact Finset.sum_le_sum fun x _ => by simpa only [Fintype.sum_unique, solo] using ea x
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    simp only [Matrix.one_mul, fun x => marg_right (X x) (U.globalU x) (U.gUnit x)] at eb
    exact eb
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    simpa only [fun x => marg_right (X x) (U.rowU x) (U.rUnit x)] using ec i
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro j _
    simpa only [fun x => marg_right (X x) (U.colU x) (U.cUnit x)] using ed j

/-- The measurements are constructed from the supports. No simultaneous diagonalization
of different lists is required. -/
theorem realize_hubs (R : Cell → Op H) (hr : ∀ x, (R x).PosSemidef)
    (Z : Hubs H) (hz : Z.valid) :
    ∃ T : Tests H, T.valid ∧ ∃ U : Rotations H,
      payoff R Z ≤ score T (fun x => root (R x)) U := by
  obtain ⟨_, _, hs, hrw, hc⟩ := hz
  obtain ⟨P, hp, fp⟩ := complete_ranges _ hs (0,0)
  obtain ⟨M, hm, fm⟩ := complete_ranges _ hrw 0
  obtain ⟨N, hn, fn⟩ := complete_ranges _ hc 0
  let T : Tests H := ⟨P,M,N⟩
  obtain ⟨U, hu⟩ := from_positive T R hr Z.sums
  refine ⟨T, ⟨hp, hm, hn⟩, U, le_trans ?_ hu⟩
  have he (x) : solo (Z.single x) (R x) ≤ (P x * R x * (P x)ᴴ).trace.re := by
    have h := solo_lower (P x) (Z.single x) (root (R x)) (hp.herm x) (fp x)
    rw [root_gram (hr x), mass, conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (P x), root_gram (hr x)] at h
    exact h
  have em (i) := forget_test (M i) (Z.sums.row i) (hm.herm i) (fm i)
    (fun j => R (i,j))
  have en (j) := forget_test (N j) (Z.sums.col j) (hn.herm j) (fn j)
    (fun i => R (i,j))
  simp only [payoff, value, T, jointScore, em, en]
  exact add_le_add (add_le_add (add_le_add (Finset.sum_le_sum fun x _ => he x) le_rfl) le_rfl) le_rfl

/-- A single finite space with no measurements and no unitary variables. -/
def hubTest (H : Type) [Fintype H] [DecidableEq H] (t : ℝ) : Prop :=
  ∀ (R : Cell → Op H) (Z : Hubs H), (∀ x, (R x).PosSemidef) →
    weight R = 1 → Z.valid → payoff R Z ≤ t

theorem hub_criterion (t : ℝ) :
    (∀ T : Tests H, T.valid → unrestricted T t) ↔ hubTest H t := by
  constructor
  · intro h R Z hr hw hz
    obtain ⟨T, ht, U, hu⟩ := realize_hubs R hr Z hz
    exact hu.trans ((square_criterion T t).mp (h T ht) R U hr hw)
  · intro h T ht K _ _ X U hx
    obtain ⟨Z, hz, hu⟩ := extract_hubs T ht X U
    exact hu.trans (h (marg X) Z (fun x => posSemidef_self_mul_conjTranspose _) hx hz)

end Clone2
