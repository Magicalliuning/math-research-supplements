import SpectralMatrix
open Matrix
open scoped ComplexOrder
namespace Wave.Cube
noncomputable section

structure Frame (Q : Op) (v : I3 → Vec) : Prop where
  unit : ∀ i j, star (v i) ⬝ᵥ v j = if i=j then 1 else 0
  source : ∀ p q, Q p q = ∑ i, v i p * star (v i q)

theorem frame {Q : Op} (hh : Q.IsHermitian) (hp : Q*Q=Q) (hr : Q.rank=3) :
    ∃ v : I3 → Vec, Frame Q v := by
  classical
  let U : Op := hh.eigenvectorUnitary
  let c := fun i => (hh.eigenvalues i : ℂ)
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have he : Q = U * diagonal c * Uᴴ := hh.spectral_theorem
  have e : Uᴴ * Q * U = diagonal c := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul,Matrix.mul_assoc,hu,mul_one]
  have hpu : Q * U = U * diagonal c := by rw [he,Matrix.mul_assoc,hu,mul_one]
  have hid : diagonal c * diagonal c = diagonal c := by
    calc
      _ = Uᴴ * Q * (U * diagonal c) := by rw [← Matrix.mul_assoc,e]
      _ = diagonal c := by rw [← hpu,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ Q Q,hp,e]
  rw [Matrix.diagonal_mul_diagonal] at hid
  let S := fun i => hh.eigenvalues i ≠ 0
  have hc : Fintype.card {i // S i} = 3 := hh.rank_eq_card_non_zero_eigs.symm.trans hr
  let φ : I3 ≃ {i // S i} := (Fintype.equivFinOfCardEq hc).symm
  have hone (i : {i // S i}) : c i = 1 := by
    have hi := congrFun (congrFun hid i) i
    simp only [Matrix.diagonal_apply_eq] at hi
    have hn : c i ≠ 0 := by simpa [c] using i.property
    exact mul_left_cancel₀ hn (hi.trans (mul_one _).symm)
  refine ⟨fun i p => U p (φ i), ?_, ?_⟩
  · intro i j
    have H := congrFun (congrFun hu (φ i)) (φ j)
    simpa [Matrix.mul_apply,Matrix.one_apply,dotProduct,Subtype.val_inj] using H
  · intro p q
    have hsum := Fintype.sum_subtype_add_sum_subtype S (fun i => U p i * c i * star (U q i))
    have hz : ∑ i : {i // ¬ S i}, U p i * c i * star (U q i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have h0 : hh.eigenvalues i = 0 := not_not.mp i.property
      simp [c,h0]
    rw [hz,add_zero] at hsum
    have H := congrFun (congrFun he p) q
    rw [Matrix.mul_apply] at H
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply] at H
    rw [H,← hsum,← Equiv.sum_comp φ]
    simp only [hone,mul_one]

theorem compl_rank_six {P : Op} (hh : P.IsHermitian) (hp : P*P=P) (hr : P.rank=6) :
    (1-P).rank=3 := by
  have h := trace_complement hh hp
  rw [trace_rank (isHermitian_one.sub hh) (compl_idem hp),hr] at h
  norm_num at h
  exact_mod_cast h
end
end Wave.Cube
#print axioms Wave.Cube.frame
