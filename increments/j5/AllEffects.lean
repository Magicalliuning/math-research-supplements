import EffectBlocks
import RankTwo

/-! Li–Wang U126-all-effect on two complex qutrits. The positive contraction
Q may have arbitrary rank. Only rotations on the first local factor are used. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real Kronecker
namespace Qutrit.U126
open Qutrit.U117

theorem rotate_rows (v : U117.Vector) :
    ∃ U : SqM Idx, Uᴴ*U = 1 ∧ ∀ i j : Idx, i ≠ j →
      star (row (Zeta2.move U v) i) ⬝ᵥ row (Zeta2.move U v) j = 0 := by
  let T := Zeta2.squareRows v
  have h := isHermitian_mul_conjTranspose_self T
  let A : SqM Idx := h.eigenvectorUnitary
  let B := Aᴴ * T
  have ha : A * Aᴴ = 1 := h.eigenvectorUnitary.property.2
  have hb : B * Bᴴ = diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    unfold B
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc T, ← Matrix.mul_assoc]
    simpa only [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] using!
      h.conjStarAlgAut_star_eigenvectorUnitary
  have he (i : Idx) : row (Zeta2.move Aᴴ v) i = B.row i := by
    funext j
    rw [U117.row,Zeta2.strand,Zeta2.move_apply]; rfl
  refine ⟨Aᴴ,by rw [conjTranspose_conjTranspose,ha],?_⟩
  intro i j hij
  rw [he,he,dotProduct_comm]
  change (B*Bᴴ) j i = 0
  rw [hb,diagonal_apply_ne _ (Ne.symm hij)]

theorem row_sub (U : SqM Idx) (Q R : Mat) :
    Zeta2.rowMap U (Q-R) = Zeta2.rowMap U Q - Zeta2.rowMap U R := by
  simp only [Zeta2.rowMap, Matrix.mul_sub, Matrix.sub_mul]

theorem row_mark (U : SqM Idx) (v : U117.Vector) :
    Zeta2.rowMap U (mark v) = mark (Zeta2.move U v) := Zeta2.rowMap_ket _ _

theorem effects_pos {v : U117.Vector} {Q : Mat} {b : ℝ} (hb : Range b)
    (hv : sqLen v = 1) (hp : Q.PosSemidef) (hc : (complement v - Q).PosSemidef) :
    Sep (target v Q b) := by
  obtain ⟨U,hU,ho⟩ := rotate_rows v
  have hu := Zeta2.reverse_iso hU
  have he : sqLen (Zeta2.move U v) = 1 := by
    have h := Zeta2.move_dot hU v v
    rw [sqLen_dot,sqLen_dot,hv] at h
    exact_mod_cast h
  have hq : (Zeta2.rowMap U Q).PosSemidef := hp.mul_mul_conjTranspose_same _
  have hr : (complement (Zeta2.move U v) - Zeta2.rowMap U Q).PosSemidef := by
    have hh : (Zeta2.rowMap U (complement v - Q)).PosSemidef :=
      hc.mul_mul_conjTranspose_same _
    rwa [row_sub,complement,row_sub,Zeta2.rowMap_unit hu,row_mark] at hh
  have hh := effect_sorted (v:=Zeta2.move U v) (Q:=Zeta2.rowMap U Q) (b:=b)
    ⟨hb,he,hq,hr,ho⟩
  have ht : Zeta2.rowMap U (target v Q b) =
      target (Zeta2.move U v) (Zeta2.rowMap U Q) b := by
    rw [target,Zeta2.rowMap_add,Zeta2.rowMap_add,Zeta2.rowMap_unit hu,
      Zeta2.rowMap_scale,Zeta2.rowMap_scale,row_mark]; rfl
  rw [← ht] at hh
  have hs := Zeta2.sep_map Uᴴ hh
  rw [Zeta2.undo_map hU] at hs
  exact sep_of_old hs

theorem all_effects {v : Ket} {Q : Op} {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hv : star v ⬝ᵥ v = 1) (hp : Q.PosSemidef)
    (hc : (1 - outer v - Q).PosSemidef) :
    Sep (1 + (2-b^2) • outer v + b • Q) := by
  have hh : sqLen v = 1 := by rw [sqLen_dot] at hv; exact_mod_cast hv
  rcases hb.eq_or_lt with h|h
  · have hm : mass v = 1 := by
      rw [← hv,dotProduct_comm,dotProduct,Fintype.sum_prod_type_right]
      rfl
    simpa [← h] using positive_endpoint v hm
  · exact effects_pos (v:=v) (Q:=Q) ⟨h,hb'⟩ hh hp hc

#check all_effects
#print axioms all_effects
end Qutrit.U126
