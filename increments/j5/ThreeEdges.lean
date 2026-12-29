import StrongPair

/-! The three simultaneous PPT edge blocks on a prepared row basis.
All degenerate spectra and vanishing weak entries are permitted. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
namespace Qutrit.U117
variable {I : Type} [Fintype I] [DecidableEq I]

def allocated (F : Twin I) (S : SqM I) : SqM I := mark (F.col 1) + S

def Prepared (F G : Twin I) (r : ℝ) (z : I → ℂ) : Prop :=
  0 ≤ r ∧ sqLen z = 1 ∧ a G ≤ a F ∧ ‖perturbGram F G r‖^2 ≤ 4 ∧
  star (F.col 1) ⬝ᵥ (metric r z *ᵥ G.col 1) = 0

def EdgeData (F G : Twin I) (r : ℝ) (z : I → ℂ) : Prop :=
  ∃ A B C D : SqM I,
    LocalPPT (side F - A) (F*Gᴴ) (side G - B) ∧
    LocalPPT (allocated F A) (√r • dy (F.col 1) z) C ∧
    LocalPPT (allocated G B) (√r • dy (G.col 1) z) D ∧
    C+D = 1 + r • mark z

theorem paid_left (F : Twin I) {T : SqM I} {r : ℝ} (hr : 1 ≤ r)
    {z : I → ℂ} (hz : sqLen z = 1) (ht : T.PosSemidef)
    (hf : Fixed (mark z+T) (F.col 1)) :
    LocalPPT (allocated F ((r*a F) • (1 : SqM I))) (√r • dy (F.col 1) z)
      ((mark z+T) + ((r-1)/2) • mark z) := by
  have hp : (mark z).PosSemidef := posSemidef_vecMulVec_self_star _
  have hq := hp.smul (show 0 ≤ (r-1)/2 by linarith)
  have hh := hp.add ht
  apply paid_edge hr hz (hh.add hq)
  · convert ht.add hq using 1
    abel
  · rw [smul_add,add_sub_right_comm]
    exact (mark_fix hh hf).add (hq.smul (sqLen_nn _))

omit [Fintype I] in
theorem pair_corner {S T : SqM I} {F G : Twin I}
    (hh : (fromBlocks (side F) (F*Gᴴ) (F*Gᴴ)ᴴ (side G) - embed S T).PosSemidef)
    (hk : (fromBlocks (side F) (F*Gᴴ)ᴴ (F*Gᴴ) (side G) - embed S T).PosSemidef) :
    LocalPPT (side F-S) (F*Gᴴ) (side G-T) := by
  have he (X Y : SqM I) :
      fromBlocks (side F) X Y (side G) - embed S T =
        fromBlocks (side F-S) X Y (side G-T) := by
    ext i j
    cases i <;> cases j <;> simp [embed]
  exact ⟨by rwa [he] at hh, by rwa [he] at hk⟩

theorem scalar_cost (F : Twin I) {r : ℝ} (hr : 0 ≤ r) {z : I → ℂ} (hz : sqLen z = 1) :
    ((r*a F) • (1 : SqM I)).PosSemidef ∧
    ((r*a F) • (1 : SqM I) - costOp F r z).PosSemidef := by
  have ha : 0 ≤ r*a F := mul_nonneg hr (sqLen_nn _)
  refine ⟨PosSemidef.one.smul ha,?_⟩
  have he : ((1 : SqM I)-mark z).PosSemidef := by simpa [hz] using mark_cap z
  rw [costOp,← sub_add,← smul_sub]
  exact (he.smul ha).add (posSemidef_vecMulVec_self_star _)

theorem shared_cost (F G : Twin I) {r : ℝ} (hr : 0 ≤ r)
    (hab : a G ≤ a F) (hh : ‖perturbGram F G r‖^2 ≤ 4)
    {z : I → ℂ} (hz : sqLen z = 1) :
    ∃ A B : SqM I, A.PosSemidef ∧ B.PosSemidef ∧
      (A-costOp F r z).PosSemidef ∧ (B-costOp G r z).PosSemidef ∧
      LocalPPT (side F-A) (F*Gᴴ) (side G-B) := by
  by_cases hb : r = 0 ∨ a G = 0
  · obtain ⟨h0,h1⟩ := scalar_cost F hr hz
    obtain ⟨h2,h3⟩ := scalar_cost G hr hz
    exact ⟨_,_,h0,h2,h1,h3,simple_corner F G hr hh (hb.imp_right Or.inr)⟩
  push Not at hb
  have hg : 0 ≤ a G := sqLen_nn _
  obtain ⟨A,B,h0,h1,h2,h3,h4,h5⟩ :=
    primal_pair F G (hr.lt_of_ne (Ne.symm hb.1)) (hg.lt_of_ne (Ne.symm hb.2)) hab hh hz
  exact ⟨A,B,h0,h1,h2,h3,pair_corner h4 h5⟩

theorem edges {F G : Twin I} {r : ℝ} {z : I → ℂ} (h : Prepared F G r z) :
    EdgeData F G r z := by
  obtain ⟨hr,hz,hab,hh,ho⟩ := h
  obtain ⟨T,U,hT,hU,hTU,hx,hy⟩ := split_metric hr hz _ _ ho
  have hp : (mark z).PosSemidef := posSemidef_vecMulVec_self_star _
  unfold metric at hTU
  rcases le_total r 1 with hlt|hgt
  · rw [min_eq_right hlt] at hx hy hTU
    obtain ⟨A,B,hA,hB,h0,h1,h2⟩ := shared_cost F G hr hab hh hz
    have hm := hp.smul hr
    refine ⟨A,B,r • mark z+T,r • mark z+U,h2,?_,?_,?_⟩
    · exact free_edge hr (hm.add hT) hx (by simpa using hT) hA h0
    · exact free_edge hr (hm.add hU) hy (by simpa using hU) hB h1
    · rw [add_add_add_comm,hTU]; abel
  · rw [min_eq_left hgt,one_smul] at hx hy hTU
    refine ⟨_,_,_,_,simple_corner F G hr hh (.inr (.inl hgt)),
      paid_left F hgt hz hT hx,paid_left G hgt hz hU hy,?_⟩
    rw [add_add_add_comm,add_add_add_comm (mark z) T,hTU]
    module

#print axioms edges
end Qutrit.U117
