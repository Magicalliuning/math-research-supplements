import WeakEdge
/-! Assemble the weak row and its two off-diagonal blocks. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
namespace Qutrit.U711
open U117

def actual (a : ℝ) (x : PlaneVec) (u : LocalVec) : Ket :=
  Zeta2.joinRows (√(1-a) • x) (√a • u)

def made (a b : ℝ) (x y : PlaneVec) (u v : LocalVec) : Op :=
  1 - mark2 (1-b^2) (2*b) (actual a x u) (actual a y v)

def diagCost (k l : ℝ) : Two :=
  Zeta2.pairBlocks (k • 1) 0 0 (l • 1)

theorem diag_rev (k l : ℝ) : rev (diagCost k l) = diagCost k l :=
  Zeta2.pt_blocks ..

theorem diag_pos {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) :
    (diagCost k l).PosSemidef :=
  Zeta2.blocks_pos (embed_psd (PosSemidef.one.smul hk) (PosSemidef.one.smul hl))

theorem diag_upper {r k l : ℝ} (hk : k ≤ r) (hl : l ≤ r) :
    (r • (1 : Two) - diagCost k l).PosSemidef := by
  rw [show r • (1 : Two) - diagCost k l = diagCost (r-k) (r-l) by
    apply Zeta2.sect_ext
    intro i j
    have he (X Y : Two) : Zeta2.sect (X-Y) i j = Zeta2.sect X i j - Zeta2.sect Y i j := rfl
    rw [he,Zeta2.sect_scale,Zeta2.sect_one,diagCost,diagCost,Zeta2.sect_pair,Zeta2.sect_pair]
    fin_cases i <;> fin_cases j <;> simp [sub_smul]]
  exact diag_pos (sub_nonneg.mpr hk) (sub_nonneg.mpr hl)

def paid (a b k d : ℝ) (x y : PlaneVec) (u v : LocalVec) (i : Fin 2) : Two :=
  let X := crossScaled (fiber x i) (fiber y i) u v a (1-b^2) (2*b)
  Zeta2.pairBlocks (k • 1) X Xᴴ (d • 1)

theorem section_sub {I : Type} (M N : SqM (I × Fin 3)) (i j : I) :
    Zeta2.sect (M-N) i j = Zeta2.sect M i j - Zeta2.sect N i j := rfl

theorem section_mark {I : Type} (v : I × Fin 3 → ℂ) (i j : I) :
    Zeta2.sect (mark v) i j = dy (Zeta2.strand v i) (Zeta2.strand v j) := rfl

theorem actual0 (a : ℝ) (x : PlaneVec) (u : LocalVec) :
    Zeta2.strand (actual a x u) 0 = √(1-a) • fiber x 0 := rfl
theorem actual1 (a : ℝ) (x : PlaneVec) (u : LocalVec) :
    Zeta2.strand (actual a x u) 1 = √(1-a) • fiber x 1 := rfl
theorem actual2 (a : ℝ) (x : PlaneVec) (u : LocalVec) :
    Zeta2.strand (actual a x u) 2 = √a • u := rfl

set_option maxHeartbeats 1200000 in
theorem assemble_rows {a b k l d e : ℝ} (ha : 0 ≤ a) (ht : a ≤ 1)
    (hs : d+e = weakRow a b) (x y : PlaneVec) (u v : LocalVec) :
    made a b x y u v - includeTwo (1 - (1-a) • planeMark b x y - diagCost k l) =
      Zeta2.edge 0 2 (paid a b k d x y u v 0) +
      Zeta2.edge 1 2 (paid a b l e x y u v 1) +
      Zeta2.tailBlock (a • ((1-b^2) • (1 : RowOp) - mark2 (1-b^2) (2*b) u v)) := by
  have he (M : Two) : includeTwo M = Zeta2.edge 0 1 M := rfl
  have hy (z : LocalVec) : dy z z = mark z := rfl
  have hv (r : ℝ) (z : PlaneVec) (i : Fin 2) :
      Zeta2.strand (r • z) i = r • fiber z i := rfl
  have hu (z : PlaneVec) (i : Fin 2) : Zeta2.strand z i = fiber z i := rfl
  have heq : e = 1-a*(1-b^2)-d := by unfold weakRow at hs; linarith
  apply Zeta2.sect_ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [made,he,section_sub,planeMark,mark2,Zeta2.sect_add,Zeta2.sect_one,
      Zeta2.sect_scale,section_mark,Zeta2.sect_edge,Zeta2.sect_tail,diagCost,paid,
      Zeta2.sect_pair,crossScaled,cross,conjTranspose_add,conjTranspose_smul,star_trivial,
      dy_adj,actual,Zeta2.join_strand,Fin.ext_iff] <;>
    norm_num [hv,hu,dy_scale,hy,mark_scale,Real.sq_sqrt ha,
      Real.sq_sqrt (sub_nonneg.mpr ht),heq] <;>
    (try simp only [Real.mul_self_sqrt (sub_nonneg.mpr ht)]) <;> module

structure Range (a b : ℝ) : Prop where
  a0 : 0 ≤ a
  a1 : a ≤ 1
  b0 : 0 < b
  lim : 2*b ≤ 1-b^2

theorem Range.cap {a b : ℝ} (h : Range a b) : 0 ≤ capRow a b := by
  unfold capRow
  linarith only [h.a0,mul_nonneg (sub_nonneg.mpr h.a1) (sq_nonneg b)]

theorem Range.weak {a b : ℝ} (h : Range a b) : 0 ≤ weakRow a b := by
  unfold weakRow
  linarith only [h.a1,mul_nonneg h.a0 (sq_nonneg b)]

theorem Range.costs {a b g r t : ℝ} (h : Range a b) (hg : 1/2 ≤ g ∧ g ≤ 1)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hu : r ≤ (1-b^2)^2) (hv : r+t ≤ (1-b^2)^2+(2*b)^2*g) :
    ∃ k l d e : ℝ, 0 ≤ k ∧ k ≤ l ∧ l ≤ capRow a b ∧
      0 ≤ d ∧ 0 ≤ e ∧ d+e = weakRow a b ∧
      a*(1-a)*r ≤ d*k ∧ a*(1-a)*t ≤ e*l ∧
      coupling a b g ^ 2 ≤ (capRow a b-k)*(1-l) := by
  by_cases he : 0 < a ∧ a < 1
  · obtain ⟨k,l,d,e,hk,hb⟩ := physical (Input.mk he.1 he.2 h.b0 h.lim hg.1 hg.2) hr ht hu hv
    exact ⟨k,l,d,e,hk.le,hb⟩
  have heq : a*(1-a) = 0 := by
    rcases h.a0.eq_or_lt with h0|h0
    · rw [← h0,zero_mul]
    · have hh := h.a1.eq_or_lt.resolve_right (fun h1 => he ⟨h0,h1⟩)
      rw [hh,sub_self,mul_zero]
  refine ⟨0,0,0,weakRow a b,le_rfl,le_rfl,h.cap,le_rfl,h.weak,zero_add _,by simp [heq],
    by simp [heq],?_⟩
  have hc : 0 ≤ g*(1-g) := mul_nonneg (by linarith [hg.1]) (sub_nonneg.mpr hg.2)
  rw [coupling,mul_pow,Real.sq_sqrt hc,sub_zero,sub_zero,mul_one]
  rcases mul_eq_zero.mp heq with h0|h1
  · rw [capRow,h0,sub_zero,one_mul,one_mul,sub_sub_cancel]
    linarith only [mul_nonneg (sq_nonneg b) (sq_nonneg (2*g-1))]
  · rw [h1,zero_mul,zero_pow (by decide),zero_mul]
    exact h.cap

theorem allow_diag {a b : ℝ} {x y : PlaneVec} {u v : LocalVec} (hw : Pair u v)
    (h : Range a b) (hx : Pair x y) :
    ∃ k l : ℝ, 0 ≤ k ∧ k ≤ l ∧ l ≤ capRow a b ∧
      coupling a b (clip x y) ^ 2 ≤ (capRow a b-k)*(1-l) ∧
      Allow (made a b x y u v) (planeMark b x y) (1-b^2) (1-a) (diagCost k l) := by
  have hB : 0 ≤ 2*b := by linarith [h.b0]
  obtain ⟨r₀,r₁,h0,h1,hr,ht⟩ := row_costs hx hB h.lim
  obtain ⟨k,l,d,e,hk,hkl,hl,hd,he,hs,hkp,hlp,hdet⟩ :=
    h.costs (clip_range x y) h0.1 h1.1 hr ht
  have hu := diag_upper (hkl.trans hl) hl
  refine ⟨k,l,hk,hkl,hl,hdet,diag_pos hk (hk.trans hkl),hu,by rw [diag_rev]; exact hu,?_⟩
  have hp := edge_ppt hw h.a0 h.a1 h0 hk hd hkp
  have hq := edge_ppt hw h.a0 h.a1 h1 (hk.trans hkl) he hlp
  rw [assemble_rows h.a0 h.a1 hs]
  exact sep_of_old (Zeta2.Sep.add (Zeta2.Sep.add (edge_sep hp 0 2) (edge_sep hq 1 2))
    (Zeta2.sep_tail ((hw.bound hB h.lim).smul h.a0)))

#print axioms assemble_rows
#print axioms allow_diag
end Qutrit.U711
