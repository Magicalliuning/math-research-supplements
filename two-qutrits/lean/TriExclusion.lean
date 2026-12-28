import Coefficients
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

theorem all_expansion {n : ℕ} (hn : small n) (X Q : Op) (a b c : Z3) (A B C : Column)
    (x : Shape) :
    LS (chooseN (n+1)) (fun f => polWeight x f *
      see X Q (combine (coefficients a b c A B C f.1))) =
    ((n:ℝ)+1) * (x 0 * columnEval X Q n A (sumTriangle a b c x) +
        x 1 * columnEval X Q n B (sumTriangle a b c x) +
        x 2 * columnEval X Q n C (sumTriangle a b c x)) := by
  simp only [sum_coeff,mul_add,LSp,column_expand hn]
  ring

theorem column_bound {n : ℕ} (hn : small n) (X Q : Op) {a b c : Z3} {A B C : Column}
    (h : verifiedTri n a b c A B C) {x : Shape} (hx : ∀ j, 0 ≤ x j) :
    0 ≤ x 0 * columnEval X Q n A (sumTriangle a b c x) +
        x 1 * columnEval X Q n B (sumTriangle a b c x) +
        x 2 * columnEval X Q n C (sumTriangle a b c x) := by
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ)<(n:ℝ)+1 by positivity)
  rw [← all_expansion hn]
  exact LSpos fun f hf => mul_nonneg (pol_pos hn hx hf) (valid_value h X Q hf)

theorem impossible_triple {x y z a b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : 0 < x+y+z) (ha : a<0) (hb : b<0) (hc : c<0)
    (he : 0 ≤ x*a+y*b+z*c) : False := by
  have u := mul_nonpos_of_nonneg_of_nonpos hx ha.le
  have v := mul_nonpos_of_nonneg_of_nonpos hy hb.le
  have w := mul_nonpos_of_nonneg_of_nonpos hz hc.le
  rcases hx.eq_or_lt with e|h1
  · rcases hy.eq_or_lt with f|h2
    · have h3 : 0 < z := by linarith
      linarith only [u,v,he,mul_neg_of_pos_of_neg h3 hc]
    · linarith only [u,w,he,mul_neg_of_pos_of_neg h2 hb]
  · linarith only [v,w,he,mul_neg_of_pos_of_neg h1 ha]

theorem one_triangle {k : ℕ} {a b c : Z3} {u v w : WeightsZ}
    (h : verifiedTri (fieldN k) a b c (column k u) (column k v) (column k w))
    {s : Shape} (ht : InTri (lift3 a) (lift3 b) (lift3 c) s)
    {X Q : Op} (he : EdgeTest k X Q s) (hs : ShapeOK s) : False := by
  obtain ⟨r,t,l,hr,ht,hl,h0⟩ := ht
  let x : Shape := three r t l
  have hx : ∀ i, 0 ≤ x i := by
    intro i
    fin_cases i
    · exact hr
    · exact ht
    · exact hl
  have hm : sumTriangle a b c x = s := h0.symm
  have hc := column_bound (fieldN_small k) X Q h hx
  rw [hm] at hc
  have hp : 0 < r+t+l := by
    by_contra! hn
    have hr' : r=0 := by linarith
    have ht' : t=0 := by linarith
    have hl' : l=0 := by linarith
    have h00 : s=0 := by simpa only [hr',ht',hl',zero_smul,add_zero] using h0
    have hz := shape_first hs
    rw [h00] at hz
    exact (lt_irrefl 0 hz)
  exact impossible_triple hr ht hl hp (col_neg he hs u) (col_neg he hs v) (col_neg he hs w) hc

end
end Wave.SOS

#print axioms Wave.SOS.one_triangle
