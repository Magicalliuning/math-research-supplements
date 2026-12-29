import NodeValue
import CheckBasis
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

theorem blend_eq (U : List (ℤ × Picture)) : item (blend U) = combine U := by
  funext i
  simp only [blend,item,combine,Vector.getElem_ofFn,Fin.eta]
  rfl
theorem blend_value (X Q : Op) (U : List (ℤ × Picture)) :
    seeP X Q (blend U) = LS U (fun w => (w.1:ℝ)*seeP X Q w.2) := by
  rw [seeP,blend_eq,see_combine]
  rfl
def columnEval (X Q : Op) (n : ℕ) (C : Column) (a : Shape) :=
    LS C fun p => ipR a (lift3 p.1)^n * seeP X Q p.2
def column (k : ℕ) (u : WeightsZ) := preCol (fieldN k) (samples k) u

variable {k : ℕ} {X Q : Op}
theorem zips (h : Common k X Q) (u : WeightsZ) (l : List ℤ) (S : List Triple) :
    LS (l.zip ((S.map (rawStencils k (den k) (cut k) (cash k))).map (nodePic u)))
        (fun w => (w.1:ℝ)*seeP X Q w.2) =
      2 * LS (l.zip S) (fun w => (w.1:ℝ)*valueAt k X Q u (lift3 w.2)) := by
  induction l generalizing S with
  | nil => simp
  | cons r l ih =>
    cases S with
    | nil => simp
    | cons b S =>
      simp only [List.map_cons,List.zip_cons_cons,LS_cons,node_val h,ih]
      ring

theorem chosen (k : ℕ) : checkBasis (fieldN k) := by
  unfold fieldN
  split
  · exact basis2
  · exact basis4
theorem col_value (h : Common k X Q) (u : WeightsZ) (a : Shape) :
    columnEval X Q (fieldN k) (column k u) a =
      2*((scaleN (fieldN k):ℝ) * valueAt k X Q u a) := by
  rw [← interp (fieldN_small k) (chosen k) (value_hom k X Q u)]
  unfold columnEval column preCol rayCol samples stencilTable rebuild
  have key {α β : Type} (l : List α) (f : α → β) (g : β → ℝ) :
      LS (l.map f) g = LS l (fun x => g (f x)) := by simp [LS,Function.comp_def]
  rw [key,← LSc]
  refine LS_ext fun p _ => ?_
  simp only [blend_value,zips h,beam]
  ring

theorem col_neg {a : Shape} (h : EdgeTest k X Q a) (hs : ShapeOK a) (u : WeightsZ) :
    columnEval X Q (fieldN k) (column k u) a < 0 := by
  rw [col_value h.toCommon]
  exact mul_neg_of_pos_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg (scale_pos (fieldN_small k)) (value_neg h hs u))

end
end Wave.SOS

#print axioms Wave.SOS.col_value
#print axioms Wave.SOS.col_neg
