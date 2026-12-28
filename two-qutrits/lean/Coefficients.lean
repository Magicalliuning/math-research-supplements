import Slope
import BeamEval
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

theorem gather_ok (l : List (ℤ × Picture)) : gather l = combine l := by
  funext i
  have h (v : ℤ) : List.foldl (fun a (w : ℤ × Picture) => a+w.1*item w.2 i) v l =
      v+combine l i := by
    induction l generalizing v with
    | nil => simp [combine]
    | cons p l ih => rw [List.foldl_cons,ih,add_assoc]; rfl
  rw [gather,h,zero_add]
def nz (l : List (ℤ × Picture)) := l.filter (fun y => decide (y.1≠0))
theorem nz_ok (l : List (ℤ × Picture)) : gather (nz l) = combine l := by
  rw [gather_ok]
  funext i
  induction l with
  | nil => rfl
  | cons p l ih =>
    unfold nz combine at *
    by_cases h : p.1=0 <;> simpa [h] using ih
theorem valid_value {n : ℕ} {a b c : Z3} {A B C : Column}
    (h : verifiedTri n a b c A B C) (X Q : Op)
    {f : Coeff} (hf : f ∈ chooseN (n+1)) :
    0 ≤ see X Q (combine (coefficients a b c A B C f.1)) := by
  have he : test (gather (nz (coefficients a b c A B C f.1))) := List.all_eq_true.mp h _ hf
  rw [nz_ok] at he
  exact test_ok X Q he

theorem sum_coeff (X Q : Op) (a b c : Z3) (A B C : Column) (e : Powers) :
    see X Q (combine (coefficients a b c A B C e)) =
      see X Q (combine (contribution a b c 0 A e)) +
      see X Q (combine (contribution a b c 1 B e)) +
      see X Q (combine (contribution a b c 2 C e)) := by
  simp only [coefficients,see_combine,List.map_append,List.sum_append]
theorem contribution_eval (X Q : Op) (a b c : Z3) (i : I3) (A : Column) (e : Powers) :
    see X Q (combine (contribution a b c i A e)) =
    LS A (fun p => diffTerm e i (lift3 (dots a b c p.1))*seeP X Q p.2) := by
  simp only [see_combine,contribution,List.map_map,Function.comp_def,slope_val,LS]
theorem column_expand {n : ℕ} (hn : small n) (X Q : Op) (a b c : Z3)
    (i : I3) (A : Column) (x : Shape) :
    LS (chooseN (n+1)) (fun f => polWeight x f *
      see X Q (combine (contribution a b c i A f.1))) =
    ((n:ℝ)+1)*x i*columnEval X Q n A (sumTriangle a b c x) := by
  simp only [contribution_eval,← LSc]
  rw [LSswap,columnEval,← LSc]
  refine LS_ext fun p _ => ?_
  simp only [← mul_assoc,LSd,axis_expansion hn,dots_val]

end
end Wave.SOS

#print axioms Wave.SOS.column_expand
#print axioms Wave.SOS.valid_value
