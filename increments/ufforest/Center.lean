import FourKernel

/-!
# Recovering a cleared four-terminal matrix from marked-slack tests
Liuning Peng with OpenAI Codex (GPT-6).
The polynomial is from Bolívar Centeno, DOI 10.5281/zenodo.25731986,
Theorem 1.2. The identities concern its entries, with no analytic sign
assumption. Each coordinate identity is reduced to integer arithmetic.
-/

namespace ForestWords.Four

private lemma column0 (x : Vec) : decode x 0 = (x 13*(2)) := by
  unfold decode
  simp only [Fin.sum_univ_succ]
  change x 0*(0) + (x 1*(0) + (x 2*(0) + (x 3*(0) + (x 4*(0) + (x 5*(0) + (x 6*(0) + (x 7*(0) + (x 8*(0) + (x 9*(0) + (x 10*(0) + (x 11*(0) + (x 12*(0) + (x 13*(2) + (0)))))))))))))) = _
  ring

private lemma column1 (x : Vec) : decode x 1 = (x 9*(1)+x 10*(1)+x 11*(-1)+x 13*(-1)) := by
  unfold decode
  simp only [Fin.sum_univ_succ]
  change x 0*(0) + (x 1*(0) + (x 2*(0) + (x 3*(0) + (x 4*(0) + (x 5*(0) + (x 6*(0) + (x 7*(0) + (x 8*(0) + (x 9*(1) + (x 10*(1) + (x 11*(-1) + (x 12*(0) + (x 13*(-1) + (0)))))))))))))) = _
  ring

private lemma column2 (x : Vec) : decode x 2 = (x 8*(1)+x 10*(1)+x 12*(-1)+x 13*(-1)) := by
  unfold decode
  simp only [Fin.sum_univ_succ]
  change x 0*(0) + (x 1*(0) + (x 2*(0) + (x 3*(0) + (x 4*(0) + (x 5*(0) + (x 6*(0) + (x 7*(0) + (x 8*(1) + (x 9*(0) + (x 10*(1) + (x 11*(0) + (x 12*(-1) + (x 13*(-1) + (0)))))))))))))) = _
  ring

private lemma column3 (x : Vec) : decode x 3 = (x 8*(-1)+x 9*(-1)+x 11*(1)+x 12*(1)) := by
  unfold decode
  simp only [Fin.sum_univ_succ]
  change x 0*(0) + (x 1*(0) + (x 2*(0) + (x 3*(0) + (x 4*(0) + (x 5*(0) + (x 6*(0) + (x 7*(0) + (x 8*(-1) + (x 9*(-1) + (x 10*(0) + (x 11*(1) + (x 12*(1) + (x 13*(0) + (0)))))))))))))) = _
  ring

private lemma column4 (x : Vec) : decode x 4 = (x 7*(-1)+x 10*(-1)+x 11*(1)+x 12*(1)) := by
  unfold decode
  simp only [Fin.sum_univ_succ]
  change x 0*(0) + (x 1*(0) + (x 2*(0) + (x 3*(0) + (x 4*(0) + (x 5*(0) + (x 6*(0) + (x 7*(-1) + (x 8*(0) + (x 9*(0) + (x 10*(-1) + (x 11*(1) + (x 12*(1) + (x 13*(0) + (0)))))))))))))) = _
  ring

private lemma column5 (x : Vec) : decode x 5 = (x 7*(1)+x 9*(1)+x 12*(-1)+x 13*(-1)) := by
  unfold decode
  simp only [Fin.sum_univ_succ]
  change x 0*(0) + (x 1*(0) + (x 2*(0) + (x 3*(0) + (x 4*(0) + (x 5*(0) + (x 6*(0) + (x 7*(1) + (x 8*(0) + (x 9*(1) + (x 10*(0) + (x 11*(0) + (x 12*(-1) + (x 13*(-1) + (0)))))))))))))) = _
  ring

private lemma column6 (x : Vec) : decode x 6 = (x 7*(1)+x 8*(1)+x 11*(-1)+x 13*(-1)) := by
  unfold decode
  simp only [Fin.sum_univ_succ]
  change x 0*(0) + (x 1*(0) + (x 2*(0) + (x 3*(0) + (x 4*(0) + (x 5*(0) + (x 6*(0) + (x 7*(1) + (x 8*(1) + (x 9*(0) + (x 10*(0) + (x 11*(-1) + (x 12*(0) + (x 13*(-1) + (0)))))))))))))) = _
  ring

private lemma column7 (x : Vec) : decode x 7 = (x 4*(-1)+x 5*(1)+x 6*(1)+x 7*(1)+x 11*(-1)+x 12*(-1)) := by
  unfold decode
  simp only [Fin.sum_univ_succ]
  change x 0*(0) + (x 1*(0) + (x 2*(0) + (x 3*(0) + (x 4*(-1) + (x 5*(1) + (x 6*(1) + (x 7*(1) + (x 8*(0) + (x 9*(0) + (x 10*(0) + (x 11*(-1) + (x 12*(-1) + (x 13*(0) + (0)))))))))))))) = _
  ring

private lemma column8 (x : Vec) : decode x 8 = (x 2*(1)+x 3*(-1)+x 6*(1)+x 8*(1)+x 11*(-1)+x 12*(-1)) := by
  unfold decode
  simp only [Fin.sum_univ_succ]
  change x 0*(0) + (x 1*(0) + (x 2*(1) + (x 3*(-1) + (x 4*(0) + (x 5*(0) + (x 6*(1) + (x 7*(0) + (x 8*(1) + (x 9*(0) + (x 10*(0) + (x 11*(-1) + (x 12*(-1) + (x 13*(0) + (0)))))))))))))) = _
  ring

private lemma column11 (x : Vec) : decode x 11 = (x 1*(-1)+x 3*(1)+x 4*(1)+x 6*(-1)+x 7*(-1)+x 8*(-1)+x 9*(-1)+x 10*(-1)+x 11*(2)+x 12*(1)+x 13*(1)) := by
  unfold decode
  simp only [Fin.sum_univ_succ]
  change x 0*(0) + (x 1*(-1) + (x 2*(0) + (x 3*(1) + (x 4*(1) + (x 5*(0) + (x 6*(-1) + (x 7*(-1) + (x 8*(-1) + (x 9*(-1) + (x 10*(-1) + (x 11*(2) + (x 12*(1) + (x 13*(1) + (0)))))))))))))) = _
  ring

private lemma column12 (x : Vec) : decode x 12 = (x 2*(-1)+x 3*(1)+x 4*(1)+x 5*(-1)+x 7*(-1)+x 8*(-1)+x 9*(-1)+x 10*(-1)+x 11*(1)+x 12*(2)+x 13*(1)) := by
  unfold decode
  simp only [Fin.sum_univ_succ]
  change x 0*(0) + (x 1*(0) + (x 2*(-1) + (x 3*(1) + (x 4*(1) + (x 5*(-1) + (x 6*(0) + (x 7*(-1) + (x 8*(-1) + (x 9*(-1) + (x 10*(-1) + (x 11*(1) + (x 12*(2) + (x 13*(1) + (0)))))))))))))) = _
  ring

lemma translated0 (x : Vec) (d p q : ℤ) :
    decode (shift d p q x) 0 = d^2*decode x 0 := by
  simp only [column0]
  change ((d^2*x 13-d*q*0-d*p*0+p*q*0)*(2)) = d^2*(x 13*(2))
  ring

lemma translated1 (x : Vec) (d p q : ℤ) :
    decode (shift d p q x) 1 = d^2*decode x 1-d*q*(decode x 0) := by
  simp only [column1,column0]
  change ((d^2*x 9-d*q*x 13-d*p*0+p*q*0)*(1)+(d^2*x 10-d*q*x 13-d*p*0+p*q*0)*(1)+(d^2*x 11-d*q*0-d*p*0+p*q*0)*(-1)+(d^2*x 13-d*q*0-d*p*0+p*q*0)*(-1)) = d^2*(x 9*(1)+x 10*(1)+x 11*(-1)+x 13*(-1))-d*q*((x 13*(2)))
  ring

lemma translated2 (x : Vec) (d p q : ℤ) :
    decode (shift d p q x) 2 = d^2*decode x 2 := by
  simp only [column2]
  change ((d^2*x 8-d*q*0-d*p*x 13+p*q*0)*(1)+(d^2*x 10-d*q*x 13-d*p*0+p*q*0)*(1)+(d^2*x 12-d*q*x 13-d*p*x 13+p*q*0)*(-1)+(d^2*x 13-d*q*0-d*p*0+p*q*0)*(-1)) = d^2*(x 8*(1)+x 10*(1)+x 12*(-1)+x 13*(-1))
  ring

lemma translated3 (x : Vec) (d p q : ℤ) :
    decode (shift d p q x) 3 = d^2*decode x 3 := by
  simp only [column3]
  change ((d^2*x 8-d*q*0-d*p*x 13+p*q*0)*(-1)+(d^2*x 9-d*q*x 13-d*p*0+p*q*0)*(-1)+(d^2*x 11-d*q*0-d*p*0+p*q*0)*(1)+(d^2*x 12-d*q*x 13-d*p*x 13+p*q*0)*(1)) = d^2*(x 8*(-1)+x 9*(-1)+x 11*(1)+x 12*(1))
  ring

lemma translated4 (x : Vec) (d p q : ℤ) :
    decode (shift d p q x) 4 = d^2*decode x 4 := by
  simp only [column4]
  change ((d^2*x 7-d*q*0-d*p*x 13+p*q*0)*(-1)+(d^2*x 10-d*q*x 13-d*p*0+p*q*0)*(-1)+(d^2*x 11-d*q*0-d*p*0+p*q*0)*(1)+(d^2*x 12-d*q*x 13-d*p*x 13+p*q*0)*(1)) = d^2*(x 7*(-1)+x 10*(-1)+x 11*(1)+x 12*(1))
  ring

lemma translated5 (x : Vec) (d p q : ℤ) :
    decode (shift d p q x) 5 = d^2*decode x 5 := by
  simp only [column5]
  change ((d^2*x 7-d*q*0-d*p*x 13+p*q*0)*(1)+(d^2*x 9-d*q*x 13-d*p*0+p*q*0)*(1)+(d^2*x 12-d*q*x 13-d*p*x 13+p*q*0)*(-1)+(d^2*x 13-d*q*0-d*p*0+p*q*0)*(-1)) = d^2*(x 7*(1)+x 9*(1)+x 12*(-1)+x 13*(-1))
  ring

lemma translated6 (x : Vec) (d p q : ℤ) :
    decode (shift d p q x) 6 = d^2*decode x 6-d*p*(decode x 0) := by
  simp only [column6,column0]
  change ((d^2*x 7-d*q*0-d*p*x 13+p*q*0)*(1)+(d^2*x 8-d*q*0-d*p*x 13+p*q*0)*(1)+(d^2*x 11-d*q*0-d*p*0+p*q*0)*(-1)+(d^2*x 13-d*q*0-d*p*0+p*q*0)*(-1)) = d^2*(x 7*(1)+x 8*(1)+x 11*(-1)+x 13*(-1))-d*p*((x 13*(2)))
  ring

lemma translated7 (x : Vec) (d p q : ℤ) :
    decode (shift d p q x) 7 = d^2*decode x 7-d*q*(decode x 2+decode x 4) := by
  simp only [column7,column2,column4]
  change ((d^2*x 4-d*q*x 7-d*p*x 10+p*q*x 13)*(-1)+(d^2*x 5-d*q*x 8-d*p*x 10+p*q*x 13)*(1)+(d^2*x 6-d*q*x 11-d*p*0+p*q*0)*(1)+(d^2*x 7-d*q*0-d*p*x 13+p*q*0)*(1)+(d^2*x 11-d*q*0-d*p*0+p*q*0)*(-1)+(d^2*x 12-d*q*x 13-d*p*x 13+p*q*0)*(-1)) = d^2*(x 4*(-1)+x 5*(1)+x 6*(1)+x 7*(1)+x 11*(-1)+x 12*(-1))-d*q*((x 8*(1)+x 10*(1)+x 12*(-1)+x 13*(-1))+(x 7*(-1)+x 10*(-1)+x 11*(1)+x 12*(1)))
  ring

lemma translated8 (x : Vec) (d p q : ℤ) :
    decode (shift d p q x) 8 = d^2*decode x 8-d*q*(decode x 3+decode x 5) := by
  simp only [column8,column3,column5]
  change ((d^2*x 2-d*q*x 7-d*p*x 9+p*q*x 13)*(1)+(d^2*x 3-d*q*x 8-d*p*x 9+p*q*x 13)*(-1)+(d^2*x 6-d*q*x 11-d*p*0+p*q*0)*(1)+(d^2*x 8-d*q*0-d*p*x 13+p*q*0)*(1)+(d^2*x 11-d*q*0-d*p*0+p*q*0)*(-1)+(d^2*x 12-d*q*x 13-d*p*x 13+p*q*0)*(-1)) = d^2*(x 2*(1)+x 3*(-1)+x 6*(1)+x 8*(1)+x 11*(-1)+x 12*(-1))-d*q*((x 8*(-1)+x 9*(-1)+x 11*(1)+x 12*(1))+(x 7*(1)+x 9*(1)+x 12*(-1)+x 13*(-1)))
  ring

lemma translated11 (x : Vec) (d p q : ℤ) :
    decode (shift d p q x) 11 = d^2*decode x 11-d*q*decode x 6-d*p*decode x 1+p*q*decode x 0 := by
  simp only [column11,column6,column1,column0]
  change ((d^2*x 1-d*q*0-d*p*x 11+p*q*0)*(-1)+(d^2*x 3-d*q*x 8-d*p*x 9+p*q*x 13)*(1)+(d^2*x 4-d*q*x 7-d*p*x 10+p*q*x 13)*(1)+(d^2*x 6-d*q*x 11-d*p*0+p*q*0)*(-1)+(d^2*x 7-d*q*0-d*p*x 13+p*q*0)*(-1)+(d^2*x 8-d*q*0-d*p*x 13+p*q*0)*(-1)+(d^2*x 9-d*q*x 13-d*p*0+p*q*0)*(-1)+(d^2*x 10-d*q*x 13-d*p*0+p*q*0)*(-1)+(d^2*x 11-d*q*0-d*p*0+p*q*0)*(2)+(d^2*x 12-d*q*x 13-d*p*x 13+p*q*0)*(1)+(d^2*x 13-d*q*0-d*p*0+p*q*0)*(1)) = d^2*(x 1*(-1)+x 3*(1)+x 4*(1)+x 6*(-1)+x 7*(-1)+x 8*(-1)+x 9*(-1)+x 10*(-1)+x 11*(2)+x 12*(1)+x 13*(1))-d*q*(x 7*(1)+x 8*(1)+x 11*(-1)+x 13*(-1))-d*p*(x 9*(1)+x 10*(1)+x 11*(-1)+x 13*(-1))+p*q*(x 13*(2))
  ring

lemma translated12 (x : Vec) (d p q : ℤ) :
    decode (shift d p q x) 12 = d^2*decode x 12 := by
  simp only [column12]
  change ((d^2*x 2-d*q*x 7-d*p*x 9+p*q*x 13)*(-1)+(d^2*x 3-d*q*x 8-d*p*x 9+p*q*x 13)*(1)+(d^2*x 4-d*q*x 7-d*p*x 10+p*q*x 13)*(1)+(d^2*x 5-d*q*x 8-d*p*x 10+p*q*x 13)*(-1)+(d^2*x 7-d*q*0-d*p*x 13+p*q*0)*(-1)+(d^2*x 8-d*q*0-d*p*x 13+p*q*0)*(-1)+(d^2*x 9-d*q*x 13-d*p*0+p*q*0)*(-1)+(d^2*x 10-d*q*x 13-d*p*0+p*q*0)*(-1)+(d^2*x 11-d*q*0-d*p*0+p*q*0)*(1)+(d^2*x 12-d*q*x 13-d*p*x 13+p*q*0)*(2)+(d^2*x 13-d*q*0-d*p*0+p*q*0)*(1)) = d^2*(x 2*(-1)+x 3*(1)+x 4*(1)+x 5*(-1)+x 7*(-1)+x 8*(-1)+x 9*(-1)+x 10*(-1)+x 11*(1)+x 12*(2)+x 13*(1))
  ring

def scale (n : ℤ) (m : ℤ × ℤ × ℤ) := (n*m.1,n*m.2.1,n*m.2.2)

theorem translateMatrix (x : Vec) (d p q : ℤ) :
    reducedMatrix (decode (shift d p q x)) = scale (d^4) (reducedMatrix (decode x)) := by
  unfold reducedMatrix scale
  rw [translated0 x d p q,translated1 x d p q,translated2 x d p q,translated3 x d p q,translated4 x d p q,translated5 x d p q,translated6 x d p q,translated7 x d p q,translated8 x d p q,translated11 x d p q,translated12 x d p q]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

lemma scale_inj (d : ℤ) (h : d ≠ 0) {u v : ℤ × ℤ × ℤ} (e : scale d u = scale d v) :
    u = v := by
  exact Prod.ext (mul_left_cancel₀ h (congrArg Prod.fst e))
    (Prod.ext (mul_left_cancel₀ h (congrArg (fun x => x.2.1) e))
      (mul_left_cancel₀ h (congrArg (fun x => x.2.2) e)))

lemma scaledRead {V : Type} (p : Port → V) (l : List (Edge V)) :
    reducedMatrix (decode (signature p l)) = scale 4 (centered (raw p l)) := by
  rw [centeredEq]
  unfold reducedMatrix scale
  simp only [decoded]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

theorem matrixFromCompact {V : Type} {p : Port → V} (inj : Function.Injective p)
    {l k : List (Edge V)} (h : compact (signature p l) = compact (signature p k)) :
    centered (raw p l) = centered (raw p k) := by
  obtain ⟨eq,d⟩ := normalSeparates h
  have u := congrArg (fun z => reducedMatrix (decode z)) eq
  dsimp only [normal] at u
  rw [translateMatrix,translateMatrix,scaledRead,scaledRead,← d] at u
  exact scale_inj 4 (by decide) (scale_inj _ (pow_ne_zero 4 (topPositive inj l).ne') u)

theorem matrixFromTests {V : Type} {p : Port → V} (inj : Function.Injective p)
    {l k : List (Edge V)} (h : panel (signature p l) (signature p k)) :
    centered (raw p l) = centered (raw p k) :=
  matrixFromCompact inj ((compact_iff inj l k).mpr ((panel_iff inj l k).mp h))

end ForestWords.Four
