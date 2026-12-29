import NegativeTriple

/-! A strict obstruction for the scalar relaxation using the two complete
arcs. No physical witness realization is asserted. -/
noncomputable section
namespace Qutrit.TailSix
open U126

def sampleW : Spec := fun i =>
  if i.val = 0 then -43/100 else if i.val = 1 then -25/100 else
  if i.val = 2 then -24/100 else 32/100

def ScalarLaws (w : Spec) : Prop :=
  Monotone w ∧ total w = 1 ∧ squareSum w < 1 ∧
    4*(negPart w 0^2 + negPart w 1^2) < 1 ∧
    ∀ b : ℝ, (2-b^2)*(-w 0) + b*tailLoss w < 1

theorem sample_laws : ScalarLaws sampleW := by
  have hs : Monotone sampleW := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i; fin_cases i <;> norm_num [sampleW]
  refine ⟨hs,?_,?_,?_,?_⟩
  · norm_num [total,sampleW,Fin.sum_univ_succ]
  · norm_num [squareSum,sampleW,Fin.sum_univ_succ]
  · norm_num [negPart,sampleW]
  · have he : tailLoss sampleW = 49/100 := by
      norm_num [tailLoss,tailWeight,sampleW,negPart,Fin.sum_univ_succ]
    intro b
    rw [he,show -sampleW 0 = 43/100 by norm_num [sampleW]]
    linarith [sq_nonneg (86*b-49)]

theorem scalar_gap :
    ScalarLaws sampleW ∧
    ∃ a b d : ℝ, b ≤ a ∧ d ≤ b ∧ 0 < d ∧ a^2+b^2+d^2+a*b*d = 4 ∧
      Feasible (triple a b d) ∧ price (triple a b d) sampleW < 0 := by
  obtain ⟨a,b,d,ha,hb,hd,he,hp⟩ := selected
    (by norm_num : (0 : ℝ) < 24/100)
    (by norm_num : (24 : ℝ)/100 ≤ 25/100) (by norm_num : (25 : ℝ)/100 ≤ 43/100)
    (by norm_num) (by norm_num [score3])
  refine ⟨sample_laws,a,b,d,ha,hb,hd,he,(triple_test ha hb hd.le).mpr he.le,?_⟩
  rw [triple_price,sample_laws.2.1]
  norm_num [score3,sampleW] at hp ⊢
  linarith

#print axioms sample_laws
#print axioms scalar_gap
end Qutrit.TailSix
