import gram.Header

/-! Final upper comparison. The two profiles include the long-word charges. -/
noncomputable section
namespace Clone2.Gram

def lo : ℝ := 57488965756 / 10^11
def hi : ℝ := 57488966429732551 / 10^17
def U : Profile :=
  ⟨459911725994675,459911725976278,19538,104163,21598,30983,33015⟩
def V : Profile :=
  ⟨459911725927320,459911725993570,199346,864867,401162,79543,203546⟩

theorem numeric : (capA U < 8*lo ∧ capB U < 8*lo) ∧ (capA V < 8*hi ∧ capB V < 8*hi) := by
  norm_num [lo,hi,capA,capB,U,V]

theorem main {I J K H : Type*} [Fintype I] [Fintype J] [Fintype K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {z : ℝ}
    (hu : z < 4*hi)
    (input : 4*lo ≤ z → Nonempty (Comparison J K I H lo hi U V z)) :
    z/4 < 57488965756 / 10^11 := by
  by_contra! bad
  have h : 4*lo ≤ z := by unfold lo; linarith only [bad]
  obtain ⟨c⟩ := input h
  exact rejects h hu c numeric.1 numeric.2

end Clone2.Gram
