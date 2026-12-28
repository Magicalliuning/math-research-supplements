import Mathlib
namespace RecordPenalty
def x (i j : Fin 4) : ℝ := if i=0 ∧ j=1 then 1 else 0

theorem test (δ : ℝ) (hd : 0 < δ) :
    let Δ := ∑ j : Fin 4, (x 0 j - x j 0)^2
    Δ=1 ∧ δ*(Δ/2)=δ/2 ∧ δ/4 < δ*(Δ/2) := by
  have h : (∑ j : Fin 4, (x 0 j - x j 0)^2) = 1 := by
    norm_num [Fin.sum_univ_succ, x]
  dsimp only
  rw [h]
  exact ⟨rfl, by ring, by linarith⟩

theorem normalization (s d δ : ℝ) (hd : d*(s-1)=8) (hδ : δ*(s^2-1)=8) :
    s - 4/(s-1) + 4/(s^2-1) = s - d/2 + δ/2 := by
  have h : s-1 ≠ 0 := by intro hz; rw [hz] at hd; norm_num at hd
  have h' : s^2-1 ≠ 0 := by intro hz; rw [hz] at hδ; norm_num at hδ
  have h1 : 4/(s-1)=d/2 := (div_eq_iff h).mpr (by linarith)
  have h2 : 4/(s^2-1)=δ/2 := (div_eq_iff h').mpr (by linarith)
  rw [h1,h2]

#print axioms test
#print axioms normalization
end RecordPenalty
