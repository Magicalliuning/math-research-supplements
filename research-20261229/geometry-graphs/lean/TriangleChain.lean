import TriangleLine
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace SquareFan
variable {g : Plane → ℝ}

private lemma cross_lines (x a b c : Plane) (h : wedge (x-c) (b-a) ≠ 0) :
    ∃ s t : ℝ, along a b s = along c x t := by
  refine ⟨wedge (a-c) (x-c)/wedge (x-c) (b-a),
    wedge (a-c) (b-a)/wedge (x-c) (b-a),?_⟩
  simp [wedge] at h
  ext <;> simp [along,wedge] <;> field_simp <;> ring

private lemma splice (hg : Continuous g) (x a c : Plane) (t : ℝ) :
    S g x a c = S g x a (along c x t) - S g c a (along c x t) := by
  have h := S_split hg a c x t
  rw [S_rot hg x a c,S_rot hg x a (along c x t),S_flip g a (along c x t) c,
    S_rot hg c a (along c x t)] at h
  linarith only [h]

private lemma chain_aux (hg : Continuous g) (x a b c : Plane)
    (h : wedge (x-c) (b-a) ≠ 0) :
    S g x a b = S g c a b + S g x a c - S g x b c := by
  obtain ⟨s,t,he⟩ := cross_lines x a b c h
  have hx := S_split hg x a b s
  have hc := S_split hg c a b s
  rw [he,S_flip g x b (along c x t)] at hx
  rw [he,S_flip g c b (along c x t)] at hc
  linarith only [hx,hc,splice hg x a c t,splice hg x b c t]

theorem S_chain (hg : Continuous g) (x a b c : Plane) (h : area c a b ≠ 0) :
    S g x a b = S g c a b + S g x a c - S g x b c := by
  by_cases h₁ : wedge (x-c) (b-a) = 0
  · by_cases h₂ : wedge (x-b) (c-a) = 0
    · have h₃ : wedge (x-a) (b-c) ≠ 0 := by
        intro hn
        apply h
        have hD : wedge (x-c) (b-a) - wedge (x-b) (c-a) - wedge (x-a) (b-c) =
            2*area c a b := by simp [area,wedge]; ring
        linarith only [hD,h₁,h₂,hn]
      have hh := chain_aux hg x c b a h₃
      rw [S_flip g x b c,S_flip g x a c,S_flip g x a b,
        S_flip g a b c,S_rot hg c a b] at hh
      linarith only [hh]
    · have hh := chain_aux hg x a c b h₂
      rw [S_flip g x b c,S_rot hg c b a,S_flip g c a b] at hh
      linarith only [hh]
  · exact chain_aux hg x a b c h₁

lemma S_diameter (hg : Continuous g) (x a : Plane) :
    S g x a (-a) = S g x a 0 - S g x (-a) 0 := by
  have h₀ : along a (-a) (1/2) = 0 := by
    ext <;> simp [along] <;> ring
  have h := S_split hg x a (-a) (1/2)
  rwa [h₀,S_flip g x (-a) 0,← sub_eq_add_neg] at h

#print axioms S_chain
end SquareFan
