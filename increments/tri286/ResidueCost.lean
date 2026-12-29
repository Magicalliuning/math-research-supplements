import OMAReductions.R_oeis_a286297_R1_H2_R1

/-! Three forbidden distance classes at an input progression of step five.
The two remaining classes cannot accommodate all the marks, even if
their order is arbitrary. -/
namespace Tri286.Pairing
open Finset OMA.R_oeis_a286297_R1_H2_R1

lemma no_thin_sequence (x D : ℕ → ℕ) (a : ℕ)
    (ix : Function.Injective x) (iD : Function.Injective D)
    (eq : ∀ i, x i+2*D i=a+5*i) (b c : ℕ)
    (thin : ∀ i, D i%5=b ∨ D i%5=c) : False := by
  let f (i : ℕ) := 2*(D i/5)+(if D i%5=b then 0 else 1)
  have inj : Function.Injective f := by
    intro i j e
    apply iD
    have hi := thin i
    have hj := thin j
    dsimp only [f] at e
    split_ifs at e <;> omega
  have cost (i : ℕ) : x i+5*f i ≤ a+5*i+5 := by
    have := eq i
    dsimp [f]
    split <;> omega
  let n := 2*(a+5)+2
  have h₁ := set_low_Q ((range n).image x) n (by simp [card_image_of_injective _ ix])
  have h₂ := set_low_Q ((range n).image f) n (by simp [card_image_of_injective _ inj])
  rw [sum_image ix.injOn] at h₁
  rw [sum_image inj.injOn] at h₂
  have h := sum_le_sum (s:=range n) (fun i _ => cost i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul] at h
  rw [← mul_sum] at h
  have hn : n=2*(a+5)+2 := rfl
  nlinarith only [h₁,h₂,h,twice_tri_Q n,congrArg (fun t => n*t) hn,show 0<n by omega]

lemma two_classes (a b : ℕ) (h : a%5 ≠ b%5) :
    ∃ u v : ℕ, ∀ d : ℕ, d%5≠0 → (d+b)%5≠a%5 → (2*d+b)%5≠a%5 →
       d%5=u ∨ d%5=v := by
  have clean (d : ℕ) (hi : (d+b)%5≠a%5) : d%5 ≠ (a+5-b%5)%5 := by omega
  have two (d : ℕ) (hi : (2*d+b)%5≠a%5) : (2*d)%5 ≠ (a+5-b%5)%5 := by omega
  have e : (a+5-b%5)%5=1 ∨ (a+5-b%5)%5=2 ∨ (a+5-b%5)%5=3 ∨ (a+5-b%5)%5=4 := by omega
  rcases e with e|e|e|e
  · exact ⟨2,4,fun d hd h₁ h₂ => by have := clean d h₁;have := two d h₂;omega⟩
  · exact ⟨3,4,fun d hd h₁ h₂ => by have := clean d h₁;have := two d h₂;omega⟩
  · exact ⟨1,2,fun d hd h₁ h₂ => by have := clean d h₁;have := two d h₂;omega⟩
  exact ⟨1,3,fun d hd h₁ h₂ => by have := clean d h₁;have := two d h₂;omega⟩

end Tri286.Pairing
