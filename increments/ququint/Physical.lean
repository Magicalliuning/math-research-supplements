import PseudoWitness

/-!
# The stated moment constraints hold for every full-support pure input
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintRelaxation
noncomputable section

def phaseTerm (z : F2 → ℂ) (u w x : F2) :=
  star (z (x+w+u)) * z (x+w) * (z (x+u) * star (z x))

def realGram (z : F2 → ℂ) (x y : F2) := (z x * star (z y)).re

def physical (z : F2 → ℂ) (u w : F2) := realGram (phaseTerm z u w)

lemma realGramForm (z : F2 → ℂ) (f : F2 → ℝ) :
    form (realGram z) f = (∑ x, (z x).re * f x)^2 + (∑ x, (z x).im * f x)^2 := by
  rw [sq (∑ x, (z x).re * f x), sq (∑ x, (z x).im * f x),sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [realGram,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

lemma cross (z : F2 → ℂ) (u w x y : F2) :
    physical z u w x y =
    (((list4 u w x y).map z).prod * star ((list4 u w y x).map z).prod).re := by
  simp only [physical,realGram,phaseTerm,list4,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,star_mul,star_star,star_one]
  congr 1
  ring

theorem physical_inclusion (z : F2 → ℂ) (hn : IsNormalized z) (h : ∀ x, z x ≠ 0) :
    Relaxed (fun x => ‖z x‖^2) (physical z) := by
  refine ⟨fun x => pow_pos (norm_pos_iff.mpr (h x)) _,hn,?_,?_,?_,?_⟩
  · intro u w x y _ _
    simp only [physical,realGram,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  · intro u w x _ _
    unfold physical realGram
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,← Complex.sq_norm]
    simp only [phaseTerm,norm_mul,norm_star,mul_pow]
    ring
  · intro u w _ _ f
    rw [physical,realGramForm]
    positivity
  · intro u w x y v t r s _ _ _ _ _ _ a b
    rw [cross,cross,(a.map z).prod_eq,(b.map z).prod_eq]

theorem physical_energy (z : F2 → ℂ) :
    E (physical z) =
      ∑ u ∈ S, ∑ w ∈ S, ‖∑ x, phaseTerm z u w x‖^2 := by
  unfold E physical realGram
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  rw [show ‖∑ x, phaseTerm z u w x‖^2 =
    ((∑ x, phaseTerm z u w x) * star (∑ x, phaseTerm z u w x)).re by
      rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]]
  rw [star_sum,sum_mul,Complex.re_sum]
  exact sum_congr rfl fun x _ => by rw [mul_sum,Complex.re_sum]

end
end QuquintRelaxation
