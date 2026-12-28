import BiasedCost
import RegionCount

/-! Repeated light updates give an exponentially small coefficient on
the initial block count in the bound for the logarithmic moment. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace FairCube
variable {E : Type*} [DecidableEq E] {R W : Finset E} {f : Finset E → ℝ}

theorem Law.extra (h : Law f) (R W Y : Finset E) : avg R (W ∪ Y) f ≤ avg R W f := by
  apply le_trans (b := avg R W (fun x => f (x ∪ Y)))
  · simp only [avg,union_right_comm W Y]
    exact le_rfl
  apply mono
  intro X _
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert e Y he ih =>
    have hh := (h.range ((W ∪ X) ∪ Y) e).1
    rw [drop] at hh
    rw [union_insert]
    linarith only [ih,hh]

end FairCube
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n d : ℕ} {p : ℝ}

theorem bias_contract (s : Fin n) (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : p*d=1)
    (R W : Edges n) :
    2*bias p R W components ≤ components W + 2^(2*d)*avg R W components := by
  have hu (X : Edges n) (_ : X ⊆ R) : (d:ℝ)*components (W ∪ X) ≤
      (∑ e ∈ R, drop components (W ∪ X) e) + 2^(2*d)*avg R W components := by
    have ha := sparse_bound R (W ∪ X) (2*d)
    rw [Nat.cast_mul,Nat.cast_ofNat] at ha
    have hb := (region_law s).extra R W X
    have hc : 0 ≤ avg R W components := by linarith only [(region_law s).mean R W]
    linarith only [ha,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (2:ℝ)^(2*d)),
      mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(2*d)) hc,(region_law s).unit (W ∪ X)]
  have hh := bias_mono hp hp' (f := fun X => (d:ℝ)*components X)
      (g := fun X => (∑ e ∈ R, drop components X e)+2^(2*d)*avg R W components)
      (W := W) (R := R) hu
  rw [bias_scale,bias_add,bias_const] at hh
  have hh' := mul_le_mul_of_nonneg_left hh hp
  rw [← mul_assoc,hd,one_mul] at hh'
  have hn : 0 ≤ avg R W components := by linarith only [(region_law s).mean R W]
  linarith only [hh',(region_law s).bias_residual hp hp' R W,
    mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ 2^(2*d)*avg R W components)]

theorem bias_decay (s : Fin n) (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : p*d=1)
    (R : Edges n) (j : ℕ) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q ≤ j*p ∧ ∀ W : Edges n,
      bias q R W components ≤ components W/2^j + 2^(2*d)*avg R W components := by
  induction j with
  | zero =>
    refine ⟨0,le_rfl,zero_le_one,by simp,?_⟩
    intro W
    have he : bias 0 R W components = components W := by
      induction R using Finset.induction_on with
      | empty => simp
      | @insert e R he ih => rw [bias_insert 0 W _ he]; simpa using ih
    have hn : 0 ≤ avg R W components := by linarith only [(region_law s).mean R W]
    rw [he,pow_zero,div_one]
    exact le_add_of_nonneg_right (by positivity)
  | succ j ih =>
    obtain ⟨q,hq,hq',hqj,hu⟩ := ih
    have hm := sub_nonneg.mpr hq'
    refine ⟨q+(1-q)*p,by positivity,?_,?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left hp' hm]
    · rw [Nat.cast_succ]
      linarith only [hqj,mul_nonneg hq hp]
    intro W
    rw [← bias_twice]
    have hh (X) (_ : X ⊆ R) : 2*bias p R (W ∪ X) components ≤
        components (W ∪ X) + 2^(2*d)*avg R W components :=
      (bias_contract s hp hp' hd R _).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((region_law s).extra R W X) (by positivity)))
    have hh' := bias_mono hq hq' (f := fun X => 2*bias p R X components)
      (g := fun X => components X + 2^(2*d)*avg R W components) (W := W) (R := R) hh
    rw [bias_scale,bias_add,bias_const] at hh'
    rw [pow_succ (2:ℝ) j,← div_div]
    linarith only [hu W,hh']

#print axioms bias_contract
#print axioms bias_decay
end OMA.S_half_connected_spanning_subgraphs.CutFlower
