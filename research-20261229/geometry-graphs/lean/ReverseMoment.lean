import FairReverse
import DimensionFree

/-! A lower bound for every integer moment of the reciprocal of the
success probability, with the base optimal even on a single edge. -/
noncomputable section
open Finset Real
open scoped Classical
namespace FairCube
variable {E : Type*} [DecidableEq E] {f : Finset E → ℝ}

lemma join_step {c a b r p : ℝ} {j : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hu : 2*p ≤ 1)
    (hc : a*(1-p) ≤ c) (he : b*(1+(reverseBase j-1)*p) ≤ r) :
    a^j*b ≤ c^j*r := by
  have hq := reverse_ge j
  have hy := mul_le_mul_of_nonneg_left (sharp_one j hp hu) (by positivity : 0 ≤ a^j*b)
  have hz := mul_le_mul (pow_le_pow_left₀
    (mul_nonneg ha (by linarith : 0 ≤ 1-p)) hc j) he
    (mul_nonneg hb (by nlinarith only [hq,hp] : 0 ≤ 1+(reverseBase j-1)*p))
    (pow_nonneg (by nlinarith only [ha,hc,hu] : 0 ≤ c) _)
  rw [mul_pow] at hz
  linarith only [hy,hz]

theorem Law.reverse_moment (hf : Law f) (hd : ∀ x a, drop f x a = 0 ∨ drop f x a = 1)
    (R W : Finset E) (j : ℕ) (t : ℝ) (ht : f (W ∪ R) ≤ t) :
    expo f j (W ∪ R) ≤ (avg R W (level f t))^j * avg R W (expo f j) := by
  induction R using Finset.induction_on generalizing W with
  | empty =>
    rw [union_empty] at ht
    simp [level,mark,ht]
  | @insert e R he ih =>
    have hm := mem_insert_self e R
    have hp := hf.half hm W
    rw [union_insert,← insert_union] at ht ⊢
    apply (ih (insert e W) ht).trans
    have ha (g : Finset E → ℝ) : avg R (insert e W) g =
        avg (insert e R) (insert e W) g := by
      simpa only [erase_insert he] using forced W g hm
    rw [ha,ha]
    exact join_step (lower fun _ _ => level_nn _ _ _)
      (lower fun _ _ => (exp_pos _).le)
      hp.1 (hp.2.trans (hf.range W e).2) (hf.level_force hd _ _ _ _)
        (hf.expo_force hd _ _ _ j)

#print axioms Law.reverse_moment
end FairCube

open FairCube
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ}

lemma expo_regions (j : ℕ) : expo (components (n := n)) j =
    fun W => (reverseBase j)^(regions W).card := by
  funext W
  have h := reverse_ge j
  rw [expo,components,mul_comm,exp_nat_mul,exp_log (by linarith : 0 < reverseBase j)]

theorem reverse_moment (s : Fin n) (R W : Edges n) (j : ℕ) (t : ℝ)
    (ht : components (W ∪ R) ≤ t) :
    (reverseBase j)^(regions (W ∪ R)).card ≤
      (avg R W (level components t))^j *
      avg R W (fun x => (reverseBase j)^(regions x).card) := by
  simpa only [expo_regions] using (region_law s).reverse_moment drop_values R W j t ht

#print axioms reverse_moment
end OMA.S_half_connected_spanning_subgraphs.CutFlower
