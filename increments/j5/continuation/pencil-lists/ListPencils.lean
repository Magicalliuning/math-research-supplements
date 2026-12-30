import CommonList

/-! The eight ordered spectral gaps and the two Hildebrand pencils.
Coordinates use zero-based indices, so index 5 represents rank six.
This file needs the spectral definitions only. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace Qutrit.CommonList

abbrev Triple := Fin 3 → ℝ
abbrev Fees := Fin 8 → ℝ
abbrev Mask := Set (Fin 8)
abbrev Param := Triple × Triple

def mass (p : Triple) : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
def both (p : Param) : ℝ := mass p.1 + mass p.2
def step (j : Fin 8) : Spec := fun i => if i.val ≤ j.val then 1 else 0
def gaps (x : Spec) : Fees := fun i => x i.castSucc - x i.succ
def fromGaps (r : ℝ) (g : Fees) : Spec := r • (1 : Spec) + ∑ i, g i • step i
def usesGaps (S : Mask) (x : Spec) : Prop := ∀ i, i ∉ S → gaps x i = 0

def halfForm (d e : Fin 9) (p : Triple) : Spec →ₗ[ℝ] ℝ where
  toFun x := x 8 * p 0^2 + x e * p 1^2 + x 3 * p 2^2 -
    (x 0 - x 7) * (p 0 * p 1) - (x 1 - x d) * (p 0 * p 2) -
    (x 2 - x 4) * (p 1 * p 2)
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def charge (d e : Fin 9) (p : Triple) : Fees := fun i => -halfForm d e p (step i)
def score (p : Param) : Fees := charge 5 6 p.1 + charge 6 5 p.2

def ValidOn (S : Mask) (b : Fees) : Prop :=
  ∀ x : Spec, Feasible x → usesGaps S x → bill b x ≤ x 8

def Envelope (S : Mask) : Set Fees :=
  {b | ∃ p : Param, both p = 1 ∧ ∀ i ∈ S, b i ≤ score p i}

theorem mass_nonneg (p : Triple) : 0 ≤ mass p :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem mass_zero : mass 0 = 0 := by simp [mass]

theorem charge_zero (d e : Fin 9) : charge d e 0 = 0 := by
  funext i
  simp [charge,halfForm]

theorem halfForm_one (d e : Fin 9) (p : Triple) :
    halfForm d e p 1 = mass p := by simp [halfForm,mass]

theorem halfForm_eq (d e : Fin 9) (p : Triple) (x : Spec) :
    p ⬝ᵥ (H x d e *ᵥ p) = 2 * halfForm d e p x := by
  simp only [halfForm,LinearMap.coe_mk, AddHom.coe_mk, H, mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem halfForm_psd (d e : Fin 9) (x : Spec) :
    (H x d e).PosSemidef ↔ ∀ p : Triple, 0 ≤ halfForm d e p x := by
  constructor
  · intro h p
    have hz : 0 ≤ p ⬝ᵥ (H x d e *ᵥ p) := by simpa using h.dotProduct_mulVec_nonneg p
    rw [halfForm_eq] at hz
    linarith
  · intro h
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j; fin_cases i <;> fin_cases j <;> simp [H]
    · intro p
      simpa only [star_trivial, halfForm_eq] using
        (show 0 ≤ p ⬝ᵥ (H x d e *ᵥ p) by rw [halfForm_eq]; exact mul_nonneg (by norm_num) (h p))

theorem fromGaps_last (r : ℝ) (g : Fees) : fromGaps r g 8 = r := by
  have hz (i : Fin 8) : step i 8 = 0 := by
    exact if_neg (show ¬ (8 : Fin 9).val ≤ i.val by omega)
  simp [fromGaps,Finset.sum_apply,hz]

theorem step_gap (j i : Fin 8) : gaps (step j) i = if j = i then 1 else 0 := by
  simp only [gaps,step,Fin.val_castSucc,Fin.val_succ,Fin.ext_iff]
  split_ifs <;> norm_num <;> omega

theorem gaps_fromGaps (r : ℝ) (g : Fees) : gaps (fromGaps r g) = g := by
  funext i
  simp only [gaps,fromGaps,Pi.add_apply,Pi.smul_apply,Pi.one_apply,Finset.sum_apply,
    smul_eq_mul,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,← mul_sub]
  change ∑ j, g j * gaps (step j) i = _
  simp [step_gap]

theorem fromGaps_gaps (x : Spec) : fromGaps (x 8) (gaps x) = x := by
  funext j
  simp only [fromGaps, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one, Finset.sum_apply]
  fin_cases j <;> norm_num [Fin.sum_univ_succ, gaps, step] <;> ring!

theorem halfForm_fromGaps (d e : Fin 9) (p : Triple) (r : ℝ) (g : Fees) :
    halfForm d e p (fromGaps r g) = r * mass p - ∑ i, g i * charge d e p i := by
  simp only [fromGaps, map_add, map_sum, map_smul, halfForm_one, smul_eq_mul,
    charge, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]

theorem halfForm_price (d e : Fin 9) (p : Triple) (x : Spec) :
    halfForm d e p x = x 8 * mass p - bill (charge d e p) x := by
  conv_lhs => rw [← fromGaps_gaps x]
  exact halfForm_fromGaps _ _ _ _ _

theorem score_valid {p : Param} (hp : both p = 1) : Valid (score p) := by
  intro x hx
  have h₁ := (halfForm_psd _ _ _).mp hx.2.2.1 p.1
  have h₂ := (halfForm_psd _ _ _).mp hx.2.2.2 p.2
  rw [halfForm_price] at h₁ h₂
  have h : bill (score p) x = bill (charge 5 6 p.1) x + bill (charge 6 5 p.2) x := by
    simp only [score,bill,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  unfold both at hp
  rw [h]
  linear_combination h₁ + h₂ + x 8 * hp

theorem envelope_valid {S : Mask} {b : Fees} (he : b ∈ Envelope S) : ValidOn S b := by
  obtain ⟨p,hp,hb⟩ := he
  intro x hx hm
  refine le_trans (Finset.sum_le_sum ?_) (score_valid hp x hx)
  intro i _
  by_cases hi : i ∈ S
  · exact mul_le_mul_of_nonneg_left (hb i hi) (sub_nonneg.mpr (hx.1 (Fin.castSucc_le_succ i)))
  · change gaps x i * _ ≤ gaps x i * _
    rw [hm i hi, zero_mul, zero_mul]

theorem valid_univ (b : Fees) : ValidOn Set.univ b ↔ Valid b :=
  ⟨fun h x hx => h x hx (fun _ hi => (hi trivial).elim), fun h x hx _ => h x hx⟩

#print axioms halfForm_psd
#print axioms gaps_fromGaps
#print axioms halfForm_price
#print axioms score_valid
#print axioms envelope_valid
end Qutrit.CommonList
