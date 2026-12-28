import Mathlib.Tactic
namespace Erdos564PairLaw
open Finset
variable {I E V X J : Type*} [Fintype I] [Fintype E] [Fintype V] [Fintype J]

theorem nonposChoice [Nonempty I] (f : I → ℝ) (s : ∑ i, f i = 0) :
    ∃ i, f i ≤ 0 := by
  by_contra! h
  have u : 0 < ∑ i, f i := sum_pos (fun i _ => h i) univ_nonempty
  linarith

theorem heavy {D : ℝ} (hd : 0 < D) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (B : Finset V) (hb : ∀ v ∈ B, (∑ z, w z) / D < w v) :
    (B.card : ℝ) ≤ D := by
  rcases B.eq_empty_or_nonempty with h | h
  · simpa [h] using hd.le
  have h1 := sum_lt_sum_of_nonempty h hb
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 : ∑ z ∈ B, w z ≤ ∑ z, w z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun z _ _ => hw z)
  by_contra! e
  have nn : 0 ≤ ∑ z, w z := sum_nonneg fun v _ => hw v
  have h3 := mul_le_mul_of_nonneg_right e.le (div_nonneg nn hd.le)
  rw [mul_div_cancel₀ _ hd.ne'] at h3
  linarith

/-- Each bad replacement test is indexed by the template, position and deleted tuple. -/
theorem obstruction [Nonempty I] {Y : Type*} {D : ℝ} (hd : 0 < D)
    (valid : I → X → Prop) (p : X → E → ℝ) (hp : ∀ x e, 0 ≤ p x e)
    (other : J → X → Y) (val : J → X → V)
    (robust : ∀ (label : E → I) (B : I → J → Y → Finset V),
      (∀ i j y, ((B i j y).card : ℝ) ≤ D) →
      ∃ i x, valid i x ∧ (∀ e, 0 < p x e → label e = i) ∧
        ∀ j, val j x ∉ B i j (other j x))
    (w : I → E → ℝ) (h0 : ∀ e, ∑ i, w i e = 0)
    (b : I → J → Y → V → ℝ) (hn : ∀ i j y v, 0 ≤ b i j y v) :
    ∃ i x, valid i x ∧ (∑ e, p x e * w i e) +
      (∑ j, (b i j (other j x) (val j x) - (∑ v, b i j (other j x) v) / D)) ≤ 0 := by
  classical
  choose label hl using fun e => nonposChoice (fun i => w i e) (h0 e)
  let B := fun (i : I) (j : J) (y : Y) =>
    univ.filter fun v => (∑ z, b i j y z) / D < b i j y v
  have sz : ∀ i j y, ((B i j y).card : ℝ) ≤ D := by
    intro i j y
    exact heavy hd (b i j y) (hn i j y) _ fun _ hv => (mem_filter.mp hv).2
  obtain ⟨i, x, hx, hcol, hxB⟩ := robust label B sz
  refine ⟨i, x, hx, add_nonpos (sum_nonpos ?_) (sum_nonpos ?_)⟩
  · intro e _
    rcases eq_or_lt_of_le (hp x e) with z | pos
    · simp [← z]
    · apply mul_nonpos_of_nonneg_of_nonpos pos.le
      rw [← hcol e pos]
      exact hl e
  · intro j _
    apply sub_nonpos.mpr
    exact le_of_not_gt fun h => hxB j (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem shared [Nonempty I] (u : I → E → ℝ)
    (eq : ∀ i e, u i e - (∑ l, u l e) / Fintype.card I = 0)
    (tot : ∑ i, ∑ e, u i e = 1) :
    (∀ i l e, u i e = u l e) ∧ ∀ i, ∑ e, u i e = 1 / (Fintype.card I : ℝ) := by
  have he : ∀ i l e, u i e = u l e := fun i l e =>
    (sub_eq_zero.mp (eq i e)).trans (sub_eq_zero.mp (eq l e)).symm
  refine ⟨he, fun i => ?_⟩
  have h : ∑ l : I, ∑ e, u i e = 1 := by
    rw [← tot]
    exact sum_congr rfl fun l _ => sum_congr rfl fun e _ => he i l e
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at h
  exact (eq_div_iff (by positivity)).2 h

theorem mix {D : ℝ} (w a b : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, D * a i ≤ b i) :
    D * ∑ i, w i * a i ≤ ∑ i, w i * b i := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hc i) (hw i)

theorem chain {D a b : ℝ} {h : ℕ} (d : 0 ≤ D) (q : D * a ≤ b)
    (r : D ^ h * b ≤ 1) : D ^ (h+1) * a ≤ 1 := by
  rw [pow_succ, mul_assoc]
  exact (mul_le_mul_of_nonneg_left q (pow_nonneg d h)).trans r

theorem replace [DecidableEq V] (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (s : ∑ v, p v = 1)
    {D : ℝ} (h : ∀ v, D * p v ≤ 1) (B : Finset V) (bs : (B.card : ℝ) < D) :
    ∃ v, v ∉ B ∧ 0 < p v := by
  by_contra! h0
  have e : ∑ v ∈ B, p v = 1 := by
    rw [← s]
    exact sum_subset (subset_univ B) fun v _ hv => (h0 v hv).antisymm (hp v)
  have l : D * ∑ v ∈ B, p v ≤ ∑ _v ∈ B, (1 : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun v _ => h v
  simp [e] at l
  linarith

/-- The two sampling rules cannot also preserve a uniform single-vertex mean. -/
theorem biasedMeans {x y z u v w : ℝ} (xy : x < y) (yz : y < z)
    (uv : u < v) (vw : v < w) (same : x+y = v+w) :
    (u+v+w)/3 < (v+w)/2 ∧ (x+y)/2 < (x+y+z)/3 ∧ u+v+w < x+y+z := by
  constructor
  · linarith
  constructor <;> linarith

#print axioms biasedMeans
#print axioms nonposChoice
#print axioms heavy
#print axioms obstruction
#print axioms shared
#print axioms mix
#print axioms chain
#print axioms replace
end Erdos564PairLaw
