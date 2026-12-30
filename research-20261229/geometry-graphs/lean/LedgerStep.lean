import LayerLinear

/-! Variance plus an influence term. The extra term pays for the variance of a new bit in the dense case. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

def debt (k I : ℝ) := 2*I^2/(5*k)

lemma debt_split {k l I A B g : ℝ} (hk : 0 < k) (hl : 0 < l) (h : A+B=2*(I-g)) :
    2*debt ((k+l)/2) (I-g) ≤ debt k A + debt l B := by
  have hkl : 0 < k+l := by linarith
  rw [show I-g = (A+B)/2 by linarith]
  unfold debt
  field_simp
  nlinarith only [sq_nonneg (A*l-B*k)]

lemma debt_drop {k I g : ℝ} (hk : 0 < k) (hl : 0 < k-1)
    (hg : 0 ≤ g) (hi : 5*k*g ≤ I) :
    g^2 + debt k I ≤ debt ((k+(k-1))/2) (I-g) := by
  have hp : 0 < k+(k-1) := by linarith
  unfold debt
  field_simp
  linarith only [sq_nonneg (I-5*k*g),
    mul_nonneg hk.le (mul_nonneg hg (sub_nonneg.mpr hi)),mul_nonneg hk.le (sq_nonneg g)]

lemma debt_step {k l I A B g : ℝ} (hk : 0 < k) (hl : 0 < l) (h : A+B=2*(I-g))
    (hg : 0 ≤ g) (hi : 5*k*g ≤ I) (hd : l=k ∧ g=0 ∨ l=k-1) :
    2*g^2 + 2*debt k I ≤ debt k A + debt l B := by
  apply le_trans _ (debt_split hk hl h)
  rcases hd with ⟨rfl,rfl⟩|rfl
  · rw [show (l+l)/2=l by ring]
    simp
  linarith only [debt_drop hk hl hg hi]

variable {n : ℕ}
def conn (R W : Edges n) := avg R W (level components 1)
def next (R W : Edges n) := avg R W (strip components 1)
def influence (R W : Edges n) := -total R W (level components 1)

lemma span (s : Fin n) (R W : Edges n) :
    0 ≤ influence R W ∧ influence R W ≤ R.card * next R W ∧
    (influence R W)^2 ≤ R.card * (conn R W * (1-conn R W)) := by
  have hb := (region_law s).layer_bound drop_values 1 R W
  refine ⟨hb.1,hb.2.1.trans ?_,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (mark_bounds R W _).1
    simpa using sum_le_sum (fun e (_ : e ∈ R) => ((region_law s).range W e).2)
  have hv := bessel R W (level components 1)
  unfold level at hv
  rw [var_mark] at hv
  unfold influence total conn level
  rw [neg_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg R.card))
  simpa using sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ))
    (jump R W (mark (fun X => components X ≤ 1)))

lemma debt_pick (s : Fin n) (R W : Edges n) (hne : R.Nonempty)
    (hh : 5 * components W ≤ R.card) :
    ∃ e ∈ R, 2*jump R W (level components 1) e ^ 2 + 2*debt (components W) (influence R W) ≤
      debt (components W) (influence (R.erase e) W) +
      debt (components (insert e W)) (influence (R.erase e) (insert e W)) := by
  obtain ⟨e,he,hm⟩ := exists_min_image R (fun e => -jump R W (level components 1) e) hne
  have hj := (region_law s).layer_jump 1 W he
  have hmin := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul,sum_neg_distrib] at hmin
  have lo (X : Edges n) : 0 < components X :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,here X s⟩)
  refine ⟨e,he,?_⟩
  rw [← neg_sq (jump R W (level components 1) e)]
  apply debt_step (lo W) (lo (insert e W)) _ hj.1
    ((mul_le_mul_of_nonneg_right hh hj.1).trans hmin)
  · rcases drop_values W e with h|h
    · exact Or.inl ⟨by unfold drop at h; linarith,by rw [hj.2.2 h,neg_zero]⟩
    exact Or.inr (by unfold drop at h; linarith)
  have ht := split_total W (level components 1) he
  unfold influence
  unfold total at ht ⊢
  linarith only [ht]

#print axioms debt_step
#print axioms debt_pick
end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
