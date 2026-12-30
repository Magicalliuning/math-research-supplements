import Lower
import Sections
namespace Pyramid
open Real

def crossW (X Y : ℕ → ℝ) (i : ℕ) :=
  Y i*X (i+1)-X i*Y (i+1)
def areaFan (X Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => areaFan X Y i + crossW X Y i
def momentFan (X Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => momentFan X Y i + crossW X Y i*(X i+X (i+1))

/-- A normalized graph of the upper rim, with the first reflected
point appended. left and right are chord inequalities from the two
axis endpoints. The fan centre (0,0) is interior. -/
structure Rim (k : ℕ) (X Y : ℕ → ℝ) : Prop where
  length : 0 < k
  root : X 0 = -1 ∧ Y 0 = 0
  endX : 0 < X k
  last : X (k+1)=X k ∧ Y (k+1) = -Y k
  upper : ∀ i, i < k → 0 < Y (i+1)
  inc : ∀ i, i < k → X i < X (i+1)
  left : ∀ i, i < k → (X i+1)*Y (i+1) ≤ (X (i+1)+1)*Y i
  right : ∀ i, i < k → (X k-X (i+1))*Y i ≤ (X k-X i)*Y (i+1)

theorem Rim.monoX {k : ℕ} {X Y : ℕ → ℝ} (h : Rim k X Y)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) : X i ≤ X j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.inc j hj).le

theorem Rim.positive {k : ℕ} {X Y : ℕ → ℝ} (h : Rim k X Y)
    (i : ℕ) (hi : 0 < i) (hk : i ≤ k) : 0 < Y i := by
  cases i with
  | zero => omega
  | succ j => exact h.upper j hk

theorem Rim.cross_pos {k : ℕ} {X Y : ℕ → ℝ} (h : Rim k X Y)
    (i : ℕ) (hi : i < k) : 0 < crossW X Y i := by
  have ha := h.inc i hi
  have hb := h.endX
  have hx := h.monoX (i+1) k hi le_rfl
  have hy := h.upper i hi
  by_cases hi0 : i = 0
  · subst i
    simp only [crossW,h.root.1,h.root.2,zero_mul,neg_one_mul,zero_sub,neg_neg]
    exact hy
  have hy' := h.positive i (by omega) hi.le
  rcases le_or_gt 0 (X (i+1)) with hp|hp
  · apply pos_of_mul_pos_right _ (show 0 ≤ X (i+1)+1 by linarith)
    unfold crossW
    linarith only [mul_nonneg hp (sub_nonneg.mpr (h.left i hi)),
      mul_pos hy (sub_pos.mpr ha)]
  · apply pos_of_mul_pos_right _ (show 0 ≤ X k-X i by linarith)
    unfold crossW
    linarith only [mul_nonneg (show 0 ≤ -X i by linarith) (sub_nonneg.mpr (h.right i hi)),
      mul_pos (mul_pos hb hy') (sub_pos.mpr ha)]

/-- The moment estimate from the fan at (-1,0), by telescoping. -/
theorem Rim.fan_limit {k : ℕ} {X Y : ℕ → ℝ} (h : Rim k X Y)
    (i : ℕ) (hi : i ≤ k) :
    momentFan X Y i - (2*X k-1)*areaFan X Y i + Y i*(2*X k-X i) ≤ 0 := by
  induction i with
  | zero => simp [momentFan,areaFan,h.root.2]
  | succ i ih =>
    have hl := h.left i hi
    have hx := h.monoX (i+1) k hi le_rfl
    have hu := h.inc i hi
    have e := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl)
        (show X i + X (i+1) - 2*X k ≤ 0 by linarith)
    rw [momentFan,areaFan,crossW]
    linarith only [ih (by omega),e]

theorem Rim.area_nonneg {k : ℕ} {X Y : ℕ → ℝ} (h : Rim k X Y)
    (i : ℕ) (hi : i ≤ k) : 0 ≤ areaFan X Y i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [areaFan]
    exact add_nonneg (ih (by omega)) (h.cross_pos i hi).le

theorem axis_inside (a b t h : ℝ) (hb : 0 < b) (hh : 0 < h)
    (hlo : -1 ≤ t) (hhi : t ≤ b) (ha : h^2/4 ≤ a*(t-a)) : -1 < a ∧ a < b := by
  have hp : 0 < a*(t-a) := lt_of_lt_of_le (by positivity) ha
  rcases mul_pos_iff.mp hp with ⟨h1,h2⟩|⟨h1,h2⟩ <;> constructor <;> linarith

theorem Rim.forced {k : ℕ} {X Y : ℕ → ℝ} (r : Rim k X Y)
    {a h : ℝ} (ha : -1 < a) (hb : a < X k) (hh : 0 < h)
    (blocked : ∀ i, i < k →
       0 ≤ block (X (i+1)) (Y (i+1)) (X i) (Y i) ∨
       0 ≤ block (X (i+1)) (Y (i+1)) (X (i+2)) (Y (i+2)) ∨
       h^2/4 ≤ block (X (i+1)) (Y (i+1)) a 0) :
    ∀ i, i < k → 0 ≤ block (X (i+1)) (Y (i+1)) (X i) (Y i) := by
  apply force_chain X Y k (r.positive k r.length le_rfl) r.last r.inc
  intro i hi
  rcases blocked i hi with hl|hr|hx
  · exact Or.inl hl
  · exact Or.inr hr
  have hy := r.upper i hi
  have hpos : 0 < block (X (i+1)) (Y (i+1)) a 0 :=
    lt_of_lt_of_le (by positivity) hx
  rcases le_or_gt (X (i+1)) 0 with hn|hn
  · left
    have hd : 0 < X (i+1)+1 := by
      have hm := r.monoX 0 i (by omega) hi.le
      rw [r.root.1] at hm
      linarith [r.inc i hi]
    have hl : 0 ≤ block (X (i+1)) (Y (i+1)) (-1) 0 := by
      unfold block at *
      linarith only [hpos,mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr ha.le)]
    apply nonneg_of_mul_nonneg_right _ hd
    have hc := mul_nonneg hy.le (sub_nonneg.mpr (r.left i hi))
    have he := mul_nonneg (sub_nonneg.mpr (r.inc i hi).le) hl
    unfold block at *
    linarith only [hc,he]
  · right
    have hr : 0 < block (X (i+1)) (Y (i+1)) (X k) 0 := by
      unfold block at *
      linarith only [hpos,mul_pos hn (sub_pos.mpr hb)]
    have hd : 0 < X k-X (i+1) := by
      unfold block at hr
      by_contra! hneg
      linarith only [hr,mul_nonpos_of_nonneg_of_nonpos hn.le hneg,sq_nonneg (Y (i+1))]
    have hi' : i+1 < k := by
      by_contra! hg
      rw [show i+1=k by omega] at hd
      linarith
    apply nonneg_of_mul_nonneg_right _ hd
    have hc := mul_nonneg hy.le (sub_nonneg.mpr (r.right (i+1) hi'))
    have he := mul_nonneg (sub_nonneg.mpr (r.inc (i+1) hi').le) hr.le
    unfold block at *
    linarith only [hc,he]

#print axioms Rim.monoX
#print axioms Rim.positive
#print axioms Rim.cross_pos
#print axioms Rim.fan_limit
#print axioms Rim.area_nonneg
#print axioms axis_inside
#print axioms Rim.forced
end Pyramid
