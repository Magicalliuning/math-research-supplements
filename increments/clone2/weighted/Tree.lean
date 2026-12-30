import weighted.Price

/-! A certificate-independent two-coordinate evaluator for the signed residual. -/
noncomputable section
namespace Clone2.SOS.WordBound
open Matrix Clone2.Physical Clone2.SOS.Fast
open scoped ComplexOrder BigOperators InnerProductSpace

def row (D : ℤ) (fee : ℕ → ℤ × ℤ) (k : ℕ) (z : ℤ) : ℤ × ℤ :=
  if k = 0 then (D*z,0)
  else if k = 1 then (0,D*z)
  else (|z| * (fee k).1,|z| * (fee k).2)

def total (D : ℤ) (fee : ℕ → ℤ × ℤ) : ℕ → ℕ → ℕ → IntTree → ℤ × ℤ
  | 0, base, _, .leaf z => row D fee base z
  | n+1, base, stride, .node l r =>
      total D fee n base (2*stride) l + total D fee n (base+stride) (2*stride) r
  | _, _, _, _ => (0,0)

def value (a b : ℝ) (z : ℤ × ℤ) := (z.1:ℝ)*a+(z.2:ℝ)*b

theorem value_add (a b : ℝ) (p q : ℤ × ℤ) :
    value a b (p+q) = value a b p + value a b q := by
  simp only [value,Prod.fst_add,Prod.snd_add,Int.cast_add]
  ring

theorem row_bound {D : ℤ} {fee : ℕ → ℤ × ℤ} {M : ℕ → ℝ}
    (hd : 0 ≤ (D : ℝ))
    (h : ∀ k, (D:ℝ)*|M k| ≤ value (M 0) (M 1) (fee k)) (k : ℕ) (z : ℤ) :
    (D:ℝ)*((z:ℝ)*M k) ≤ value (M 0) (M 1) (row D fee k z) := by
  unfold row
  split_ifs with h0 h1
  · subst k; simp [value,mul_assoc]
  · subst k; simp [value,mul_assoc]
  calc
    _ ≤ (D:ℝ) * |(z:ℝ)*M k| := mul_le_mul_of_nonneg_left (le_abs_self _) hd
    _ = |(z:ℝ)| * ((D:ℝ) * |M k|) := by rw [abs_mul]; ring
    _ ≤ |(z:ℝ)| * value (M 0) (M 1) (fee k) :=
      mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)
    _ = _ := by simp only [value,Int.cast_mul,Int.cast_abs]; ring

theorem total_bound {D : ℤ} {fee : ℕ → ℤ × ℤ} {M : ℕ → ℝ}
    (hd : 0 ≤ (D : ℝ))
    (h : ∀ k, (D:ℝ)*|M k| ≤ value (M 0) (M 1) (fee k))
    (d base stride : ℕ) (t : IntTree) :
    (D:ℝ)*t.eval M d base stride ≤ value (M 0) (M 1) (total D fee d base stride t) := by
  induction d generalizing base stride t with
  | zero =>
    cases t with
    | leaf z => exact row_bound hd h base z
    | _ => simp [IntTree.eval,total,value]
  | succ d ih =>
    cases t with
    | node l r =>
      rw [IntTree.eval,total,value_add,mul_add]
      exact add_le_add (ih _ _ _) (ih _ _ _)
    | _ => simp [IntTree.eval,total,value]

def ledger (u v d : ℕ) (tags : ValTree TagN) (t : IntTree) :=
  total (scale u v) (fun k => tagPrices u v (tags.get d k)) d 0 1 t

theorem value_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℤ × ℤ) :
    value a b p ≤ (max p.1 p.2 : ℤ) * (a + b) := by
  unfold value
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left p.1 p.2) ha)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right p.1 p.2) hb)

end Clone2.SOS.WordBound
