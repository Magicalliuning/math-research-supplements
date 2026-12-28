import Mathlib

/-! Local arithmetic and finite geometry for the 4 × 4 Delacorte bound.
Indices 0..15 denote labels 1..16, or cells in row-major order. -/
namespace DelacorteFour
abbrev I := Fin 16
abbrev Cell := Fin 4 × Fin 4
abbrev V := ℤ × ℤ

def v : I → V := ![(-3, -3), (-3, -1), (-3, 1), (-3, 3), (-1, -3), (-1, -1), (-1, 1), (-1, 3), (1, -3), (1, -1), (1, 1), (1, 3), (3, -3), (3, -1), (3, 1), (3, 3)]
def N (a : V) : ℤ := a.1^2 + a.2^2
def radius (i : I) := N (v i)
def corner (i : I) : Prop := radius i = 18
def edge (i : I) : Prop := radius i = 10
instance (i : I) : Decidable (corner i) := inferInstanceAs (Decidable (radius i = 18))
instance (i : I) : Decidable (edge i) := inferInstanceAs (Decidable (radius i = 10))
def w : I → ℤ := ![0,8,10,16,12,22,12,24,10,20,0,30,0,20,22,24]
def dualLabel (i : I) : ℤ := 10*w i + 8*(max (w i-22) 0 + max (8-w i) 0)
def dualCell (l : I) : ℤ := if corner l then 176 else if edge l then 0 else -64
def slack (i l : I) : ℤ := dualLabel i + dualCell l - w i * radius l

theorem coordinates : ∀ c : Cell, v (finProdFinEquiv c) =
    (2*((c.1 : ℕ) : ℤ)-3, 2*((c.2 : ℕ) : ℤ)-3) := by decide +kernel
theorem all_cells : (∑ i : I, v i) = 0 ∧ (∑ i : I, radius i) = 160 := by decide +kernel
theorem dual_total : (∑ i : I, dualLabel i) + (∑ l : I, dualCell l) = 3036 := by decide +kernel
theorem slack_gap : ∀ i l : I, slack i l = 0 ∨ 16 ≤ slack i l := by decide +kernel
theorem slack_rules : ∀ i l : I, slack i l = 0 →
    (22 < w i → corner l) ∧ (8 < w i → w i < 22 → edge l) ∧
    (w i = 22 → edge l ∨ corner l) := by decide +kernel
theorem w_values : w 2 = 10 ∧ w 3 = 16 ∧ w 4 = 12 ∧ w 6 = 12 ∧ w 7 = 24 ∧
    w 8 = 10 ∧ w 9 = 20 ∧ w 11 = 30 ∧ w 13 = 20 ∧ w 14 = 22 ∧ w 15 = 24 := by decide +kernel
theorem coord_odd : ∀ i : I, (v i).1 % 2 = 1 ∧ (v i).2 % 2 = 1 := by decide +kernel
theorem N_nonneg (u : V) : 0 ≤ N u := by unfold N; positivity

private theorem odd_square (z : ℤ) (h : z % 2 = 1) : z^2 = 1 ∨ 9 ≤ z^2 := by
  rcases lt_trichotomy z (-1) with h₁ | h₁ | h₁
  · right
    have lo : z ≤ -3 := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show z+3 ≤ 0 by omega) (show z-3 ≤ 0 by omega)]
  · subst z; decide
  · by_cases h' : z = 1
    · subst z; decide
    · right
      have hi : 3 ≤ z := by omega
      nlinarith [mul_nonneg (show 0 ≤ z-3 by omega) (show 0 ≤ z+3 by omega)]

theorem odd_norm (u : V) (hx : u.1 % 2 = 1) (hy : u.2 % 2 = 1) : N u = 2 ∨ 10 ≤ N u := by
  have h1 := odd_square u.1 hx
  have h2 := odd_square u.2 hy
  unfold N
  omega

theorem seven_pair : ∀ a b : I, v a + v b = 0 ∨ 24 ≤ 6*N (v a + v b) := by decide +kernel

set_option maxRecDepth 150000
set_option maxHeartbeats 0

/-- The sharp corner allocation under the remaining penalty budget. -/
theorem corner_budget : ∀ a : I, corner a → ∀ b : I, corner b → a ≠ b →
    ∀ c : I, corner c → ∀ e : I, edge e → ∀ d : I,
    4*N (v a+v b) + 2*N (v e+v a+v c+v b) + 2*N (v d+v c) < 16 →
    v a+v b=0 ∧ v d+v c=0 ∧ corner d ∧ 2*N (v e+v a+v c+v b)=8 := by decide +kernel

theorem four_corners : ∀ a : I, corner a → ∀ b : I, corner b → b ≠ a →
    ∀ c : I, corner c → c ≠ a → c ≠ b → ∀ d : I, corner d → d ≠ a → d ≠ b → d ≠ c →
    ∀ e : I, e ≠ a → e ≠ b → e ≠ c → e ≠ d → ¬ corner e := by decide +kernel

def fresh (l : I) (previous : List I) : Prop := edge l ∧ l ∉ previous
instance (l : I) (previous : List I) : Decidable (fresh l previous) := by unfold fresh; infer_instance

set_option synthInstance.maxSize 2048

/-- Seven different edge positions cannot simultaneously balance the 7 group
and make both three-term odd groups as small as possible. -/
theorem edge_obstruction : ∀ u : I, edge u →
    ∀ z : I, fresh z [u] → v u + v z = 0 →
    ∀ s : I, fresh s [u,z] → ∀ a : I, fresh a [u,z,s] →
    ∀ b : I, fresh b [u,z,s,a] → N (v a+v b+v s) = 2 →
    ∀ c : I, fresh c [u,z,s,a,b] → ∀ d : I, fresh d [u,z,s,a,b,c] →
    N (v c+v d+v s) ≠ 2 := by decide +kernel

end DelacorteFour
