import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Auto-generated kernel-verified Bernstein positivity certificates for `SixEdgePoly`.
All box identities are discharged by pure kernel reduction on `List ℤ` (`rfl`), with `ring`
applied only once per theorem to connect the original polynomial to its small integer table.
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice.SixEdgeBern

section Engine

def eval1 : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * eval1 cs x

def eval2 : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | row :: rows, x, y => eval1 row x + y * eval2 rows x y

def evalBB1 : ℕ → List ℤ → ℝ → ℝ
  | _, [], _ => 0
  | d, c :: cs, t => (c : ℝ) * (1 - t) ^ d + t * evalBB1 (d - 1) cs t

def evalBB2 : ℕ → ℕ → List (List ℤ) → ℝ → ℝ → ℝ
  | _, _, [], _, _ => 0
  | dx, dy, row :: rows, t, r => evalBB1 dx row t * (1 - r) ^ dy + r * evalBB2 dx (dy - 1) rows t r

def add1 : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add1 p q

def scale1 (s : ℤ) (p : List ℤ) : List ℤ := p.map (s * ·)

def mul1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add1 (scale1 a q) (0 :: mul1 p q)

def pow1 : List ℤ → ℕ → List ℤ
  | _, 0 => [1]
  | p, n + 1 => mul1 p (pow1 p n)

def bbToPow1 : ℕ → List ℤ → List ℤ
  | _, [] => []
  | d, c :: cs => add1 (scale1 c (pow1 [1, -1] d)) (0 :: bbToPow1 (d - 1) cs)

def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => add1 a b :: add2 p q

def scale2 (s : ℤ) (p : List (List ℤ)) : List (List ℤ) := p.map (scale1 s)

def scaleX2 (s : List ℤ) (p : List (List ℤ)) : List (List ℤ) := p.map (mul1 s)

def mulY2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: p, q => add2 (scaleX2 a q) ([] :: mulY2 p q)

def powY2 : List (List ℤ) → ℕ → List (List ℤ)
  | _, 0 => [[1]]
  | p, n + 1 => mulY2 p (powY2 p n)

def bbToPow2 : ℕ → ℕ → List (List ℤ) → List (List ℤ)
  | _, _, [] => []
  | dx, dy, row :: rows =>
      add2 (scaleX2 (bbToPow1 dx row) (powY2 [[1], [-1]] dy)) ([] :: bbToPow2 dx (dy - 1) rows)

def compHom1D (D a b : ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | 0, c :: _ => [c]
  | k + 1, c :: cs => add1 (scale1 (c * D ^ (k + 1)) [1]) (mul1 [a, b] (compHom1D D a b k cs))

def compHom2GoY (Dx ax bx Dy ay by_ : ℤ) (dx : ℕ) : ℕ → List (List ℤ) → List (List ℤ)
  | _, [] => []
  | 0, row :: _ => [compHom1D Dx ax bx dx row]
  | k + 1, row :: rows =>
      add2 (scale2 (Dy ^ (k + 1)) [compHom1D Dx ax bx dx row])
           (mulY2 [[ay], [by_]] (compHom2GoY Dx ax bx Dy ay by_ dx k rows))

def compHom2D (Dx ax bx Dy ay by_ : ℤ) (dx dy : ℕ) (p : List (List ℤ)) : List (List ℤ) :=
  compHom2GoY Dx ax bx Dy ay by_ dx dy p

private lemma eval1_add (p q : List ℤ) (x : ℝ) : eval1 (add1 p q) x = eval1 p x + eval1 q x := by
  induction p generalizing q with
  | nil => simp [add1, eval1]
  | cons a p ih =>
    cases q with
    | nil => simp [add1, eval1]
    | cons b q => simp [add1, eval1, ih]; ring

private lemma eval1_scale (s : ℤ) (p : List ℤ) (x : ℝ) : eval1 (scale1 s p) x = (s : ℝ) * eval1 p x := by
  induction p with
  | nil => simp [scale1, eval1]
  | cons a p ih =>
    change eval1 (s * a :: scale1 s p) x = (s : ℝ) * ((a : ℝ) + x * eval1 p x)
    simp only [eval1, ih]; push_cast; ring

private lemma eval1_mul (p q : List ℤ) (x : ℝ) : eval1 (mul1 p q) x = eval1 p x * eval1 q x := by
  induction p with
  | nil => simp [mul1, eval1]
  | cons a p ih => simp [mul1, eval1, eval1_add, eval1_scale, ih]; ring

private lemma eval1_pow (p : List ℤ) (n : ℕ) (x : ℝ) : eval1 (pow1 p n) x = (eval1 p x) ^ n := by
  induction n with
  | zero => simp [pow1, eval1]
  | succ n ih => simp [pow1, eval1_mul, ih, pow_succ']

private lemma eval1_bbToPow (d : ℕ) (cs : List ℤ) (t : ℝ) :
    eval1 (bbToPow1 d cs) t = evalBB1 d cs t := by
  induction cs generalizing d with
  | nil => simp [bbToPow1, eval1, evalBB1]
  | cons c cs ih =>
    simp only [bbToPow1, eval1_add, eval1_scale, eval1_pow, eval1, evalBB1, ih]
    push_cast; ring

private lemma evalBB1_nonneg {d : ℕ} {cs : List ℤ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hcs : ∀ c ∈ cs, 0 ≤ c) : 0 ≤ evalBB1 d cs t := by
  induction cs generalizing d with
  | nil => simp [evalBB1]
  | cons c cs ih =>
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcs c (by simp)
    have hrest : 0 ≤ evalBB1 (d - 1) cs t := ih (fun x hx => hcs x (by simp [hx]))
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    simp only [evalBB1]; positivity

private lemma eval2_add (p q : List (List ℤ)) (x y : ℝ) :
    eval2 (add2 p q) x y = eval2 p x y + eval2 q x y := by
  induction p generalizing q with
  | nil => simp [add2, eval2]
  | cons a p ih =>
    cases q with
    | nil => simp [add2, eval2]
    | cons b q => simp [add2, eval2, eval1_add, ih]; ring

private lemma eval2_scale (s : ℤ) (p : List (List ℤ)) (x y : ℝ) :
    eval2 (scale2 s p) x y = (s : ℝ) * eval2 p x y := by
  induction p with
  | nil => simp [scale2, eval2]
  | cons a p ih =>
    change eval2 (scale1 s a :: scale2 s p) x y = (s : ℝ) * (eval1 a x + y * eval2 p x y)
    simp only [eval2, eval1_scale, ih]; ring

private lemma eval2_scaleX (s : List ℤ) (p : List (List ℤ)) (x y : ℝ) :
    eval2 (scaleX2 s p) x y = eval1 s x * eval2 p x y := by
  induction p with
  | nil => simp [scaleX2, eval2]
  | cons a p ih =>
    change eval2 (mul1 s a :: scaleX2 s p) x y = eval1 s x * (eval1 a x + y * eval2 p x y)
    simp only [eval2, eval1_mul, ih]; ring

private lemma eval2_mulY (p q : List (List ℤ)) (x y : ℝ) :
    eval2 (mulY2 p q) x y = eval2 p x y * eval2 q x y := by
  induction p with
  | nil => simp [mulY2, eval2]
  | cons a p ih => simp [mulY2, eval2, eval2_add, eval2_scaleX, eval1, ih]; ring

private lemma eval2_powY (p : List (List ℤ)) (n : ℕ) (x y : ℝ) :
    eval2 (powY2 p n) x y = (eval2 p x y) ^ n := by
  induction n with
  | zero => simp [powY2, eval2, eval1]
  | succ n ih => simp [powY2, eval2_mulY, ih, pow_succ']

private lemma eval2_bbToPow (dx dy : ℕ) (rows : List (List ℤ)) (t r : ℝ) :
    eval2 (bbToPow2 dx dy rows) t r = evalBB2 dx dy rows t r := by
  induction rows generalizing dy with
  | nil => simp [bbToPow2, eval2, evalBB2]
  | cons row rows ih =>
    simp only [bbToPow2, eval2_add, eval2_scaleX, eval2_powY, eval1_bbToPow, eval2, eval1, evalBB2, ih]
    push_cast; ring

private lemma evalBB2_nonneg {dx dy : ℕ} {rows : List (List ℤ)} {t r : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hrows : ∀ row ∈ rows, ∀ c ∈ row, 0 ≤ c) : 0 ≤ evalBB2 dx dy rows t r := by
  induction rows generalizing dy with
  | nil => simp [evalBB2]
  | cons row rows ih =>
    have h1 := evalBB1_nonneg (d := dx) ht0 ht1 (hrows row (by simp))
    have h2 := ih (dy := dy - 1) (fun x hx => hrows x (by simp [hx]))
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    simp only [evalBB2]; positivity

private lemma eval1_compHom1D (D a b : ℤ) (hD : D ≠ 0) (k : ℕ) (p : List ℤ) (t : ℝ)
    (hlen : p.length ≤ k + 1) :
    eval1 (compHom1D D a b k p) t = ((D : ℝ) ^ k) * eval1 p (((a : ℝ) + (b : ℝ) * t) / (D : ℝ)) := by
  induction k generalizing p with
  | zero =>
    cases p with
    | nil => simp [compHom1D, eval1]
    | cons c cs =>
      have : cs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst this; simp [compHom1D, eval1]
  | succ k ih =>
    cases p with
    | nil => simp [compHom1D, eval1]
    | cons c cs =>
      have hD' : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD
      have hcs : cs.length ≤ k + 1 := by simp at hlen; omega
      simp only [compHom1D, eval1_add, eval1_scale, eval1_mul, eval1, mul_zero, add_zero, ih cs hcs]
      push_cast; field_simp; ring

private lemma eval2_compHom2D (Dx ax bx Dy ay by_ : ℤ) (hDx : Dx ≠ 0) (hDy : Dy ≠ 0)
    (dx dy : ℕ) (p : List (List ℤ)) (t r : ℝ)
    (hlenY : p.length ≤ dy + 1) (hlenX : ∀ row ∈ p, row.length ≤ dx + 1) :
    eval2 (compHom2D Dx ax bx Dy ay by_ dx dy p) t r =
      ((Dx : ℝ) ^ dx * (Dy : ℝ) ^ dy) *
        eval2 p (((ax : ℝ) + (bx : ℝ) * t) / (Dx : ℝ)) (((ay : ℝ) + (by_ : ℝ) * r) / (Dy : ℝ)) := by
  unfold compHom2D
  induction dy generalizing p with
  | zero =>
    cases p with
    | nil => simp [compHom2GoY, eval2]
    | cons row rows =>
      have : rows = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenY)
      subst this
      simp [compHom2GoY, eval2, eval1_compHom1D Dx ax bx hDx dx row t (hlenX row (by simp))]
  | succ dy ih =>
    cases p with
    | nil => simp [compHom2GoY, eval2]
    | cons row rows =>
      have hDy' : (Dy : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hDy
      have hrows : rows.length ≤ dy + 1 := by simp at hlenY; omega
      have hrowX : row.length ≤ dx + 1 := hlenX row (by simp)
      have hrowsX : ∀ x ∈ rows, x.length ≤ dx + 1 := fun x hx => hlenX x (by simp [hx])
      simp only [compHom2GoY, eval2_add, eval2_scale, eval2_mulY, eval2, eval1,
        mul_zero, add_zero, eval1_compHom1D Dx ax bx hDx dx row t hrowX, ih rows hrows hrowsX]
      push_cast; field_simp; ring

theorem cert1 {D a b s : ℤ} {d : ℕ} {p bs : List ℤ} {x : ℝ}
    (hD : 0 < D) (hs : 0 < s) (hb : 0 < b)
    (hlo : (a : ℝ) / (D : ℝ) ≤ x) (hhi : x ≤ ((a : ℝ) + (b : ℝ)) / (D : ℝ))
    (hlen : p.length ≤ d + 1)
    (heq : scale1 s (compHom1D D a b d p) = bbToPow1 d bs)
    (hpos : bs.all (fun c => decide (0 ≤ c)) = true) :
    0 ≤ eval1 p x := by
  have hD' : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hs' : (0 : ℝ) < (s : ℝ) := Int.cast_pos.mpr hs
  have hb' : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  let t : ℝ := ((D : ℝ) * x - (a : ℝ)) / (b : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (by have := (div_le_iff₀ hD').mp hlo; linarith) hb'.le
  have ht1 : t ≤ 1 := (div_le_one hb').mpr (by have := (le_div_iff₀ hD').mp hhi; linarith)
  have hxt : ((a : ℝ) + (b : ℝ) * t) / (D : ℝ) = x := by dsimp only [t]; field_simp; ring
  have hb_nn : 0 ≤ evalBB1 d bs t := evalBB1_nonneg ht0 ht1 (fun c hc => by
    have := List.all_eq_true.mp hpos c hc; simpa using this)
  have hid : (s : ℝ) * (D : ℝ) ^ d * eval1 p x = evalBB1 d bs t := by
    calc (s : ℝ) * (D : ℝ) ^ d * eval1 p x
        = (s : ℝ) * ((D : ℝ) ^ d * eval1 p (((a : ℝ) + (b : ℝ) * t) / (D : ℝ))) := by rw [hxt]; ring
      _ = eval1 (scale1 s (compHom1D D a b d p)) t := by
          rw [eval1_scale, eval1_compHom1D D a b hD.ne' d p t hlen]
      _ = eval1 (bbToPow1 d bs) t := by rw [heq]
      _ = evalBB1 d bs t := eval1_bbToPow d bs t
  have hfac : 0 < (s : ℝ) * (D : ℝ) ^ d := by positivity
  exact nonneg_of_mul_nonneg_right (hid.symm ▸ hb_nn) hfac

theorem cert2 {Dx ax bx Dy ay by_ s : ℤ} {dx dy : ℕ} {p bs : List (List ℤ)} {x y : ℝ}
    (hDx : 0 < Dx) (hDy : 0 < Dy) (hs : 0 < s) (hbx : 0 < bx) (hby : 0 < by_)
    (hx_lo : (ax : ℝ) / (Dx : ℝ) ≤ x) (hx_hi : x ≤ ((ax : ℝ) + (bx : ℝ)) / (Dx : ℝ))
    (hy_lo : (ay : ℝ) / (Dy : ℝ) ≤ y) (hy_hi : y ≤ ((ay : ℝ) + (by_ : ℝ)) / (Dy : ℝ))
    (hlenY : p.length ≤ dy + 1) (hlenX : ∀ row ∈ p, row.length ≤ dx + 1)
    (heq : scale2 s (compHom2D Dx ax bx Dy ay by_ dx dy p) = bbToPow2 dx dy bs)
    (hpos : bs.all (fun row => row.all (fun c => decide (0 ≤ c))) = true) :
    0 ≤ eval2 p x y := by
  have hDx' : (0 : ℝ) < (Dx : ℝ) := Int.cast_pos.mpr hDx
  have hDy' : (0 : ℝ) < (Dy : ℝ) := Int.cast_pos.mpr hDy
  have hs' : (0 : ℝ) < (s : ℝ) := Int.cast_pos.mpr hs
  have hbx' : (0 : ℝ) < (bx : ℝ) := Int.cast_pos.mpr hbx
  have hby' : (0 : ℝ) < (by_ : ℝ) := Int.cast_pos.mpr hby
  let t : ℝ := ((Dx : ℝ) * x - (ax : ℝ)) / (bx : ℝ)
  let r : ℝ := ((Dy : ℝ) * y - (ay : ℝ)) / (by_ : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (by have := (div_le_iff₀ hDx').mp hx_lo; linarith) hbx'.le
  have ht1 : t ≤ 1 := (div_le_one hbx').mpr (by have := (le_div_iff₀ hDx').mp hx_hi; linarith)
  have hr0 : 0 ≤ r := div_nonneg (by have := (div_le_iff₀ hDy').mp hy_lo; linarith) hby'.le
  have hr1 : r ≤ 1 := (div_le_one hby').mpr (by have := (le_div_iff₀ hDy').mp hy_hi; linarith)
  have hxt : ((ax : ℝ) + (bx : ℝ) * t) / (Dx : ℝ) = x := by dsimp only [t]; field_simp; ring
  have hyr : ((ay : ℝ) + (by_ : ℝ) * r) / (Dy : ℝ) = y := by dsimp only [r]; field_simp; ring
  have hb_nn : 0 ≤ evalBB2 dx dy bs t r := evalBB2_nonneg ht0 ht1 hr0 hr1 (fun row hrow c hc => by
    have h1 := List.all_eq_true.mp hpos row hrow
    have h2 := List.all_eq_true.mp h1 c hc
    simpa using h2)
  have hid : (s : ℝ) * ((Dx : ℝ) ^ dx * (Dy : ℝ) ^ dy) * eval2 p x y = evalBB2 dx dy bs t r := by
    calc (s : ℝ) * ((Dx : ℝ) ^ dx * (Dy : ℝ) ^ dy) * eval2 p x y
        = (s : ℝ) * (((Dx : ℝ) ^ dx * (Dy : ℝ) ^ dy) *
            eval2 p (((ax : ℝ) + (bx : ℝ) * t) / (Dx : ℝ)) (((ay : ℝ) + (by_ : ℝ) * r) / (Dy : ℝ))) := by
            rw [hxt, hyr]; ring
      _ = eval2 (scale2 s (compHom2D Dx ax bx Dy ay by_ dx dy p)) t r := by
          rw [eval2_scale, eval2_compHom2D Dx ax bx Dy ay by_ hDx.ne' hDy.ne' dx dy p t r hlenY hlenX]
      _ = eval2 (bbToPow2 dx dy bs) t r := by rw [heq]
      _ = evalBB2 dx dy bs t r := eval2_bbToPow dx dy bs t r
  have hfac : 0 < (s : ℝ) * ((Dx : ℝ) ^ dx * (Dy : ℝ) ^ dy) := by positivity
  exact nonneg_of_mul_nonneg_right (hid.symm ▸ hb_nn) hfac

end Engine


theorem bow_K_v78 {u s : ℝ} (u_lo : (0 : ℝ) ≤ u) (u_hi : u ≤ (39 / 50 : ℝ)) (s_lo : (0 : ℝ) ≤ s) (s_hi : s ≤ (1521 / 2500 : ℝ)) :
    0 ≤ 4 * (2 * (1 - u) + u * (1 - s)) * (13 / 200 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2 := by
  suffices h : 0 ≤ eval2 [[26, -13, 0, 0, 0, 0], [0, -63, 0, 0, 0, 0], [0, 0, 0, 100, 0, 0], [0, 0, 0, 0, 0, -50]] u s by
    have hid : eval2 [[26, -13, 0, 0, 0, 0], [0, -63, 0, 0, 0, 0], [0, 0, 0, 100, 0, 0], [0, 0, 0, 0, 0, -50]] u s = (50 : ℝ) * (4 * (2 * (1 - u) + u * (1 - s)) * (13 / 200 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  exact cert2 (Dx := 50) (ax := 0) (bx := 39) (Dy := 2500) (ay := 0) (by_ := 1521) (s := 1) (dx := 5) (dy := 3)
    (bs := [[126953125000000000000, 585253906250000000000, 1071484375000000000000, 972460937500000000000, 436718750000000000000, 77441406250000000000], [380859375000000000000, 1609781367187500000000, 2630531718750000000000, 2041500703125000000000, 726234843750000000000, 86343867187500000000], [380859375000000000000, 1463801015625000000000, 2046610312500000000000, 1251387972924375000000, 313852195848750000000, 26132894799375000000], [126953125000000000000, 439273554687500000000, 487562968750000000000, 182348207299375000000, 24336102098750000000, 1356641995751378050]])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) rfl (by decide)

theorem bow_K_v78_85 {u s : ℝ} (u_lo : (0 : ℝ) ≤ u) (u_hi : u ≤ (17 / 20 : ℝ)) (s_lo : (1521 / 2500 : ℝ) ≤ s) (s_hi : s ≤ (289 / 400 : ℝ)) :
    0 ≤ 4 * (2 * (1 - u) + u * (1 - s)) * (17 / 250 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2 := by
  suffices h : 0 ≤ eval2 [[68, -34, 0, 0, 0, 0], [0, -159, 0, 0, 0, 0], [0, 0, 0, 250, 0, 0], [0, 0, 0, 0, 0, -125]] u s by
    have hid : eval2 [[68, -34, 0, 0, 0, 0], [0, -159, 0, 0, 0, 0], [0, 0, 0, 250, 0, 0], [0, 0, 0, 0, 0, -125]] u s = (125 : ℝ) * (4 * (2 * (1 - u) + u * (1 - s)) * (17 / 250 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : u ≤ (17 / 40 : ℝ)
  ·
    exact cert2 (Dx := 40) (ax := 0) (bx := 17) (Dy := 10000) (ay := 6084) (by_ := 1141) (s := 1) (dx := 5) (dy := 3)
      (bs := [[6963200000000000000000, 29126386688000000000000, 46873546752000000000000, 36221740008512000000000, 13512386513024000000000, 1961037664829902584000], [20889600000000000000000, 86589624576000000000000, 137462498304000000000000, 104200849334112000000000, 37924702060224000000000, 5343932307611431050000], [20889600000000000000000, 85800089088000000000000, 134304356352000000000000, 99762063208100000000000, 35363413712200000000000, 4826118867957559062500], [6963200000000000000000, 28336851200000000000000, 43715404800000000000000, 31782953882500000000000, 10951098165000000000000, 1442960585024154296875]])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : s ≤ (13309 / 20000 : ℝ)
    ·
      exact cert2 (Dx := 40) (ax := 17) (bx := 17) (Dy := 20000) (ay := 12168) (by_ := 1141) (s := 1) (dx := 5) (dy := 3)
        (bs := [[15688301318639220672000, 48783921082200206720000, 52513235980128826880000, 24341041383105653760000, 6237796414145653760000, 994620018151061504000], [44908181208404555208000, 135234365686861552080000, 137011954597302208320000, 56768893531500416640000, 13652462825580416640000, 2520135982737766656000], [42794192955340257829000, 124441974809962578290000, 117426044069810313160000, 41784318974980626320000, 9349501161780626320000, 2195856593608250528000], [13574049425423046993375, 37988893803782469933750, 32916779846561879735000, 9335375614435759470000, 1913743538195759470000, 661904144161503788000]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      by_cases hc : u ≤ (51 / 80 : ℝ)
      ·
        exact cert2 (Dx := 80) (ax := 34) (bx := 17) (Dy := 20000) (ay := 13309) (by_ := 1141) (s := 1) (dx := 5) (dy := 3)
          (bs := [[434369581613537503788000, 1693746254894363278410000, 2564902794527377835230000, 1887038288924186752845000, 678321313297996064633750, 96390746372560419390125], [1236803315110336772200000, 4747870495979557791500000, 7044329784259761374500000, 5047604815154762061750000, 1756057609112527546312500, 240352589669879863893750], [1171840079747842810000000, 4422931272848021075000000, 6414735438140863225000000, 4459130847643294837500000, 1491783641814071128125000, 194817396041181338437500], [369397909766183500000000, 1368743758126376250000000, 1935118627499128750000000, 1298279590048693125000000, 413833797476519843750000, 50791488186955953125000]])
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) (by decide) rfl (by decide)
      ·
        by_cases hc : s ≤ (27759 / 40000 : ℝ)
        ·
          exact cert2 (Dx := 80) (ax := 51) (bx := 17) (Dy := 40000) (ay := 26618) (by_ := 1141) (s := 1) (dx := 5) (dy := 3)
            (bs := [[771125970980483355121000, 2284689203420865034140000, 2528781099541080091040000, 1511001037365365454720000, 668577825152419636480000, 169447460905344969728000], [2118099315150244488256500, 6016906955476381921710000, 6246161765510565124560000, 3562996202282204166080000, 1707558028877288110720000, 481443930092196296192000], [1929389628997244648790750, 5216170690106217658605000, 4984691050410713756280000, 2675013279209591675040000, 1449874334509647783360000, 461850132060727408896000], [582352220270577574846375, 1483525841004661165642500, 1266171458985123108380000, 621499547017945477840000, 409881752601574318560000, 149583695358354751616000]])
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) (by decide) rfl (by decide)
        ·
          by_cases hc : u ≤ (119 / 160 : ℝ)
          ·
            exact cert2 (Dx := 160) (ax := 102) (bx := 17) (Dy := 40000) (ay := 27759) (by_ := 1141) (s := 1) (dx := 5) (dy := 3)
              (bs := [[18635271048658482395084000, 70324591077720784637990000, 104190376205676348155310000, 76578764690828230181195000, 28594519377928734272363750, 4513014515238236396884875], [50071158164039065609200000, 184137645104845653387000000, 263996096427593841903000000, 186592560700763439553500000, 67035906368428273072875000, 10361097976135275450337500], [44440558157062297320000000, 158373943986374867700000000, 217658133153607491300000000, 145760732045813539850000000, 49469713193828564912500000, 7421383919071145146250000], [13002620975860724000000000, 44548931241960890000000000, 57824509258015410000000000, 35714381749924645000000000, 11009336203189376250000000, 1568869458141521125000000]])
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) (by decide) rfl (by decide)
          ·
            exact cert2 (Dx := 160) (ax := 119) (bx := 17) (Dy := 40000) (ay := 27759) (by_ := 1141) (s := 1) (dx := 5) (dy := 3)
              (bs := [[4513014515238236396884875, 16535625774453629696485000, 28343190276927811877680000, 30054908088062322145920000, 18524803670293569226240000, 4786678251467352051712000], [10361097976135275450337500, 36575073392924481430500000, 64749228798748272984000000, 75585353025530277696000000, 51002822104748858112000000, 13940865282860835225600000], [7421383919071145146250000, 24744125996882886550000000, 46858383258030826400000000, 63343855995079801600000000, 47550087244884915200000000, 13729527876785397760000000], [1568869458141521125000000, 4679358378225835000000000, 10394470450070480000000000, 17747269016309120000000000, 15034273358256640000000000, 4566701884895232000000000]])
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) (by decide) rfl (by decide)

theorem bow_K_v85_90 {u s : ℝ} (u_lo : (0 : ℝ) ≤ u) (u_hi : u ≤ (9 / 10 : ℝ)) (s_lo : (289 / 400 : ℝ) ≤ s) (s_hi : s ≤ (81 / 100 : ℝ)) :
    0 ≤ 4 * (2 * (1 - u) + u * (1 - s)) * (141 / 2000 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2 := by
  suffices h : 0 ≤ eval2 [[282, -141, 0, 0, 0, 0], [0, -641, 0, 0, 0, 0], [0, 0, 0, 1000, 0, 0], [0, 0, 0, 0, 0, -500]] u s by
    have hid : eval2 [[282, -141, 0, 0, 0, 0], [0, -641, 0, 0, 0, 0], [0, 0, 0, 1000, 0, 0], [0, 0, 0, 0, 0, -500]] u s = (500 : ℝ) * (4 * (2 * (1 - u) + u * (1 - s)) * (141 / 2000 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : u ≤ (9 / 20 : ℝ)
  ·
    exact cert2 (Dx := 20) (ax := 0) (bx := 9) (Dy := 400) (ay := 289) (by_ := 35) (s := 1) (dx := 5) (dy := 3)
      (bs := [[57753600000000000, 233092070400000000, 354832281600000000, 253222311840000000, 85548060480000000, 11106910184059500], [173260800000000000, 694107187200000000, 1043820748800000000, 731012418720000000, 240687339840000000, 30252412596906000], [173260800000000000, 688938163200000000, 1023144652800000000, 702500785920000000, 225016266240000000, 27295621408296000], [57753600000000000, 227923046400000000, 334156185600000000, 224710679040000000, 69876986880000000, 8148853132512000]])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : s ≤ (613 / 800 : ℝ)
    ·
      by_cases hc : u ≤ (27 / 40 : ℝ)
      ·
        exact cert2 (Dx := 40) (ax := 18) (bx := 9) (Dy := 800) (ay := 578) (by_ := 35) (s := 1) (dx := 5) (dy := 3)
          (bs := [[2843369007119232000, 10375115811954240000, 14481120169302720000, 9710048279554080000, 3203342290945560000, 436966178611668000], [8137362323082816000, 29201000061201120000, 39817087433523360000, 25866289531085040000, 8217112627353780000, 1086133515310134000], [7751755337874336000, 27321040958537520000, 36298831591132560000, 22730167911498840000, 6896851439864130000, 876991823383239000], [2457721514296752000, 8494852902185640000, 10961952905596920000, 6572559527995380000, 1882055754476535000, 227516881990960500]])
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) (by decide) rfl (by decide)
      ·
        exact cert2 (Dx := 40) (ax := 27) (bx := 9) (Dy := 800) (ay := 578) (by_ := 35) (s := 1) (dx := 5) (dy := 3)
          (bs := [[436966178611668000, 1166319495171120000, 1561957096456320000, 1856248814261760000, 1421555468067840000, 392209236455424000], [1086133515310134000, 2644222525747560000, 3574729124660160000, 5060627921306880000, 4271201849617920000, 1209074766170112000], [876991823383239000, 1873066793968260000, 2635029327915360000, 4717087191780480000, 4347829327000320000, 1250458817098752000], [227516881990960500, 393113065433070000, 616788771821520000, 1505416714215360000, 1493322031770240000, 432297043736064000]])
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) (by decide) rfl (by decide)
    ·
      by_cases hc : u ≤ (27 / 40 : ℝ)
      ·
        exact cert2 (Dx := 40) (ax := 18) (bx := 9) (Dy := 800) (ay := 613) (by_ := 35) (s := 1) (dx := 5) (dy := 3)
          (bs := [[2457721514296752000, 8494852902185640000, 10961952905596920000, 6572559527995380000, 1882055754476535000, 227516881990960500], [6994573747906176000, 23648076454576320000, 29472885842448960000, 16705189256473440000, 4395483086995080000, 488109468562524000], [6622999143146496000, 21855071053278720000, 26165195936156160000, 13816332221034240000, 3214375921615680000, 308368805668704000], [2086106401923072000, 6701543693783040000, 7653351577989120000, 3682335360583680000, 699923240117760000, 47468614403328000]])
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) (by decide) rfl (by decide)
      ·
        by_cases hc : s ≤ (1261 / 1600 : ℝ)
        ·
          exact cert2 (Dx := 40) (ax := 27) (bx := 9) (Dy := 1600) (ay := 1226) (by_ := 35) (s := 1) (dx := 5) (dy := 3)
            (bs := [[1820135055927684000, 3144904523464560000, 4934310174572160000, 12043333713722880000, 11946576254161920000, 3458376349888512000], [4682640458141622000, 6659803179717480000, 11664278473913280000, 35326652944631040000, 36368275835727360000, 10560858306103296000], [3934276777533267000, 4039749057261780000, 8835699992698080000, 34808712108877440000, 37007841490824960000, 10756684088902656000], [1071463770625516500, 522799703050110000, 2100263165466960000, 11518101507449280000, 12581280995579520000, 3652905889039872000]])
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) (by decide) rfl (by decide)
        ·
          by_cases hc : u ≤ (63 / 80 : ℝ)
          ·
            by_cases hc : s ≤ (2557 / 3200 : ℝ)
            ·
              exact cert2 (Dx := 80) (ax := 54) (bx := 9) (Dy := 3200) (ay := 2522) (by_ := 35) (s := 1) (dx := 5) (dy := 3)
                (bs := [[274294725280132224000, 752655175190744640000, 953990379771044160000, 1013450461708991520000, 789868658755311720000, 251574520249690068000], [730738836236336832000, 1869435779882951520000, 2234157861063206880000, 2562173890396461360000, 2202706997971802460000, 734553487059212574000], [640416102389181792000, 1490221082164947120000, 1625116852122263280000, 2102568750862427160000, 2044774875942282510000, 716057467888697919000], [183962148082775184000, 373383057929895240000, 344815391896795560000, 553689013419434820000, 631845356618403645000, 233057225720784850500]])
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
                (by decide) (by decide) rfl (by decide)
            ·
              by_cases hc : u ≤ (117 / 160 : ℝ)
              ·
                exact cert2 (Dx := 160) (ax := 108) (bx := 9) (Dy := 3200) (ay := 2557) (by_ := 35) (s := 1) (dx := 5) (dy := 3)
                  (bs := [[5886788738648805888000, 20691100773500338560000, 29423752835553026880000, 22672220070067779120000, 10374025062562233690000, 2320752193668089299500], [14827417155439017984000, 49069779135228334080000, 64621219375927203840000, 46739693123963804160000, 21667694826094153920000, 5305358030638736016000], [12051846517533179904000, 36355986635943444480000, 41554158220739543040000, 26046733716030504960000, 12504409878965483520000, 3706172651147844096000], [3110903113536503808000, 7975602093513768960000, 6352994955511726080000, 1975255876876369920000, 1208570856752087040000, 721096808129544192000]])
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
                  (by decide) (by decide) rfl (by decide)
              ·
                exact cert2 (Dx := 160) (ax := 117) (bx := 9) (Dy := 3200) (ay := 2557) (by_ := 35) (s := 1) (dx := 5) (dy := 3)
                  (bs := [[2320752193668089299500, 12833496874118659305000, 32510107316293481580000, 43293141576807183240000, 28754103763557246360000, 7457831223065115216000], [5305358030638736016000, 31385885480293206240000, 85612455740760013440000, 120220905992694808320000, 82523627135171124480000, 21833148365952357888000], [3706172651147844096000, 24557316632512957440000, 74258360730220400640000, 111114219072099409920000, 79052854310283386880000, 21344330372922851328000], [721096808129544192000, 6002397224543354880000, 21150561348041441280000, 34180584394059939840000, 25280170028280053760000, 6968332418567110656000]])
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
                  (by decide) (by decide) rfl (by decide)
          ·
            exact cert2 (Dx := 80) (ax := 63) (bx := 9) (Dy := 1600) (ay := 1261) (by_ := 35) (s := 1) (dx := 5) (dy := 3)
              (bs := [[31446815031211258500, 215734567967698620000, 594685250206762560000, 786978275041328640000, 493532967052462080000, 116892988449275904000], [89297926671169368000, 638503264251984960000, 1796608596627348480000, 2398614298558341120000, 1508537611349360640000, 357144039850770432000], [85092435508376448000, 633689669065282560000, 1816061285561057280000, 2441984608526008320000, 1538515918627799040000, 363807763807076352000], [27220048510027776000, 210799399304478720000, 613860056908431360000, 830031005315235840000, 523329800220180480000, 123515232608845824000]])
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) (by decide) rfl (by decide)

theorem bow_K_u57_v95 {u s : ℝ} (u_lo : (0 : ℝ) ≤ u) (u_hi : u ≤ (14 / 25 : ℝ)) (s_lo : (81 / 100 : ℝ) ≤ s) (s_hi : s ≤ (361 / 400 : ℝ)) :
    0 ≤ 4 * (2 * (1 - u) + u * (1 - s)) * (29 / 400 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2 := by
  suffices h : 0 ≤ eval2 [[58, -29, 0, 0, 0, 0], [0, -129, 0, 0, 0, 0], [0, 0, 0, 200, 0, 0], [0, 0, 0, 0, 0, -100]] u s by
    have hid : eval2 [[58, -29, 0, 0, 0, 0], [0, -129, 0, 0, 0, 0], [0, 0, 0, 200, 0, 0], [0, 0, 0, 0, 0, -100]] u s = (100 : ℝ) * (4 * (2 * (1 - u) + u * (1 - s)) * (29 / 400 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  exact cert2 (Dx := 25) (ax := 0) (bx := 14) (Dy := 400) (ay := 324) (by_ := 37) (s := 1) (dx := 5) (dy := 3)
    (bs := [[36250000000000000, 134528500000000000, 175614000000000000, 96573707200000000, 23169414400000000, 2101948163942400], [108750000000000000, 399409125000000000, 510136500000000000, 267952378800000000, 59381757600000000, 4792286096140800], [108750000000000000, 395232750000000000, 493431000000000000, 246371462800000000, 49630925600000000, 3394987981811200], [36250000000000000, 130352125000000000, 158908500000000000, 74992791200000000, 13418582400000000, 701925809705600]])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) rfl (by decide)

theorem bow_K_u57_v97 {u s : ℝ} (u_lo : (0 : ℝ) ≤ u) (u_hi : u ≤ (14 / 25 : ℝ)) (s_lo : (361 / 400 : ℝ) ≤ s) (s_hi : s ≤ (9409 / 10000 : ℝ)) :
    0 ≤ 4 * (2 * (1 - u) + u * (1 - s)) * (37 / 500 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2 := by
  suffices h : 0 ≤ eval2 [[74, -37, 0, 0, 0, 0], [0, -162, 0, 0, 0, 0], [0, 0, 0, 250, 0, 0], [0, 0, 0, 0, 0, -125]] u s by
    have hid : eval2 [[74, -37, 0, 0, 0, 0], [0, -162, 0, 0, 0, 0], [0, 0, 0, 250, 0, 0], [0, 0, 0, 0, 0, -125]] u s = (125 : ℝ) * (4 * (2 * (1 - u) + u * (1 - s)) * (37 / 500 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  exact cert2 (Dx := 25) (ax := 0) (bx := 14) (Dy := 10000) (ay := 9025) (by_ := 384) (s := 1) (dx := 5) (dy := 3)
    (bs := [[722656250000000000000, 2611378906250000000000, 3218953125000000000000, 1564367992187500000000, 304110984375000000000, 20554703314562500000], [2167968750000000000000, 7800116718750000000000, 9520779375000000000000, 4518701496562500000000, 835687993125000000000, 51053551408327500000], [2167968750000000000000, 7766096718750000000000, 9384699375000000000000, 4344931234162500000000, 760307468325000000000, 40806811341933900000], [722656250000000000000, 2577358906250000000000, 3082873125000000000000, 1390597729787500000000, 228730459575000000000, 10304156590133188000]])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) rfl (by decide)

theorem bow_K_u57_v1 {u s : ℝ} (u_lo : (0 : ℝ) ≤ u) (u_hi : u ≤ (14 / 25 : ℝ)) (s_lo : (9409 / 10000 : ℝ) ≤ s) (s_hi : s ≤ (1 : ℝ)) :
    0 ≤ 4 * (2 * (1 - u) + u * (1 - s)) * (3 / 40 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2 := by
  suffices h : 0 ≤ eval2 [[6, -3, 0, 0, 0, 0], [0, -13, 0, 0, 0, 0], [0, 0, 0, 20, 0, 0], [0, 0, 0, 0, 0, -10]] u s by
    have hid : eval2 [[6, -3, 0, 0, 0, 0], [0, -13, 0, 0, 0, 0], [0, 0, 0, 20, 0, 0], [0, 0, 0, 0, 0, -10]] u s = (10 : ℝ) * (4 * (2 * (1 - u) + u * (1 - s)) * (3 / 40 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  exact cert2 (Dx := 25) (ax := 0) (bx := 14) (Dy := 10000) (ay := 9409) (by_ := 591) (s := 1) (dx := 5) (dy := 3)
    (bs := [[58593750000000000000, 209670390625000000000, 252744062500000000000, 116512887133000000000, 20506399266000000000, 1181010652210655040], [175781250000000000000, 624809531250000000000, 741425625000000000000, 328143470883000000000, 52341941766000000000, 2311863025636800000], [175781250000000000000, 620607890625000000000, 724619062500000000000, 306868083750000000000, 43404292500000000000, 1147472577000000000], [58593750000000000000, 205468750000000000000, 235937500000000000000, 95237500000000000000, 11568750000000000000, 15510000000000000]])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) rfl (by decide)

theorem bow_K_u72_v95 {u s : ℝ} (u_lo : (18 / 25 : ℝ) ≤ u) (u_hi : u ≤ (19 / 20 : ℝ)) (s_lo : (81 / 100 : ℝ) ≤ s) (s_hi : s ≤ (361 / 400 : ℝ)) :
    0 ≤ 4 * (2 * (1 - u) + u * (1 - s)) * (183 / 2500 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2 := by
  suffices h : 0 ≤ eval2 [[366, -183, 0, 0, 0, 0], [0, -808, 0, 0, 0, 0], [0, 0, 0, 1250, 0, 0], [0, 0, 0, 0, 0, -625]] u s by
    have hid : eval2 [[366, -183, 0, 0, 0, 0], [0, -808, 0, 0, 0, 0], [0, 0, 0, 1250, 0, 0], [0, 0, 0, 0, 0, -625]] u s = (625 : ℝ) * (4 * (2 * (1 - u) + u * (1 - s)) * (183 / 2500 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  exact cert2 (Dx := 100) (ax := 72) (bx := 23) (Dy := 400) (ay := 324) (by_ := 37) (s := 1) (dx := 5) (dy := 3)
    (bs := [[3107843789291520000, 14313042456576000000, 44175794411520000000, 70705795315200000000, 48455604951000000000, 10583583917625000000], [5536865620131840000, 33377499630592000000, 131465918851840000000, 225301205018400000000, 154871983623250000000, 32738725039468750000], [2695874322677760000, 28422410309888000000, 138513888277760000000, 244189558927600000000, 165071917583312500000, 33160145622679687500], [205596627578880000, 8953834586944000000, 50157339888880000000, 88187062070050000000, 57727252246734375000, 10760039964416015625]])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) rfl (by decide)

theorem bow_K_u72_v97 {u s : ℝ} (u_lo : (18 / 25 : ℝ) ≤ u) (u_hi : u ≤ (1 : ℝ)) (s_lo : (361 / 400 : ℝ) ≤ s) (s_hi : s ≤ (9409 / 10000 : ℝ)) :
    0 ≤ 4 * (2 * (1 - u) + u * (1 - s)) * (371 / 5000 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2 := by
  suffices h : 0 ≤ eval2 [[742, -371, 0, 0, 0, 0], [0, -1621, 0, 0, 0, 0], [0, 0, 0, 2500, 0, 0], [0, 0, 0, 0, 0, -1250]] u s by
    have hid : eval2 [[742, -371, 0, 0, 0, 0], [0, -1621, 0, 0, 0, 0], [0, 0, 0, 2500, 0, 0], [0, 0, 0, 0, 0, -1250]] u s = (1250 : ℝ) * (4 * (2 * (1 - u) + u * (1 - s)) * (371 / 5000 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  exact cert2 (Dx := 25) (ax := 18) (bx := 7) (Dy := 10000) (ay := 9025) (by_ := 384) (s := 1) (dx := 5) (dy := 3)
    (bs := [[37045795519375000000, 453678154648437500000, 2185907198242187500000, 3621482165527343750000, 2116168869018554687500, 248518180847167968750], [83447634362925000000, 1358315718145312500000, 6775131789726562500000, 11162893434082031250000, 6395398716430664062500, 684467628479003906250], [59764989088173000000, 1372973159737312500000, 7013810899926562500000, 11456205331582031250000, 6416604825805664062500, 610645714416503906250], [13229408737899160000, 467406835777077500000, 2422006418266187500000, 3911210882227343750000, 2134886658393554687500, 174005066784667968750]])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) rfl (by decide)

theorem bow_K_u72_v985 {u s : ℝ} (u_lo : (18 / 25 : ℝ) ≤ u) (u_hi : u ≤ (1 : ℝ)) (s_lo : (9409 / 10000 : ℝ) ≤ s) (s_hi : s ≤ (38809 / 40000 : ℝ)) :
    0 ≤ 4 * (2 * (1 - u) + u * (1 - s)) * (373 / 5000 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2 := by
  suffices h : 0 ≤ eval2 [[746, -373, 0, 0, 0, 0], [0, -1623, 0, 0, 0, 0], [0, 0, 0, 2500, 0, 0], [0, 0, 0, 0, 0, -1250]] u s by
    have hid : eval2 [[746, -373, 0, 0, 0, 0], [0, -1623, 0, 0, 0, 0], [0, 0, 0, 2500, 0, 0], [0, 0, 0, 0, 0, -1250]] u s = (1250 : ℝ) * (4 * (2 * (1 - u) + u * (1 - s)) * (373 / 5000 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  exact cert2 (Dx := 25) (ax := 18) (bx := 7) (Dy := 40000) (ay := 37636) (by_ := 1173) (s := 1) (dx := 5) (dy := 3)
    (bs := [[1599872159225546240000, 33000672489732960000000, 159823050769036000000000, 253773506462550000000000, 137681436137187500000000, 11210199274218750000000], [3791972192186647680000, 100289255332851720000000, 491490855651477000000000, 774554271913162500000000, 412287486337265625000000, 29262125197851562500000], [2918915530533733920000, 102121053601650930000000, 504017530786544250000000, 787195140932353125000000, 410293322486660156250000, 24340929531884765625000], [723003377469667160000, 34805997702261577500000, 172276189636684937500000, 266312241776992968750000, 135616346102729492187500, 6269301890515136718750]])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) rfl (by decide)

theorem bow_K_u72_v1 {u s : ℝ} (u_lo : (18 / 25 : ℝ) ≤ u) (u_hi : u ≤ (1 : ℝ)) (s_lo : (38809 / 40000 : ℝ) ≤ s) (s_hi : s ≤ (1 : ℝ)) :
    0 ≤ 4 * (2 * (1 - u) + u * (1 - s)) * (3 / 40 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2 := by
  suffices h : 0 ≤ eval2 [[6, -3, 0, 0, 0, 0], [0, -13, 0, 0, 0, 0], [0, 0, 0, 20, 0, 0], [0, 0, 0, 0, 0, -10]] u s by
    have hid : eval2 [[6, -3, 0, 0, 0, 0], [0, -13, 0, 0, 0, 0], [0, 0, 0, 20, 0, 0], [0, 0, 0, 0, 0, -10]] u s = (10 : ℝ) * (4 * (2 * (1 - u) + u * (1 - s)) * (3 / 40 : ℝ) - u * s * (1 - u ^ 2 * s) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  exact cert2 (Dx := 25) (ax := 18) (bx := 7) (Dy := 40000) (ay := 38809) (by_ := 1191) (s := 1) (dx := 5) (dy := 3)
    (bs := [[11598407019757337280, 302003251618092620000, 1414286797093479500000, 2155541954215943750000, 1091936148821835937500, 50452165124121093750], [28489537876550400000, 923511978123600000000, 4344444126831000000000, 6559355939962500000000, 3246425965312500000000, 106115308593750000000], [23199533424000000000, 944850411000000000000, 4448373120000000000000, 6644669250000000000000, 3205083750000000000000, 55828125000000000000], [6276480000000000000, 323120000000000000000, 1517600000000000000000, 2240000000000000000000, 1050000000000000000000, 0]])
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) (by decide) rfl (by decide)

theorem bow_L_diag {v : ℝ} (hlo : (0 : ℝ) ≤ v) (hhi : v ≤ (17 / 20 : ℝ)) :
    0 ≤ 4 * (2 - v) * (63 / 10000 : ℝ) - v ^ 3 * (1 - v) ^ 2 := by
  suffices h : 0 ≤ eval1 [126, -63, 0, -2500, 5000, -2500] v by
    have hid : eval1 [126, -63, 0, -2500, 5000, -2500] v = (2500 : ℝ) * (4 * (2 - v) * (63 / 10000 : ℝ) - v ^ 3 * (1 - v) ^ 2) := by simp only [eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : v ≤ (17 / 40 : ℝ)
  ·
    exact cert1 (D := 40) (a := 0) (b := 17) (s := 1) (d := 5)
      (bs := [12902400000, 61770240000, 118056960000, 92921440000, 30945160000, 3663197500])
      (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) rfl (by decide)
  ·
    by_cases hc : v ≤ (51 / 80 : ℝ)
    ·
      exact cert1 (D := 80) (a := 34) (b := 17) (s := 1) (d := 5)
        (bs := [117222320000, 384044840000, 410138360000, 145042740000, 7650135000, 2373592500])
        (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) rfl (by decide)
    ·
      exact cert1 (D := 80) (a := 51) (b := 17) (s := 1) (d := 5)
        (bs := [2373592500, 16085790000, 178785360000, 466402240000, 429087360000, 124208640000])
        (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) rfl (by decide)

theorem c5c_f_72 {u : ℝ} (hlo : (0 : ℝ) ≤ u) (hhi : u ≤ (1 : ℝ)) :
    0 ≤ (2989 / 10000 : ℝ) * (1 - u + (2016 / 10000 : ℝ) * u ^ 2) ^ 2 - (2016 / 10000 : ℝ) * u * (1 - u) := by
  suffices h : 0 ≤ eval1 [1167578125, -3122656250, 2425845625, -470767500, 47453364] u by
    have hid : eval1 [1167578125, -3122656250, 2425845625, -470767500, 47453364] u = (3906250000 : ℝ) * ((2989 / 10000 : ℝ) * (1 - u + (2016 / 10000 : ℝ) * u ^ 2) ^ 2 - (2016 / 10000 : ℝ) * u * (1 - u)) := by simp only [eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : u ≤ (1 / 2 : ℝ)
  ·
    exact cert1 (D := 2) (a := 0) (b := 1) (s := 1) (d := 4)
      (bs := [18681250000, 49743750000, 46847132500, 18246480000, 2509300864])
      (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) rfl (by decide)
  ·
    by_cases hc : u ≤ (3 / 4 : ℝ)
    ·
      exact cert1 (D := 4) (a := 2) (b := 1) (s := 1) (d := 4)
        (bs := [40148813824, 94921042944, 72524236624, 19377156624, 1672602484])
        (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) rfl (by decide)
    ·
      by_cases hc : u ≤ (7 / 8 : ℝ)
      ·
        by_cases hc : u ≤ (13 / 16 : ℝ)
        ·
          exact cert1 (D := 16) (a := 12) (b := 1) (s := 1) (d := 4)
            (bs := [428186235904, 900793155584, 524116157824, 53343273984, 1881489204])
            (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) rfl (by decide)
        ·
          by_cases hc : u ≤ (27 / 32 : ℝ)
          ·
            by_cases hc : u ≤ (53 / 64 : ℝ)
            ·
              by_cases hc : u ≤ (105 / 128 : ℝ)
              ·
                by_cases hc : u ≤ (209 / 256 : ℝ)
                ·
                  exact cert1 (D := 256) (a := 208) (b := 1) (s := 1) (d := 4)
                    (bs := [123305276473344, 305553374773248, 272924534880256, 122329016052992, 31652626926004])
                    (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
                    (by decide) rfl (by decide)
                ·
                  exact cert1 (D := 256) (a := 209) (b := 1) (s := 1) (d := 4)
                    (bs := [31652626926004, 130891999355040, 298613484786400, 331080633744000, 131706568840000])
                    (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
                    (by decide) rfl (by decide)
              ·
                exact cert1 (D := 128) (a := 105) (b := 1) (s := 1) (d := 4)
                  (bs := [8231660552500, 57394847412000, 146697328069600, 154096428286080, 56562334529344])
                  (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
                  (by decide) rfl (by decide)
            ·
              exact cert1 (D := 64) (a := 53) (b := 1) (s := 1) (d := 4)
                (bs := [3535145908084, 23159697361248, 54213729232096, 53068881005952, 18479750680384])
                (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
                (by decide) rfl (by decide)
          ·
            exact cert1 (D := 32) (a := 27) (b := 1) (s := 1) (d := 4)
              (bs := [1154984417524, 7226202884544, 16220099722624, 15371588865024, 5222755062784])
              (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) rfl (by decide)
      ·
        exact cert1 (D := 8) (a := 7) (b := 1) (s := 1) (d := 4)
          (bs := [20401386964, 167846663264, 471248137024, 518124386304, 194368978944])
          (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) rfl (by decide)

theorem c5c_f_65 {u : ℝ} (hlo : (0 : ℝ) ≤ u) (hhi : u ≤ (1 : ℝ)) :
    0 ≤ (305 / 1000 : ℝ) * (1 - u + (2275 / 10000 : ℝ) * u ^ 2) ^ 2 - (2275 / 10000 : ℝ) * u * (1 - u) := by
  suffices h : 0 ≤ eval1 [9760000, -26800000, 21480800, -4440800, 505141] u by
    have hid : eval1 [9760000, -26800000, 21480800, -4440800, 505141] u = (32000000 : ℝ) * ((305 / 1000 : ℝ) * (1 - u + (2275 / 10000 : ℝ) * u ^ 2) ^ 2 - (2275 / 10000 : ℝ) * u * (1 - u)) := by simp only [eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : u ≤ (1 / 2 : ℝ)
  ·
    exact cert1 (D := 2) (a := 0) (b := 1) (s := 1) (d := 4)
      (bs := [156160000, 410240000, 379683200, 144404800, 19306741])
      (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) rfl (by decide)
  ·
    by_cases hc : u ≤ (3 / 4 : ℝ)
    ·
      exact cert1 (D := 4) (a := 2) (b := 1) (s := 1) (d := 4)
        (bs := [308907856, 698208736, 490416056, 108115256, 7505221])
        (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) rfl (by decide)
    ·
      by_cases hc : u ≤ (7 / 8 : ℝ)
      ·
        by_cases hc : u ≤ (13 / 16 : ℝ)
        ·
          by_cases hc : u ≤ (25 / 32 : ℝ)
          ·
            exact cert1 (D := 32) (a := 24) (b := 1) (s := 1) (d := 4)
              (bs := [30741385216, 82981222400, 78005859200, 29939980000, 4174463125])
              (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) rfl (by decide)
          ·
            by_cases hc : u ≤ (51 / 64 : ℝ)
            ·
              exact cert1 (D := 64) (a := 50) (b := 1) (s := 1) (d := 4)
                (bs := [66791410000, 161228620000, 135868191800, 55032980600, 13602503941])
                (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
                (by decide) rfl (by decide)
            ·
              exact cert1 (D := 64) (a := 51) (b := 1) (s := 1) (d := 4)
                (bs := [13602503941, 53787050928, 132130402784, 157128506112, 65183155456])
                (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
                (by decide) rfl (by decide)
        ·
          exact cert1 (D := 16) (a := 13) (b := 1) (s := 1) (d := 4)
            (bs := [254621701, 2637301112, 9624411704, 12310621408, 5069394256])
            (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) rfl (by decide)
      ·
        exact cert1 (D := 8) (a := 7) (b := 1) (s := 1) (d := 4)
          (bs := [316837141, 2263218016, 5665859456, 5788030976, 2069057536])
          (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) rfl (by decide)

theorem c5c_f_50 {u : ℝ} (hlo : (0 : ℝ) ≤ u) (hhi : u ≤ (1 : ℝ)) :
    0 ≤ (31 / 100 : ℝ) * (1 - u + (1 / 4 : ℝ) * u ^ 2) ^ 2 - (1 / 4 : ℝ) * u * (1 - u) := by
  suffices h : 0 ≤ eval1 [496, -1392, 1144, -248, 31] u by
    have hid : eval1 [496, -1392, 1144, -248, 31] u = (1600 : ℝ) * ((31 / 100 : ℝ) * (1 - u + (1 / 4 : ℝ) * u ^ 2) ^ 2 - (1 / 4 : ℝ) * u * (1 - u)) := by simp only [eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : u ≤ (1 / 2 : ℝ)
  ·
    exact cert1 (D := 2) (a := 0) (b := 1) (s := 1) (d := 4)
      (bs := [7936, 20608, 18784, 6992, 911])
      (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) rfl (by decide)
  ·
    by_cases hc : u ≤ (3 / 4 : ℝ)
    ·
      exact cert1 (D := 4) (a := 2) (b := 1) (s := 1) (d := 4)
        (bs := [14576, 31520, 20200, 3400, 175])
        (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) rfl (by decide)
    ·
      by_cases hc : u ≤ (7 / 8 : ℝ)
      ·
        by_cases hc : u ≤ (13 / 16 : ℝ)
        ·
          by_cases hc : u ≤ (25 / 32 : ℝ)
          ·
            exact cert1 (D := 32) (a := 24) (b := 1) (s := 1) (d := 4)
              (bs := [716800, 1484800, 860800, 129440, 36671])
              (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) rfl (by decide)
          ·
            exact cert1 (D := 32) (a := 25) (b := 1) (s := 1) (d := 4)
              (bs := [36671, 163928, 964264, 1578592, 741616])
              (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) rfl (by decide)
        ·
          exact cert1 (D := 16) (a := 13) (b := 1) (s := 1) (d := 4)
            (bs := [46351, 358888, 968104, 1042592, 387056])
            (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) rfl (by decide)
      ·
        exact cert1 (D := 8) (a := 7) (b := 1) (s := 1) (d := 4)
          (bs := [24191, 159968, 375424, 366592, 126976])
          (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) rfl (by decide)

theorem p0212_hq0b {t : ℝ} (hlo : (0 : ℝ) ≤ t) (hhi : t ≤ (1 : ℝ)) :
    0 ≤ (21 / 100 : ℝ) - t ^ 2 * (1 - t ^ 2 - (2 / 5 : ℝ) * t * (1 - t)) := by
  suffices h : 0 ≤ eval1 [21, 0, -100, 40, 60] t by
    have hid : eval1 [21, 0, -100, 40, 60] t = (100 : ℝ) * ((21 / 100 : ℝ) - t ^ 2 * (1 - t ^ 2 - (2 / 5 : ℝ) * t * (1 - t))) := by simp only [eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : t ≤ (1 / 2 : ℝ)
  ·
    exact cert1 (D := 2) (a := 0) (b := 1) (s := 1) (d := 4)
      (bs := [336, 1344, 1616, 624, 76])
      (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) rfl (by decide)
  ·
    by_cases hc : t ≤ (3 / 4 : ℝ)
    ·
      by_cases hc : t ≤ (5 / 8 : ℝ)
      ·
        exact cert1 (D := 8) (a := 4) (b := 1) (s := 1) (d := 4)
          (bs := [19456, 57344, 58496, 24064, 3516])
          (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) rfl (by decide)
      ·
        by_cases hc : t ≤ (11 / 16 : ℝ)
        ·
          exact cert1 (D := 16) (a := 10) (b := 1) (s := 1) (d := 4)
            (bs := [56256, 145024, 127136, 47264, 8956])
            (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) rfl (by decide)
        ·
          exact cert1 (D := 16) (a := 11) (b := 1) (s := 1) (d := 4)
            (bs := [8956, 24384, 58496, 82944, 39936])
            (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) rfl (by decide)
    ·
      exact cert1 (D := 4) (a := 3) (b := 1) (s := 1) (d := 4)
        (bs := [156, 1824, 7616, 11264, 5376])
        (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) rfl (by decide)

theorem p0212_hu25 {u : ℝ} (hlo : (0 : ℝ) ≤ u) (hhi : u ≤ (1 : ℝ)) :
    0 ≤ (75 / 1000 : ℝ) - u ^ 2 * (1 / 25 + (24 / 25 : ℝ) * (1 - u) ^ 2) := by
  suffices h : 0 ≤ eval1 [15, 0, -200, 384, -192] u by
    have hid : eval1 [15, 0, -200, 384, -192] u = (200 : ℝ) * ((75 / 1000 : ℝ) - u ^ 2 * (1 / 25 + (24 / 25 : ℝ) * (1 - u) ^ 2)) := by simp only [eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : u ≤ (1 / 2 : ℝ)
  ·
    exact cert1 (D := 2) (a := 0) (b := 1) (s := 1) (d := 4)
      (bs := [240, 960, 640, 128, 16])
      (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) rfl (by decide)
  ·
    exact cert1 (D := 2) (a := 1) (b := 1) (s := 1) (d := 4)
      (bs := [16, 0, 256, 576, 112])
      (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) rfl (by decide)

theorem bow_z62 {z : ℝ} (hlo : (0 : ℝ) ≤ z) (hhi : z ≤ (1 : ℝ)) :
    0 ≤ (62 / 100 : ℝ) - z * (1 - z) * (1 + z) ^ 2 := by
  suffices h : 0 ≤ eval1 [31, -50, -50, 50, 50] z by
    have hid : eval1 [31, -50, -50, 50, 50] z = (50 : ℝ) * ((62 / 100 : ℝ) - z * (1 - z) * (1 + z) ^ 2) := by simp only [eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : z ≤ (1 / 2 : ℝ)
  ·
    exact cert1 (D := 2) (a := 0) (b := 1) (s := 1) (d := 4)
      (bs := [496, 1584, 1576, 484, 46])
      (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) rfl (by decide)
  ·
    by_cases hc : z ≤ (3 / 4 : ℝ)
    ·
      by_cases hc : z ≤ (5 / 8 : ℝ)
      ·
        exact cert1 (D := 8) (a := 4) (b := 1) (s := 1) (d := 4)
          (bs := [11776, 27904, 19456, 3504, 226])
          (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) rfl (by decide)
      ·
        by_cases hc : z ≤ (11 / 16 : ℝ)
        ·
          by_cases hc : z ≤ (21 / 32 : ℝ)
          ·
            exact cert1 (D := 32) (a := 20) (b := 1) (s := 1) (d := 4)
              (bs := [57856, 65024, 12736, 67424, 61906])
              (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) rfl (by decide)
          ·
            exact cert1 (D := 32) (a := 21) (b := 1) (s := 1) (d := 4)
              (bs := [61906, 427824, 1093936, 1157824, 429856])
              (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) rfl (by decide)
        ·
          exact cert1 (D := 16) (a := 11) (b := 1) (s := 1) (d := 4)
            (bs := [26866, 177664, 421696, 420864, 150016])
            (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) rfl (by decide)
    ·
      exact cert1 (D := 4) (a := 3) (b := 1) (s := 1) (d := 4)
        (bs := [586, 5144, 15616, 18944, 7936])
        (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) rfl (by decide)

theorem bow_5a_cube {u : ℝ} (hlo : (14 / 25 : ℝ) ≤ u) (hhi : u ≤ (18 / 25 : ℝ)) :
    0 ≤ (74 / 480 : ℝ) - u ^ 2 * (1 - (96 / 100 : ℝ) * u - (4 / 100 : ℝ) * u ^ 2) := by
  suffices h : 0 ≤ eval1 [185, 0, -1200, 1152, 48] u by
    have hid : eval1 [185, 0, -1200, 1152, 48] u = (1200 : ℝ) * ((74 / 480 : ℝ) - u ^ 2 * (1 - (96 / 100 : ℝ) * u - (4 / 100 : ℝ) * u ^ 2)) := by simp only [eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  exact cert1 (D := 25) (a := 14) (b := 4) (s := 1) (d := 4)
    (bs := [6136793, 10392164, 2612502, 610916, 2266073])
    (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
    (by decide) rfl (by decide)

theorem c5c_hc12_p {x : ℝ} (hlo : (0 : ℝ) ≤ x) (hhi : x ≤ (2 : ℝ)) :
    0 ≤ (188 / 775 : ℝ) - ((59 / 100 : ℝ) * (41 / 100) * (1 - x ^ 2 * (3 - x) / 4) + (59 / 100) ^ 2 * (x ^ 2 * (2 - x) ^ 2 / 16) * (5 / 2)) := by
  suffices h : 0 ≤ eval1 [6752, 0, -358484, 1558308, -539555] x by
    have hid : eval1 [6752, 0, -358484, 1558308, -539555] x = (9920000 : ℝ) * ((188 / 775 : ℝ) - ((59 / 100 : ℝ) * (41 / 100) * (1 - x ^ 2 * (3 - x) / 4) + (59 / 100) ^ 2 * (x ^ 2 * (2 - x) ^ 2 / 16) * (5 / 2))) := by simp only [eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 : ℝ)
  ·
    by_cases hc : x ≤ (1 / 2 : ℝ)
    ·
      by_cases hc : x ≤ (1 / 4 : ℝ)
      ·
        exact cert1 (D := 4) (a := 0) (b := 1) (s := 1) (d := 4)
          (bs := [1728512, 6914048, 4635328, 1675792, 1686445])
          (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) rfl (by decide)
      ·
        exact cert1 (D := 4) (a := 1) (b := 1) (s := 1) (d := 4)
          (bs := [1686445, 11815768, 35055256, 45484000, 20018512])
          (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) rfl (by decide)
    ·
      exact cert1 (D := 2) (a := 1) (b := 1) (s := 1) (d := 4)
        (bs := [1251157, 9328384, 25156792, 28291456, 10672336])
        (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) rfl (by decide)
  ·
    exact cert1 (D := 1) (a := 1) (b := 1) (s := 1) (d := 4)
      (bs := [667021, 4467820, 10480444, 9625600, 2406400])
      (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) rfl (by decide)

theorem c5c_hc10_p {x : ℝ} (hlo : (0 : ℝ) ≤ x) (hhi : x ≤ (2 : ℝ)) :
    0 ≤ (188 / 775 : ℝ) - ((65 / 100 : ℝ) * (35 / 100) * (1 - x ^ 2 * (3 - x) / 4) + (65 / 100) ^ 2 * (x ^ 2 * (2 - x) ^ 2 / 16) * (11 / 5)) := by
  suffices h : 0 ≤ eval1 [14960, 0, -61256, 174096, -57629] x by
    have hid : eval1 [14960, 0, -61256, 174096, -57629] x = (992000 : ℝ) * ((188 / 775 : ℝ) - ((65 / 100 : ℝ) * (35 / 100) * (1 - x ^ 2 * (3 - x) / 4) + (65 / 100) ^ 2 * (x ^ 2 * (2 - x) ^ 2 / 16) * (11 / 5))) := by simp only [eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 : ℝ)
  ·
    exact cert1 (D := 1) (a := 0) (b := 1) (s := 1) (d := 4)
      (bs := [14960, 59840, 28504, 111424, 70171])
      (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) rfl (by decide)
  ·
    exact cert1 (D := 1) (a := 1) (b := 1) (s := 1) (d := 4)
      (bs := [70171, 449944, 1044064, 962560, 240640])
      (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) rfl (by decide)

theorem c5c_hc00_p {x : ℝ} (hlo : (0 : ℝ) ≤ x) (hhi : x ≤ (2 : ℝ)) :
    0 ≤ (188 / 775 : ℝ) - ((2 / 3 : ℝ) * (1 / 3) * (1 - x ^ 2 * (3 - x) / 4) + (2 / 3) ^ 2 * (x ^ 2 * (2 - x) ^ 2 / 16) * 2) := by
  suffices h : 0 ≤ eval1 [284, 0, -775, 2325, -775] x by
    have hid : eval1 [284, 0, -775, 2325, -775] x = (13950 : ℝ) * ((188 / 775 : ℝ) - ((2 / 3 : ℝ) * (1 / 3) * (1 - x ^ 2 * (3 - x) / 4) + (2 / 3) ^ 2 * (x ^ 2 * (2 - x) ^ 2 / 16) * 2)) := by simp only [eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 : ℝ)
  ·
    exact cert1 (D := 1) (a := 0) (b := 1) (s := 1) (d := 4)
      (bs := [284, 1136, 929, 1911, 1059])
      (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) rfl (by decide)
  ·
    exact cert1 (D := 1) (a := 1) (b := 1) (s := 1) (d := 4)
      (bs := [1059, 6561, 14879, 13536, 3384])
      (by decide) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) rfl (by decide)

theorem c2_w50_S1 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz : (3 / 4 : ℝ) ≤ ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y)) :
    0 ≤ (188 / 2500 : ℝ) * (((31 / 150 : ℝ) * (1 - (2 / 3 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 150 : ℝ) * (1 - (2 / 3 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) ^ 2 := by
  suffices h : 0 ≤ eval2 [[-16497, 68949, 0, 0], [68949, -311400, 144150, -24025], [0, 144150, -48050, 0], [0, -24025, 0, 0]] x y by
    have hid : eval2 [[-16497, 68949, 0, 0], [68949, -311400, 144150, -24025], [0, 144150, -48050, 0], [0, -24025, 0, 0]] x y = (5062500 : ℝ) * ((188 / 2500 : ℝ) * (((31 / 150 : ℝ) * (1 - (2 / 3 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 150 : ℝ) * (1 - (2 / 3 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact False.elim (by linarith)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[1150560, 1732748, 974816, 296528], [5658048, 8853048, 4383752, 804352], [7864416, 13372752, 7380656, 1391820], [3356928, 6156352, 3779520, 787896]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[1150560, 5658048, 7864416, 3356928], [1732748, 8853048, 13372752, 6156352], [974816, 4383752, 7380656, 3779520], [296528, 804352, 1391820, 787896]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[296528, 804352, 1391820, 787896], [804352, 442360, 970264, 947856], [1391820, 970264, 551968, 493024], [787896, 947856, 493024, 140864]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)

theorem c2_w50_S2 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz1 : (1 / 2 : ℝ) ≤ ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y)) (hz2 : ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) ≤ (3 / 4 : ℝ)) :
    0 ≤ (188 / 2500 : ℝ) * (4 * (31 / 100 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) - 16 * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) ^ 2 * ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - (961 / 10000 : ℝ) * x * y := by
  suffices h : 0 ≤ eval2 [[0, 11656, -18800, 18800], [11656, -61625, 56400, -18800], [-18800, 56400, -37600, 0], [18800, -18800, 0, 0]] x y by
    have hid : eval2 [[0, 11656, -18800, 18800], [11656, -61625, 56400, -18800], [-18800, 56400, -37600, 0], [18800, -18800, 0, 0]] x y = (250000 : ℝ) * ((188 / 2500 : ℝ) * (4 * (31 / 100 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) - 16 * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) ^ 2 * ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - (961 / 10000 : ℝ) * x * y) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[0, 372992, 445184, 222592], [372992, 1251952, 933728, 430768], [445184, 933728, 381504, 193760], [222592, 430768, 193760, 60784]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[222592, 430768, 193760, 60784], [890368, 1650880, 781056, 170944], [1263360, 2686256, 1732832, 385136], [745984, 1842144, 1446336, 350176]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[222592, 890368, 1263360, 745984], [430768, 1650880, 2686256, 1842144], [193760, 781056, 1732832, 1446336], [60784, 170944, 385136, 350176]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      by_cases hc : x ≤ (3 / 4 : ℝ)
      ·
        exact cert2 (Dx := 4) (ax := 2) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
          (bs := [[486272, 1413184, 1818752, 967040], [1367552, 3029760, 3160064, 1648256], [3081088, 6933568, 5375872, 1598592], [2801408, 6820992, 5237760, 1218176]])
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) (by decide) rfl (by decide)
      ·
        by_cases hc : y ≤ (3 / 4 : ℝ)
        ·
          exact cert2 (Dx := 4) (ax := 3) (bx := 1) (Dy := 4) (ay := 2) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
            (bs := [[7736320, 31867904, 45941248, 22411264], [18197504, 74719744, 109586176, 54567936], [15592448, 59250176, 84356608, 41902080], [5432064, 16999936, 21012480, 9745408]])
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) (by decide) rfl (by decide)
        ·
          by_cases hc : x ≤ (7 / 8 : ℝ)
          ·
            exact cert2 (Dx := 8) (ax := 6) (bx := 1) (Dy := 4) (ay := 3) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
              (bs := [[43456512, 133184512, 142617088, 53189888], [135999488, 374996992, 356433920, 118038016], [168099840, 419022848, 341566976, 90944768], [77963264, 183226368, 132562944, 27299840]])
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) (by decide) rfl (by decide)
          ·
            exact False.elim (by linarith)

theorem c2_w50_S3 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz : ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) ≤ (1 / 2 : ℝ)) :
    0 ≤ (188 / 2500 : ℝ) * (((31 / 100 : ℝ) * (1 - ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 100 : ℝ) * (1 - ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) ^ 2 := by
  suffices h : 0 ≤ eval2 [[4512, 7144, 0, 0], [7144, -114900, 96100, -24025], [0, 96100, -48050, 0], [0, -24025, 0, 0]] x y by
    have hid : eval2 [[4512, 7144, 0, 0], [7144, -114900, 96100, -24025], [0, 96100, -48050, 0], [0, -24025, 0, 0]] x y = (1000000 : ℝ) * ((188 / 2500 : ℝ) * (((31 / 100 : ℝ) * (1 - ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 100 : ℝ) * (1 - ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[288768, 1094912, 1323520, 517376], [1094912, 2132160, 1748384, 615036], [1323520, 1748384, 871608, 254544], [517376, 615036, 254544, 60784]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[517376, 615036, 254544, 60784], [1780736, 1941832, 655656, 110160], [2009344, 2519056, 1316480, 326268], [745984, 1096160, 723168, 180792]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[517376, 1780736, 2009344, 745984], [615036, 1941832, 2519056, 1096160], [254544, 655656, 1316480, 723168], [60784, 110160, 326268, 180792]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[60784, 110160, 326268, 180792], [110160, 5304, 641128, 361584], [326268, 641128, 1168352, 372992], [180792, 361584, 372992, 0]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)

theorem c2_w72_S1 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz : (3 / 4 : ℝ) ≤ ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y)) :
    0 ≤ (188 / 2500 : ℝ) * (((31 / 150 : ℝ) * (1 - (2 / 3 : ℝ) * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 150 : ℝ) * (1 - (2 / 3 : ℝ) * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) ^ 2 := by
  suffices h : 0 ≤ eval2 [[-412425, 1435239, 0, 0], [2012211, -7785000, 5189400, -1245456], [0, 2018100, -968688, 0], [0, -188356, 0, 0]] x y by
    have hid : eval2 [[-412425, 1435239, 0, 0], [2012211, -7785000, 5189400, -1245456], [0, 2018100, -968688, 0], [0, -188356, 0, 0]] x y = (126562500 : ℝ) * ((188 / 2500 : ℝ) * (((31 / 150 : ℝ) * (1 - (2 / 3 : ℝ) * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 150 : ℝ) * (1 - (2 / 3 : ℝ) * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    exact False.elim (by linarith)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[19532448, 104524992, 150452640, 65460096], [34961472, 186192288, 294069888, 137857248], [23595648, 104015040, 186507840, 96124800], [7413200, 19334048, 39123472, 22220800]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[7413200, 19334048, 39123472, 22220800], [20883552, 11989248, 48232992, 37200000], [29537280, 2140704, 17520192, 20007648], [15313504, 6471808, 4643552, 3521600]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)

theorem c2_w72_S2 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz1 : (1 / 2 : ℝ) ≤ ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y)) (hz2 : ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y) ≤ (3 / 4 : ℝ)) :
    0 ≤ (188 / 2500 : ℝ) * (4 * (31 / 100 : ℝ) * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y) - 16 * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y) ^ 2 * ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - (961 / 10000 : ℝ) * x * y := by
  suffices h : 0 ≤ eval2 [[0, 419616, -974592, 974592], [163184, -1358641, 1732608, -974592], [-147392, 905408, -758016, 0], [147392, -147392, 0, 0]] x y by
    have hid : eval2 [[0, 419616, -974592, 974592], [163184, -1358641, 1732608, -974592], [-147392, 905408, -758016, 0], [147392, -147392, 0, 0]] x y = (6250000 : ℝ) * ((188 / 2500 : ℝ) * (4 * (31 / 100 : ℝ) * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y) - 16 * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y) ^ 2 * ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - (961 / 10000 : ℝ) * x * y) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[0, 13427712, 11261952, 5630976], [5221888, 34210544, 19835872, 10339056], [8085504, 28306400, 10265536, 5638112], [4042752, 10471408, 4049888, 1519600]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[4042752, 10471408, 4049888, 1519600], [16171008, 34522048, 14033792, 3479488], [21392896, 46641840, 27372384, 6021808], [10443776, 25539040, 19746752, 4651488]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[5630976, 22523904, 35951616, 26855424], [10339056, 42198464, 78935728, 66568160], [5638112, 23563136, 54901600, 52570048], [1519600, 5067712, 12507056, 12857312]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      by_cases hc : x ≤ (3 / 4 : ℝ)
      ·
        exact cert2 (Dx := 4) (ax := 2) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
          (bs := [[12156800, 38506048, 54402560, 31951680], [27835904, 69126400, 88530944, 55037184], [48174464, 107295552, 89992704, 34769984], [37211904, 88466560, 65297408, 14042752]])
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) (by decide) rfl (by decide)
      ·
        by_cases hc : y ≤ (3 / 4 : ℝ)
        ·
          exact cert2 (Dx := 4) (ax := 3) (bx := 1) (Dy := 4) (ay := 2) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
            (bs := [[255613440, 1098460160, 1634527744, 822867968], [603568896, 2614458880, 3953586944, 2020664320], [481398784, 2027868160, 3056820224, 1572724736], [135801600, 516585984, 740119296, 374928384]])
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) (by decide) rfl (by decide)
        ·
          by_cases hc : x ≤ (7 / 8 : ℝ)
          ·
            exact cert2 (Dx := 8) (ax := 6) (bx := 1) (Dy := 4) (ay := 3) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
              (bs := [[1086412800, 3695963136, 4361392128, 1767435264], [2667286528, 8287520768, 9054846976, 3465799680], [2460743680, 6499187712, 5869105152, 1846254592], [898736128, 1954795520, 1213382656, 157323264]])
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) (by decide) rfl (by decide)
          ·
            exact False.elim (by linarith)

theorem c2_w72_S3 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz : ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y) ≤ (1 / 2 : ℝ)) :
    0 ≤ (188 / 2500 : ℝ) * (((31 / 100 : ℝ) * (1 - ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 100 : ℝ) * (1 - ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) ^ 2 := by
  suffices h : 0 ≤ eval2 [[28200, 12596, 0, 0], [76704, -718125, 864900, -311364], [0, 336350, -242172, 0], [0, -47089, 0, 0]] x y by
    have hid : eval2 [[28200, 12596, 0, 0], [76704, -718125, 864900, -311364], [0, 336350, -242172, 0], [0, -47089, 0, 0]] x y = (6250000 : ℝ) * ((188 / 2500 : ℝ) * (((31 / 100 : ℝ) * (1 - ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 100 : ℝ) * (1 - ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[1804800, 5817472, 6220544, 2207872], [7868928, 13326000, 9964416, 3261888], [10323456, 11890384, 5680112, 1622272], [4259328, 4193500, 1559528, 379900]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[4259328, 4193500, 1559528, 379900], [15232512, 13270616, 3677056, 657128], [17687040, 16086464, 5958304, 1331600], [6713856, 6820992, 3464064, 866016]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[2207872, 7026688, 7429760, 2610944], [3261888, 9606912, 12610992, 5020512], [1622272, 4053520, 8637200, 3715040], [379900, 719872, 2514188, 928760]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[379900, 719872, 2514188, 928760], [657128, 265712, 6447928, 1857520], [1331600, 2031296, 8232448, 1305472], [866016, 1732032, 3356928, 0]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)

theorem t3ba_w50_S1 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz : (33 / 40 : ℝ) ≤ ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y)) :
    0 ≤ (188 / 2500 : ℝ) * (((31 / 165 : ℝ) * (1 - (20 / 33 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 165 : ℝ) * (1 - (20 / 33 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) ^ 2 := by
  suffices h : 0 ≤ eval2 [[-69250599, 215224515, 0, 0], [215224515, -801955935, 317130000, -48050000], [0, 317130000, -96100000, 0], [0, -48050000, 0, 0]] x y by
    have hid : eval2 [[-69250599, 215224515, 0, 0], [215224515, -801955935, 317130000, -48050000], [0, 317130000, -96100000, 0], [0, -48050000, 0, 0]] x y = (14824012500 : ℝ) * ((188 / 2500 : ℝ) * (((31 / 165 : ℝ) * (1 - (20 / 33 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 165 : ℝ) * (1 - (20 / 33 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    exact False.elim (by linarith)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact False.elim (by linarith)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[816315664, 2578356512, 4283806032, 2329565184], [2578356512, 2749363136, 3683416736, 2743610112], [4283806032, 3683416736, 1242415376, 881804672], [2329565184, 2743610112, 881804672, 83359744]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)

theorem t3ba_w50_S2 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz1 : (1 / 2 : ℝ) ≤ ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y)) (hz2 : ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) ≤ (33 / 40 : ℝ)) :
    0 ≤ (188 / 2500 : ℝ) * (4 * (31 / 100 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) - 16 * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) ^ 2 * ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - (961 / 10000 : ℝ) * x * y := by
  suffices h : 0 ≤ eval2 [[0, 11656, -18800, 18800], [11656, -61625, 56400, -18800], [-18800, 56400, -37600, 0], [18800, -18800, 0, 0]] x y by
    have hid : eval2 [[0, 11656, -18800, 18800], [11656, -61625, 56400, -18800], [-18800, 56400, -37600, 0], [18800, -18800, 0, 0]] x y = (250000 : ℝ) * ((188 / 2500 : ℝ) * (4 * (31 / 100 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) - 16 * ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) ^ 2 * ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - (961 / 10000 : ℝ) * x * y) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[0, 372992, 445184, 222592], [372992, 1251952, 933728, 430768], [445184, 933728, 381504, 193760], [222592, 430768, 193760, 60784]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[222592, 430768, 193760, 60784], [890368, 1650880, 781056, 170944], [1263360, 2686256, 1732832, 385136], [745984, 1842144, 1446336, 350176]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[222592, 890368, 1263360, 745984], [430768, 1650880, 2686256, 1842144], [193760, 781056, 1732832, 1446336], [60784, 170944, 385136, 350176]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      by_cases hc : x ≤ (3 / 4 : ℝ)
      ·
        exact cert2 (Dx := 4) (ax := 2) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
          (bs := [[486272, 1413184, 1818752, 967040], [1367552, 3029760, 3160064, 1648256], [3081088, 6933568, 5375872, 1598592], [2801408, 6820992, 5237760, 1218176]])
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) (by decide) rfl (by decide)
      ·
        by_cases hc : y ≤ (3 / 4 : ℝ)
        ·
          exact cert2 (Dx := 4) (ax := 3) (bx := 1) (Dy := 4) (ay := 2) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
            (bs := [[7736320, 31867904, 45941248, 22411264], [18197504, 74719744, 109586176, 54567936], [15592448, 59250176, 84356608, 41902080], [5432064, 16999936, 21012480, 9745408]])
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) (by decide) rfl (by decide)
        ·
          by_cases hc : x ≤ (7 / 8 : ℝ)
          ·
            exact cert2 (Dx := 8) (ax := 6) (bx := 1) (Dy := 4) (ay := 3) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
              (bs := [[43456512, 133184512, 142617088, 53189888], [135999488, 374996992, 356433920, 118038016], [168099840, 419022848, 341566976, 90944768], [77963264, 183226368, 132562944, 27299840]])
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) (by decide) rfl (by decide)
          ·
            by_cases hc : y ≤ (7 / 8 : ℝ)
            ·
              exact cert2 (Dx := 8) (ax := 7) (bx := 1) (Dy := 8) (ay := 6) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
                (bs := [[425519104, 1412177920, 1607958528, 623706112], [1110430720, 3525443584, 3874807808, 1465810944], [973180928, 2874513408, 2957023232, 1060503552], [289472512, 763654144, 691377152, 218398720]])
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
                (by decide) (by decide) rfl (by decide)
            ·
              exact False.elim (by linarith)

theorem t3ba_w50_S3 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz : ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y) ≤ (1 / 2 : ℝ)) :
    0 ≤ (188 / 2500 : ℝ) * (((31 / 100 : ℝ) * (1 - ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 100 : ℝ) * (1 - ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) ^ 2 := by
  suffices h : 0 ≤ eval2 [[4512, 7144, 0, 0], [7144, -114900, 96100, -24025], [0, 96100, -48050, 0], [0, -24025, 0, 0]] x y by
    have hid : eval2 [[4512, 7144, 0, 0], [7144, -114900, 96100, -24025], [0, 96100, -48050, 0], [0, -24025, 0, 0]] x y = (1000000 : ℝ) * ((188 / 2500 : ℝ) * (((31 / 100 : ℝ) * (1 - ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 100 : ℝ) * (1 - ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y))) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[288768, 1094912, 1323520, 517376], [1094912, 2132160, 1748384, 615036], [1323520, 1748384, 871608, 254544], [517376, 615036, 254544, 60784]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[517376, 615036, 254544, 60784], [1780736, 1941832, 655656, 110160], [2009344, 2519056, 1316480, 326268], [745984, 1096160, 723168, 180792]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[517376, 1780736, 2009344, 745984], [615036, 1941832, 2519056, 1096160], [254544, 655656, 1316480, 723168], [60784, 110160, 326268, 180792]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[60784, 110160, 326268, 180792], [110160, 5304, 641128, 361584], [326268, 641128, 1168352, 372992], [180792, 361584, 372992, 0]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)

theorem t3ba_w65_S1 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz : (33 / 40 : ℝ) ≤ ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y)) :
    0 ≤ (188 / 2500 : ℝ) * (((31 / 165 : ℝ) * (1 - (20 / 33 : ℝ) * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 165 : ℝ) * (1 - (20 / 33 : ℝ) * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) ^ 2 := by
  suffices h : 0 ≤ eval2 [[-69250599, 196184439, 0, 0], [234264591, -801955935, 412269000, -81204500], [0, 221991000, -87451000, 0], [0, -23544500, 0, 0]] x y by
    have hid : eval2 [[-69250599, 196184439, 0, 0], [234264591, -801955935, 412269000, -81204500], [0, 221991000, -87451000, 0], [0, -23544500, 0, 0]] x y = (14824012500 : ℝ) * ((188 / 2500 : ℝ) * (((31 / 165 : ℝ) * (1 - (20 / 33 : ℝ) * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 165 : ℝ) * (1 - (20 / 33 : ℝ) * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    exact False.elim (by linarith)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[1845863712, 11815493184, 18093395232, 8123765760], [3176097088, 21152552448, 35100511632, 16799238272], [2240727040, 12213317344, 22002045568, 11379819264], [816315664, 2499546080, 4524039168, 2515990752]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[816315664, 2499546080, 4524039168, 2515990752], [2657166944, 2783959136, 5142189440, 3716125248], [4008976896, 2293836032, 1380799376, 1471850240], [2073947616, 1632710976, 291759104, 83359744]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)

theorem t3ba_w65_S2 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz1 : (1 / 2 : ℝ) ≤ ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y)) (hz2 : ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y) ≤ (33 / 40 : ℝ)) :
    0 ≤ (188 / 2500 : ℝ) * (4 * (31 / 100 : ℝ) * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y) - 16 * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y) ^ 2 * ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - (961 / 10000 : ℝ) * x * y := by
  suffices h : 0 ≤ eval2 [[0, 75764, -158860, 158860], [40796, -291205, 329940, -158860], [-46060, 217140, -171080, 0], [46060, -46060, 0, 0]] x y by
    have hid : eval2 [[0, 75764, -158860, 158860], [40796, -291205, 329940, -158860], [-46060, 217140, -171080, 0], [46060, -46060, 0, 0]] x y = (1250000 : ℝ) * ((188 / 2500 : ℝ) * (4 * (31 / 100 : ℝ) * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y) - 16 * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y) ^ 2 * ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - (961 / 10000 : ℝ) * x * y) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[0, 2424448, 2307136, 1153568], [1305472, 6530480, 4158784, 2110976], [1873984, 5313856, 1975200, 1077088], [936992, 2129024, 860512, 303920]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[936992, 2129024, 860512, 303920], [3747968, 7460288, 3187872, 746432], [5053440, 10823344, 6584128, 1449664], [2610944, 6413280, 4993728, 1191392]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[1153568, 4614272, 7038720, 4848896], [2110976, 8507072, 15227056, 12008160], [1077088, 4487328, 10338112, 9469632], [303920, 963008, 2334016, 2310368]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      by_cases hc : x ≤ (3 / 4 : ℝ)
      ·
        exact cert2 (Dx := 4) (ax := 2) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
          (bs := [[2431360, 7499072, 10343584, 5911312], [5971456, 14120064, 16973440, 10095712], [11597312, 25851392, 20919008, 7300368], [9531136, 22915200, 17236992, 3852928]])
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) (by decide) rfl (by decide)
      ·
        by_cases hc : y ≤ (3 / 4 : ℝ)
        ·
          exact cert2 (Dx := 4) (ax := 3) (bx := 1) (Dy := 4) (ay := 2) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
            (bs := [[47290496, 200994304, 296483840, 147863552], [111318592, 475894784, 714225152, 362357760], [90451456, 370915456, 551421824, 281124864], [27160320, 97488896, 134417472, 66630656]])
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) (by decide) rfl (by decide)
        ·
          by_cases hc : x ≤ (7 / 8 : ℝ)
          ·
            exact cert2 (Dx := 8) (ax := 6) (bx := 1) (Dy := 4) (ay := 3) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
              (bs := [[217282560, 715879424, 821752448, 325697344], [580083712, 1726197248, 1801300480, 660270464], [603492864, 1553638144, 1344113536, 396510016], [246587392, 558059520, 376356864, 64884736]])
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) (by decide) rfl (by decide)
          ·
            exact False.elim (by linarith)

theorem t3ba_w65_S3 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz : ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y) ≤ (1 / 2 : ℝ)) :
    0 ≤ (188 / 2500 : ℝ) * (((31 / 100 : ℝ) * (1 - ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 100 : ℝ) * (1 - ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) ^ 2 := by
  suffices h : 0 ≤ eval2 [[90240, 72944, 0, 0], [212816, -2298000, 2498600, -812045], [0, 1345400, -874510, 0], [0, -235445, 0, 0]] x y by
    have hid : eval2 [[90240, 72944, 0, 0], [212816, -2298000, 2498600, -812045], [0, 1345400, -874510, 0], [0, -235445, 0, 0]] x y = (20000000 : ℝ) * ((188 / 2500 : ℝ) * (((31 / 100 : ℝ) * (1 - ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((31 / 100 : ℝ) * (1 - ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[5775360, 19660288, 21994496, 8109568], [24136192, 42643200, 32866624, 11111436], [30946304, 37068736, 17778120, 5159328], [12585472, 13144044, 5022432, 1215680]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[12585472, 13144044, 5022432, 1215680], [44566528, 41795528, 12356472, 2134752], [51376640, 52096784, 22023328, 5062284], [19395584, 22503520, 12805728, 3201432]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[8109568, 26662912, 28997120, 10443776], [11111436, 33801992, 44513936, 18575200], [5159328, 13177848, 27868192, 13353312], [1215680, 2271648, 7642476, 3338328]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[1215680, 2271648, 7642476, 3338328], [2134752, 452040, 17986664, 6676656], [5062284, 8350376, 24750880, 5221888], [3201432, 6402864, 9697792, 0]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)

theorem t3bb_w65_S1 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz : (43 / 50 : ℝ) ≤ ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y)) :
    0 ≤ (188 / 2500 : ℝ) * (((61 / 344 : ℝ) * (1 - (25 / 43 : ℝ) * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((61 / 344 : ℝ) * (1 - (25 / 43 : ℝ) * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) ^ 2 := by
  suffices h : 0 ≤ eval2 [[-11957852800, 30108760992, 0, 0], [35197800672, -109936303632, 52000975000, -9825765625], [0, 28000525000, -10581593750, 0], [0, -2848890625, 0, 0]] x y by
    have hid : eval2 [[-11957852800, 30108760992, 0, 0], [35197800672, -109936303632, 52000975000, -9825765625], [0, 28000525000, -10581593750, 0], [0, -2848890625, 0, 0]] x y = (2188032640000 : ℝ) * ((188 / 2500 : ℝ) * (((61 / 344 : ℝ) * (1 - (25 / 43 : ℝ) * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((61 / 344 : ℝ) * (1 - (25 / 43 : ℝ) * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    exact False.elim (by linarith)
  ·
    exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 1) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
      (bs := [[24772221568, 194751708672, 315186752640, 145207265536], [10330039927, 131076640282, 305687813908, 175115447928], [37182327650, 20090617048, 56520369896, 53960549248], [40228946791, 38183435438, 9041496128, 1261241856]])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) (by decide) rfl (by decide)

theorem t3bb_w65_S2 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz1 : (1 / 2 : ℝ) ≤ ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y)) (hz2 : ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y) ≤ (43 / 50 : ℝ)) :
    0 ≤ (188 / 2500 : ℝ) * (4 * (61 / 200 : ℝ) * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y) - 16 * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y) ^ 2 * ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - (3721 / 40000 : ℝ) * x * y := by
  suffices h : 0 ≤ eval2 [[0, 298168, -635440, 635440], [160552, -1149445, 1319760, -635440], [-184240, 868560, -684320, 0], [184240, -184240, 0, 0]] x y by
    have hid : eval2 [[0, 298168, -635440, 635440], [160552, -1149445, 1319760, -635440], [-184240, 868560, -684320, 0], [184240, -184240, 0, 0]] x y = (5000000 : ℝ) * ((188 / 2500 : ℝ) * (4 * (61 / 200 : ℝ) * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y) - 16 * ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y) ^ 2 * ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - (3721 / 40000 : ℝ) * x * y) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[0, 9541376, 8915712, 4457856], [5137664, 25646000, 15935968, 8136432], [7327488, 20772832, 7440960, 4162656], [3663744, 8353008, 3368544, 1221040]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[3663744, 8353008, 3368544, 1221040], [14654976, 29345216, 12770304, 3163584], [19792640, 42790768, 26594656, 6138288], [10275328, 25483360, 20140736, 4932704]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[4457856, 17831424, 27372800, 19082752], [8136432, 32882624, 59539312, 47501920], [4162656, 17534976, 40960864, 37755584], [1221040, 3957696, 9531312, 9336416]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      by_cases hc : x ≤ (3 / 4 : ℝ)
      ·
        exact cert2 (Dx := 4) (ax := 2) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
          (bs := [[9768320, 30483264, 42219648, 24046464], [25308672, 62807808, 76280320, 43864704], [49106304, 114599744, 97913216, 34961536], [39461632, 97014400, 75643904, 18091136]])
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) (by decide) rfl (by decide)
      ·
        by_cases hc : y ≤ (3 / 4 : ℝ)
        ·
          exact cert2 (Dx := 4) (ax := 3) (bx := 1) (Dy := 4) (ay := 2) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
            (bs := [[192371712, 816473088, 1201297920, 597530624], [464016384, 1972341248, 2938198784, 1480709120], [389660672, 1583698432, 2322195968, 1168826368], [120963840, 433725952, 588242944, 285647872]])
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) (by decide) rfl (by decide)
        ·
          by_cases hc : x ≤ (7 / 8 : ℝ)
          ·
            exact cert2 (Dx := 8) (ax := 6) (bx := 1) (Dy := 4) (ay := 3) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
              (bs := [[967710720, 3186469888, 3637172736, 1428580608], [2688978944, 8108097536, 8505886720, 3107102208], [2855518208, 7652313088, 6927334912, 2140707072], [1157832704, 2789642240, 2105786368, 473976832]])
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) (by decide) rfl (by decide)
          ·
            by_cases hc : y ≤ (7 / 8 : ℝ)
            ·
              exact cert2 (Dx := 8) (ax := 7) (bx := 1) (Dy := 8) (ay := 6) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
                (bs := [[11428644864, 39474487296, 46245969920, 18281463808], [29571376128, 99758637056, 114848063488, 44864143360], [25281306624, 81986586624, 91426502656, 34883895296], [7150366720, 21726019584, 22836200448, 8301215744]])
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
                (by decide) (by decide) rfl (by decide)
            ·
              exact False.elim (by linarith)

theorem t3bb_w65_S3 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz : ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y) ≤ (1 / 2 : ℝ)) :
    0 ≤ (188 / 2500 : ℝ) * (((61 / 200 : ℝ) * (1 - ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((61 / 200 : ℝ) * (1 - ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) ^ 2 := by
  suffices h : 0 ≤ eval2 [[330880, 311328, 0, 0], [861792, -8946000, 9674600, -3144245], [0, 5209400, -3386110, 0], [0, -911645, 0, 0]] x y by
    have hid : eval2 [[330880, 311328, 0, 0], [861792, -8946000, 9674600, -3144245], [0, 5209400, -3386110, 0], [0, -911645, 0, 0]] x y = (80000000 : ℝ) * ((188 / 2500 : ℝ) * (((61 / 200 : ℝ) * (1 - ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((61 / 200 : ℝ) * (1 - ((13 / 20 : ℝ) * x + (7 / 20 : ℝ) * y))) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[21176320, 73491456, 83453952, 31138816], [91106304, 160070400, 124218688, 42677612], [118683648, 141341632, 67881480, 20069536], [48753664, 51116108, 19823584, 4884160]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[48753664, 51116108, 19823584, 4884160], [173838336, 165355016, 51060024, 9235424], [201415680, 208097168, 90575776, 21009388], [76331008, 90211680, 52046176, 13011544]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[31138816, 103378944, 113341440, 41101312], [42677612, 131846984, 175326992, 73580640], [20069536, 52535736, 110650144, 53029984], [4884160, 9481376, 30431692, 13257496]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[4884160, 9481376, 30431692, 13257496], [9235424, 4352520, 71940008, 26514992], [21009388, 35480552, 97906720, 20550656], [13011544, 26023088, 38165504, 0]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)

theorem t3bb_w72_S1 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz : (43 / 50 : ℝ) ≤ ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y)) :
    0 ≤ (188 / 2500 : ℝ) * (((61 / 344 : ℝ) * (1 - (25 / 43 : ℝ) * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((61 / 344 : ℝ) * (1 - (25 / 43 : ℝ) * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) ^ 2 := by
  suffices h : 0 ≤ eval2 [[-747365800, 1807582400, 0, 0], [2274077704, -6871018977, 3600067500, -753502500], [0, 1400026250, -586057500, 0], [0, -113955625, 0, 0]] x y by
    have hid : eval2 [[-747365800, 1807582400, 0, 0], [2274077704, -6871018977, 3600067500, -753502500], [0, 1400026250, -586057500, 0], [0, -113955625, 0, 0]] x y = (136752040000 : ℝ) * ((188 / 2500 : ℝ) * (((61 / 344 : ℝ) * (1 - (25 / 43 : ℝ) * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((61 / 344 : ℝ) * (1 - (25 / 43 : ℝ) * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    exact False.elim (by linarith)
  ·
    exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 1) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
      (bs := [[1251403200, 10984539200, 18214868800, 8481732800], [909387824, 9074838864, 20361141756, 11442188216], [2492556048, 1735905128, 4701282112, 3950928032], [2378748924, 1822315464, 275896656, 78827616]])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by decide) (by decide) rfl (by decide)

theorem t3bb_w72_S2 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz1 : (1 / 2 : ℝ) ≤ ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y)) (hz2 : ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y) ≤ (43 / 50 : ℝ)) :
    0 ≤ (188 / 2500 : ℝ) * (4 * (61 / 200 : ℝ) * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y) - 16 * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y) ^ 2 * ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - (3721 / 40000 : ℝ) * x * y := by
  suffices h : 0 ≤ eval2 [[0, 1651392, -3898368, 3898368], [642208, -5357689, 6930432, -3898368], [-589568, 3621632, -3032064, 0], [589568, -589568, 0, 0]] x y by
    have hid : eval2 [[0, 1651392, -3898368, 3898368], [642208, -5357689, 6930432, -3898368], [-589568, 3621632, -3032064, 0], [589568, -589568, 0, 0]] x y = (25000000 : ℝ) * ((188 / 2500 : ℝ) * (4 * (61 / 200 : ℝ) * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y) - 16 * ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y) ^ 2 * ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - (3721 / 40000 : ℝ) * x * y) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[0, 52844544, 43315200, 21657600], [20550656, 134462576, 75594976, 39650416], [31668224, 111065312, 38762944, 21739744], [15834112, 41238640, 15916256, 6105200]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[15834112, 41238640, 15916256, 6105200], [63336448, 136366528, 56734592, 14891456], [83887104, 185065008, 111538272, 25953840], [41101312, 101728480, 80153024, 19525856]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[21657600, 86630400, 139474944, 105689088], [39650416, 162307520, 307887664, 263197920], [21739744, 91675520, 216890464, 209328576], [6105200, 20714944, 50836016, 51819744]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      by_cases hc : x ≤ (3 / 4 : ℝ)
      ·
        exact cert2 (Dx := 4) (ax := 2) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
          (bs := [[48841600, 156122176, 221163008, 129475904], [119131648, 309154048, 396056576, 237221120], [207630720, 488185152, 433178112, 168217152], [156206848, 382318720, 296016896, 69905024]])
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by decide) (by decide) rfl (by decide)
      ·
        by_cases hc : y ≤ (3 / 4 : ℝ)
        ·
          exact cert2 (Dx := 4) (ax := 3) (bx := 1) (Dy := 4) (ay := 2) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
            (bs := [[1035807232, 4445539328, 6601447936, 3316463616], [2502595328, 10777389568, 16188496640, 8225571840], [2062174208, 8595484672, 12785567744, 6501752832], [604819200, 2282500608, 3207952128, 1592644608]])
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by decide) (by decide) rfl (by decide)
        ·
          by_cases hc : x ≤ (7 / 8 : ℝ)
          ·
            exact cert2 (Dx := 8) (ax := 6) (bx := 1) (Dy := 4) (ay := 3) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
              (bs := [[4838553600, 16387832832, 19174821888, 7687916544], [12533927936, 39198967808, 42722811904, 16182519808], [12093831168, 33282579456, 31295508480, 10169134080], [4473921536, 10660106240, 7898447872, 1712263168]])
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
              (by decide) (by decide) rfl (by decide)
          ·
            by_cases hc : y ≤ (7 / 8 : ℝ)
            ·
              exact cert2 (Dx := 8) (ax := 7) (bx := 1) (Dy := 8) (ay := 6) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
                (bs := [[61503332352, 215621419008, 255548350464, 101929254912], [156985077760, 540921356288, 633314357248, 250625556480], [131195846656, 438643884032, 501913403392, 195463348224], [35751833600, 113419411456, 124185128960, 46767046656]])
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
                (by decide) (by decide) rfl (by decide)
            ·
              exact False.elim (by linarith)

theorem t3bb_w72_S3 {x y : ℝ} (x_lo : (0 : ℝ) ≤ x) (x_hi : x ≤ (1 : ℝ)) (y_lo : (0 : ℝ) ≤ y) (y_hi : y ≤ (1 : ℝ)) (hz : ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y) ≤ (1 / 2 : ℝ)) :
    0 ≤ (188 / 2500 : ℝ) * (((61 / 200 : ℝ) * (1 - ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((61 / 200 : ℝ) * (1 - ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) ^ 2 := by
  suffices h : 0 ≤ eval2 [[103400, 57152, 0, 0], [309448, -2795625, 3348900, -1205604], [0, 1302350, -937692, 0], [0, -182329, 0, 0]] x y by
    have hid : eval2 [[103400, 57152, 0, 0], [309448, -2795625, 3348900, -1205604], [0, 1302350, -937692, 0], [0, -182329, 0, 0]] x y = (25000000 : ℝ) * ((188 / 2500 : ℝ) * (((61 / 200 : ℝ) * (1 - ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) - ((1 / 4 : ℝ) * (1 - x) * (1 - y))) - x * y * ((61 / 200 : ℝ) * (1 - ((18 / 25 : ℝ) * x + (7 / 25 : ℝ) * y))) ^ 2) := by simp only [eval2, eval1]; ring
    exact nonneg_of_mul_nonneg_right (hid ▸ h) (by norm_num)
  by_cases hc : x ≤ (1 / 2 : ℝ)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[6617600, 21681664, 23510528, 8446464], [29755136, 50022000, 37569792, 12480512], [39657472, 45417808, 21694832, 6289664], [16519936, 16348156, 6176936, 1526300]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 0) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[16519936, 16348156, 6176936, 1526300], [59462144, 52671128, 15366784, 2868136], [69364480, 64528640, 24913696, 5637456], [26422272, 27476352, 14265216, 3566304]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
  ·
    by_cases hc : y ≤ (1 / 2 : ℝ)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 0) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[8446464, 27168256, 28997120, 10275328], [12480512, 37313280, 49508976, 19853792], [6289664, 16043152, 34114448, 14716128], [1526300, 2980864, 9956012, 3679032]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)
    ·
      exact cert2 (Dx := 2) (ax := 1) (bx := 1) (Dy := 2) (ay := 1) (by_ := 1) (s := 1) (dx := 3) (dy := 3)
        (bs := [[1526300, 2980864, 9956012, 3679032], [2868136, 1842032, 25621624, 7358064], [5637456, 8911040, 32523328, 5137664], [3566304, 7132608, 13211136, 0]])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        (by decide) (by decide) rfl (by decide)

end OMA.S_matching_pennies_pairwise_shared_dice.SixEdgeBern
