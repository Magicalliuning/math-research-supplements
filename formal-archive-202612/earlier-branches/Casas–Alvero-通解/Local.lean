import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Algebraic steps of the single-centre reduction. -/
namespace CAThird

theorem greedyGap {α : Type*} (a : ℕ → α) (hit : ℕ → α → Prop)
    (hzero : ∀ i, hit i (a i))
    (hstay : ∀ i, hit i (a (i+1)) → a i = a (i+1))
    (j d : ℕ) (hswitch : a j ≠ a (j+1))
    (hblock : ∀ i, j < i → i ≤ j + d + 1 → a i = a (j+1)) :
    IsLeast {r : ℕ | r ≤ j+d+1 ∧ ¬hit (j+d+1-r) (a (j+d+1))} (d+1) := by
  have e := hblock (j+d+1) (by omega) (by omega)
  constructor
  · change d+1 ≤ j+d+1 ∧ ¬hit (j+d+1-(d+1)) (a (j+d+1))
    rw [e, show j+d+1-(d+1) = j by omega]
    exact ⟨by omega, fun h => hswitch (hstay j h)⟩
  · intro r hr
    by_contra! h
    have eq := hblock (j+d+1-r) (by omega) (by omega)
    apply hr.2
    rw [e, ← eq]
    apply hzero

theorem adjacentChoose (h r : ℕ) :
    (h+r).choose (h+1) * (h+1) = (h+r).choose h * r := by
  rw [Nat.choose_succ_right_eq, Nat.add_sub_cancel_left]

variable {K : Type*} [Field K]

theorem transform (t z a : K) (hz : 1-t*z ≠ 0) (ha : 1-t*a ≠ 0) :
    t*z/(1-t*z) - t*a/(1-t*a) = t*(z-a)/((1-t*z)*(1-t*a)) := by
  field_simp
  ring

theorem centreRatio [CharZero K] (h r : ℕ) (hr : 0 < r) (x : K) (hx : x ≠ 0) :
    ((↑((h+r).choose h) : K)*x) / ((↑((h+r).choose (h+1)) : K)*x) =
    ((↑(h+1) : K) / r) := by
  have e : (↑((h+r).choose (h+1)) : K) * ↑(h+1) = ↑((h+r).choose h) * ↑r := by
    exact_mod_cast adjacentChoose h r
  have he : (↑((h+r).choose (h+1)) : K) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show h+1 ≤ h+r by omega)).ne'
  have hr' : (r : K) ≠ 0 := by exact_mod_cast hr.ne'
  rw [div_eq_div_iff (mul_ne_zero he hx) hr']
  linear_combination -x * e

theorem exactArc (t a u v : K) (hv : v+t*a*u ≠ 0) :
    -t*u + t * (u/(v+t*a*u)) * (v+t*a*u) = 0 := by
  rw [mul_assoc t _ _, div_mul_cancel₀ u hv]
  ring

theorem border (a b c d u : K) (e : a*u+b=0) :
    a*(c*u+d) = a*d-b*c := by
  linear_combination c * e

theorem digitStep {a b p q r : ℕ} (ha : a < r) (hb : b < r)
    (e : a+r*p = b+r*q) : a=b ∧ p=q := by
  have h := congrArg (fun n : ℕ => n % r) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  subst b
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (Nat.add_left_cancel e)⟩

def encode : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (x,r)::xs => x + r * encode xs

theorem mixedInjective {xs ys : List (ℕ × ℕ)}
    (valid : List.Forall₂ (fun x y => x.2=y.2 ∧ x.1<x.2 ∧ y.1<y.2) xs ys)
    (e : encode xs = encode ys) : xs=ys := by
  induction valid with
  | nil => rfl
  | @cons x y xs ys h _ ih =>
    obtain ⟨a,r⟩ := x
    obtain ⟨b,s⟩ := y
    obtain ⟨he,ha,hb⟩ := h
    change r=s at he
    subst s
    obtain ⟨hab,hrest⟩ := digitStep (show a<r from ha) (show b<r from hb) e
    rw [hab, ih hrest]

#print axioms greedyGap
#print axioms adjacentChoose
#print axioms transform
#print axioms centreRatio
#print axioms exactArc
#print axioms border
#print axioms digitStep
#print axioms mixedInjective
end CAThird
