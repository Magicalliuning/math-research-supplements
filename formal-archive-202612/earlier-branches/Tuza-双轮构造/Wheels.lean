import Mathlib.Tactic.LinearCombination

namespace WheelProfile

/-- A path on 2*r+1 vertices labelled with nonnegative integral costs.
All consecutive pairs have sum at least one. -/
def PathCover (r : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ i, i < 2*r → 1 ≤ w i + w (i+1)

def cost (r : ℕ) (w : ℕ → ℕ) : ℕ :=
  match r with
  | 0 => w 0
  | r+1 => w 0 + w 1 + cost r (fun i => w (i+2))

theorem tail_cover {r : ℕ} {w : ℕ → ℕ} (h : PathCover (r+1) w) :
    PathCover r (fun i => w (i+2)) := by
  intro i hi
  have he := h (i+2) (by omega)
  exact he

theorem odd_lower (r : ℕ) (w : ℕ → ℕ) (h : PathCover r w) : r ≤ cost r w := by
  induction r generalizing w with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have ht := ih _ (tail_cover h)
    have hp : 1 ≤ w 0 + w 1 := h 0 (by omega)
    rw [cost]
    omega

/-- Equality is rigid on the whole odd path. -/
theorem odd_rigid (r : ℕ) (w : ℕ → ℕ) (h : PathCover r w) (e : cost r w = r) :
    ∀ i, i ≤ 2*r → w i = i%2 := by
  induction r generalizing w with
  | zero =>
    rw [cost] at e
    intro i hi
    have he : i = 0 := by omega
    rw [he]; exact e
  | succ r ih =>
    have lo := odd_lower r _ (tail_cover h)
    have hp : 1 ≤ w 0 + w 1 := h 0 (by omega)
    rw [cost] at e
    have t := ih _ (tail_cover h) (by omega)
    have w2 : w 2 = 0 := t 0 (by omega)
    have h1 : 1 ≤ w 1 + w 2 := h 1 (by omega)
    intro i hi
    match i with
    | 0 => omega
    | 1 => omega
    | j+2 =>
      have h' : w (j+2) = j%2 := t j (by omega)
      omega

theorem side_parity (p q t : ℕ) (eq : q%2=0) (odd : (p+t)%2=1) :
    (p+q)%2=p%2 ∧ (t+q)%2=t%2 ∧ p%2+t%2=1 := by omega

/-- The six rim contacts occur in two triples, one triple on each wheel.
These are the gaps from one designated edge to the next in a wheel. -/
theorem gaps (q t p : ℕ) (long : 8 ≤ q) (even : q%2=0)
    (choice : (t=4 ∧ p=5) ∨ (t=5 ∧ p=4)) :
    let k := q+t+1+(if t=4 then 1 else 2)
    let n := q+t+p+6
    let i := 2
    let j := q-3
    3 ≤ j-i ∧ 3 ≤ k-j ∧ 3 ≤ n+i-k ∧
    (j-i)%2=1 ∧ (k-j)%2=1 ∧ (n+i-k)%2=1 ∧ k%2=0 := by
  dsimp
  split <;> omega

theorem triple_loss (a b c r : ℕ)
    (odd : 2*a+1+(2*b+1)+(2*c+1)=2*r+1) : a+b+c+1=r := by omega

theorem helper_pack (x y z r s : ℕ)
    (xcap : x≤r) (ycap : y≤s) (zcap : z≤17)
    (perfect : z=17 → x<r ∧ y<s) :
    x+y+z ≤ r+s+16 ∧ (x<r ∨ y<s → x+y+z ≤ r+s+15) := by omega

theorem helper_lower (r s : ℕ) (hr : 1≤r) (hs : 1≤s) :
    (r-1)+(s-1)+17+1 = r+s+16 := by omega

theorem rim_choice (r s a b m : ℕ)
    (nonempty : m=0 → r<a ∧ s<b)
    (lx : r≤a) (ly : s≤b) (cap : a+b+m≤r+s+1) :
    m=1 ∧ a=r ∧ b=s := by omega

/-- The deletion loss for the corresponding H and G, respectively. -/
def lossH (a b : ℕ) : ℕ := if a=2 ∨ b=2 then 1 else 0
def mix (a b : ℕ) : ℕ := if 0<a ∧ 0<b then 1 else 0
def lossG (a b : ℕ) : ℕ := if (a=2 ∨ b=2) ∧ 0<a ∧ 0<b then 1 else 0

theorem budgets (a b : ℕ) (ha : a≤2) (hb : b≤2) :
    2*lossH a b + mix a b ≤ a+b ∧
    (0 < a+b → 2*lossG a b + 1 ≤ a+b) := by
  unfold lossH lossG mix
  split_ifs <;> omega

theorem all_four (p c r t : ℤ) (tight : c=2*p)
    (lo : c+1 ≤ t+4) (cap : r < p) (proper : t ≤ 2*r) :
    r=p-1 ∧ (t=c-3 ∨ t=c-2) := by omega

theorem outside_target (r s : ℕ) (hr : 11≤r) (hs : 11≤s) :
    (r+s+19)+1 < 2*(r+s+16) := by omega

#print axioms tail_cover
#print axioms odd_lower
#print axioms odd_rigid
#print axioms side_parity
#print axioms gaps
#print axioms triple_loss
#print axioms helper_pack
#print axioms helper_lower
#print axioms rim_choice
#print axioms budgets
#print axioms all_four
#print axioms outside_target
end WheelProfile
