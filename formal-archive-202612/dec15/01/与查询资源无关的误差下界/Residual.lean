import Mathlib
namespace E86Residual
open Finset

theorem classes (x y z : Bool) :
    ¬ ((y=false ∧ z=true) ∧ (z=false ∧ x=true)) ∧
    ¬ ((z=false ∧ x=true) ∧ (x=false ∧ y=true)) ∧
    ¬ ((x=false ∧ y=true) ∧ (y=false ∧ z=true)) := by
  cases x <;> cases y <;> cases z <;> decide

def sw (c p w : Bool) : Bool := c && p && w

theorem switch_same (c p q w : Bool) :
    sw c p w = sw c p (w ^^ (!q)) ∨ sw c q w = sw c q (w ^^ (!p)) := by
  cases p <;> cases q <;> simp [sw]

theorem switch_cross (a b c d : Bool)
    (h : (a=true ∨ b=true) → c=false ∧ d=false) : a=b ∨ c=d := by
  by_cases e : a=b
  · exact Or.inl e
  have f : a=true ∨ b=true := by cases a <;> cases b <;> simp_all
  exact Or.inr ((h f).1.trans (h f).2.symm)

theorem endpoint (c p w : Bool) :
    sw c p w = sw c p (w ^^ (!p)) := by cases p <;> simp [sw]

theorem readout (u v a b c d : Bool) (h : a=b ∨ c=d) :
    (u ^^ a) ≠ ((!u) ^^ b) ∨ (v ^^ c) ≠ ((!v) ^^ d) := by
  rcases h with rfl|rfl
  · left; cases u <;> cases a <;> decide
  · right; cases v <;> cases c <;> decide

theorem event_fee (g : ℝ) (h : g ≥ (2:ℝ)^(-10:ℤ)) :
    g*(1/8)*(1/8) ≥ (2:ℝ)^(-16:ℤ) ∧ g*(1/8) ≥ (2:ℝ)^(-13:ℤ) := by
  norm_num at *
  constructor <;> linarith

theorem joint_bound (q r u v a b t : ℝ)
    (ht : 0 ≤ t) (h : q+r ≥ 1+t) (h' : a+b ≥ 1+t)
    (hu : q+r-1 ≤ u) (hv : a+b-1 ≤ v) : t^2 ≤ u*v := by
  rw [sq]
  exact mul_le_mul (by linarith) (by linarith) ht (by linarith)

theorem signed_cov {Ω : Type*} [Fintype Ω] (w a b : Ω → ℝ) (u v : ℝ)
    (hs : (∑ i, w i)=1)
    (ha : (∑ i, w i*a i)=u) (hb : (∑ i, w i*b i)=v)
    (hd : ∀ i, a i*b i=0) :
    (∑ i, w i*((a i-u)*(b i-v))) = -u*v := by
  have h (i : Ω) : w i*((a i-u)*(b i-v)) =
        w i*(u*v) - w i*a i*v - w i*b i*u := by
    linear_combination w i * hd i
  simp_rw [h]
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_mul,
      hs, ha, hb]
  ring

theorem both_hits (a b v : ℝ)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hv : v=0 ∨ v=1) (hn : a*b*v=0) :
    a+b+2*v ≤ 2+(a-b)^2 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hv with rfl|rfl <;> norm_num at *

theorem uncertain (q r v t d e : ℝ)
    (hq : 1+t ≤ q+r) (hv : 1+t ≤ v)
    (h : q+r+v ≤ 2+d+e) (hp : d ≤ 2-q-r) (hp' : e ≤ 2-v) :
    (t ≤ d ∧ d ≤ 1-t) ∨ (t ≤ e ∧ e ≤ 1-t) := by
  rcases le_total t d with hd|hd
  · exact Or.inl ⟨hd, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

theorem opposite_conflict (a b c d : ℝ)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1) (h : a*b*c*d=0) :
    a+b+(c+d) ≤ 2+(a-b)^2+(c-d)^2 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num at *

theorem hidden_character (a b c d : ℝ) (s : a+b+c+d=1)
    (h : a+b-c-d=0) (h' : a+c-b-d=0) (h'' : a+d-b-c=0) :
    a=1/4 ∧ b=1/4 ∧ c=1/4 ∧ d=1/4 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end E86Residual
#print axioms E86Residual.classes
#print axioms E86Residual.switch_same
#print axioms E86Residual.switch_cross
#print axioms E86Residual.endpoint
#print axioms E86Residual.readout
#print axioms E86Residual.event_fee
#print axioms E86Residual.joint_bound
#print axioms E86Residual.signed_cov
#print axioms E86Residual.both_hits
#print axioms E86Residual.uncertain
#print axioms E86Residual.opposite_conflict
#print axioms E86Residual.hidden_character
