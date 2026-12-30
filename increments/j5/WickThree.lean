import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite replacement for the third complex Gaussian moment used in
Li–Wang W333, Supplement S9.2. Each coordinate is independently rotated,
and the radial mixture is supported on the seven nonempty coordinate sets.
The weights are for homogeneous degree (3,3), without dividing by a mass. -/
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace Qutrit.Wick

abbrev T := Fin 3
abbrev C := T → ℂ
abbrev Triple := T × T × T

def mon (x : C) (i : Triple) := x i.1 * x i.2.1 * x i.2.2

def exponent (k : T) (i : Triple) : ℕ :=
  (if i.1 = k then 1 else 0) + (if i.2.1 = k then 1 else 0) + (if i.2.2 = k then 1 else 0)

theorem exp_bound (k : T) (i : Triple) : exponent k i ≤ 3 := by
  unfold exponent; split_ifs <;> omega

def twist (k : T) (z : ℂ) (x : C) : C :=
  fun i => if i = k then z*x i else x i

theorem mon_twist (k : T) (z : ℂ) (x : C) (i : Triple) :
    mon (twist k z x) i = z^(exponent k i) * mon x i := by
  unfold exponent mon twist
  split_ifs <;> ring

def avg (k : T) (f : C → ℂ) : C → ℂ :=
  fun x => (f x + f (twist k (-1) x) + f (twist k Complex.I x) +
    f (twist k (-Complex.I) x))/4

def pairMon (i j : Triple) (x : C) : ℂ := conj (mon x i) * mon x j

theorem phase_cut (p q : ℕ) (hp : p ≤ 3) (hq : q ≤ 3) :
    1 + conj ((-1 : ℂ)^p)*(-1)^q + conj (Complex.I^p)*Complex.I^q +
      conj ((-Complex.I)^p)*(-Complex.I)^q = if p=q then 4 else 0 := by
  have ph : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
  have qh : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
  rcases ph with rfl|rfl|rfl|rfl <;> rcases qh with rfl|rfl|rfl|rfl <;>
    norm_num [pow_succ,Complex.I_mul_I]

theorem avg_mon (k : T) (i j : Triple) :
    avg k (pairMon i j) =
      if exponent k i = exponent k j then pairMon i j else 0 := by
  funext x
  have he := phase_cut _ _ (exp_bound k i) (exp_bound k j)
  simp only [avg,pairMon,mon_twist,map_mul,ite_apply,Pi.zero_apply]
  split_ifs at he ⊢ <;>
    linear_combination (conj (mon x i) * mon x j / 4) * he

def allAvg (f : C → ℂ) : C → ℂ := avg 0 (avg 1 (avg 2 f))

@[simp] theorem avg_zero (k : T) : avg k 0 = 0 := by funext x; simp [avg]

def same (i j : Triple) : Prop := exponent 0 i = exponent 0 j ∧
  exponent 1 i = exponent 1 j ∧ exponent 2 i = exponent 2 j

instance (i j : Triple) : Decidable (same i j) := by unfold same; infer_instance

theorem all_mon (i j : Triple) : allAvg (pairMon i j) = if same i j then pairMon i j else 0 := by
  unfold allAvg same
  by_cases h2 : exponent 2 i = exponent 2 j
  · by_cases h1 : exponent 1 i = exponent 1 j <;> simp [avg_mon,h2,h1]
  · simp [avg_mon,h2]

def mask (x y z : ℂ) : C := ![x,y,z]

def radial (f : C → ℂ) : ℂ :=
  f (mask 1 1 1) +
    (f (mask 1 1 0) + f (mask 1 0 1) + f (mask 0 1 1)) +
    3*(f (mask 1 0 0) + f (mask 0 1 0) + f (mask 0 0 1))

def expect (f : C → ℂ) : ℂ := radial (allAvg f)

def delta (i j : T) : ℕ := if i=j then 1 else 0

def shells (i : Triple) : ℕ :=
  if i.1 = i.2.1 ∧ i.2.1 = i.2.2 then 6
  else if i.1 = i.2.1 ∨ i.1 = i.2.2 ∨ i.2.1 = i.2.2 then 2 else 1

def wickCount (i j : Triple) : ℕ :=
  let (a,b,c) := i
  let (d,e,f) := j
  delta a d * (delta b e*delta c f + delta b f*delta c e) +
  delta a e * (delta b d*delta c f + delta b f*delta c d) +
  delta a f * (delta b d*delta c e + delta b e*delta c d)

set_option maxHeartbeats 1500000 in
theorem count_iff : ∀ i j : Triple, wickCount i j = if same i j then shells i else 0 := by
  decide +kernel

theorem radial_mono (i : Triple) :
    radial (pairMon i i) = (shells i : ℂ) := by
  rcases i with ⟨a,b,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [radial,pairMon,mon,mask,shells]

theorem mon_expansion (x : C) (i : Triple) :
    mon x i = (x 0)^(exponent 0 i) * (x 1)^(exponent 1 i) * (x 2)^(exponent 2 i) := by
  rcases i with ⟨a,b,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [mon,exponent] <;> ring_nf! <;> simp

theorem wick_third (i j : Triple) :
    expect (pairMon i j) = (wickCount i j : ℂ) := by
  rw [expect,all_mon,count_iff]
  split
  · rename_i h
    have hm : pairMon i j = pairMon i i := by
      funext x
      rw [pairMon,pairMon,mon_expansion x i,mon_expansion x j,h.1,h.2.1,h.2.2]
    rw [hm,radial_mono]
  · simp [radial]

#print axioms wick_third
end Qutrit.Wick
