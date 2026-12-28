import CubePivotal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Mean and one-sided differences on a finite fair cube.
R = undecided bits, W = bits forced to one. -/
noncomputable section
open Finset
open scoped Classical
namespace FairCube
variable {E : Type*} [DecidableEq E] {R W : Finset E} {e : E}
  {f g : Finset E → ℝ}

def avg (R W : Finset E) (f : Finset E → ℝ) : ℝ :=
  (∑ x ∈ R.powerset, f (W ∪ x)) / 2^R.card

def jump (R W : Finset E) (f : Finset E → ℝ) (e : E) : ℝ :=
  avg R W f - avg R (insert e W) f

def total (R W : Finset E) (f : Finset E → ℝ) :=
  ∑ e ∈ R, jump R W f e

def variance (R W : Finset E) (f : Finset E → ℝ) : ℝ :=
  avg R W (fun x => f x ^ 2) - (avg R W f)^2

def mark (A : Finset E → Prop) (x : Finset E) : ℝ := if A x then 1 else 0

@[simp] theorem base (W : Finset E) (f : Finset E → ℝ) : avg ∅ W f = f W := by
  simp [avg]

theorem avg_mark (R W : Finset E) (A : Finset E → Prop) :
    avg R W (mark A) = BitEntropy.cnt R W A / 2^R.card := by
  rw [BitEntropy.sum_cells]
  rfl

@[simp] theorem avg_const (R W : Finset E) (c : ℝ) : avg R W (fun _ => c) = c := by
  simp only [avg,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem mono (h : ∀ x ⊆ R, f (W ∪ x) ≤ g (W ∪ x)) : avg R W f ≤ avg R W g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun x hx => h x (mem_powerset.mp hx))
    (by positivity)

theorem lower {a : ℝ} (h : ∀ x ⊆ R, a ≤ f (W ∪ x)) : a ≤ avg R W f :=
  (avg_const R W a).symm.le.trans (mono h)

theorem upper {a : ℝ} (h : ∀ x ⊆ R, f (W ∪ x) ≤ a) : avg R W f ≤ a :=
  (mono (g := fun _ => a) h).trans (avg_const R W a).le

theorem difference (R W : Finset E) (f g : Finset E → ℝ) :
    avg R W f - avg R W g = avg R W (fun x => f x-g x) := by
  rw [avg,avg,avg,← sub_div,← sum_sub_distrib]

theorem bit_add (W : Finset E) (f : Finset E → ℝ) (he : e ∉ R) :
    avg R W f + avg R (insert e W) f = 2*avg (insert e R) W f := by
  have hd : Disjoint R.powerset (R.powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨z, _, rfl⟩ := mem_image.mp hy
    exact he (mem_powerset.mp hx (mem_insert_self _ _))
  have hi : Set.InjOn (insert e) (↑R.powerset : Set (Finset E)) := by
    intro x hx y hy h
    have hx' : e ∉ x := fun h' => he (mem_powerset.mp hx h')
    have hy' : e ∉ y := fun h' => he (mem_powerset.mp hy h')
    have H := congrArg (fun s : Finset E => s.erase e) h
    simpa [hx',hy'] using H
  unfold avg
  rw [powerset_insert,sum_union hd,sum_image hi,card_insert_of_notMem he,pow_succ]
  simp only [insert_union,union_insert]
  field_simp

theorem split (W : Finset E) (f : Finset E → ℝ) (he : e ∈ R) :
    avg (R.erase e) W f + avg (R.erase e) (insert e W) f = 2*avg R W f := by
  have h := bit_add W f (notMem_erase e R)
  rwa [insert_erase he] at h

theorem forced (W : Finset E) (f : Finset E → ℝ) (he : e ∈ R) :
    avg (R.erase e) (insert e W) f = avg R (insert e W) f := by
  have h := split (insert e W) f he
  rw [insert_idem] at h
  linarith

theorem jump_value (R W : Finset E) (f : Finset E → ℝ) (e : E) :
    jump R W f e = avg R W (fun x => f x-f (insert e x)) := by
  simp only [jump,avg,insert_union,← sum_sub_distrib,← sub_div]

theorem two_jump (W : Finset E) (f : Finset E → ℝ) (he : e ∈ R) :
    2*jump R W f e = avg (R.erase e) W (fun x => f x-f (insert e x)) := by
  rw [jump,← forced W f he,← sub_eq_zero]
  have h : avg (R.erase e) W (fun x => f x-f (insert e x)) =
      avg (R.erase e) W f - avg (R.erase e) (insert e W) f := by
    simp only [avg,insert_union,← sum_sub_distrib,← sub_div]
  rw [h]
  linarith only [split W f he]

theorem split_var (W : Finset E) (f : Finset E → ℝ) (he : e ∈ R) :
    variance (R.erase e) W f + variance (R.erase e) (insert e W) f +
       2*(jump R W f e)^2 = 2*variance R W f := by
  rw [jump,← forced W f he]
  have h : avg (R.erase e) W f = 2*avg R W f - avg (R.erase e) (insert e W) f := by
    linarith only [split W f he]
  unfold variance
  rw [h]
  linarith only [split W (fun x => f x^2) he]

lemma split_total (W : Finset E) (f : Finset E → ℝ) (he : e ∈ R) :
    total (R.erase e) W f + total (R.erase e) (insert e W) f =
      2*(total R W f - jump R W f e) := by
  unfold total
  rw [← sum_erase_add R _ he,add_sub_cancel_right,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  unfold jump
  rw [insert_comm a e W]
  linarith only [split W f he,split (insert a W) f he]

theorem all_totals (R W : Finset E) (f : Finset E → ℝ) :
    (∑ e ∈ R, (total (R.erase e) W f + total (R.erase e) (insert e W) f)) =
      2*((R.card:ℝ)-1)*total R W f := by
  rw [sum_congr rfl (fun e he => split_total W f he),← mul_sum,sum_sub_distrib,
    sum_const,nsmul_eq_mul]
  change 2*((R.card:ℝ)*total R W f-total R W f) = _
  ring

#print axioms split_var
#print axioms all_totals
end FairCube
