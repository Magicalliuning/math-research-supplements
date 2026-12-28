import CubeLevels

/-! Finite biased product measure. Composition is union of two
independent sets, with bit probability p + (1-p)q. -/
noncomputable section
open Finset
open scoped Classical
namespace FairCube
variable {E : Type*} [DecidableEq E] {R W : Finset E} {e : E}
  {f g : Finset E → ℝ} {p q : ℝ}

def bias (p : ℝ) (R W : Finset E) (f : Finset E → ℝ) :=
  ∑ x ∈ R.powerset, p^x.card * (1-p)^(R.card-x.card) * f (W ∪ x)

@[simp] lemma bias_base (p : ℝ) (W : Finset E) (f : Finset E → ℝ) :
    bias p ∅ W f = f W := by simp [bias]

lemma bias_insert (p : ℝ) (W : Finset E) (f : Finset E → ℝ) (he : e ∉ R) :
    bias p (insert e R) W f = (1-p)*bias p R W f + p*bias p R (insert e W) f := by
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
  unfold bias
  rw [powerset_insert,sum_union hd,sum_image hi,card_insert_of_notMem he,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl ?_
    intro x hx
    have hc := card_le_card (mem_powerset.mp hx)
    rw [show R.card+1-x.card=R.card-x.card+1 by omega,pow_succ]
    ring
  refine sum_congr rfl ?_
  intro x hx
  have hx' : e ∉ x := fun h' => he (mem_powerset.mp hx h')
  rw [card_insert_of_notMem hx',show R.card+1-(x.card+1)=R.card-x.card by omega,pow_succ,union_insert,insert_union]
  ring

lemma bias_diff (p : ℝ) (R W : Finset E) (f g : Finset E → ℝ) :
    bias p R W f - bias p R W g = bias p R W (fun x => f x-g x) := by
  simp only [bias,mul_sub,sum_sub_distrib]

lemma bias_add (p : ℝ) (R W : Finset E) (f g : Finset E → ℝ) :
    bias p R W (fun x => f x+g x) = bias p R W f + bias p R W g := by
  simp only [bias,mul_add,sum_add_distrib]

lemma bias_scale (p : ℝ) (R W : Finset E) (a : ℝ) (f : Finset E → ℝ) :
    bias p R W (fun x => a*f x) = a*bias p R W f := by
  rw [bias,bias,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

@[simp] lemma bias_const (p : ℝ) (R W : Finset E) (a : ℝ) :
    bias p R W (fun _ => a) = a := by
  induction R using Finset.induction_on generalizing W with
  | empty => simp
  | @insert e R he ih => rw [bias_insert p W _ he,ih,ih]; ring

lemma bias_mono (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : ∀ x ⊆ R, f (W ∪ x) ≤ g (W ∪ x)) : bias p R W f ≤ bias p R W g := by
  have hq := sub_nonneg.mpr hp'
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h _ (mem_powerset.mp hx)) (by positivity)

lemma bias_upper (hp : 0 ≤ p) (hp' : p ≤ 1) {a : ℝ}
    (h : ∀ x ⊆ R, f (W ∪ x) ≤ a) : bias p R W f ≤ a :=
  (bias_mono hp hp' (g := fun _ => a) h).trans (bias_const _ _ _ _).le

lemma bias_lower (hp : 0 ≤ p) (hp' : p ≤ 1) {a : ℝ}
    (h : ∀ x ⊆ R, a ≤ f (W ∪ x)) : a ≤ bias p R W f :=
  (bias_const p R W a).symm.le.trans (bias_mono hp hp' h)

lemma bias_force (p : ℝ) (R W : Finset E) (f : Finset E → ℝ) (e : E) :
    bias p R (insert e W) f = bias p R W (fun x => f (insert e x)) := by
  simp only [bias,insert_union]

lemma bias_twice (p q : ℝ) (R W : Finset E) (f : Finset E → ℝ) :
    bias p R W (fun x => bias q R x f) = bias (p+(1-p)*q) R W f := by
  induction R using Finset.induction_on generalizing W with
  | empty => simp
  | @insert e R he ih =>
    rw [bias_insert p W _ he,bias_insert _ W f he]
    have h₁ (X : Finset E) : bias q (insert e R) X f =
        (1-q)*bias q R X f + q*bias q R (insert e X) f := bias_insert q X f he
    have h₂ (X : Finset E) : bias q (insert e R) (insert e X) f =
        bias q R (insert e X) f := by rw [h₁,insert_idem]; ring
    rw [bias_force p R W _ e]
    simp_rw [h₂,h₁]
    rw [bias_add,bias_scale,bias_scale,← bias_force p R W (fun x => bias q R x f) e,ih,ih]
    ring

#print axioms bias_insert
#print axioms bias_twice
end FairCube
