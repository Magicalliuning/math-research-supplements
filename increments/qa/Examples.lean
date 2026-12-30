import Plane
noncomputable section
namespace Paired
open Finset Module
variable {I : Type} [Fintype I] {A : Tab I} {g : Equiv.Perm I}

theorem addError (n : 4 ≤ Fintype.card I) (a : Good A) (c : I → ℝ)
    (d : ∀ i j, i ≠ j → A (g i) (g j) - A i j = c i + c j) : Fix (res A) g := by
  have l : Law A g 1 := by
    intro i j k m s
    unfold rect
    linear_combination d _ _ s.1 - d _ _ s.2.1 - d _ _ s.2.2.1 + d _ _ s.2.2.2
  intro i j
  simpa using rect_scale n a g 1 1 (fun i j k m _ _ s => by
    rw [l _ _ _ _ s,one_mul]) i j

theorem rowFlip (n : 4 ≤ Fintype.card I) (C : ℝ) (w : ∀ i, row A (g i) + row A i = C) :
    ∀ i, eff A (g i) = -1 * eff A i := by
  have u := sum_congr (s₁ := univ) rfl (fun i _ => w i)
  rw [sum_add_distrib,Equiv.sum_comp g (row A),sum_const,card_univ,nsmul_eq_mul,← sz_def] at u
  have av : avg A = C / 2 := by
    apply (div_eq_iff (by linarith [size n] : sz I ≠ 0)).mpr
    linarith
  intro i
  rw [eff,eff,av,← mul_div_assoc]
  congr 1
  linarith [w i]

variable [LinearOrder I]
theorem together (n : 4 ≤ Fintype.card I) (a : Good A) (c : I → ℝ)
    (d : ∀ i j, i ≠ j → A (g i) (g j) - A i j = c i + c j)
    (C : ℝ) (w : ∀ i, row A (g i) + row A i = C) : Preserves A A g g := by
  have u := rowFlip n C w
  have r := addError n a c d
  apply (theorem1 n (Equiv.refl I) a a _ _).mpr
  have v : ∀ i, flat (res A) (both g i) = 1 * flat (res A) i :=
    fun i => (r i.1 i.2).trans (one_mul _).symm
  exact ⟨.inr (.inr ⟨-1,.inr rfl,u,u⟩),.inr (.inr ⟨1,.inl rfl,v,v⟩)⟩

theorem invisible {B : Tab I} (n : 4 ≤ Fintype.card I) (a : Good A) (b : Good B)
    (c : I → ℝ) (d : ∀ i j, i ≠ j → A (g i) (g j) - A i j = c i + c j)
    (C : ℝ) (w : ∀ i, row B i = C) : Preserves A B g (Equiv.refl I) := by
  have u (i) : eff B i = 0 := by
    have z : sz I ≠ 0 := by linarith [size n]
    rw [eff,avg,w,sum_congr (s₁ := univ) rfl (fun j _ => w j),sum_const,card_univ,
      nsmul_eq_mul,← sz_def,mul_div_cancel_left₀ _ z,sub_self,zero_div]
  have r := addError n a c d
  apply (theorem1 n (Equiv.refl I) a b _ _).mpr
  have v : ∀ i, flat (res A) (both g i) = 1 * flat (res A) i :=
    fun i => (r i.1 i.2).trans (one_mul _).symm
  exact ⟨.inr (.inl u),.inr (.inr ⟨1,.inl rfl,v,fun _ => (one_mul _).symm⟩)⟩

def Compensation (A : Tab I) (g : Equiv.Perm I) :=
  Preserves A A g g ∧ ¬Fix A g ∧ ¬Preserves A A g (Equiv.refl I) ∧
    ¬Preserves A A (Equiv.refl I) g

theorem genuine (n : 4 ≤ Fintype.card I) (a : Good A) (na : ¬AddTable A) (ua : Uneven A)
    (bad : ¬ Fix A g) (p : Preserves A A g g) : Compensation A g := by
  refine ⟨p,bad,?_,fun q => bad (separate n (Equiv.refl I) a a na ua
    ((original a a _ _).mp q) (fun _ _ => rfl))⟩
  intro q
  have w := (hold_iff.mp ((original a a _ _).mp q))
  have t : Hold A A (Equiv.refl I) g := by
    apply hold_iff.mpr
    intro r
    rw [flip, flip A A r]
    exact w r.symm
  exact bad (separate n (Equiv.refl I) a a na ua t (fun _ _ => rfl))
end Paired
