import Outer

noncomputable section
namespace Paired
open Finset
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : Tab I} {B : Tab J} {g : Equiv.Perm I} {h : Equiv.Perm J}

theorem flip (A : Tab I) (B : Tab J) (p : I ≃ J) :
    value A B p = value B A p.symm := by
  unfold value form
  rw [← Equiv.sum_comp p (fun i => ∑ j, B i j * A (p.symm i) (p.symm j))]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp p (fun j => B (p i) j * A (p.symm (p i)) (p.symm j))]
  simp only [Equiv.symm_apply_apply, mul_comm]

theorem piece (A : Tab I) (b : Good B) (p : I ≃ J) :
    value A B p = value (res A) B p + 2 * ∑ i, z A i * row B (p i) := by
  have term (i j : I) : A i j * B (p i) (p j) =
      res A i j * B (p i) (p j) + (z A i * B (p i) (p j) + z A j * B (p j) (p i)) := by
    by_cases e : i = j
    · subst j
      simp [b.diag]
    rw [entry _ e, b.sym (p j) (p i)]
    ring
  have s : (∑ i, ∑ j, z A i * B (p i) (p j)) = ∑ i, z A i * row B (p i) := by
    apply sum_congr rfl
    intro i _
    rw [← mul_sum,Equiv.sum_comp p (B (p i))]
    rfl
  have t : (∑ i, ∑ j, z A j * B (p j) (p i)) = ∑ i, z A i * row B (p i) :=
    sum_comm.trans s
  unfold value form
  rw [sum_congr (s₁ := univ) rfl (fun i _ => sum_congr rfl (fun j _ => term i j))]
  simp only [sum_add_distrib, s,t,two_mul]

def corr (u : I → ℝ) (v : J → ℝ) (p : I ≃ J) := ∑ i, u i * v (p i)
theorem expand (n : 4 ≤ Fintype.card I) (a : Good A) (b : Good B) (p : I ≃ J) :
    value A B p = value (res A) (res B) p +
    2 * (sz J - 2) * corr (eff A) (eff B) p + mu A * ∑ j, row B j := by
  have t (i : I) : z A i * row B (p i) =
      (sz J - 2) * (eff A i * eff B (p i)) + avg B * eff A i + mu A / 2 * row B (p i) := by
    have m : 4 ≤ Fintype.card J := by rw [← Fintype.card_congr p]; exact n
    unfold z
    linear_combination eff A i * row_eff m B (p i)
  rw [piece A b p,flip, piece B a.residual, flip, Equiv.symm_symm]
  simp only [zero_res n a, mul_zero, sum_const_zero, t, sum_add_distrib, ← mul_sum,
    sum_eff n A, Equiv.sum_comp p (row B), corr]
  ring

omit [Fintype J] in
theorem corr_move (u : I → ℝ) (v : J → ℝ) (p : I ≃ J) :
    corr u v ((g.symm.trans p).trans h) = corr (u ∘ g) (v ∘ h) p := by
  unfold corr
  rw [← Equiv.sum_comp g (fun i => u i * v (((g.symm.trans p).trans h) i))]
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply,Function.comp_apply]

theorem after_res (n : 4 ≤ Fintype.card I) (a : Good A) (b : Good B)
    (r : ∀ i j x y, res A (g i) (g j) * res B (h x) (h y) = res A i j * res B x y) :
    Hold A B g h ↔ ∀ p : I ≃ J, corr (eff A ∘ g) (eff B ∘ h) p = corr (eff A) (eff B) p := by
  unfold Hold
  apply forall_congr'
  intro p
  have m : 4 ≤ Fintype.card J := by rw [← Fintype.card_congr p]; exact n
  have v : value (pull (res A) g) (pull (res B) h) p = value (res A) (res B) p := by
    unfold value form pull
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => r _ _ _ _))
  rw [expand n a b,expand n a b p,← move, v, corr_move, add_left_inj, add_right_inj]
  exact mul_right_inj' (show 2 * (sz J - 2) ≠ 0 by linarith [size m])

omit [Fintype J] in
theorem exchange [DecidableEq I] (u : I → ℝ) (v : J → ℝ) (p : I ≃ J) (i j : I) (ne : i ≠ j) :
    corr u v p - corr u v ((Equiv.swap i j).trans p) =
      (u i - u j) * (v (p i) - v (p j)) := by
  have term (k : I) : u k * v (p k) - u k * v (p (Equiv.swap i j k)) =
      (if k = i then u i * (v (p i) - v (p j)) else 0) +
      (if k = j then u j * (v (p j) - v (p i)) else 0) := by
    by_cases ki : k = i
    · subst k; simp [ne, mul_sub]
    by_cases kj : k = j
    · subst k; simp [Ne.symm ne,mul_sub]
    simp [Equiv.swap_apply_def,ki,kj]
  unfold corr
  rw [← sum_sub_distrib]
  simp only [Equiv.trans_apply,term,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  ring

theorem uncenter {u u' : I → ℝ} (n : 4 ≤ Fintype.card I)
    (a : ∑ i, u i = 0) (a' : ∑ i, u' i = 0) {x y : ℝ}
    (p : ∀ i j, (u' i - u' j) * x = (u i - u j) * y) (i : I) :
    u' i * x = u i * y := by
  have h := sum_congr (s₁ := univ) rfl (fun j _ => p i j)
  simp only [← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,a,a',sub_zero,
    ← sz_def, mul_assoc] at h
  exact mul_left_cancel₀ (by linarith [size n] : sz I ≠ 0) h

theorem eff_outer (n : 4 ≤ Fintype.card I) (e : I ≃ J) (a : Good A) (b : Good B)
    (p : Hold A B g h) (i : I) (x : J) : eff A (g i) * eff B (h x) = eff A i * eff B x := by
  classical
  have m : 4 ≤ Fintype.card J := by rw [← Fintype.card_congr e]; exact n
  have t := (after_res n a b (res_outer n e a b p)).mp p
  apply uncenter n (sum_eff n A) ((Equiv.sum_comp g (eff A)).trans (sum_eff n A)) _ i
  intro i j
  rw [mul_comm, mul_comm _ (eff B x)]
  apply uncenter m (sum_eff m B) ((Equiv.sum_comp h (eff B)).trans (sum_eff m B)) _ x
  intro x y
  by_cases ij : i = j
  · subst j; simp
  by_cases xy : x = y
  · subst y; simp
  have f : Function.Injective (![i,j] : Fin 2 → I) := by
    intro k l; fin_cases k <;> fin_cases l <;> simp [ij,Ne.symm ij]
  have f' : Function.Injective (![x,y] : Fin 2 → J) := by
    intro k l; fin_cases k <;> fin_cases l <;> simp [xy,Ne.symm xy]
  obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair (e ∘ ![i,j]) ![x,y] (e.injective.comp f) f'
  let w := e.trans q
  have wx : w i = x := hq 0
  have wy : w j = y := hq 1
  have d := exchange (eff A ∘ g) (eff B ∘ h) w i j ij
  rw [t,t,exchange _ _ w i j ij,wx,wy] at d
  rw [mul_comm, mul_comm _ (eff A i - eff A j)]
  exact d.symm

/-- Theorem 1. The two signs are chosen independently. -/
theorem criterion (n : 4 ≤ Fintype.card I) (e : I ≃ J) (a : Good A) (b : Good B)
    (g : Equiv.Perm I) (h : Equiv.Perm J) :
    Hold A B g h ↔ Signs (eff A) (eff B) g h ∧
      Signs (flat (res A)) (flat (res B)) (both g) (both h) := by
  rw [← outer_iff, ← outer_iff]
  constructor
  · intro p
    exact ⟨eff_outer n e a b p,fun i j => res_outer n e a b p i.1 i.2 j.1 j.2⟩
  · rintro ⟨u,v⟩
    apply (after_res n a b (g := g) (h := h) (fun i j x y => v (i,j) (x,y))).mpr
    intro p
    exact sum_congr rfl (fun i _ => u i (p i))
end Paired
