import Swap

noncomputable section
namespace Paired
open Finset
variable {I J : Type}
abbrev Tab (I : Type) := I → I → ℝ

structure Good (A : Tab I) : Prop where
  sym : Sym A
  diag : ∀ i, A i i = 0

def AddTable (A : Tab I) : Prop := ∃ z : I → ℝ, ∀ i j, i ≠ j → A i j = z i + z j
def Fix (A : Tab I) (g : Equiv.Perm I) : Prop := ∀ i j, A (g i) (g j) = A i j
def Vanish (A : Tab I) : Prop := ∀ i j k l, i ≠ j → k ≠ l → Apart i j k l → rect A i j k l = 0

variable [Fintype I] [Fintype J]
def row (A : Tab I) (i : I) := ∑ j, A i j
theorem row_def (A : Tab I) (i : I) : row A i = ∑ j, A i j := rfl
def sz (I : Type) [Fintype I] := (Fintype.card I : ℝ)
theorem sz_def (I : Type) [Fintype I] : sz I = (Fintype.card I : ℝ) := rfl
def avg (A : Tab I) := (∑ i, row A i) / sz I
def mu (A : Tab I) := avg A / (sz I - 1)
def eff (A : Tab I) (i : I) := (row A i - avg A) / (sz I - 2)
def z (A : Tab I) (i : I) := eff A i + mu A / 2
def res (A : Tab I) : Tab I := by
  classical
  exact fun i j => if i = j then 0 else A i j - (z A i + z A j)

def Hold (A : Tab I) (B : Tab J) (g : Equiv.Perm I) (h : Equiv.Perm J) : Prop :=
  ∀ p : I ≃ J, value A B ((g.symm.trans p).trans h) = value A B p

omit [Fintype J] in
theorem move (A : Tab I) (B : Tab J) (g : Equiv.Perm I) (h : Equiv.Perm J) (p : I ≃ J) :
    value (pull A g) (pull B h) p = value A B ((g.symm.trans p).trans h) := by
  unfold value form pull
  simp only [Equiv.trans_apply]
  rw [← Equiv.sum_comp g (fun i => ∑ j, A i j * B (h (p (g.symm i))) (h (p (g.symm j))))]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp g (fun j => A (g i) j * B (h (p (g.symm (g i)))) (h (p (g.symm j))))]
  simp only [Equiv.symm_apply_apply]

omit [Fintype J] in
theorem hold_iff {A : Tab I} {B : Tab J} {g : Equiv.Perm I} {h : Equiv.Perm J} :
    Hold A B g h ↔ ∀ p : I ≃ J, value (pull A g) (pull B h) p = value A B p := by
  simp only [Hold, move]

omit [Fintype J] in
theorem fixed {A : Tab I} {B : Tab J} {g : Equiv.Perm I} {h : Equiv.Perm J}
    (a : Fix A g) (b : Fix B h) : Hold A B g h := by
  apply hold_iff.mpr
  intro p
  simp only [value, form, pull, a _ _, b _ _]

variable {A : Tab I} {B : Tab J}
theorem size (n : 4 ≤ Fintype.card I) : 4 ≤ sz I := by
  unfold sz
  exact_mod_cast n

theorem sum_eff (n : 4 ≤ Fintype.card I) (A : Tab I) : ∑ i, eff A i = 0 := by
  have h : sz I ≠ 0 := by linarith [size n]
  simp only [eff, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sz_def]
  unfold avg
  rw [mul_div_cancel₀ _ h, sub_self, zero_div]

theorem row_eff (n : 4 ≤ Fintype.card I) (A : Tab I) (i : I) :
    row A i = (sz I - 2) * eff A i + avg A := by
  unfold eff
  rw [mul_div_cancel₀ _ (show sz I - 2 ≠ 0 by linarith [size n])]
  ring

theorem Good.residual (a : Good A) : Good (res A) := by
  classical
  constructor
  · intro i j
    simp only [res, eq_comm (a := j) (b := i), a.sym j i, add_comm (z A j) (z A i)]
  · simp [res]

theorem entry (A : Tab I) {i j : I} (ne : i ≠ j) :
    res A i j = A i j - (z A i + z A j) := by simp [res,ne]

theorem zero_res (n : 4 ≤ Fintype.card I) (a : Good A) (i : I) : row (res A) i = 0 := by
  classical
  have t (j : I) : res A i j = A i j - (z A i + z A j) + (if j = i then 2*z A i else 0) := by
    by_cases e : j = i
    · subst j
      rw [a.residual.diag, a.diag, if_pos rfl]
      ring
    · rw [entry _ (Ne.symm e), if_neg e, add_zero]
  have u : ∑ j, z A j = sz I * (mu A / 2) := by
    simp [z, sum_add_distrib, sum_eff n A, sz]
  unfold row
  simp only [t, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← sz_def, u, sum_ite_eq', mem_univ, if_true, ← row_def]
  have m : (sz I - 1) * mu A = avg A :=
    mul_div_cancel₀ _ (by linarith [size n])
  unfold z
  linear_combination row_eff n A i - m

theorem res_rect (A : Tab I) {i j k l : I} (s : Apart i j k l) :
    rect (res A) i j k l = rect A i j k l := by
  obtain ⟨a,b,c,d⟩ := s
  rw [rect, entry _ a, entry _ b, entry _ c, entry _ d, rect]
  ring

theorem row_gap (a : Good A) {i j : I} (ij : i ≠ j) {t : ℝ}
    (h : ∀ k, i ≠ k → j ≠ k → A i k - A j k = t) :
    row A i - row A j = (sz I - 2) * t := by
  classical
  have point (k : I) : A i k - A j k =
      t + (if k = i then -A i j - t else 0) + (if k = j then A i j - t else 0) := by
    by_cases u : k = i
    · subst k
      rw [a.diag,a.sym j i, if_pos rfl, if_neg ij]
      ring
    by_cases v : k = j
    · subst k
      rw [a.diag,if_neg u,if_pos rfl]
      ring
    simp [u,v,h k (Ne.symm u) (Ne.symm v)]
  unfold row
  rw [← sum_sub_distrib]
  simp only [point, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sz_def,
    sum_ite_eq', mem_univ, if_true]
  ring

theorem kernel_zero (n : 4 ≤ Fintype.card I) (a : Good A) (r : ∀ i, row A i = 0)
    (v : Vanish A) : ∀ i j, A i j = 0 := by
  classical
  have same (i j k : I) (ik : i ≠ k) (jk : j ≠ k) : A i k = A j k := by
    by_cases ij : i = j
    · rw [ij]
    have h := row_gap a ij (t := A i k - A j k) (by
      intro l il jl
      by_cases kl : k = l
      · rw [kl]
      have p := v i j k l ij kl ⟨ik,il,jk,jl⟩
      unfold rect at p
      linarith)
    rw [r,r,sub_self,eq_comm,mul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_left (by linarith [size n]))
  intro i j
  by_cases ij : i = j
  · subst j
    exact a.diag i
  have p (k : I) : A i k = A i j - (if k = i then A i j else 0) := by
    by_cases e : k = i
    · subst k
      simp [a.diag]
    rw [if_neg e, sub_zero, a.sym i k, a.sym i j, same k j i e (Ne.symm ij)]
  have u := r i
  unfold row at u
  rw [sum_congr (s₁ := univ) rfl (fun k _ => p k)] at u
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sz_def,
    sum_ite_eq', mem_univ, if_true] at u
  apply (mul_eq_zero.mp (show (sz I - 1) * A i j = 0 by linarith)).resolve_left
  linarith [size n]

theorem additive_iff (n : 4 ≤ Fintype.card I) (a : Good A) :
    AddTable A ↔ ∀ i j, res A i j = 0 := by
  constructor
  · rintro ⟨w,hw⟩
    apply kernel_zero n a.residual (zero_res n a)
    intro i j k l _ _ s
    rw [res_rect _ s, rect, hw _ _ s.1, hw _ _ s.2.1, hw _ _ s.2.2.1, hw _ _ s.2.2.2]
    ring
  · exact fun h => ⟨z A,fun i j ij => sub_eq_zero.mp ((entry _ ij).symm.trans (h i j))⟩

theorem has_rect (n : 4 ≤ Fintype.card I) (a : Good A) (na : ¬AddTable A) :
    ∃ i j k l, i ≠ j ∧ k ≠ l ∧ Apart i j k l ∧ rect A i j k l ≠ 0 := by
  by_contra! hn
  apply na
  apply (additive_iff n a).mpr
  apply kernel_zero n a.residual (zero_res n a)
  intro i j k l ij kl s
  rw [res_rect _ s]
  exact hn i j k l ij kl s
end Paired
