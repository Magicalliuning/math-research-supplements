import R1Swap

/-!
Once the cell distances have been recovered, a single symmetric error table
is left. Two disjoint swaps make its row differences constant off the two
rows, one swap kills these constants, and the value kills the last scalar.
-/

namespace Delacorte

variable {n : ℕ}

def rowSum (a : Cell n) : ℤ := ∑ x, distSq a x

/-- The second difference of three consecutive rows is positive. -/
theorem unequal_rows (hn : 3 ≤ n) : ∃ a b : Cell n, rowSum a ≠ rowSum b := by
  let o : Fin n := ⟨0, by omega⟩
  let i : Fin n := ⟨1, by omega⟩
  let j : Fin n := ⟨2, by omega⟩
  let a : Cell n := (o, o)
  let b : Cell n := (i, o)
  let c : Cell n := (j, o)
  have diff : rowSum a - rowSum b + (rowSum c - rowSum b) = ∑ _ : Cell n, (2 : ℤ) := by
    unfold rowSum
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    simp [distSq, X, Y, a, b, c, o, i, j]
    ring
  have pos : 0 < ∑ _ : Cell n, (2 : ℤ) :=
    Finset.sum_pos (fun _ _ => by decide) ⟨a, Finset.mem_univ _⟩
  by_cases ab : rowSum a = rowSum b
  · exact ⟨c, b, by omega⟩
  · exact ⟨a, b, ab⟩

private theorem arrange_two (a b : Label n) (x y : Cell n) (ab : a ≠ b) (xy : x ≠ y) :
    ∃ p : Layout n, p a = x ∧ p b = y := by
  let e : Label n ≃ Cell n := finProdFinEquiv.symm
  let f : Fin 2 → Cell n := ![e a, e b]
  let t : Fin 2 → Cell n := ![x, y]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have ht : Function.Injective t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair f t hf ht
  exact ⟨e.trans q, hq 0, hq 1⟩

theorem zero_rect (hn : 3 ≤ n) (A : Label n → Label n → ℤ) (ha : Sym A)
    (zero : ∀ p : Layout n, value A distSq p = 0)
    (a b c d : Label n) (ab : a ≠ b) (cd : c ≠ d) (sep : Apart a b c d) :
    rect A a b c d = 0 := by
  let o : Fin n := ⟨0, by omega⟩
  let i : Fin n := ⟨1, by omega⟩
  let x : Cell n := (o, o)
  let y : Cell n := (i, o)
  let z : Cell n := (o, i)
  let w : Cell n := (i, i)
  have xy : x ≠ y := by simp [x, y, o, i]
  have zw : z ≠ w := by simp [z, w, o, i]
  have dis : Apart x y z w := by simp [Apart, x, y, z, w, o, i]
  have nz : rect distSq x y z w ≠ 0 := by
    norm_num [rect, distSq, X, Y, x, y, z, w, o, i]
  let Z : Label n → Label n → ℤ := fun _ _ => 0
  have same (p : Layout n) : value A distSq p = value Z distSq p := by
    rw [zero]
    simp [value, form, Z]
  have e := compare_rect A Z distSq distSq ha (fun _ _ => rfl) dist_symm dist_symm
    same a b c d x y z w ab cd sep xy zw dis
  have ez : rect Z a b c d = 0 := by simp [rect, Z]
  rw [ez, zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_right nz

private theorem swap_row_sum (A : Label n → Label n → ℤ) (ha : Sym A)
    (p : Layout n) (a b : Label n) (ab : a ≠ b) (t : ℤ)
    (ht : ∀ j, a ≠ j → b ≠ j → slope A a b j = t) :
    value A distSq p - value A distSq ((Equiv.swap a b).trans p) =
      t * (2 * (rowSum (p a) - rowSum (p b))) := by
  let s := Equiv.swap a b
  let f (j : Label n) := slope distSq (p a) (p b) (p j)
  have pair : f a + f b = 0 := by
    unfold f slope
    rw [dist_self, dist_self, dist_symm (p b) (p a)]
    ring
  have term (j : Label n) :
      slope A a b j * (f j + f (s j)) = t * (f j + f (s j)) := by
    by_cases aj : a = j
    · subst j
      simp [s, pair]
    by_cases bj : b = j
    · subst j
      simp [s, add_comm (f b) (f a), pair]
    rw [ht j aj bj]
  have sum : (∑ j, f j) = rowSum (p a) - rowSum (p b) := by
    unfold f slope
    rw [Finset.sum_sub_distrib, Equiv.sum_comp p (distSq (p a)), Equiv.sum_comp p (distSq (p b))]
    rfl
  have e := single_swap A distSq ha dist_symm p a b ab
  change value A distSq p - value A distSq (s.trans p) =
    ∑ j, slope A a b j * (f j + f (s j)) at e
  simp only [term] at e
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp s f, sum, ← two_mul] at e
  exact e

theorem zero_slope (hn : 3 ≤ n) (A : Label n → Label n → ℤ) (ha : Sym A)
    (zero : ∀ p : Layout n, value A distSq p = 0)
    (a b c : Label n) (ac : a ≠ c) (bc : b ≠ c) : A a c = A b c := by
  by_cases ab : a = b
  · rw [ab]
  have flat (j : Label n) (aj : a ≠ j) (bj : b ≠ j) : slope A a b j = slope A a b c := by
    by_cases cj : c = j
    · rw [cj]
    have e := zero_rect hn A ha zero a b c j ab cj ⟨ac, aj, bc, bj⟩
    unfold rect at e
    unfold slope
    omega
  obtain ⟨x, y, ne⟩ := unequal_rows hn
  have xy : x ≠ y := fun eq => ne (congrArg rowSum eq)
  obtain ⟨p, pa, pb⟩ := arrange_two a b x y ab xy
  have e := swap_row_sum A ha p a b ab (slope A a b c) flat
  rw [zero, zero, sub_self, pa, pb] at e
  have nz := mul_ne_zero (by decide : (2 : ℤ) ≠ 0) (sub_ne_zero.mpr ne)
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right nz)

private theorem total_ne_zero (hn : 3 ≤ n) : (∑ x : Cell n, rowSum x) ≠ 0 := by
  have nonneg (x : Cell n) (_ : x ∈ Finset.univ) : 0 ≤ rowSum x := by
    apply Finset.sum_nonneg
    intro y _
    unfold distSq
    positivity
  intro hzero
  have van := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp hzero
  obtain ⟨x, y, ne⟩ := unequal_rows hn
  exact ne ((van x (Finset.mem_univ x)).trans (van y (Finset.mem_univ y)).symm)

/-- Only the off-diagonal entries can be identified, since the distance
diagonal vanishes. No assumption on the diagonal of A is made. -/
theorem zero_entries (hn : 3 ≤ n) (A : Label n → Label n → ℤ) (ha : Sym A)
    (zero : ∀ p : Layout n, value A distSq p = 0) (i j : Label n) (ij : i ≠ j) :
    A i j = 0 := by
  have rows := zero_slope hn A ha zero
  have uniform (k l : Label n) (kl : k ≠ l) : A k l = A i j := by
    by_cases kj : k = j
    · subst k
      rw [ha j l]
      exact rows l i j kl.symm ij
    calc
      A k l = A l k := ha k l
      _ = A j k := rows l j k kl.symm (Ne.symm kj)
      _ = A k j := ha j k
      _ = A i j := rows k i j kj ij
  let p : Layout n := finProdFinEquiv.symm
  have term (k l : Label n) : A k l * distSq (p k) (p l) = A i j * distSq (p k) (p l) := by
    by_cases kl : k = l
    · subst l
      simp [dist_self]
    rw [uniform k l kl]
  have sum (k : Label n) : (∑ l, distSq (p k) (p l)) = rowSum (p k) :=
    Equiv.sum_comp p (distSq (p k))
  have e := zero p
  unfold value form at e
  simp only [term, ← Finset.mul_sum, sum] at e
  rw [Equiv.sum_comp p rowSum] at e
  exact (mul_eq_zero.mp e).resolve_right (total_ne_zero hn)

theorem recover_gcd (hn : 3 ≤ n) (g : Equiv.Perm (Label n)) (h : Equiv.Perm (Cell n))
    (hu : Paired g h) (hh : PreservesDistance h) : PreservesGCD g := by
  let A (i j : Label n) := weight (g i) (g j) - weight i j
  have ha : Sym A := by
    intro i j
    unfold A
    rw [weight_symm (g i) (g j), weight_symm i j]
  have zero (p : Layout n) : value A distSq p = 0 := by
    have eqn := (paired_iff_value g h).mp hu p
    unfold value form pull at eqn
    unfold PreservesDistance at hh
    simp only [hh] at eqn
    unfold value form A
    simp only [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr eqn
  intro i j ij
  have eqn : weight (g i) (g j) = weight i j :=
    sub_eq_zero.mp (zero_entries hn A ha zero i j ij)
  unfold weight at eqn
  exact_mod_cast eqn

end Delacorte
