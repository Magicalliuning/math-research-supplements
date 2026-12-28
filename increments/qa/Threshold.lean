import GcdCore

noncomputable section
namespace Paired
open Finset
variable {I J : Type} [Fintype I] [Fintype J] {A C : Tab I} {B : Tab J}
    {g : Equiv.Perm I} {h : Equiv.Perm J}

theorem affine (b : Good B) {r t : ℝ} (c : ∀ i j, i ≠ j → C i j = r * (A i j - t))
    (p : Hold A B g h) : Hold C B g h := by
  have v (q : I ≃ J) : value C B q = r * (value A B q - t * (∑ i, row B i)) := by
    have e : (∑ i, row B i) = ∑ i, ∑ j, B (q i) (q j) := by
      rw [← Equiv.sum_comp q (row B)]
      exact sum_congr rfl (fun i _ => (Equiv.sum_comp q (B (q i))).symm)
    rw [e]
    unfold value form
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    by_cases ij : i = j
    · subst j; simp [b.diag]
    rw [c _ _ ij]; ring
  intro q
  rw [v,v,p q]

variable {N : ℕ} {f : ℕ → ℝ}
theorem normalize (d : Distinct N f) (ex : Extreme N f) :
    ∃ r : ℝ, Distinct N (fun k => r * (f k - f 1)) ∧
      ∀ k, 2 ≤ k → k ≤ N/2 → 0 < r * (f k - f 1) := by
  have u (r : ℝ) (hr : r ≠ 0) : Distinct N (fun k => r * (f k - f 1)) := by
    intro i hi j hj eq
    exact d hi hj (sub_left_inj.mp (mul_left_cancel₀ hr eq))
  rcases ex with m|m
  · exact ⟨1,u 1 one_ne_zero,fun k hk le => by linarith [m k hk le]⟩
  · exact ⟨-1,u (-1) (by norm_num),fun k hk le => by linarith [m k hk le]⟩

theorem keepTable {g : Equiv.Perm (Fin N)} (f : ℕ → ℝ) (w : FixGcd g) :
    Fix (gcdTable N f) g := by
  intro i j
  by_cases ij : i = j
  · subst j; simp [gcdTable]
  rw [gcdTable,gcdTable,if_neg (g.injective.ne ij),if_neg ij,w _ _ ij]

/-- Theorem 3. The one-prime proof includes N = 10. -/
theorem threshold (n : N = 5 ∨ 7 ≤ N) (e : Fin N ≃ J) (d : Distinct N f) (ex : Extreme N f)
    (b : Good B) (nb : ¬AddTable B) (g : Equiv.Perm (Fin N)) (h : Equiv.Perm J) :
    Hold (gcdTable N f) B g h ↔ FixGcd g ∧ Fix B h := by
  refine ⟨fun p => ?_,fun w => fixed (keepTable _ w.1) w.2⟩
  obtain ⟨r,dr,pos⟩ := normalize d ex
  let w := fun k => r * (f k - f 1)
  have z : w 1 = 0 := by simp [w]
  have q := shape (by omega : 5 ≤ N) dr z
  obtain ⟨u,v,a⟩ := gcdAnchors (by omega : 5 ≤ N) z pos
  have c : Hold (gcdTable N w) B g h := by
    refine affine b (r := r) (t := f 1) ?_ p
    intro i j ij; simp [gcdTable,ij,w]
  have m : 4 ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin]; omega
  obtain ⟨u',v'⟩ := (byAnchors m e a b nb (fun _ => keep_gcd n a q)).mp c
  exact ⟨fun i j ij => q.inj _ _ _ _ (g.injective.ne ij) ij (u' i j),v'⟩

theorem ordinary (n : N = 5 ∨ 7 ≤ N) (e : Fin N ≃ J) (b : Good B) (nb : ¬AddTable B)
    (g : Equiv.Perm (Fin N)) (h : Equiv.Perm J) :
    Hold (gcdTable N (fun k => k)) B g h ↔ FixGcd g ∧ Fix B h :=
  threshold n e (fun _ _ _ _ eq => Nat.cast_injective eq)
    (Or.inl (fun k hk _ => by simpa using (Nat.cast_lt (α := ℝ)).mpr (show 1 < k from hk))) b nb g h
end Paired
