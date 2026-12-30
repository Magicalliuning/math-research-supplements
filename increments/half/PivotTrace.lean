import PairForms

/-! Two simultaneous interlace recurrences. The first integer follows
the two-variable recurrence at (3,-3). The second follows the recurrence
for the linear coefficient of the vertex-nullity polynomial. No choice
of pivot is privileged. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

inductive Evaluation : {m : ℕ} → SimpleGraph (Fin m) → ℤ → ℤ → Prop
| empty (m : ℕ) : Evaluation (⊥ : SimpleGraph (Fin m)) ((-3:ℤ)^m) (if m=1 then 1 else 0)
| rename {m : ℕ} (G : SimpleGraph (Fin m)) (e : Equiv.Perm (Fin m)) {u v : ℤ}
    (h : Evaluation (G.comap e) u v) : Evaluation G u v
| branch {m : ℕ} (H : SimpleGraph (Fin m)) (A B : Finset (Fin m))
    {x y u v t w : ℤ} (first : Evaluation (spoke H B) x y)
    (second : Evaluation (spoke (pivotBase H A B) A) u v)
    (third : Evaluation (pivotBase H A B) t w) :
    Evaluation (pair H A B) (x+u+3*t) (y+v)

theorem exists_evaluation (G : SimpleGraph (Fin n)) : ∃ u v, Evaluation G u v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : G=⊥
    · subst G; exact ⟨_,_,.empty _⟩
    have hn : 2≤n := by
      by_contra! hs
      apply he;ext i j
      exact iff_of_false (fun h => h.ne (Fin.ext (by omega))) (fun e => e.elim)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨e,H,A,B,hp⟩ := presentation G he
    obtain ⟨x,y,h1⟩ := ih (m+1) (by omega) (spoke H B)
    obtain ⟨u,v,h2⟩ := ih (m+1) (by omega) (spoke (pivotBase H A B) A)
    obtain ⟨t,w,h3⟩ := ih m (by omega) (pivotBase H A B)
    exact ⟨_,_,.rename G e (by rw [hp];exact .branch H A B h1 h2 h3)⟩

lemma empty_value (n : ℕ) : total (⊥ : SimpleGraph (Fin n))=3^n := by
  simp [total,weight]

lemma sign_sq (n : ℕ) : (-1:ℤ)^n * (-1:ℤ)^n=1 := by
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem Evaluation.exact_sum {G : SimpleGraph (Fin n)} {x y : ℤ} (h : Evaluation G x y) :
    x = (-1:ℤ)^n * total G := by
  induction h with
  | empty n =>
    rw [empty_value,← mul_pow]
    norm_num
  | rename G e _ ih => rwa [← total_perm G e]
  | @branch m H A B x y u v t w h1 h2 h3 i1 i2 i3 =>
    rw [i1,i2,i3,pow_succ (-1:ℤ) (m+1),pow_succ (-1:ℤ) m]
    linarith only [congrArg (fun z : ℤ => (-1:ℤ)^m*z) (delete_exact H A B)]

def adjust (n : ℕ) : ℤ := if n=0 then 1 else if n=1 then 3 else 0

lemma correction_step (m : ℕ) :
    adjust (m+1)+adjust (m+1)+3*adjust m ≡ adjust (m+2) [ZMOD 9] := by
  cases m with
  | zero => decide
  | succ m =>
    cases m with
    | zero => decide
    | succ m => simp [adjust]

lemma correction_start (m : ℕ) :
    (-3:ℤ)^m ≡ 3*(if m=1 then 1 else 0)+adjust m [ZMOD 9] := by
  cases m with
  | zero => decide
  | succ m =>
    cases m with
    | zero => decide
    | succ m =>
      have he : 3*(if m+2=1 then (1:ℤ) else 0)+adjust (m+2)=0 := by simp [adjust]
      rw [he,Int.modEq_zero_iff_dvd,pow_add]
      exact ⟨(-3)^m,by ring⟩

theorem Evaluation.congruence {G : SimpleGraph (Fin n)} {x y : ℤ}
    (h : Evaluation G x y) : x ≡ 3*y+adjust n [ZMOD 9] := by
  induction h with
  | empty n => exact correction_start n
  | rename _ _ _ ih => exact ih
  | @branch m H A B x y u v t w h1 h2 h3 i1 i2 i3 =>
    have hh := correction_step m
    refine ((i1.add i2).add (i3.mul_left 3)).trans ?_
    have hk := hh.add_left (3*(y+v))
    have hw : 9*w ≡ 0 [ZMOD 9] := Int.modEq_zero_iff_dvd.mpr ⟨w,rfl⟩
    have hp := hk.add hw
    rw [add_zero] at hp
    refine Int.ModEq.trans ?_ hp
    rw [Int.ModEq]
    congr 1
    ring

theorem Evaluation.normalized {G : SimpleGraph (Fin n)} {x y : ℤ}
    (h : Evaluation G x y) (hn : 2≤n) :
    (-1:ℤ)^n * normCount G ≡ y [ZMOD 3] := by
  let a : Fin n := ⟨0,by omega⟩
  have he := h.congruence
  rw [h.exact_sum,three_score a,mul_left_comm,show adjust n =0 by
    unfold adjust;split_ifs <;> omega,add_zero] at he
  refine ((score_mod a G).symm.mul_left _).trans ?_
  exact Int.ModEq.mul_left_cancel' (by decide : (3:ℤ)≠0) he

theorem Evaluation.necessary {G : SimpleGraph (Fin n)} {x y : ℤ}
    (h : Evaluation G x y) (hn : 2≤n) (hg : IsHalfConnected G) :
    y ≡ (-1:ℤ)^(n+1) [ZMOD 3] := by
  rw [pow_succ]
  exact (h.normalized hn).symm.trans ((half_mod G hg).mul_left _)

theorem Evaluation.unique_mod {G : SimpleGraph (Fin n)} {x y u v : ℤ}
    (h : Evaluation G x y) (h' : Evaluation G u v) : x=u ∧ y ≡ v [ZMOD 3] := by
  have he := h.exact_sum.trans h'.exact_sum.symm
  have hh := h.congruence
  have hk := h'.congruence
  rw [Int.ModEq] at hh hk
  exact ⟨he,by rw [Int.ModEq];omega⟩

#print axioms exists_evaluation
#print axioms Evaluation.exact_sum
#print axioms Evaluation.congruence
#print axioms Evaluation.normalized
#print axioms Evaluation.necessary
#print axioms Evaluation.unique_mod
end OMA.S_half_connected_spanning_subgraphs.Phase
