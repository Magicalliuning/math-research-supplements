import Context
import Recover
namespace ForestWords.Four

/-- Strictly positive spanning-tree observation for every graph with
four distinctly labelled terminals. Deleting all optional edges works. -/
lemma topPositive {V : Type} {p : Port → V} (inj : Function.Injective p) (l : List (Edge V)) :
    0 < signature p l 13 := by
  change 0 < (score Eq l ((rep 13).map (send p)) : ℤ)
  induction l with
  | nil =>
    rw [score_nil,force_pull,pullEq p inj,← toEq, ← check_eq]
    decide +kernel
  | cons e l ih =>
    rw [score_cons,Nat.cast_add]
    exact add_pos_of_pos_of_nonneg ih (Int.natCast_nonneg _)

lemma normalSeparates {x y : Vec}
    (h : compact x = compact y) : normal x = normal y ∧ x 13 = y 13 := by
  exact ⟨by rw [normalFacts,normalFacts,h], congrFun h 0⟩

variable {V : Type} {p : Port → V} {l k t : List (Edge V)} {A B : Set V}

theorem context (inj : Function.Injective p)
    (left : ∀ i, p i ∈ A) (right : ∀ i, p i ∈ B)
    (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    (hl : inside A l) (hk : inside A k) (ht : inside B t)
    (hc : compact (signature p l) = compact (signature p k)) :
    defect (signature p (l ++ t)) = defect (signature p (k ++ t)) := by
  let x := signature p l
  let y := signature p k
  have hd : 0 < x 13 := topPositive inj _
  obtain ⟨eq,h⟩ := normalSeparates hc
  have full : shift (x 13) (x 7) (x 9) (signature p (l ++ t)) =
      shift (y 13) (y 7) (y 9) (signature p (k ++ t)) := by
    funext j
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    rw [← shiftThrough inj left right inter hl ht,← shiftThrough inj left right inter hk ht]
    exact congrArg (fun v => pair v (vec p t ((trial j).map (send p)))) eq
  have u := congrArg defect full
  change x 13 = y 13 at h
  rw [shiftDefect,shiftDefect,← h] at u
  exact mul_left_cancel₀ (pow_ne_zero 4 hd.ne') u

theorem contextFromTests (inj : Function.Injective p)
    (left : ∀ i, p i ∈ A) (right : ∀ i, p i ∈ B)
    (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    (hl : inside A l) (hk : inside A k) (ht : inside B t)
    (hc : probes (signature p l) = probes (signature p k)) :
    defect (signature p (l ++ t)) = defect (signature p (k ++ t)) :=
  context inj left right inter hl hk ht (recoverCompact (topPositive inj _) (topPositive inj _) hc)

end ForestWords.Four
