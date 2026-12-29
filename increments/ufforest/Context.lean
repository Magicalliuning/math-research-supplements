import DetectDefs
namespace ForestWords.Four

lemma shiftDefect (x : Vec) (d p q : ℤ) :
    defect (shift d p q x) = d^4 * defect x := by
  change (d^2 * x 1 - d*q*0 - d*p*x 11 + p*q*0) *
      (d^2*x 6 - d*q*x 11 - d*p*0 + p*q*0) -
    (d^2*x 0 - d*q*x 1 - d*p*x 6 + p*q*x 11) *
      (d^2*x 11 - d*q*0 - d*p*0 + p*q*0) = d^4 * (x 1*x 6-x 0*x 11)
  ring

lemma expandShift (x : Vec) (d p q : ℤ) (j : Idx) :
    shift d p q x j = (d+p)*(d+q)*x j - q*(d+p)*add 0 x j -
      p*(d+q)*add 5 x j + p*q*add 0 (add 5 x) j := by
  have act : push 0 (add 5 x) j = push 0 x j + push 0 (push 5 x) j := by
    fin_cases j <;> rfl
  unfold shift
  rw [show add 0 (add 5 x) j = add 5 x j + push 0 (add 5 x) j from rfl,act]
  simp only [add]
  ring

lemma pairShift (z x : Vec) (d p q : ℤ) : pair (shift d p q x) z =
    (d+p)*(d+q)*pair x z - q*(d+p)*pair (add 0 x) z - p*(d+q)*pair (add 5 x) z +
      p*q*pair (add 0 (add 5 x)) z := by
  simp only [pair,decode,expandShift,add_mul,sub_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp only [mul_assoc,← Finset.mul_sum]

variable {V : Type} {p : Port → V} {l k t : List (Edge V)} {A B : Set V}

theorem shiftThrough (inj : Function.Injective p) (left : ∀ i, p i ∈ A)
    (right : ∀ i, p i ∈ B) (inter : ∀ x ∈ A, x ∈ B → ∃ i, p i = x)
    (hl : inside A l) (ht : inside B t) (d r s : ℤ) (j : Idx) :
    pair (shift d r s (signature p l)) (vec p t ((trial j).map (send p))) =
      2 * shift d r s (signature p (l ++ t)) j := by
  have swap (x y : Vec) : pair x y = pair y x := by
    have invsym : ∀ i j : Idx, inv i j = inv j i := by decide +kernel
    unfold pair decode
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [invsym i k]
    ring
  have formula (a : List (Edge V)) (ha : inside A a) :
      pair (signature p a) (vec p t ((trial j).map (send p))) =
        2 * signature p (a ++ t) j := by
    rw [swap]
    rw [countGlue inj right inter ha ht (sendInside right _),
      perm_optional eqEquiv _ (show (t ++ a).Perm (a ++ t) from List.perm_append_comm)]
    rfl
  have pre (i : Contact) {a : List (Edge V)} (ha : inside A a) :
      inside A (send p (point i)::a) := by
    intro e h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨left _,left _⟩
    exact ha _ h
  rw [pairShift,expandShift]
  simp only [← addSignature]
  rw [formula _ hl,formula _ (pre 0 hl),formula _ (pre 5 hl),formula _ (pre 0 (pre 5 hl))]
  simp only [List.cons_append]
  ring

end ForestWords.Four
