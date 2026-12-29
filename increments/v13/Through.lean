import Arbitrary
open Set
noncomputable section
namespace V13.Orbit

variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

theorem rankSteps (h : Shape v) (w : works v r p) : rooted r p := by
  classical
  let D (j : ι) := Finset.univ.filter (fun l => ‖spoke v l‖^2 > ‖spoke v j‖^2)
  refine ⟨fun i => (D i).card,fun j ne => ?_⟩
  have lt : ‖spoke v j‖^2 < ‖spoke v (p j)‖^2 :=
    rise (h.inj.ne (w j ne).1) ((arrow_iff h _ _).mp (w j ne).2)
  apply Finset.card_lt_card
  constructor
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt.trans (Finset.mem_filter.mp hl).2⟩
  intro rev
  have e := rev (show p j ∈ D j from Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)
  exact (lt_irrefl _ (Finset.mem_filter.mp e).2)

theorem padLabels {m n : ℕ} (le : m ≤ n) {v : Fin m → E} {r : Fin m} {p : Fin m → Fin m}
    (b : box v r) (tree : rooted r p) (none : ¬excludes v r p) :
    ∃ (w : Fin n → E) (a : Fin n) (P : Fin n → Fin n), box w a ∧ rooted a P ∧
      ¬excludes w a P := by
  classical
  let _ : Nonempty (Fin m) := ⟨r⟩
  let e := Fin.castLE le
  let f := Function.invFun e
  have inv (i) : f (e i) = i := Function.leftInverse_invFun (Fin.castLE_injective le) i
  let w := v ∘ f
  let a := e r
  let P (i) := if f i = r then a else e (p (f i))
  have rangeEq : range w = range v := by
    rw [show range w = _ from range_comp v f,
      (Function.invFun_surjective (Fin.castLE_injective le)).range_eq,image_univ]
  have eq : hull w = hull v := congrArg (convexHull ℝ) rangeEq
  refine ⟨w,a,P,⟨?_,?_,fun i k => b.2.2 _ k⟩,?_,?_⟩
  · change v (f (e r)) = _
    rw [inv,b.1]
  · rw [rangeEq];exact b.2.1
  · obtain ⟨rank,d⟩ := tree
    refine ⟨fun i => if i=a then 0 else rank (f i) + 1,fun i ne => ?_⟩
    simp only [if_neg ne]
    by_cases hit : f i = r
    · simp [P,hit]
    unfold P;rw [if_neg hit]
    split
    · omega
    · rw [inv];exact Nat.succ_lt_succ (d _ hit)
  obtain ⟨z,hz,ok⟩ := failMetric none
  rintro ⟨s,q,_,nn,tr,ray⟩
  apply (rayToTest tr ray z hz).not_ge
  apply Finset.sum_nonpos
  intro i hi
  apply mul_nonpos_of_nonneg_of_nonpos (nn i hi).2
  unfold testRow spoke
  rw [eq]
  change evaluate (v (f i)-centroid (hull v)) (v (f i)-v (f (P i))) z ≤ 0
  by_cases hit : f i = r
  · unfold P;rw [if_pos hit,show f a = r from inv r,hit,sub_self]
    change pair _ _ 0 ≤ 0
    simp [pair]
  unfold P;rw [if_neg hit,inv]
  exact ok (f i) hit

def cleared (n : ℕ) :=
  ∀ (r : Fin n) (p : Fin n → Fin n), rooted r p →
    ∀ v : Fin n → E, box v r → excludes v r p

theorem through (n : ℕ) : n < minimum ↔ cleared n := by
  constructor
  · intro gt r p tree v b
    by_contra fail
    obtain ⟨m,le,a⟩ := recover b tree fail
    rw [Fintype.card_fin] at le
    exact gt.not_ge ((least.2 a).trans le)
  intro all
  by_contra! le
  obtain ⟨v,r,p,h⟩ := (countFive minimum).mp least.1
  have w := useWeighted h
  obtain ⟨v',_,b,no⟩ := transport h.1 w
  obtain ⟨u,a,P,c,t,f⟩ := padLabels le b (rankSteps h.1 w) no
  exact f (all a P t u c)

theorem fourteen : minimum = 14 ↔ cleared 13 := by
  rw [← through];have := interval.2;omega

theorem thirteen : minimum = 13 ↔ cleared 12 ∧ ¬cleared 13 := by
  rw [← through,← through];omega

theorem fromPathFailure (k : Fin 7) {v : Fin 13 → E} (b : box v (pathRoot k))
    (no : ¬excludes v (pathRoot k) (toward k)) : minimum ≤ 13 := by
  have tree : rooted (pathRoot k) (toward k) :=
    ⟨depth k,fun i n => by rw [closer k i n];omega⟩
  exact le_of_not_gt fun gt => no ((through _).mp gt _ _ tree _ b)

end V13.Orbit
