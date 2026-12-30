import MaxTriple
open Set
noncomputable section
namespace V13.Orbit

variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

def box (v : ι → E) (r : ι) :=
  v r = 0 ∧ (∀ j, axis j ∈ range v) ∧ ∀ i k, |v i k| ≤ 1

theorem transport (h : Shape v) (w : works v r p) :
    ∃ u : ι → E, Shape u ∧ box u r ∧ ¬excludes u r p := by
  obtain ⟨y,hy,root,eq,diff⟩ := zeroAnchor h r
  obtain ⟨L,axes,bound⟩ := fit hy
  have wy : works y r p := by
    intro i n
    refine ⟨(w i n).1,(arrow_iff hy _ _).mpr ?_⟩
    change 0 ≤ inner ℝ (spoke y i) (y (p i)-y i)
    rw [eq,diff]
    exact (arrow_iff h _ _).mp (w i n).2
  refine ⟨_,linearShape hy L,⟨by rw [Function.comp_apply,root,map_zero],axes,bound⟩,?_⟩
  intro bad
  have e : L.symm ∘ (L ∘ y) = y := by funext i;simp
  have no := rejectImage (linearShape hy L) bad L.symm
  rw [e] at no
  exact no wy

theorem boxed (r : ι) (p : ι → ι) (diff : ∀ i, i ≠ r → p i ≠ i) :
    (∃ v : ι → E, Shape v ∧ works v r p) ↔
    ∃ v : ι → E, Shape v ∧ box v r ∧ ¬excludes v r p := by
  constructor
  · exact fun ⟨_,h,w⟩ => transport h w
  rintro ⟨v,h,_,feasible⟩
  rw [← six_iff h diff] at feasible
  push Not at feasible
  obtain ⟨L,good⟩ := feasible
  exact ⟨_,linearShape h L,good⟩

theorem boxedCount (n : ℕ) :
    ¬attainable n ↔ ∀ (r : Fin n) (p : Fin n → Fin n), (∀ i, i ≠ r → p i ≠ i) →
      ∀ v : Fin n → E, Shape v → box v r → excludes v r p := by
  constructor
  · intro no r p diff v h _
    exact (sixCount _).mp no v h r p diff
  intro all a
  obtain ⟨v,r,p,h⟩ := (countFive _).mp a
  have w := useWeighted h
  obtain ⟨u,s,b,f⟩ := transport h.1 w
  exact f (all r p (fun i n => (w i n).1) u s b)

theorem boxedPaths (k : Fin 7) :
    (¬∃ v : Fin 13 → E, Shape v ∧ works v (pathRoot k) (toward k)) ↔
    ∀ v : Fin 13 → E, Shape v → box v (pathRoot k) → excludes v (pathRoot k) (toward k) := by
  have diff (i) (n : i ≠ pathRoot k) : toward k i ≠ i := by
    intro eq;have d := closer k i n;rw [eq] at d;omega
  rw [boxed _ _ diff]
  push Not
  simp

end V13.Orbit
