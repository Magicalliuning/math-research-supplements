import Unlabelled
open Set V13.Orbit
noncomputable section
namespace V13.Tube
variable {ι : Type} [Fintype ι] {v : ι → E} {X : Fin 3 → E}

omit [Fintype ι] in
theorem coveredReflect (c : covered v X) : covered v (reflect X) := by
  constructor
  · intro j
    obtain ⟨i,a⟩ := c.1 j
    refine ⟨mirror i,?_⟩
    rw [nearPoint,mirrorLin,inv,unchanged]
    exact a
  intro i
  obtain ⟨x,hx,q⟩ := c.2 (mirror i)
  exact ⟨x,hx,by rw [nearPoint,mirrorLin,unchanged];exact q⟩

theorem rootLocated (h : Shape v) {r : ι} (m : monoAt (hull v) (v r))
    (c : covered v X) (nz : ∃ i, X i ≠ 0) : False := by
  obtain ⟨a,p,tree,comp,steps⟩ := originTests h m c
  have smallAll : ∀ i, short (sample i) 100000 := by decide +kernel
  rcases coverRoots a with ⟨T,t⟩|⟨T,t⟩
  · exact freeBranch smallAll nz comp T [] t p tree steps (by simp)
  have non : ∃ i, reflect X i ≠ 0 := by
    obtain ⟨i,e⟩ := nz
    exact ⟨i,by fin_cases i <;> simpa [reflect] using e⟩
  have move (i x) (q : nearPoint sample X i x) :
      nearPoint sample (reflect X) (mirror i) x := by
    rw [nearPoint,mirrorLin,inv,unchanged];exact q
  have pass (i j) (test : possible sample X a i j) :
      possible sample (reflect X) (mirror a) (mirror i) (mirror j) := by
    simp only [possible,(Function.Involutive.injective inv).eq_iff]
    unfold possible at test
    split at test <;> rename_i e
    · rw [if_pos e];obtain ⟨x,y,b,d,w⟩ := test
      exact ⟨x,y,move _ _ b,move _ _ d,w⟩
    rw [if_neg e];obtain ⟨x,y,b,d,w⟩ := test
    exact ⟨x,y,move _ _ b,move _ _ d,w⟩
  let q (i) := mirror (p (mirror i))
  have diff (i) (n : i ≠ mirror a) : mirror i ≠ a :=
    fun e => n (by rw [← e,inv])
  have rooted' : rooted (mirror a) q := by
    obtain ⟨d,u⟩ := tree
    refine ⟨d ∘ mirror,fun i n => ?_⟩
    simp only [Function.comp_apply,q,inv]; exact u _ (diff _ n)
  have comp' (i) : possible sample (reflect X) (mirror a) i i := by
    simpa only [inv] using pass _ _ (comp (mirror i))
  have steps' (i) (n : i ≠ mirror a) : possible sample (reflect X) (mirror a) i (q i) := by
    simpa only [inv,q] using pass _ _ (steps _ (diff _ n))
  exact freeBranch smallAll non comp' T [] t q rooted' steps' (by simp)

theorem unlabelled (h : Shape v) (nz : ∃ i, X i ≠ 0) (c : covered v X) :
    ¬∃! x, unstable (hull v) (centroid (hull v)) x := by
  rintro ⟨x,hx,uniq⟩
  obtain ⟨r,rfl⟩ := ((boundaryIff (finite_range v) h.body.inside).mp hx).1
  exact rootLocated h (r:=r) (fun y => ⟨uniq y,by rintro rfl;exact hx⟩) c nz

end V13.Tube
#check V13.Tube.unlabelled
#print V13.Tube.covered
#print V13.Tube.nearPoint
#print axioms V13.Tube.blocker
#print axioms V13.Tube.originTests
#print axioms V13.Tube.unlabelled
