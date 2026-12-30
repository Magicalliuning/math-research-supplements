import Transfer

namespace Border
open Shadow Lens Mesh Real
noncomputable section

def residual (F : Form) (H : ℝ) (c u v : P) :=
  Shadow.turn c u v*(F.eval c+F.eval u+F.eval v-3*H)

theorem shift (F : Form) (H : ℝ) (c d u v : P) :
    residual F H d u v = residual F H c u v +
      (Shadow.turn c v d*(F.eval c+F.eval v+F.eval d-3*H) -
       Shadow.turn c u d*(F.eval c+F.eval u+F.eval d-3*H)) := by
  unfold residual Shadow.turn Form.eval
  ring

theorem shiftSum {n : ℕ} {p : ℕ → P} (last : p n=p 0) (F : Form) (H : ℝ) (c d : P) :
    (∑ i ∈ Finset.range n, residual F H d (p i) (p (i+1))) =
      ∑ i ∈ Finset.range n, residual F H c (p i) (p (i+1)) := by
  let g (i : ℕ) := Shadow.turn c (p i) d*(F.eval c+F.eval (p i)+F.eval d-3*H)
  have e (i : ℕ) : residual F H d (p i) (p (i+1)) =
      residual F H c (p i) (p (i+1)) + (g (i+1)-g i) := shift _ _ _ _ _ _
  simp_rw [e,Finset.sum_add_distrib,Finset.sum_range_sub g n]
  simp [g,last]

variable {ι κ : Type} [Fintype κ] [Nonempty κ] {v : ι → V} {r : Rim v κ}
   {c : P} {f : Fan} {t : κ}

/-- A coordinate list of the base triangles from one corner. -/
structure Star (r : Rim v κ) (f : Fan) (t : κ) : Prop where
  tip : ∃ i, v i=f.tip
  size : Fintype.card κ=f.n+2
  first : ∀ i, f.a i=pt r t
  second : ∀ i, f.b i=pt r (r.next^[i.val+1] t)
  third : ∀ i, f.d i=pt r (r.next^[i.val+2] t)

omit [Nonempty κ] in
theorem Star.labels (h : Star r f t) : Labels v f :=
  ⟨h.tip,fun i => ⟨_,(h.first i).symm⟩,fun i => ⟨_,(h.second i).symm⟩,
    fun i => ⟨_,(h.third i).symm⟩⟩

theorem Star.mean (h : Star r f t) (s : Sides r c) (F : Form) :
    F.eval f.base=F.eval s.outline.base := by
  let H := F.eval s.outline.base
  let p (i : ℕ) := pt r (r.next^[i] t)
  have l := s.lap t
  have last : p (Fintype.card κ)=p 0 := by simp [p,l.back]
  have e : (∑ i ∈ Finset.range (Fintype.card κ), residual F H c (p i) (p (i+1)))=0 := by
    have id (i : ℕ) : Shadow.turn c (p i) (p (i+1)) = wt r c (r.next^[i] t) := by
      unfold p;rw [Function.iterate_succ_apply'];rfl
    unfold residual
    simp_rw [id,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    exact sub_eq_zero.mpr ((l.affine s F).trans (mul_comm _ _))
  rw [← shiftSum last F H c (p 0),h.size,Finset.sum_range_succ,
    Finset.sum_range_succ'] at e
  rw [h.size] at last
  have zero : residual F H (p 0) (p 0) (p (0+1)) = 0 := by simp [residual,Shadow.turn]
  have final : residual F H (p 0) (p (f.n+1)) (p (f.n+2)) = 0 := by simp [residual,last,Shadow.turn]
  rw [zero,final,add_zero,add_zero,Finset.sum_range] at e
  have changeSum : (∑ i, f.A i*(f.xyz F.eval i-3*H))=0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i _
    unfold Fan.A Fan.xyz
    rw [h.first,h.second,h.third];rfl
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,affineArea] at changeSum
  apply mul_right_cancel₀ (areas f).ne'
  change F.eval f.base*_ = H*_
  linarith only [changeSum]

theorem Star.same (h : Star r f t) (s : Sides r c) : f.base=s.outline.base := by
  have a : f.base.x=s.outline.base.x := by simpa [Form.eval] using h.mean s ⟨1,0,0⟩
  have b : f.base.y=s.outline.base.y := by simpa [Form.eval] using h.mean s ⟨0,1,0⟩
  exact congrArg₂ P.mk a b

theorem closedBase [Fintype ι] {V : Potentials} (pass : test V = true)
    (h : Star r f t) (inj : Function.Injective (pt r))
    (base : ∀ j, (v (r.i j)).z=0) {adj : ι → ι → Prop}
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j) :
    16 ≤ Fintype.card ι :=
  sixteen pass h.labels inj (h.same _) base proper levels one

end
end Border
