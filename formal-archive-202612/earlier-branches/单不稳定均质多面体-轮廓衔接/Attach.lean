import OutlineFan

namespace Border
open Shadow Lens Mesh Real
noncomputable section

variable {ι κ : Type} [Fintype κ] [Nonempty κ] {v : ι → V} {r : Rim v κ}
  {f : Fan} {t : κ} {n : ℕ}

theorem finiteMoment (d x y : Fin n → ℝ) (H : ℝ) :
    (∑ i, d i*(H+(H-x i)+(H-y i))) = 3*(∑ i, d i)*H-∑ i, d i*(x i+y i) := by
  rw [mul_assoc,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The old geometric interface, now obtained from local support
tests and the physical quadratures. The form is chosen after the cut. -/
theorem link (s : Sides r f.centroid.p) (cut : Cuts f s) (small : Fintype.card κ ≤ 14)
    (root : Rooted r f.centroid) :
    ∃ F, Valid r F ∧ BoundaryLink r f (fun _ => F) s.outline.base := by
  obtain ⟨a,_,escape⟩ := root
  let n := Fintype.card κ
  have l := s.lap a
  have joined := l.root escape
  obtain ⟨j,k,le,fit,z,X,hx,hb,w⟩ := joined.arrange (l.support s cut) small
  let p := q r f.centroid.p a
  let d (i : Fin n) := D p i.val O
  let x (i : Fin n) := dot 1 (tiltR z) (p i.val)
  let y (i : Fin n) := dot 1 (tiltR z) (p (i.val+1))
  have area : (∑ i, d i) = T p n := Fin.sum_univ_eq_sum_range (fun i => D p i O) n
  have cost : (∑ i, d i*(x i+y i)) = M p n 1 (tiltR z) :=
    Fin.sum_univ_eq_sum_range (fun i => D p i O *
      (dot 1 (tiltR z) (p i)+dot 1 (tiltR z) (p (i+1)))) n
  refine ⟨_,l.valid hb,fun _ => ⟨j,k,n,le,fit,d,x,y,?_,?_,?_,?_⟩⟩
  · rw [area];exact l.loop.positive O
  · rw [evalCenter];exact hx
  · rw [evalCenter,finiteMoment d x y,area,cost];exact l.transfer s 1 (tiltR z) X
  · rw [evalCenter,area,cost];exact w

variable {adj : ι → ι → Prop}

theorem spatialRoot (r : Rim v κ) (f : Fan)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j) :
    Rooted r f.centroid := by
  have e := coneMoment f.height
  have h := f.high
  apply rooted r f.centroid one
  intro a _
  apply extremes r f.centroid (l:=0) (h:=f.tip.z) (by linarith) (by linarith) proper
  · intro j
    rcases levels j with g|g <;> rw [g] <;> constructor <;> linarith
  exact fun j => (levels _).imp_right (congrArg V.z)

theorem pyramid {V : Potentials} (pass : test V = true)
    (s : Sides r f.centroid.p) (cut : Cuts f s)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j) :
    15 ≤ Fintype.card κ := by
  by_contra! h
  obtain ⟨F,g,b⟩ := link s cut (by omega) (spatialRoot r f proper levels one)
  exact Lens.pyramid pass r f proper levels one (fun _ => F) s.outline.base (fun _ => cut F g) b

end
end Border
