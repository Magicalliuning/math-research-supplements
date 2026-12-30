import Expose

namespace Border
open Shadow Lens Mesh Real
noncomputable section

theorem faceSum {u v a b d : P} (ne : u≠v) (pos : 0 < Shadow.turn a b d)
    (x : 0 ≤ Shadow.turn u v a) (y : 0 ≤ Shadow.turn u v b) (z : 0 ≤ Shadow.turn u v d) :
    0 < Shadow.turn u v a + Shadow.turn u v b + Shadow.turn u v d := by
  by_contra! h
  have f : Shadow.turn u v a=0 := by linarith only [x,y,z,h]
  have g : Shadow.turn u v b=0 := by linarith only [x,y,z,h]
  have k : Shadow.turn u v d=0 := by linarith only [x,y,z,h]
  have e : Shadow.turn a b d*(v.x-u.x) =
      (d.x-b.x)*Shadow.turn u v a+(a.x-d.x)*Shadow.turn u v b+(b.x-a.x)*Shadow.turn u v d := by
    unfold Shadow.turn;ring
  have i : Shadow.turn a b d*(v.y-u.y) =
      (d.y-b.y)*Shadow.turn u v a+(a.y-d.y)*Shadow.turn u v b+(b.y-a.y)*Shadow.turn u v d := by
    unfold Shadow.turn;ring
  rw [f,g,k,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at e i
  have j := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left pos.ne')
  have l := sub_eq_zero.mp ((mul_eq_zero.mp i).resolve_left pos.ne')
  apply ne; cases v; cases u; exact congrArg₂ P.mk j.symm l.symm

variable {ι κ : Type} {v : ι → V} {r : Rim v κ} {f : Fan}

/-- A base triangulation using actual labels. Connectivity and the
integral meaning of the solid triangulation are external. -/
structure Labels (v : ι → V) (f : Fan) : Prop where
  tip : ∃ i, v i=f.tip
  a : ∀ j, ∃ i, (v i).p=f.a j
  b : ∀ j, ∃ i, (v i).p=f.b j
  d : ∀ j, ∃ i, (v i).p=f.d j

theorem Labels.center (l : Labels v f) (r : Rim v κ) (a : κ) :
    0 < Shadow.turn f.centroid.p (pt r a) (pt r (r.next a)) := by
  let u := pt r a
  let w := pt r (r.next a)
  let F := inward u w
  have non {x : P} (g : ∃ i,(v i).p=x) : 0 ≤ Shadow.turn u w x := by
    obtain ⟨i,rfl⟩ := g
    exact r.right a _
  have tip : 0 ≤ F.eval f.tip.p := by
    rw [inwardEval]
    obtain ⟨i,h⟩ := l.tip
    exact non ⟨i,congrArg V.p h⟩
  have b (i : Fin f.n) : 0 < f.xyz F.eval i := by
    simp only [Fan.xyz,F,inwardEval]
    exact faceSum (edgeNe r a) (f.oriented i) (non (l.a i)) (non (l.b i)) (non (l.d i))
  have h : 0 < 4*F.eval f.centroid.p*(∑ i, f.M i) := by
    rw [← affineVolume]
    let _ := f.nonempty
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    have e : 0 < f.M i := by rw [mass];exact mul_pos f.high (f.oriented i)
    exact mul_pos e (add_pos_of_pos_of_nonneg (b i) tip)
  have g := pos_of_mul_pos_right (pos_of_mul_pos_left h (volumes f).le) (by norm_num)
  rw [inwardEval,rotate] at g
  exact g

theorem Labels.sides (l : Labels v f) (inj : Function.Injective (pt r)) :
    Sides r f.centroid.p := ⟨l.center r,noThird inj⟩

variable [Fintype κ] [Nonempty κ] {adj : ι → ι → Prop}

/-- Final interface for the two-layer comparison. The only shape inputs
besides the rim, its actual labels and the physical tetrahedra are the
centroid transfer data, which may use the overhang case. -/
theorem physical {V : Potentials} (pass : test V = true)
    (l : Labels v f) (inj : Function.Injective (pt r)) (cut : Cuts f (l.sides inj))
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j) :
    15 ≤ Fintype.card κ := pyramid pass (l.sides inj) cut proper levels one

theorem vertices [Fintype ι] {V : Potentials} (pass : test V = true)
    (l : Labels v f) (inj : Function.Injective (pt r)) (cut : Cuts f (l.sides inj))
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j) :
    15 ≤ Fintype.card ι :=
  (physical pass l inj cut proper levels one).trans (Fintype.card_le_of_injective _ r.different)

end
end Border
