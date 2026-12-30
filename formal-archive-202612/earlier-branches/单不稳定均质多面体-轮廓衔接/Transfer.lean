import Physical

namespace Border
open Shadow Lens Mesh Real
noncomputable section

variable {ι κ : Type} {v : ι → V} {r : Rim v κ} {c : P} {f : Fan}

theorem affineInside {u a b x : P} (F : Form) (p : 0 < Shadow.turn u a b)
    (t : Triangle u a b x) (g : 0 ≤ F.eval u) (h : 0 ≤ F.eval a)
    (j : 0 ≤ F.eval b) : 0 ≤ F.eval x := by
  have eq : Shadow.turn u a b*F.eval x =
      Shadow.turn x a b*F.eval u + Shadow.turn u x b*F.eval a + Shadow.turn u a x*F.eval b := by
    unfold Shadow.turn Form.eval;ring
  apply nonneg_of_mul_nonneg_right _ p
  rw [eq]
  exact add_nonneg (add_nonneg (mul_nonneg t.1 g) (mul_nonneg t.2.1 h)) (mul_nonneg t.2.2 j)

variable [Fintype κ] [Nonempty κ]

/-- The fan may also be based at a corner. Its zero-area pieces
are never needed. This transports any valid affine slack to every
physical vertex without assuming it holds at the centre. -/
theorem Sides.every (s : Sides r c) {F : Form} (g : Valid r F) (i : ι) :
    0 ≤ F.eval (v i).p := by
  obtain ⟨t⟩ := (inferInstance : Nonempty κ)
  have l := s.lap t
  obtain ⟨j,_,h,m⟩ := l.loop.cover (l.loop.corner 0 (Nat.zero_le _)) (l.all i)
  have d := radius s t
  unfold D q at h
  unfold Triangle q at m
  rw [alignDet d] at h
  simp only [alignDet d,le_div_iff₀ d,zero_mul] at m
  exact affineInside F (by simpa using (lt_div_iff₀ d).mp h) m (g _) (g _) (g _)

def chart (p a b : P) (x y : ℝ) : P :=
  ⟨p.x+(a.x-p.x)*x+(b.x-p.x)*y,p.y+(a.y-p.y)*x+(b.y-p.y)*y⟩

theorem onChart (F : Form) (p a b : P) (x y : ℝ) :
    F.eval (chart p a b x y) =
      F.eval p+(F.eval a-F.eval p)*x+(F.eval b-F.eval p)*y := by
  unfold Form.eval chart;dsimp;ring

/-- One transfer record for the two physical centroids. There is no
quantification over support directions and no projected path data. -/
inductive Transfer (v : ι → V) (f : Fan) (out : P) : Prop
  | inside (same : f.base=out)
  | overhang (a b : ι) {kx ky qx qy : ℝ}
    (sx : Samples kx qx) (sy : Samples ky qy) (rear : Rear (kx+ky) (qx+qy))
    (base : f.base=chart f.tip.p (v a).p (v b).p kx ky)
    (outline : out=chart f.tip.p (v a).p (v b).p qx qy)

theorem Transfer.cuts (l : Labels v f) (s : Sides r f.centroid.p)
    (w : Transfer v f s.outline.base) : Cuts f s := by
  intro F g
  obtain ⟨i,tip⟩ := l.tip
  have h : 0 ≤ F.eval f.tip.p := by rw [← tip];exact s.every g i
  cases w with
  | inside e => exact .inside h (congrArg _ e)
  | overhang a b sx sy rear base outline =>
    exact .beyond sx sy rear h (s.every g a) (s.every g b)
      (by rw [base,onChart]) ((congrArg F.eval outline).trans (onChart _ _ _ _ _ _))

variable {adj : ι → ι → Prop}

/-- End-to-end conditional lower bound on the number of true corners. -/
theorem corners {V : Potentials} (pass : test V = true)
    (l : Labels v f) (inj : Function.Injective (pt r))
    (tr : Transfer v f (l.sides inj).outline.base)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j) :
    15 ≤ Fintype.card κ :=
  physical pass l inj (tr.cuts l _) proper levels one

theorem fifteen [Fintype ι] {V : Potentials} (pass : test V = true)
    (l : Labels v f) (inj : Function.Injective (pt r))
    (tr : Transfer v f (l.sides inj).outline.base)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j) :
    15 ≤ Fintype.card ι :=
  vertices pass l inj (tr.cuts l _) proper levels one

theorem sixteen [Fintype ι] {V : Potentials} (pass : test V = true)
    (l : Labels v f) (inj : Function.Injective (pt r))
    (same : f.base=(l.sides inj).outline.base)
    (base : ∀ j, (v (r.i j)).z=0)
    (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j) :
    16 ≤ Fintype.card ι := by
  have b := corners pass l inj (.inside same) proper levels one
  have e : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective _ r.different
  by_contra! h
  have bij := (Fintype.bijective_iff_injective_and_card r.i).mpr ⟨r.different,by omega⟩
  obtain ⟨i,tip⟩ := l.tip
  obtain ⟨j,hj⟩ := bij.2 i
  have z := base j
  rw [hj,tip] at z
  exact f.high.ne' z

end
end Border
