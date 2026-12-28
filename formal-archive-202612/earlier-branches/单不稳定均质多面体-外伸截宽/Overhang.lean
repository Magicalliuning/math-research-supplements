import Coordinates

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

variable {ι κ : Type} [Fintype κ] [Nonempty κ] {v : ι → V}
  {r : Rim v κ} {t : κ} {c p A B : P} {u : ℕ → P} {m k : ℕ} {f : Fan}

theorem outlineMean (s : Data u m k) (det : 0 < Shadow.turn p A B)
    (h : Sides r c) (size : Fintype.card κ=m+2)
    (eq : ∀ i, i≤m+2 → pointAt r t i=lift p A B (hull u m) i) :
    h.outline.base = centre p A B (hull u m) (m+2) := by
  have l : Lap r c t (m+2) := size ▸ h.lap t
  let w := pointAt r t
  have last : w (m+2)=w 0 := by simp [w,pointAt,l.back]
  apply identify det s.hpos
  intro F
  have e : (∑ i ∈ Finset.range (m+2),
      Border.residual F (F.eval h.outline.base) c (w i) (w (i+1)))=0 := by
    have id (i : ℕ) : Shadow.turn c (w i) (w (i+1)) = wt r c (r.next^[i] t) := by
      unfold w pointAt;rw [Function.iterate_succ_apply'];rfl
    unfold Border.residual
    simp_rw [id,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    exact sub_eq_zero.mpr ((l.affine h F).trans (mul_comm _ _))
  rw [← shiftSum last F (F.eval h.outline.base) c (embed p A B a)] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro i hi
  have l' := Finset.mem_range.mp hi
  unfold w
  rw [eq i l'.le,eq (i+1) l']

theorem affineTransfer (s : Data u m k) (pos : 0 < area u (m+k) a)
    (F : Form) (hp : 0 ≤ F.eval p) (ha : 0 ≤ F.eval A) (hb : 0 ≤ F.eval B) :
    0 ≤ F.eval p + 3*F.eval (centre p A B u (m+k)) -
      3*F.eval (centre p A B (hull u m) (m+2)) := by
  obtain ⟨x,y,xy⟩ := s.transfer pos
  unfold centre
  rw [onChart,onChart]
  linarith only [mul_nonneg ha x,mul_nonneg hb y,mul_nonneg hp (sub_nonneg.mpr xy)]

/-- Raw finite inputs. The given lists can be checked by coordinates.
There are no supplied values of means, widths or rear areas. -/
structure Picture (r : Rim v κ) (t : κ) (f : Fan) (A B : P) (u : ℕ → P) (m k : ℕ)
    : Prop extends Data u m k where
  orient : 0 < Shadow.turn f.tip.p A B
  base : Base (lift f.tip.p A B u) (m+k) f
  tip : ∃ i, v i=f.tip
  vertices : ∀ i, i≤m+k → ∃ j, (v j).p=lift f.tip.p A B u i
  size : Fintype.card κ=m+2
  list : ∀ i, i≤m+2 → pointAt r t i=lift f.tip.p A B (hull u m) i

omit [Nonempty κ] in
theorem Picture.labels (s : Picture r t f A B u m k) : Labels v f := by
  have e := s.base.length
  refine ⟨s.tip,?_,?_,?_⟩
  · intro i;rw [s.base.first];exact s.vertices _ (Nat.zero_le _)
  · intro i;rw [s.base.second];exact s.vertices _ (by omega)
  · intro i;rw [s.base.third];exact s.vertices _ (by omega)

theorem Picture.validSupport (s : Picture r t f A B u m k) (d : Sides r f.centroid.p)
    (F : Form) (g : Valid r F) :
    0 ≤ 4*F.eval f.centroid.p-3*F.eval d.outline.base := by
  obtain ⟨pos,base⟩ := s.toData.baseMean s.orient s.base
  have out := outlineMean s.toData s.orient d s.size s.list
  obtain ⟨i,tip⟩ := s.tip
  have hp : 0 ≤ F.eval f.tip.p := by rw [← tip];exact d.every g i
  have nn (j : ℕ) (hj : j≤m+k) : 0 ≤ F.eval (lift f.tip.p A B u j) := by
    obtain ⟨w,eq⟩ := s.vertices j hj
    rw [← eq];exact d.every g w
  have ha := nn 0 (Nat.zero_le _)
  have hb := nn m (by omega)
  simp [lift,embed,s.first,s.contact,a,b,chart] at ha hb
  rw [coneMoment (f.directional F),base,out,add_comm (3*_)]
  exact affineTransfer s.toData pos F hp ha hb

theorem Picture.planar (s : Picture r t f A B u m k) (d : Sides r f.centroid.p)
    (j : κ) : Support (q r f.centroid.p j) (Fintype.card κ) := by
  have l := d.lap j
  intro x y H bound
  have e := s.validSupport d _ (l.valid bound)
  rw [evalCenter] at e
  have hT : 0 < T (q r f.centroid.p j) (Fintype.card κ) := l.loop.positive O
  linarith only [l.transfer d x y H,mul_nonneg hT.le e]

/-- Direct route into the geometric and analytic theorem used for the
pyramid bound. This bypasses the old strictly positive rear interface. -/
theorem corners {V : Lens.Potentials} (pass : Lens.test V = true)
    (s : Picture r t f A B u m k) (inj : Function.Injective (pt r))
    {adj : ι → ι → Prop} (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j) :
    15 ≤ Fintype.card κ := by
  by_contra! small
  obtain ⟨j,_,e⟩ := spatialRoot r f proper levels one
  have d := s.labels.sides inj
  exact Border.planar pass ((d.lap j).root e) (s.planar d j) (by omega)

theorem fifteen [Fintype ι] {V : Lens.Potentials} (pass : Lens.test V = true)
    (s : Picture r t f A B u m k) (inj : Function.Injective (pt r))
    {adj : ι → ι → Prop} (proper : ∀ i j, adj i j → v i ≠ v j)
    (levels : ∀ j, (v j).z=0 ∨ v j=f.tip)
    (one : ∀ i j, Strict f.centroid v adj i → Strict f.centroid v adj j → i=j) :
    15 ≤ Fintype.card ι :=
  (corners pass s inj proper levels one).trans (Fintype.card_le_of_injective _ r.different)

end
end Chord
