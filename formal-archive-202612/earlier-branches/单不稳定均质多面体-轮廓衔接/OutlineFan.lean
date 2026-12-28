import Tour

namespace Border
open Shadow Lens Mesh Real
noncomputable section

variable {ι κ : Type} [Fintype κ] [Nonempty κ] {v : ι → V} {r : Rim v κ}
  {c : P} {t : κ} {n : ℕ}

/-- All projected sides are included exactly once, in arbitrary
storage order. Only the base and the area identity of this record
are used. The auxiliary height plays no role. -/
def Sides.outline (s : Sides r c) : Fan where
  n := Fintype.card κ
  a := fun _ => c
  b := fun i => pt r ((Fintype.equivFin κ).symm i)
  d := fun i => pt r (r.next ((Fintype.equivFin κ).symm i))
  tip := ⟨O,1⟩
  high := one_pos
  oriented := fun _ => s.inside _
  nonempty := ⟨⟨0,Fintype.card_pos⟩⟩

def wt (r : Rim v κ) (c : P) (a : κ) := Shadow.turn c (pt r a) (pt r (r.next a))

theorem Lap.affine (l : Lap r c t n) (s : Sides r c) (F : Form) :
    (∑ i ∈ Finset.range n, wt r c (r.next^[i] t) *
      (F.eval c + F.eval (pt r (r.next^[i] t)) + F.eval (pt r (r.next^[i+1] t)))) =
      3*F.eval s.outline.base*(∑ i ∈ Finset.range n, wt r c (r.next^[i] t)) := by
  let f (a : κ) := wt r c a * (F.eval c+F.eval (pt r a)+F.eval (pt r (r.next a)))
  simp_rw [Function.iterate_succ_apply']
  change (∑ i ∈ Finset.range n, f (r.next^[i] t)) = _
  rw [l.sum f,l.sum (wt r c),← (Fintype.equivFin κ).symm.sum_comp f,
    ← (Fintype.equivFin κ).symm.sum_comp (wt r c)]
  exact affineArea s.outline F

theorem Lap.transfer (l : Lap r c t n) (s : Sides r c) (a b H : ℝ) :
    3*T (q r c t) n * (slack c (pt r t) a b H).eval s.outline.base =
      3*T (q r c t) n*H - M (q r c t) n a b := by
  let F := slack c (pt r t) a b H
  let d := dist2 c (pt r t)
  let g (i : ℕ) := wt r c (r.next^[i] t)
  let h (i : ℕ) := F.eval c + F.eval (pt r (r.next^[i] t)) + F.eval (pt r (r.next^[i+1] t))
  have eq : (∑ i ∈ Finset.range n, g i * h i) =
      3*F.eval s.outline.base*(∑ i ∈ Finset.range n, g i) := l.affine s F
  have w (i : ℕ) : D (q r c t) i O = g i / d := by
    rw [D,q,q,Function.iterate_succ_apply',alignO (radius s t)];rfl
  have m (i : ℕ) : D (q r c t) i O *
      (dot a b (q r c t i)+dot a b (q r c t (i+1))) = 3*H*D (q r c t) i O - g i*h i/d := by
    rw [w]
    simp only [h,F,evalCenter,evalSlack,q];ring
  unfold M T
  simp_rw [m,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,eq,w,← Finset.sum_div]
  change 3*_ * F.eval s.outline.base = _
  ring

def Valid (r : Rim v κ) (F : Form) := ∀ j, 0 ≤ F.eval (pt r j)

omit [Fintype κ] [Nonempty κ] in
theorem Lap.valid (l : Lap r c t n) {a b H : ℝ} (d : Bounds (q r c t) n a b H) :
    Valid r (slack c (pt r t) a b H) := by
  intro j
  obtain ⟨i,hi,e⟩ := l.reach j
  rw [evalSlack,← e]
  exact sub_nonneg.mpr (d i hi.le)

def Cuts (f : Fan) (s : Sides r f.centroid.p) :=
  ∀ F : Form, Valid r F → Footprint (F.eval f.tip.p) (F.eval f.base) (F.eval s.outline.base)

theorem Lap.support {f : Fan} (l : Lap r f.centroid.p t n) (s : Sides r f.centroid.p)
    (cut : Cuts f s) : Support (q r f.centroid.p t) n := by
  intro a b H d
  have g := pyramidSupport (f.directional _) (cut _ (l.valid d))
  rw [evalCenter] at g
  have hT : 0 < T (q r f.centroid.p t) n := l.loop.positive O
  linarith only [l.transfer s a b H,mul_nonneg hT.le g]

end
end Border
