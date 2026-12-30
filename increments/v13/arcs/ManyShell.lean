import ShellIntegral

/-! Any finite family of subcopies of one and the same solid supplies
a family of nonnegative shell integrals. They can overlap arbitrarily. -/
open V13.Shell MeasureTheory Set
namespace V13.Arc

abbrev Group := ℤ × ℤ × List Block
def total : List Group → Formula
  | [] => .c 0
  | (a,b,p)::rest => .plus (diff a b p) (total rest)

def good (L : List Plane) (g : Group) := g.2.2.all (permitted L)
def points (Q : List Group) := Q.map (fun g => (g.1,g.2.1))

structure Series where
  terms : List Group
  k : ℤ
  u : ℤ
  v : ℤ
  rem : List Mon

def Series.bound (w : Series) := Formula.plus (.c w.k) (residue w.u w.v w.rem)
def Series.check (w : Series) (L : List Plane) : Bool :=
  w.terms.all (good L) && decide (w.k+maximum w.rem < 0) &&
  (Formula.sub (total w.terms) w.bound).grid

noncomputable section
variable {K : Set E} {F : Chart K} {L : List Plane} {Q : List Group}

def every (F : Chart K) (P : List (ℤ × ℤ)) :=
  ∀ t ∈ P, F.atPoint t.1 t.2

theorem joint (h : Body K) (ok : F.supports L) (marked : every F (points Q))
    (pass : Q.all (good L) = true) : 0 ≤ ∫ z in K, F.fn (total Q) z := by
  induction Q with
  | nil =>
    simp only [Chart.fn,total,Formula.run,Int.cast_zero,integral_zero,le_refl]
  | cons g gs ih =>
    rcases g with ⟨a,b,p⟩
    rw [List.all_cons,Bool.and_eq_true] at pass
    have here : F.atPoint a b := marked (a,b) (by simp [points])
    have tail : every F (points gs) := fun t ht => marked t (List.mem_cons_of_mem _ ht)
    change 0 ≤ ∫ z in K, F.fn (diff a b p) z + F.fn (total gs) z
    rw [integral_add (F.integrable h _) (F.integrable h _)]
    exact add_nonneg (shellPos h ok here (p:=p) pass.1) (ih tail pass.2)

theorem Series.reject (w : Series) (h : Body K) (ok : F.supports L)
    (marked : every F (points w.terms)) (pass : w.check L = true) : False := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨valid,neg⟩,eq⟩ := pass
  have lo := joint h ok marked valid
  let c := ((w.k:ℝ)+(maximum w.rem:ℝ))
  let g (z : E) := c + ((w.u:ℝ)*F.x z + (w.v:ℝ)*F.y z)
  have upper (z) (hz : z ∈ K) : F.fn (total w.terms) z ≤ g z := by
    have e := Formula.exactGrid eq (F.x z) (F.y z)
    rw [Formula.run,sub_eq_zero] at e
    rw [Chart.fn,e,bound,residue,Formula.run,Formula.run,Formula.run,Formula.run,
      Formula.run,Formula.run,Formula.run,Formula.run,Formula.run,Formula.run]
    unfold g c
    linarith only [expansionBound (F.boundX _ hz) (F.boundY _ hz) w.rem]
  have const : IntegrableOn (fun _ : E => c) K volume :=
    continuous_const.continuousOn.integrableOn_compact h.compact
  have ix := F.cx.continuousOn.integrableOn_compact (μ:=volume) h.compact
  have iy := F.cy.continuousOn.integrableOn_compact (μ:=volume) h.compact
  have sum : IntegrableOn (fun z => (w.u:ℝ)*F.x z + (w.v:ℝ)*F.y z) K volume :=
    (ix.const_mul (w.u:ℝ)).add (iy.const_mul (w.v:ℝ))
  have hi : 0 ≤ ∫ z in K, g z :=
    lo.trans (setIntegral_mono_on (F.integrable h _) (const.add sum) h.compact.measurableSet upper)
  unfold g at hi
  rw [integral_add const sum,integral_add (ix.const_mul _) (iy.const_mul _),integral_const_mul,
    integral_const_mul,F.meanX,F.meanY,mul_zero,mul_zero,add_zero,add_zero,setIntegral_const,
    smul_eq_mul] at hi
  have cn : c < 0 := by unfold c;exact_mod_cast neg
  exact (mul_neg_of_pos_of_neg h.pos cn).not_ge hi

end
end V13.Arc
#print axioms V13.Arc.joint
#print axioms V13.Arc.Series.reject
