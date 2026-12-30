import ShellData
open Set MeasureTheory Filter
noncomputable section
namespace V13.Shell

variable {K : Set E}

structure Chart (K : Set E) where
  x : E → ℝ
  y : E → ℝ
  cx : Continuous x
  cy : Continuous y
  affineX : ∀ p z : E, ∀ t : ℝ, x (H (p,t) z) = (1-t)*x p + t*x z
  affineY : ∀ p z : E, ∀ t : ℝ, y (H (p,t) z) = (1-t)*y p + t*y z
  meanX : (∫ z in K, x z) = 0
  meanY : (∫ z in K, y z) = 0
  boundX : ∀ z ∈ K, |x z| ≤ 1
  boundY : ∀ z ∈ K, |y z| ≤ 1

def Chart.atPoint (F : Chart K) (a b : ℤ) :=
  ∃ p ∈ K, F.x p = (a:ℝ)/1000 ∧ F.y p = (b:ℝ)/1000

def Chart.supports (F : Chart K) (L : List Plane) :=
  ∀ z ∈ K, ∀ l ∈ L, 0 ≤ value l (F.x z) (F.y z)

def Chart.fn (F : Chart K) (f : Formula) (x : E) := f.run (F.x x) (F.y x)

theorem Chart.cont (F : Chart K) (f : Formula) : Continuous (F.fn f) :=
  f.continuous.comp (F.cx.prodMk F.cy)

theorem Chart.integrable (F : Chart K) (h : Body K) (f : Formula) :
    IntegrableOn (F.fn f) K volume :=
  (F.cont f).continuousOn.integrableOn_compact h.compact

theorem shellPos (h : Body K) {F : Chart K} {L : List Plane} (ok : F.supports L)
    {a b : ℤ} (mark : F.atPoint a b)
    {p : List Block} (valid : p.all (permitted L) = true) :
    0 ≤ ∫ z in K, F.fn (diff a b p) z := by
  obtain ⟨P,mem,hx,hy⟩ := mark
  let t := (9999:ℝ)/10000
  let A : Tile := (P,t)
  have pos : 0 < A.2 := by norm_num [A,t]
  have sub := tileSub h (a:=A) ⟨mem,pos,by norm_num [A,t]⟩
  have f := F.integrable h (whole p)
  have non (z) (hz : z ∈ K) : 0 ≤ F.fn (whole p) z := nonneg (ok z hz) _ valid
  have le : (∫ z in tile K A, F.fn (whole p) z) ≤ ∫ z in K, F.fn (whole p) z :=
    setIntegral_mono_set f ((ae_restrict_mem h.compact.measurableSet).mono non)
      (Eventually.of_forall fun _ hz => sub hz)
  have eq (z : E) : F.fn (whole p) (H A z) = F.fn (localForm a b p) z := by
    change (whole p).run (F.x (H (P,t) z)) (F.y (H (P,t) z)) = _
    rw [F.affineX,F.affineY,hx,hy];exact (evalLocal _ _ _ _ _).symm
  rw [rescale K A pos] at le
  simp_rw [eq] at le
  change 0 ≤ ∫ z in K, (((10000:ℤ)^3:ℤ):ℝ)*F.fn (whole p) z -
    (((9999:ℤ)^3:ℤ):ℝ)*F.fn (localForm a b p) z
  rw [integral_sub (f.const_mul _) ((F.integrable h _).const_mul _),
    integral_const_mul,integral_const_mul]
  change ((9999:ℝ)/10000)^3 * _ ≤ _ at le
  norm_num
  linarith only [le]

structure Witness where
  a : ℤ
  b : ℤ
  root : List Block
  point : List Block
  k : ℤ
  u : ℤ
  v : ℤ
  rem : List Mon

def Witness.left (w : Witness) := Formula.plus (diff 1000 0 w.root) (diff w.a w.b w.point)
def Witness.right (w : Witness) := Formula.plus (.c w.k) (residue w.u w.v w.rem)

def Witness.check (w : Witness) (L : List Plane) : Bool :=
  w.root.all (permitted L) && w.point.all (permitted L) &&
    decide (w.k + maximum w.rem < 0) && (Formula.sub w.left w.right).grid

theorem Witness.reject (w : Witness) (h : Body K) {F : Chart K}
    {L : List Plane} (ok : F.supports L) (root : F.atPoint 1000 0)
    (mark : F.atPoint w.a w.b) (pass : w.check L = true) : False := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨r,p⟩,neg⟩,eq⟩ := pass
  have lo : 0 ≤ ∫ z in K, F.fn w.left z := by
    change 0 ≤ ∫ z in K, F.fn (diff 1000 0 w.root) z + F.fn (diff w.a w.b w.point) z
    rw [integral_add (F.integrable h _) (F.integrable h _)]
    exact add_nonneg (shellPos h ok root r) (shellPos h ok mark p)
  let c := ((w.k:ℝ)+(maximum w.rem:ℝ))
  let g (z : E) := c + ((w.u:ℝ)*F.x z + (w.v:ℝ)*F.y z)
  have upper (z) (hz : z ∈ K) : F.fn w.left z ≤ g z := by
    have e := Formula.exactGrid eq (F.x z) (F.y z)
    rw [Formula.run,sub_eq_zero] at e
    rw [Chart.fn,e,right,residue,Formula.run,Formula.run,Formula.run,Formula.run,
      Formula.run,Formula.run,Formula.run,Formula.run,Formula.run,Formula.run]
    unfold g c;linarith only [expansionBound (F.boundX _ hz) (F.boundY _ hz) w.rem]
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

end V13.Shell
