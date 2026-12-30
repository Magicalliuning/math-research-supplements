import Blocking
import Mathlib.Analysis.Convex.Caratheodory

open Set Filter
open scoped Topology
noncomputable section
namespace V13.Partition

variable {ι : Type} [Fintype ι] {v : ι → E} {x y : E} {w : ι → ℝ}

def point (v : ι → E) (w : ι → ℝ) := ∑ i, w i • v i

def rep (v : ι → E) (x : E) (w : ι → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ point v w = x

def onSet (s : Finset ι) (w : ι → ℝ) := ∀ i, i ∉ s → w i = 0
def region (v : ι → E) (s : Finset ι) := convexHull ℝ (v '' (s : Set ι))

theorem memRegion {s : Finset ι} :
    x ∈ region v s ↔ ∃ w, rep v x w ∧ onSet s w := by
  classical
  constructor
  · have sub : v '' (s : Set ι) ⊆ {x | ∃ w, rep v x w ∧ onSet s w} := by
      rintro _ ⟨i,hi,rfl⟩
      refine ⟨fun j => if j=i then 1 else 0,⟨fun j => ?_,?_,?_⟩,?_⟩
      · simp only; split <;> norm_num
      · simp
      · simp [point,ite_smul]
      · intro j hj
        exact if_neg (fun e : j = i => hj (e.symm ▸ hi))
    apply convexHull_min sub
    rintro a ⟨u,⟨hu,su,pu⟩,ou⟩ b ⟨w,⟨hw,sw,pw⟩,ow⟩ t z ht hz sum
    refine ⟨fun i => t*u i+z*w i,⟨fun i => add_nonneg (mul_nonneg ht (hu i))
      (mul_nonneg hz (hw i)),?_,?_⟩,?_⟩
    · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,su,sw];simpa using sum
    · unfold point at pu pw ⊢
      simp only [add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,pu,pw]
    · intro i hi; simp [ou i hi,ow i hi]
  · rintro ⟨w,⟨hw,sw,pw⟩,ow⟩
    have es : ∑ i ∈ s, w i = 1 :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ow i hi)).trans sw
    have ep : ∑ i ∈ s, w i • v i = x :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [ow i hi])).trans pw
    have m := s.centerMass_mem_convexHull (s := v '' (s : Set ι)) (w:=w) (z:=v)
      (fun i _ => hw i) (by rw [es];norm_num) (fun i hi => ⟨i,hi,rfl⟩)
    rwa [Finset.centerMass_eq_of_sum_1 _ _ es,ep] at m

theorem fiber (v : ι → E) (x : E) : IsCompact {w | rep v x w} := by
  let A := {w : ι → ℝ | ∀ i, w i ∈ Icc (0:ℝ) 1}
  have eq : {w | rep v x w} = A ∩ {w | ∑ i, w i = 1} ∩ {w | point v w = x} := by
    ext w
    constructor
    · rintro ⟨h,s,p⟩
      refine ⟨⟨fun i => ⟨h i,?_⟩,s⟩,p⟩
      exact (Finset.single_le_sum (f:=w) (fun j _ => h j) (Finset.mem_univ i)).trans_eq s
    · rintro ⟨⟨h,s⟩,p⟩
      exact ⟨fun i => (h i).1,s,p⟩
  rw [eq]
  refine ((show IsCompact A from isCompact_pi_infinite fun i => isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) continuous_const)).inter_right
    (isClosed_eq (by unfold point;fun_prop) continuous_const)

/-- A direction supported outside positive entries only by nonnegative
changes preserves feasibility for all sufficiently small positive parameters. -/
def permitted (v : ι → E) (w d : ι → ℝ) :=
  (∑ i, d i) = 0 ∧ point v d = 0 ∧ ∀ i, w i = 0 → 0 ≤ d i

theorem perturb (h : rep v x w) {d} (hd : permitted v w d) :
    ∃ t : ℝ, 0 < t ∧ rep v x (fun i => w i + t*d i) := by
  have all : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ w i + t * d i := by
    apply eventually_all.mpr
    intro i
    rcases (h.1 i).eq_or_lt with z|pos
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← z,zero_add]
      exact mul_nonneg (le_of_lt ht) (hd.2.2 i z.symm)
    · have cont : Continuous (fun t : ℝ => w i+t*d i) := by fun_prop
      exact (cont.continuousWithinAt.eventually
        (lt_mem_nhds (show 0 < w i+(0:ℝ)*d i by simpa using pos))).mono (fun _ l => le_of_lt l)
  obtain ⟨t,hh,ht⟩ := (all.and self_mem_nhdsWithin).exists
  refine ⟨t,ht,hh,?_,?_⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,h.2.1,hd.1]; ring
  · have eq : point v (fun i => w i+t*d i) = point v w + t • point v d := by
      simp only [point,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
    rw [eq,h.2.2,hd.2.1,smul_zero,add_zero]

def lex (l : List ι) (B : Set (ι → ℝ)) (w : ι → ℝ) : Prop :=
  match l with
  | [] => w ∈ B
  | i :: l => (∀ u ∈ B, u i ≤ w i) ∧ lex l {u ∈ B | u i = w i} w

omit [Fintype ι] in
theorem lexExists (l : List ι) (B : Set (ι → ℝ)) (c : IsCompact B) (ne : B.Nonempty) :
    ∃ w ∈ B, lex l B w := by
  induction l generalizing B with
  | nil =>
    obtain ⟨w,p⟩ := ne;exact ⟨w,p,p⟩
  | cons i l ih =>
    obtain ⟨u,hu,mx⟩ := c.exists_isMaxOn ne (continuous_apply i).continuousOn
    obtain ⟨w,⟨hw,e⟩,hw'⟩ := ih {y ∈ B | y i = u i}
      (c.inter_right (isClosed_eq (continuous_apply i) continuous_const)) ⟨u,hu,rfl⟩
    refine ⟨w,hw,?_⟩
    rw [lex,e]
    exact ⟨fun _ p => mx p,hw'⟩

def noGain (l : List ι) (d : ι → ℝ) : Prop :=
  match l with
  | [] => True
  | i :: l => d i ≤ 0 ∧ (d i = 0 → noGain l d)

omit [Fintype ι] in
theorem gain (l : List ι) (B : Set (ι → ℝ)) (hw : lex l B w)
    {d : ι → ℝ} {t : ℝ} (ht : 0 < t) (p : (fun i => w i+t*d i) ∈ B) : noGain l d := by
  induction l generalizing B with
  | nil => trivial
  | cons i l ih =>
    rw [lex] at hw
    rw [noGain]
    have m := hw.1 _ p
    exact ⟨nonpos_of_mul_nonpos_right (by linarith only [m]) ht,
      fun z => ih _ hw.2 ⟨p,by simp [z]⟩⟩

def best (v : ι → E) (l : List ι) (w : ι → ℝ) :=
  ∀ d, permitted v w d → noGain l d

theorem bestExists (hx : x ∈ hull v) (l : List ι) :
    ∃ w, rep v x w ∧ best v l w := by
  have p : x ∈ region v Finset.univ := by simpa [region,hull] using hx
  obtain ⟨u,hu,_⟩ := memRegion.mp p
  obtain ⟨w,hw,lexW⟩ := lexExists l _ (fiber v x) ⟨u,hu⟩
  refine ⟨w,hw,fun d hd => ?_⟩
  obtain ⟨t,ht,good⟩ := perturb hw hd
  exact gain l _ lexW ht good

end V13.Partition
