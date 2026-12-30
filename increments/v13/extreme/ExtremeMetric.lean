import PlanarLift

/-!
For a fixed labelled solid and prescribed parent map, the weak step tests
cut a compact trace-one slice of the positive semidefinite cone.
We retain all solutions, including singular limits.
-/

open Set Matrix Filter Topology
noncomputable section
namespace V13.Orbit.Extreme

variable {ι : Type} {v : ι → E} {p : ι → ι} {r : ι} {z : Six}

def tr : Six →ₗ[ℝ] ℝ where
  toFun z := z 0 + z 1 + z 2
  map_add' a b := by simp only [Pi.add_apply]; ring
  map_smul' c a := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def psd (z : Six) := ∀ x : E, 0 ≤ evaluate x x z

def valid (v : ι → E) (r : ι) (p : ι → ι) (z : Six) :=
  ∀ i, i ≠ r → testRow v p i z ≤ 0

def slice (v : ι → E) (r : ι) (p : ι → ι) : Set Six :=
  {z | tr z = 1 ∧ psd z ∧ valid v r p z}

def tightAt (v : ι → E) (r : ι) (p : ι → ι) (z : Six) (i : ι) :=
  i ≠ r ∧ testRow v p i z = 0

theorem pairSix (z : Six) (x y : E) :
    evaluate x y z =
      z 0*x 0*y 0 + z 1*x 1*y 1 + z 2*x 2*y 2 +
      z 3*(x 0*y 1+x 1*y 0) + z 4*(x 0*y 2+x 2*y 0) +
      z 5*(x 1*y 2+x 2*y 1) := by
  change pair (full z) x y = _
  rw [pair_eq]
  simp [full,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem diagSix (z : Six) (i : Fin 3) :
    evaluate (axis i) (axis i) z = z ⟨i.val,by omega⟩ := by
  rw [pairSix]
  fin_cases i <;> simp [axis,Fin.ext_iff]

theorem trPositive (h : z ∈ positiveMetrics) : 0 < tr z := by
  obtain ⟨c,hc,w⟩ := h
  have pos (i : Fin 3) : 0 < evaluate (axis i) (axis i) z := by
    have nz : axis i ≠ 0 := by
      intro eq
      have q := congrArg (fun a : E => a i) eq
      simp [axis] at q
    exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr nz))) (w _)
  have a := pos 0
  have b := pos 1
  have d := pos 2
  rw [diagSix] at a b d
  exact add_pos (add_pos a b) d

theorem metricBox (h : psd z) (unit : tr z = 1) : z ∈ Icc (-1 : Six) 1 := by
  change z 0 + z 1 + z 2 = 1 at unit
  have a : 0 ≤ z 0 := by rw [← show evaluate (axis 0) (axis 0) z = z 0 from diagSix z 0];exact h _
  have b : 0 ≤ z 1 := by rw [← show evaluate (axis 1) (axis 1) z = z 1 from diagSix z 1];exact h _
  have c : 0 ≤ z 2 := by rw [← show evaluate (axis 2) (axis 2) z = z 2 from diagSix z 2];exact h _
  have d := h (Tet.pt 1 1 0)
  have e := h (Tet.pt 1 (-1) 0)
  have f := h (Tet.pt 1 0 1)
  have g := h (Tet.pt 1 0 (-1))
  have k := h (Tet.pt 0 1 1)
  have l := h (Tet.pt 0 1 (-1))
  simp [pairSix,Tet.pt] at d e f g k l
  constructor <;> intro i <;> fin_cases i <;>
    norm_num <;> linarith!

theorem compact (v : ι → E) (r : ι) (p : ι → ι) : IsCompact (slice v r p) := by
  have cl : IsClosed (slice v r p) := by
    unfold slice psd valid
    simp only [ofPred_and,ofPred_forall]
    refine IsClosed.inter (isClosed_eq tr.continuous_of_finiteDimensional continuous_const)
      (IsClosed.inter (isClosed_iInter fun x => ?_) (isClosed_iInter fun i =>
        isClosed_iInter fun _ => ?_))
    · exact isClosed_le continuous_const (evaluate x x).continuous_of_finiteDimensional
    exact isClosed_le (testRow v p i).continuous_of_finiteDimensional continuous_const
  exact isCompact_Icc.of_isClosed_subset cl fun _ w => metricBox w.2.1 w.1

theorem normalize (hz : z ∈ positiveMetrics) (w : valid v r p z) :
    (tr z)⁻¹ • z ∈ slice v r p := by
  have pt := trPositive hz
  obtain ⟨c,hc,q⟩ := hz
  refine ⟨?_,fun x => ?_,fun i n => ?_⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ pt.ne']
  · rw [map_smul,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr pt.le) ((mul_nonneg hc.le (sq_nonneg _)).trans (q _))
  rw [map_smul,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr pt.le) (w i n)

def energy (z : Six) := ∑ i, (z i)^2

def extremal (v : ι → E) (r : ι) (p : ι → ι) (z : Six) :=
  z ∈ slice v r p ∧ ∀ w ∈ slice v r p, energy w ≤ energy z

theorem maximize (hz : z ∈ positiveMetrics) (w : valid v r p z) :
    ∃ y, extremal v r p y := by
  have cont : Continuous energy := by unfold energy; fun_prop
  obtain ⟨y,mem,best⟩ := (compact v r p).exists_isMaxOn
    ⟨_,normalize hz w⟩ cont.continuousOn
  exact ⟨y,mem,fun _ q => best q⟩

theorem energyIdentity (z u : Six) (t : ℝ) :
    energy (z + t • u) + energy (z + (-t) • u) =
      2 * energy z + 2*t^2*energy u := by
  unfold energy
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem rigidChord (m : extremal v r p z) {u : Six} {t : ℝ} (pos : 0 < t)
    (a : z + t • u ∈ slice v r p) (b : z + (-t) • u ∈ slice v r p) : u = 0 := by
  have nn : 0 ≤ energy u := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e : energy u = 0 := by
    by_contra bad
    have h := mul_pos (sq_pos_of_pos pos) (lt_of_le_of_ne nn (Ne.symm bad))
    linarith only [energyIdentity z u t,m.2 _ a,m.2 _ b,h]
  have f := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ) fun i _ => sq_nonneg (u i)).mp e
  exact funext fun i => sq_eq_zero_iff.mp (f i (Finset.mem_univ _))

end V13.Orbit.Extreme

namespace V13.Orbit.Extreme
variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι} {z : Six}

theorem allowedLine (w : valid v r p z) {d : Six}
    (eq : ∀ i, tightAt v r p z i → testRow v p i d = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), valid v r p (z + t • d) := by
  unfold valid
  rw [eventually_all]
  intro i
  by_cases n : i=r
  · exact Eventually.of_forall fun _ ne => False.elim (ne n)
  rcases (w i n).eq_or_lt with e|e
  · refine Eventually.of_forall fun t _ => ?_
    rw [map_add,map_smul,smul_eq_mul,e,eq i ⟨n,e⟩,mul_zero,add_zero]
  have cont : Continuous (fun t : ℝ => testRow v p i (z+t • d)) :=
    (testRow v p i).continuous_of_finiteDimensional.comp (by fun_prop)
  have ev := cont.continuousAt.eventually_lt (x₀:=0) (g:=fun _ => (0:ℝ))
    continuousAt_const (by simpa using e)
  exact ev.mono fun _ a _ => a.le

theorem rigid (m : extremal v r p z) {d : Six} (traceD : tr d = 0)
    (eq : ∀ i, tightAt v r p z i → testRow v p i d = 0)
    (cone : ∀ᶠ t in 𝓝 (0:ℝ), psd (z + t • d)) : d = 0 := by
  have ok : ∀ᶠ t in 𝓝 (0:ℝ), z+t • d ∈ slice v r p := by
    filter_upwards [allowedLine m.1.2.2 eq,cone] with t step good
    refine ⟨?_,good,step⟩
    rw [map_add,map_smul,m.1.1,traceD,smul_zero,add_zero]
  have rev : ∀ᶠ t in 𝓝 (0:ℝ), z+(-t) • d ∈ slice v r p :=
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by simpa using
      (continuous_neg.tendsto (0:ℝ))).eventually ok
  obtain ⟨t,ht,a,b⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and
    ((ok.and rev).filter_mono nhdsWithin_le_nhds)).exists
  exact rigidChord m ht a b

theorem rigidPD (m : extremal v r p z) (pos : z ∈ positiveMetrics)
    (d : Six) (traceD : tr d = 0)
    (eq : ∀ i, tightAt v r p z i → testRow v p i d = 0) : d = 0 := by
  apply rigid m traceD eq
  have c : Continuous (fun t : ℝ => z+t • d) := by fun_prop
  have ev := c.continuousAt (x:=0) |>.eventually
    (positiveOpen.eventually_mem (by simpa using pos))
  filter_upwards [ev] with t ht
  obtain ⟨b,hb,e⟩ := ht
  exact fun x => (mul_nonneg hb.le (sq_nonneg _)).trans (e x)

end V13.Orbit.Extreme

#print axioms V13.Orbit.Extreme.maximize
#print axioms V13.Orbit.Extreme.rigid
#print axioms V13.Orbit.Extreme.rigidPD
