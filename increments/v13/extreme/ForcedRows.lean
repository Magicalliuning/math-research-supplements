import TwoBranches

/-!
Classify mandatory equalities of a feasible tree. A step is an equality
on every feasible positive definite metric exactly when the negative
of its form is a nonnegative combination of at most five other forms.
A single metric makes every other step strict.
-/
open Filter Topology
noncomputable section
namespace V13.Orbit.Extreme
variable {ι : Type} {v : ι → E} {r : ι} {p : ι → ι} {z : Six}

def forced (v : ι → E) (r : ι) (p : ι → ι) (i : ι) :=
  ∀ y ∈ positiveMetrics, valid v r p y → testRow v p i y = 0

def oppositeRows (v : ι → E) (r : ι) (p : ι → ι) (i : ι) :=
  ∃ s : Finset ι, s.card ≤ 5 ∧ (∀ j ∈ s, j ≠ r ∧ j ≠ i) ∧
    Halfspace.represents s (testRow v p) (-(testRow v p i))

theorem forcedBySum {i : ι} (ne : i ≠ r) (h : oppositeRows v r p i)
    (y : Six) (ok : valid v r p y) : testRow v p i y = 0 := by
  obtain ⟨s,_,other,q,nn,eq⟩ := h
  have neg : -(testRow v p i y) ≤ 0 := by
    change (-(testRow v p i)) y ≤ 0
    rw [eq]
    exact Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonneg_of_nonpos (nn j hj) (ok j (other j hj).1)
  exact le_antisymm (ok i ne) (neg_nonpos.mp neg)

theorem forcedOnCone {i : ι} (pos : z ∈ positiveMetrics) (ok : valid v r p z)
    (fix : forced v r p i) (y : Six) (allow : valid v r p y) : testRow v p i y = 0 := by
  have c : Continuous (fun t : ℝ => z+t • y) := by fun_prop
  have ev := c.continuousAt (x:=0) |>.eventually
    (positiveOpen.eventually_mem (by simpa using pos))
  obtain ⟨t,ht,htz⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  have weak : valid v r p (z+t • y) := by
    intro j hj
    rw [map_add,map_smul,smul_eq_mul]
    exact add_nonpos (ok j hj) (mul_nonpos_of_nonneg_of_nonpos ht.le (allow j hj))
  have hz := fix _ htz weak
  rw [map_add,map_smul,smul_eq_mul,fix z pos ok,zero_add] at hz
  exact (mul_eq_zero.mp hz).resolve_left ht.ne'

variable [Fintype ι]

theorem forced_iff {i : ι} (ne : i ≠ r) (pos : z ∈ positiveMetrics) (ok : valid v r p z) :
    forced v r p i ↔ oppositeRows v r p i := by
  classical
  refine ⟨fun fix => ?_,fun h y _ good => forcedBySum ne h y good⟩
  let T := Finset.univ.filter (fun j => j ≠ r ∧ j ≠ i ∧ testRow v p j z = 0)
  have mem (j) : j ∈ T ↔ j ≠ r ∧ j ≠ i ∧ testRow v p j z = 0 := by simp [T]
  have dual (d) (h : Halfspace.accepts T (testRow v p) d) : (-(testRow v p i)) d ≤ 0 := by
    change -(testRow v p i d) ≤ 0
    rw [neg_nonpos]
    by_contra! neg
    have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), valid v r p (z+t • d) := by
      unfold valid
      rw [eventually_all]
      intro j
      by_cases e : j = r
      · exact Eventually.of_forall fun _ nj => False.elim (nj e)
      rcases (ok j e).eq_or_lt with a|a
      · have le : testRow v p j d ≤ 0 := by
          by_cases q : j=i
          · exact q.symm ▸ neg.le
          exact h j ((mem j).mpr ⟨e,q,a⟩)
        filter_upwards [self_mem_nhdsWithin] with t ht _
        rw [map_add,map_smul,smul_eq_mul,a,zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) le
      have ht := soon (f:=fun t => testRow v p j (z+t • d)) (g:=fun _ => 0)
        ((testRow v p j).continuous_of_finiteDimensional.comp (by fun_prop))
        continuous_const (by simpa using a)
      exact ht.mono fun _ q _ => q.le
    obtain ⟨t,ht,hz⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and ev).exists
    have eq := forcedOnCone pos ok fix _ hz
    rw [map_add,map_smul,smul_eq_mul,fix z pos ok,zero_add] at eq
    exact (mul_neg_of_pos_of_neg ht neg).ne eq
  obtain ⟨s,sub,rep,ind⟩ := Halfspace.thin (Halfspace.dual T _ _ dual)
  have nz : z ≠ 0 := by
    intro zero
    have q := trPositive pos
    rw [zero,map_zero] at q
    exact lt_irrefl _ q
  exact ⟨s,fiveIndependent ind nz fun j hj => ((mem j).mp (sub hj)).2.2,
    fun j hj => ⟨((mem j).mp (sub hj)).1,((mem j).mp (sub hj)).2.1⟩,rep⟩

end V13.Orbit.Extreme
#print axioms V13.Orbit.Extreme.forcedOnCone
#print axioms V13.Orbit.Extreme.forced_iff

namespace V13.Orbit.Extreme
variable {ι : Type} [Fintype ι] {v : ι → E} {r : ι} {p : ι → ι} {z : Six}

/-- One positive definite solution realizes every non-mandatory strict
inequality simultaneously, even if the individual choices were different. -/
theorem joint (pos : z ∈ positiveMetrics) (ok : valid v r p z) :
    ∃ y ∈ positiveMetrics, valid v r p y ∧
      ∀ i, i ≠ r → (testRow v p i y = 0 ↔ oppositeRows v r p i) := by
  classical
  let T := Finset.univ.filter (fun i => i ≠ r ∧ ¬forced v r p i)
  have mem (i) : i ∈ T ↔ i ≠ r ∧ ¬forced v r p i := by simp [T]
  have each (i : ι) : ∃ x ∈ positiveMetrics, valid v r p x ∧
      (i ∈ T → testRow v p i x ≠ 0) := by
    by_cases h : i ∈ T
    · have q := ((mem i).mp h).2
      unfold forced at q
      push Not at q
      obtain ⟨x,hx,w,n⟩ := q
      exact ⟨x,hx,w,fun _ => n⟩
    exact ⟨z,pos,ok,fun hi => False.elim (h hi)⟩
  choose x hx wx sx using each
  let y := z + ∑ i, x i
  have py : y ∈ positiveMetrics := by
    obtain ⟨c,hc,lb⟩ := pos
    refine ⟨c,hc,fun u => ?_⟩
    unfold y
    rw [map_add,map_sum]
    apply (lb u).trans
    apply le_add_of_nonneg_right
    refine Finset.sum_nonneg fun i _ => ?_
    obtain ⟨d,hd,ld⟩ := hx i
    exact (mul_nonneg hd.le (sq_nonneg _)).trans (ld _)
  have wy : valid v r p y := by
    intro j n
    unfold y
    rw [map_add,map_sum]
    exact add_nonpos (ok j n) (Finset.sum_nonpos fun i _ => wx i j n)
  refine ⟨y,py,wy,fun i n => ⟨fun eq => ?_,fun h => forcedBySum n h y wy⟩⟩
  apply (forced_iff n pos ok).mp
  by_contra bad
  unfold y at eq
  rw [map_add,map_sum] at eq
  have s : (∑ j, testRow v p i (x j)) = 0 := by
    have a := ok i n
    have b := Finset.sum_nonpos (s:=Finset.univ) fun j _ => wx j i n
    exact le_antisymm b (by linarith only [a,eq])
  have all := (Finset.sum_eq_zero_iff_of_nonpos (s:=Finset.univ)
    (fun j _ => wx j i n)).mp s
  exact sx i ((mem i).mpr ⟨n,bad⟩) (all i (Finset.mem_univ i))

end V13.Orbit.Extreme

#print axioms V13.Orbit.Extreme.joint
