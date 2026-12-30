import Reference
import Blocking

open MeasureTheory Set
noncomputable section
namespace V13.Tet

structure Triangle where
  a : E
  b : E
  c : E

def Triangle.region (f : Triangle) := cell f.a f.b f.c
def Triangle.weight (f : Triangle) := (mat f.a f.b f.c).det
def Triangle.total (f : Triangle) := f.a+f.b+f.c

variable {I J : Type} {v : I → E} {f : J → Triangle} {L : J → E →ₗ[ℝ] ℝ}

structure Fan (v : I → E) (f : J → Triangle) (L : J → E →ₗ[ℝ] ℝ) : Prop where
  base : 0 ∈ range v
  corners : ∀ j, (f j).a ∈ range v ∧ (f j).b ∈ range v ∧ (f j).c ∈ range v
  up : ∀ j, 0 < (f j).weight
  hits : ∀ j, L j (f j).a = 1 ∧ L j (f j).b = 1 ∧ L j (f j).c = 1
  bound : ∀ j i, L j (v i) ≤ 1
  inj : Function.Injective L
  cover : ∀ j x, x ∈ hull v → (∀ k, L k x ≤ L j x) → x ∈ (f j).region

theorem Fan.sub (h : Fan v f L) (j) : (f j).region ⊆ hull v := by
  apply convexHull_mono
  simp only [insert_subset_iff,singleton_subset_iff]
  exact ⟨h.base,h.corners j⟩

theorem Fan.active (h : Fan v f L) (j k) {x} (hx : x ∈ (f j).region) :
    L k x ≤ L j x := by
  have e : ({0,(f j).a,(f j).b,(f j).c} : Set E) ⊆ {x | 0 ≤ (L j-L k) x} := by
    have low (y) (hy : y ∈ range v) : L k y ≤ 1 := by
      obtain ⟨i,rfl⟩ := hy; exact h.bound k i
    obtain ⟨a,b,c⟩ := h.corners j
    obtain ⟨ha,hb,hc⟩ := h.hits j
    simp only [insert_subset_iff,singleton_subset_iff,mem_ofPred_eq,LinearMap.sub_apply,
      map_zero,sub_nonneg,ha,hb,hc]
    exact ⟨le_rfl,low _ a,low _ b,low _ c⟩
  exact sub_nonneg.mp (convexHull_min e (convex_halfSpace_ge (L j-L k).isLinear 0) hx)

theorem Fan.separate (h : Fan v f L) :
    Pairwise (Function.onFun (AEDisjoint volume) (fun j => (f j).region)) := by
  intro j k ne
  have hker : LinearMap.ker (L j-L k) ≠ ⊤ := by
    intro eq
    apply ne
    apply h.inj
    ext x
    have p : x ∈ LinearMap.ker (L j-L k) := by rw [eq]; trivial
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp p)
  apply measure_mono_null _ (Measure.addHaar_submodule volume _ hker)
  rintro x ⟨a,b⟩
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr
    ((h.active k j b).antisymm (h.active j k a)))

variable [Fintype J] [Nonempty J]

theorem Fan.union (h : Fan v f L) : (⋃ j, (f j).region) = hull v := by
  refine Subset.antisymm (iUnion_subset h.sub) ?_
  intro x hx
  obtain ⟨j,_,hi⟩ := Finset.univ.exists_max_image (fun j => L j x) Finset.univ_nonempty
  exact mem_iUnion.mpr ⟨j,h.cover j x hx (fun k => hi k (Finset.mem_univ _))⟩

theorem Fan.int [Finite I] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Fan v f L) (g : E → F) (cg : Continuous g) :
    (∫ x in hull v, g x) = ∑ j, ∫ x in (f j).region, g x := by
  have hi := cg.continuousOn.integrableOn_compact ((finite_range v).isCompact_convexHull ℝ)
    (μ := volume)
  change IntegrableOn g (hull v) volume at hi
  rw [← h.union] at hi ⊢
  rw [integral_iUnion_ae (s := fun j => (f j).region) (fun j => (compact (f j).a (f j).b (f j).c).measurableSet.nullMeasurableSet)
    h.separate hi,tsum_fintype]

theorem Fan.massFormula [Finite I] (h : Fan v f L) :
    mass (hull v) = mass ref * ∑ j, (f j).weight := by
  have eq := h.int (fun _ => (1:ℝ)) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one] at eq
  rw [Finset.mul_sum]
  refine eq.trans (Finset.sum_congr rfl (fun j _ => ?_))
  exact (cellMass _ _ _ (h.up j)).trans (mul_comm _ _)

theorem Fan.positive [Finite I] (h : Fan v f L) : 0 < mass (hull v) := by
  rw [h.massFormula]
  exact mul_pos refPos (Finset.sum_pos (fun j _ => h.up j) Finset.univ_nonempty)

theorem Fan.full [Finite I] (h : Fan v f L) : (interior (hull v)).Nonempty := by
  by_contra! empty
  have sub : hull v ⊆ frontier (hull v) := fun x hx =>
    ⟨subset_closure hx,by simp [empty]⟩
  have z := measure_mono_null sub ((convex_convexHull ℝ (range v)).addHaar_frontier volume)
  have pos := h.positive
  simp [mass,Measure.real,z] at pos

theorem Fan.center [Finite I] (h : Fan v f L) {g : E}
    (eq : ∑ j, (f j).weight • (f j).total = (4 * ∑ j, (f j).weight) • g) :
    centroid (hull v) = g := by
  have integral : (∫ x in hull v, x) = (mass ref/4) • ∑ j, (f j).weight • (f j).total := by
    rw [h.int (fun x => x) continuous_id,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => cellMoment _ _ _ (h.up j))
  unfold centroid
  rw [integral,eq,smul_smul (mass ref/4),show mass ref/4*(4 * ∑ j, (f j).weight) =
    mass (hull v) by rw [h.massFormula]; ring,inv_smul_smul₀ h.positive.ne']

end V13.Tet
