import OpenFailure

/-! Rational parameters suffice. No density assumption on the putative
counterexample is needed. Compressing the separating margin and opening
the two pencils make the real trial set open before taking rational data. -/
noncomputable section
open Matrix Filter Set Topology
namespace Qutrit.Exact

abbrev Gauss := ℚ × ℚ
abbrev QSpec := Fin 9 → ℚ
abbrev QKet := Ix → Gauss
abbrev QCols := Fin 9 → QKet
abbrev Data := QCols × QSpec × QSpec

def embed (z : Gauss) : ℂ := (z.1 : ℝ) + (z.2 : ℝ) * Complex.I
def column (v : QKet) : Ket := fun i => embed (v i)
def columns (f : QCols) : Columns := fun j => column (f j)
def cast (q : QSpec) : Spec := fun i => q i
def lift (q : Data) : Trial := (columns q.1,cast q.2.1,cast q.2.2)

theorem dense_embed : DenseRange embed := by
  let f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + p.2 * Complex.I
  have hs : Function.Surjective f := fun z => ⟨(z.re,z.im),Complex.re_add_im z⟩
  have h : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  exact hs.denseRange.comp (h.prodMap h) (by unfold f; fun_prop)

theorem dense_lift : DenseRange lift := by
  have hv : DenseRange column :=
    DenseRange.piMap (f:=fun _ : Ix => embed) (fun _ => dense_embed)
  have hf : DenseRange columns :=
    DenseRange.piMap (f:=fun _ : Fin 9 => column) (fun _ => hv)
  have hs : DenseRange cast := DenseRange.piMap (f:=fun _ : Fin 9 => ((↑) : ℚ → ℝ))
    (fun _ => Rat.denseRange_cast)
  exact hf.prodMap (hs.prodMap hs)

def PassAt (t : Trial) (n : ℕ) : Prop :=
  BasePass t ∧ 2 ≤ n ∧ MeshPass (test t) n

theorem rational_failure (h : ¬ Problem) : ∃ q : Data, ∃ n : ℕ, PassAt (lift q) n := by
  obtain ⟨t,hb,hm⟩ := strict_failure h
  obtain ⟨q,hq,hq'⟩ := dense_lift.exists_mem_open (base_open.inter margin_open) ⟨t,hb,hm⟩
  obtain ⟨n,hn,hn'⟩ := mesh_complete (F:=test (lift q)) hq'
  exact ⟨q,n,hq,hn,hn'⟩

theorem PassAt.bad {t : Trial} {n : ℕ} (h : PassAt t n) :
    let U := normalize (project t.1)
    Unitary U ∧ Feasible (values t) ∧ ¬ Sep (orbit U (values t)) := by
  obtain ⟨⟨hp,hx,hn⟩,h2,hm⟩ := h
  refine ⟨unit_project hp,strict_feasible hx,returns_bad (unit_project hp) ?_ hn⟩
  apply (block_iff _ _).mpr
  rw [readings,norm_orbit hp]
  exact mesh_sound h2 hm

theorem PassAt.density {t : Trial} {n : ℕ} (h : PassAt t n) :
    let U := normalize (project t.1)
    let A := orbit U ((total (values t))⁻¹ • values t)
    Density A ∧ AbsolutePPT A ∧ ¬ Mixture A := by
  obtain ⟨hu,hx,hbad⟩ := h.bad
  have hp : 0 < total (values t) := Finset.sum_pos' (fun i _ => hx.2.1 i)
    ⟨8,Finset.mem_univ _,h.1.2.1.2.1⟩
  have hy := hx.scale (inv_pos.mpr hp).le
  refine ⟨orbit_density hu hy.2.1 ?_,(test_on_orbit hu _).mpr (sufficient_tests hy),?_⟩
  · rw [total_scale,inv_mul_cancel₀ hp.ne']
  · intro hm
    have he := Sep.scale hp.le hm.sep
    rw [orbit_scale,smul_smul,mul_inv_cancel₀ hp.ne',one_smul] at he
    exact hbad he

theorem rational_iff :
    (¬ DensityQuestion) ↔ ∃ q : Data, ∃ n : ℕ, PassAt (lift q) n := by
  rw [density_equivalence,physical_iff]
  refine ⟨rational_failure,?_⟩
  rintro ⟨q,n,h⟩ hp
  obtain ⟨hu,hx,hn⟩ := h.bad
  exact hn (homogeneous.mp hp _ hx _ hu)

#print axioms dense_lift
#print axioms rational_failure
#print axioms PassAt.density
#print axioms rational_iff
end Qutrit.Exact
