import NearCritical
import AllFaces
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Near
open Wave.Witness Wave.Edge Wave.Contact
noncomputable section

theorem around4 : ∃ δ : ℝ, 0<δ ∧ Around 4 t4 δ :=
  segment_gap (Or.inl ⟨rfl,rfl⟩) faces4 sep4_endpoint
theorem around5 : ∃ δ : ℝ, 0<δ ∧ Around 5 t5 δ :=
  segment_gap (Or.inr (Or.inl ⟨rfl,rfl⟩)) faces5 sep5_endpoint
theorem around6 : ∃ δ : ℝ, 0<δ ∧ Around 6 2 δ :=
  segment_gap (Or.inr (Or.inr ⟨rfl,rfl⟩)) faces6 sep6_endpoint

theorem Around.smaller {p : ℕ} {r b c : ℝ} (h : Around p r b)
    (hc : 0≤c) (hl : c≤b) : Around p r c :=
  fun P t hp ht X hx hd => h P t hp ht X hx (hd.trans_le (pow_le_pow_left₀ hc hl _))

/-- One common positive radius about all three closed segments. Each PPT
    conjugate in these neighbourhoods is separable, including for spectra
    with no repeated eigenvalues. This is an existence result for the radius. -/
theorem spectral_neighbourhood : ∃ δ : ℝ, 0<δ ∧ ∀ (p : ℕ) (r : ℝ), pairAt p r → Around p r δ := by
  obtain ⟨a,ha,A⟩ := around4
  obtain ⟨b,hb,B⟩ := around5
  obtain ⟨c,hc,C⟩ := around6
  let d := min a (min b c)
  have hd : 0<d := lt_min ha (lt_min hb hc)
  refine ⟨d,hd,?_⟩
  rintro p r (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact A.smaller hd.le (min_le_left _ _)
  · exact B.smaller hd.le ((min_le_right _ _).trans (min_le_left _ _))
  · exact C.smaller hd.le ((min_le_right _ _).trans (min_le_right _ _))

theorem diagonal_distance (v w : Idx → ℝ) :
    purity (diagonal (fun i => (v i:ℂ)) - diagonal (fun i => (w i:ℂ))) =
       ∑ i, (v i-w i)^2 := by
  have e : diagonal (fun i => (v i:ℂ)) - diagonal (fun i => (w i:ℂ)) =
      diagonal (fun i => ((v i-w i:ℝ):ℂ)) := by
    ext i j
    by_cases h : i=j
    · subst j; simp
    · simp [h]
  rw [purity,e,Matrix.diagonal_mul_diagonal,trace_diagonal,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [sq,Complex.mul_re]

def values (p : ℕ) (t : ℝ) (i : Idx) : ℝ :=
  if 3*i.1.val+i.2.val < p then (1+t)/(9+(p:ℝ)*t) else 1/(9+(p:ℝ)*t)

theorem nearby_values : ∃ δ : ℝ, 0<δ ∧ ∀ (p : ℕ) (r t : ℝ), pairAt p r →
    t ∈ Set.Icc 0 r → ∀ v : Idx → ℝ,
    Density (diagonal fun i => (v i:ℂ)) → ∑ i, (v i-values p t i)^2 < δ^2 →
    (Absolutely PPT (diagonal fun i => (v i:ℂ)) ↔ Absolutely Sep (diagonal fun i => (v i:ℂ))) := by
  obtain ⟨δ,hd,H⟩ := spectral_neighbourhood
  refine ⟨δ,hd,?_⟩
  intro p r t h ht v hv he
  have hp : p=4 ∨ p=5 ∨ p=6 := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  refine (H p r h _ _ (canonical_projection hp) ht _ hv ?_).2
  have hx : rayState p t (Wave.canonical p) = diagonal (fun i => (values p t i:ℂ)) := by
    change raySpectrum p t=_
    rw [spectrum_diagonal]
    congr 1
    funext i
    by_cases f : 3*i.1.val+i.2.val < p <;> simp [values,f]
  rw [hx,diagonal_distance]
  exact he

end
end Wave.Near

set_option pp.fullNames true
#print Wave.Near.Around
#check Wave.Near.spectral_neighbourhood
#check Wave.Near.nearby_values
#print axioms Wave.Near.near_kernel
#print axioms Wave.Near.strict_trace
#print axioms Wave.Near.segment_gap
#print axioms Wave.Near.around4
#print axioms Wave.Near.around5
#print axioms Wave.Near.around6
#print axioms Wave.Near.spectral_neighbourhood
#print axioms Wave.Near.nearby_values

