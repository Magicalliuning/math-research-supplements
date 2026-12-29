import BoxDecision
import AllFaces
import NearSpectrum
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

theorem all_rules {p : ℕ} {r : ℝ} (h : pairAt p r) : Rule (9-p) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact sound_box4 complete4
  · exact sound_box5 complete5
  · exact sound_box6 complete6

theorem box4 {X : Op} (hx : Density X)
    (hb : ∀ i, hx.1.isHermitian.eigenvalues i ∈ Set.Icc (78077/1102693:ℝ) (178077/1102693)) :
    EntireOrbit X := by
  refine all_in_range (Or.inr (Or.inr rfl)) (sound_box4 complete4) hx.2
    ((range_eigenvalues hx.1.isHermitian).mpr ?_)
  norm_num [floorD,ceilD,scaleD,price,cash] at hb ⊢
  exact hb

theorem box5 {X : Op} (hx : Density X)
    (hb : ∀ i, hx.1.isHermitian.eigenvalues i ∈ Set.Icc (117/2053:ℝ) (317/2053)) :
    EntireOrbit X := by
  refine all_in_range (Or.inr (Or.inl rfl)) (sound_box5 complete5) hx.2
    ((range_eigenvalues hx.1.isHermitian).mpr ?_)
  norm_num [floorD,ceilD,scaleD,price,cash] at hb ⊢
  exact hb

theorem box6 {X : Op} (hx : Density X)
    (hb : ∀ i, hx.1.isHermitian.eigenvalues i ∈ Set.Icc (49999/1049991:ℝ) (149999/1049991)) :
    EntireOrbit X := by
  refine all_in_range (Or.inl rfl) (sound_box6 complete6) hx.2
    ((range_eigenvalues hx.1.isHermitian).mpr ?_)
  norm_num [floorD,ceilD,scaleD,price,cash] at hb ⊢
  exact hb

theorem beyond_cut {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op} (hp : IsProjection p P)
    {t : ℝ} (ht : 0≤t) (hu : t≤stop p) : Sep (1+t • P) ↔ PPT (1+t • P) :=
  before_stop h (all_rules h) hp ht hu

theorem fixed_exact {p : ℕ} {r : ℝ} (h : pairAt p r)
    {P U : Op} {s : Idx → ℝ} {e : Nine ≃ Idx}
    (hp : IsProjection p P) (hs : Sorted (rowPT P) U e s)
    (hb : s (e (Fin.last 8)) ≤ 1-price (9-p)) {t : ℝ} (ht : 0≤t) :
    Sep (1+t • P) ↔ 0 ≤ 1+t*s (e (Fin.last 8)) :=
  least_full h (all_rules h) hp hs hb ht

theorem explicit_tube {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op} (hp : IsProjection p P)
    {t : ℝ} (ht : t ∈ Set.Icc 0 r) {X : Op} (hx : Density X)
    (hd : purity (X-rayState p t P) ≤ (width p)^2) : EntireOrbit X :=
  close_ray h (all_rules h) hp ht hx hd

theorem common_tube {p : ℕ} {r : ℝ} (h : pairAt p r) {P : Op} (hp : IsProjection p P)
    {t : ℝ} (ht : t ∈ Set.Icc 0 r) {X : Op} (hx : Density X)
    (hd : purity (X-rayState p t P) ≤ (21/10^8:ℝ)^2) : EntireOrbit X :=
  explicit_tube h hp ht hx (hd.trans (pow_le_pow_left₀ (by norm_num) (room h).2.2 _))

theorem close_values {p : ℕ} {r : ℝ} (h : pairAt p r) {t : ℝ} (ht : t ∈ Set.Icc 0 r)
    {v : Idx → ℝ} (hv : Density (diagonal fun i => (v i:ℂ)))
    (hd : ∑ i, (v i-Near.values p t i)^2 ≤ (width p)^2) :
    EntireOrbit (diagonal fun i => (v i:ℂ)) := by
  have hp : p=4 ∨ p=5 ∨ p=6 := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  refine explicit_tube h (canonical_projection hp) ht hv ?_
  have hx : rayState p t (Wave.canonical p) = diagonal (fun i => (Near.values p t i:ℂ)) := by
    change raySpectrum p t=_
    rw [spectrum_diagonal]
    congr 1
    funext i
    by_cases f : 3*i.1.val+i.2.val < p <;> simp [Near.values,f]
  rw [hx,Near.diagonal_distance]
  exact hd

end
end Wave.Interval
set_option pp.fullNames true
#print Wave.Interval.EntireOrbit
#print Wave.Interval.stop
#print Wave.Interval.width
#check Wave.Interval.box4
#check Wave.Interval.box5
#check Wave.Interval.box6
#check Wave.Interval.beyond_cut
#check Wave.Interval.fixed_exact
#check Wave.Interval.explicit_tube
#check Wave.Interval.close_values
#print axioms Wave.Interval.sound_box4
#print axioms Wave.Interval.sound_box5
#print axioms Wave.Interval.sound_box6
#print axioms Wave.Interval.box4
#print axioms Wave.Interval.box5
#print axioms Wave.Interval.box6
#print axioms Wave.Interval.beyond_cut
#print axioms Wave.Interval.fixed_exact
#print axioms Wave.Interval.explicit_tube
#print axioms Wave.Interval.common_tube
#print axioms Wave.Interval.close_values

