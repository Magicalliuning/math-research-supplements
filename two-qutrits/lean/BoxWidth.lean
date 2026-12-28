import BoxSpectra
import ExactRank
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

def lower (p : ℕ) (t : ℝ) := 1/(9+(p:ℝ)*t)
def upper (p : ℕ) (t : ℝ) := (1+t)/(9+(p:ℝ)*t)
def stop (p : ℕ) := 1/(price (9-p)-1)
def width (p : ℕ) : ℝ := if p=4 then 21/10^8 else if p=5 then 16/10^7 else 27/10^8

theorem ray_range {p : ℕ} {P : Op} (hp : IsProjection p P) {t : ℝ} (ht : 0≤t) :
    InRange (lower p t) (upper p t) (rayState p t P) := by
  let b := (9+(p:ℝ)*t)⁻¹
  have hb : 0≤b := by unfold b; positivity
  have a : rayState p t P-lower p t • (1:Op) = (b*t) • P := by
    unfold rayState lower b
    rw [one_div]
    module
  have c : upper p t • (1:Op)-rayState p t P = (b*t) • (1-P) := by
    unfold rayState upper b
    rw [div_eq_mul_inv]
    module
  rw [InRange,a,c]
  exact ⟨(project_pos hp.1 hp.2.1).smul (mul_nonneg hb ht),
    (project_pos (isHermitian_one.sub hp.1) (compl_idem hp.2.1)).smul (mul_nonneg hb ht)⟩

theorem endpoints_monotone {p : ℕ} (hp : p≤9) {s t : ℝ} (hs : 0≤s) (ht : s≤t) :
    lower p t ≤ lower p s ∧ upper p s ≤ upper p t := by
  have ht' := hs.trans ht
  have h1 : 0 < 9+(p:ℝ)*s := by positivity
  have h2 : 0 < 9+(p:ℝ)*t := by positivity
  have h3 : (p:ℝ)≤9 := by exact_mod_cast hp
  unfold lower upper
  constructor
  · rw [div_le_div_iff₀ h2 h1]
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) p)]
  · rw [div_le_div_iff₀ h1 h2]
    linarith only [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr ht)]

theorem range_at_stop {p : ℕ} {r : ℝ} (h : pairAt p r) :
    lower p (stop p) = floorD (9-p) ∧ upper p (stop p) = ceilD (9-p) ∧ r < stop p := by
  have h4 := t4_bracket.2
  have h5 := t5_bracket.2
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [stop,price,cash,lower,upper,floorD,ceilD,scaleD] <;> linarith only [h4,h5]

theorem room {p : ℕ} {r : ℝ} (h : pairAt p r) :
    floorD (9-p)+width p ≤ lower p r ∧ upper p r+width p ≤ ceilD (9-p) ∧
    21/10^8 ≤ width p := by
  have hr := at_positive h
  have H : 0 < (9+(p:ℝ)*r) := by positivity
  have h4 := t4_bracket.2
  have h5 := t5_bracket.2
  rw [lower,le_div_iff₀ H,upper,← le_sub_iff_add_le,div_le_iff₀ H]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [width,price,cash,floorD,ceilD,scaleD] <;>
    constructor <;> linarith only [h4,h5]

theorem pq {p : ℕ} {r : ℝ} (h : pairAt p r) : p≤9 ∧ Valid (9-p) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Valid <;> decide

end
end Wave.Interval
#print axioms Wave.Interval.ray_range
#print axioms Wave.Interval.range_at_stop
#print axioms Wave.Interval.room

