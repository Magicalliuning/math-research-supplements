import Products
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Tilt
open Wave.Witness Wave.Edge Wave.Short
noncomputable section

/-- T is the desired individual PPT and separability cutoff, z=T*v is
    the common exchange magnitude. -/
def curve (p : ℕ) (T z : ℝ) : ℝ :=
  if p=4 then 2*z^2-(1-z)*(1+T)
  else if p=5 then z^2-(1-z^2)*(1+T) else z-1

structure Layout (p : ℕ) (T u v : ℝ) : Prop where
  row : p=4 ∨ p=5 ∨ p=6
  pos : 0<T
  range : 0≤u ∧ u≤1/2
  mix : u*(1-u)=v^2
  mag : 0<T*v
  edge : curve p T (T*v)=0

theorem upper_sign {p : ℕ} {r T : ℝ} (h : pairAt p r) (ht : r≤T) :
    0 ≤ curve p T (T/2) := by
  have hT := (at_positive h).le.trans ht
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num [curve]
    rcases ht.eq_or_lt with e|e
    · subst T; linarith only [t4_zero]
    have he := not_le.mp (mt (bound4 hT).mp (not_le.mpr e))
    linarith only [he]
  · norm_num [curve]
    rcases ht.eq_or_lt with e|e
    · subst T; have he := t5_zero; unfold cubic at he; linarith only [he]
    have he := not_le.mp (mt (bound5 hT).mp (not_le.mpr e))
    linarith only [he]
  · norm_num [curve]; linarith only [ht]

theorem make_layout {p : ℕ} {r T : ℝ} (h : pairAt p r) (ht : r≤T) :
    ∃ u v, Layout p T u v := by
  have hT := (at_positive h).trans_le ht
  have hp : p=4 ∨ p=5 ∨ p=6 := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have el : curve p T 0 < 0 := by
    rcases hp with rfl|rfl|rfl <;> norm_num [curve] <;> linarith only [hT]
  have cc : Continuous (curve p T) := by
    change Continuous fun z => curve p T z
    rcases hp with rfl|rfl|rfl <;> norm_num [curve] <;> fun_prop
  obtain ⟨z,⟨hz,htz⟩,he⟩ := intermediate_value_Icc
    (by positivity : (0:ℝ)≤T/2) cc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨el.le,upper_sign h ht⟩)
  have hz' : 0<z := hz.lt_of_ne (by intro f; rw [← f] at he; exact el.ne he)
  let v := z/T
  have hv : 0<v := by unfold v; positivity
  have hv' : v≤1/2 := (div_le_iff₀ hT).mpr (by linarith only [htz])
  have e : T*v=z := mul_div_cancel₀ _ hT.ne'
  have cu : Continuous fun x : ℝ => x*(1-x) := by fun_prop
  have hb : v^2 ∈ Set.Icc ((0:ℝ)*(1-0)) ((1/2:ℝ)*(1-1/2)) := by
    constructor <;> nlinarith only [hv,hv']
  obtain ⟨u,hu,hue⟩ := intermediate_value_Icc
    (by norm_num : (0:ℝ)≤1/2) cu.continuousOn hb
  exact ⟨u,v,hp,hT,hu,hue,by rw [e]; exact hz',by rw [e]; exact he⟩

end
end Wave.Tilt
#print axioms Wave.Tilt.upper_sign
#print axioms Wave.Tilt.make_layout

