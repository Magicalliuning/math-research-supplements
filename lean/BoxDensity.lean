import BoxRule
import Orbit
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Interval
open Wave.Witness Wave.Edge Wave.Mom Wave.Cube Wave.SOS
noncomputable section

def floorD (k : ℕ) := (price k - 1)/scaleD k
def ceilD (k : ℕ) := price k/scaleD k

/-- Closed, inclusive bounds in the Loewner order. -/
def InRange (lo hi : ℝ) (X : Op) :=
  (X-lo • (1:Op)).PosSemidef ∧ (hi • (1:Op)-X).PosSemidef

def EntireOrbit (X : Op) :=
  (∀ U : Op, Uᴴ*U=1 → (PPT (U*X*Uᴴ) ↔ Sep (U*X*Uᴴ))) ∧
  (Absolutely PPT X ↔ Absolutely Sep X)

theorem EntireOrbit.at_id {X : Op} (h : EntireOrbit X) : PPT X ↔ Sep X := by
  simpa using h.1 1 (by simp)

theorem InRange.push {l u : ℝ} {X U : Op} (h : InRange l u X) (hu : Uᴴ*U=1) :
    InRange l u (U*X*Uᴴ) := by
  have hv : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  have a := h.1.mul_mul_conjTranspose_same U
  have b := h.2.mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,hv] at a b
  exact ⟨a,b⟩

theorem lift_effect {k : ℕ} {X : Op} (h : Valid k) (ht : X.trace=1)
    (hb : InRange (floorD k) (ceilD k) X) :
    Effect k (price k • (1:Op)-scaleD k • X) := by
  have hd := scaleD_pos h
  have h1 : (1:Op).trace = 9 := by rw [trace_one,Fintype.card_prod,Fintype.card_fin]; norm_num
  have l := hb.1.smul hd.le
  have u := hb.2.smul hd.le
  rw [smul_sub,smul_smul,floorD,mul_div_cancel₀ _ hd.ne'] at l
  rw [smul_sub,smul_smul,ceilD,mul_div_cancel₀ _ hd.ne'] at u
  refine ⟨u,?_,?_⟩
  · have e : (1:Op)-(price k • (1:Op)-scaleD k • X) =
        scaleD k • X-(price k-1) • (1:Op) := by module
    rw [e]; exact l
  · rw [trace_sub,trace_smul,trace_smul,h1,ht,Complex.real_smul,Complex.real_smul]
    unfold scaleD
    push_cast
    ring

theorem in_range {k : ℕ} (hk : Valid k) (ha : Rule k) {X : Op} (ht : X.trace=1)
    (hb : InRange (floorD k) (ceilD k) X) (hp : PPT X) : Sep X := by
  have hd := scaleD_pos hk
  have hr := lift_effect hk ht hb
  have e : target k (price k • (1:Op)-scaleD k • X)=scaleD k • X := by
    unfold target
    abel
  have hs := ha hr (by rw [e]; exact ppt_scale hd.le hp)
  rw [e] at hs
  have z := Sep.scale (inv_pos.mpr hd).le hs
  rwa [smul_smul,inv_mul_cancel₀ hd.ne',one_smul] at z

theorem all_in_range {k : ℕ} (hk : Valid k) (ha : Rule k) {X : Op} (ht : X.trace=1)
    (hb : InRange (floorD k) (ceilD k) X) : EntireOrbit X := by
  have g (U : Op) (hu : Uᴴ*U=1) : PPT (U*X*Uᴴ) ↔ Sep (U*X*Uᴴ) := by
    refine ⟨in_range hk ha ?_ (hb.push hu),sep_ppt⟩
    rw [trace_mul_cycle,hu,one_mul,ht]
  exact ⟨g,⟨fun h U hu => (g U hu).mp (h U hu),fun h U hu => (g U hu).mpr (h U hu)⟩⟩

end
end Wave.Interval
#print axioms Wave.Interval.lift_effect
#print axioms Wave.Interval.in_range
#print axioms Wave.Interval.all_in_range

