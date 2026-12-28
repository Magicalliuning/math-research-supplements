import FieldMinor
import FieldGeometry
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

open Low
def lowR (k : ℕ) (X Q : Op) : Low → RF
  | spectral => fun a => pointG (rowPT X) (den k) (cut k) (cut k) (diagv a)
  | minor D =>
      if lastOnly k D then fun a => ipR a a*minorReal X Q (lift3 lastVec) D
      else fun a => minorReal X Q a D
  | fixed i j => fun a =>
      ipR a a * mixedP X Q (uni i.1) (uni i.2) (uni j.1) (uni j.2) bare
  | vary i p => fun a => mixedP X Q (uni i.1) (uni i.2) (lift3 p.x) (lyR p a) bare

def highR (X Q : Op) (t : High) : RF :=
  fun a => mixedP X Q (lift3 t.1.x) (lyR t.1 a) (lift3 t.1.x) (lyR t.1 a) t.2

theorem low_hom (k : ℕ) (X Q : Op) (t : Low) : Hom 2 (lowR k X Q t) := by
  cases t with
  | spectral => exact point_hom _ _ _ _
  | minor D =>
    rw [lowR]
    split
    · exact Hom.norm.right _
    · exact minor_hom X Q D
  | fixed i j => exact Hom.norm.right _
  | vary i p =>
    exact mixed_hom (n:=0) (m:=1) X Q (uni i.1) (lift3 p.x)
      (fun _ => uni i.2) (lyR p) bare (fun _ => Hom.const _) (ly_hom p)

theorem high_hom (X Q : Op) (t : High) : Hom 4 (highR X Q t) :=
  mixed_hom X Q _ _ (lyR t.1) (lyR t.1) t.2 (ly_hom t.1) (ly_hom t.1)
variable {k : ℕ} {X Q : Op} {a : Shape}
theorem low_pos (h : EdgeTest k X Q a) (t : Low) (ht : lowOK t) : 0 ≤ lowR k X Q t a := by
  cases t with
  | spectral =>
    change 0 ≤ pointG (rowPT X) (den k) (cut k) (cut k) (diagv a)
    rw [eig_zero h.eigen (by rw [threshold,mul_div_cancel₀ _ (step_pos _).ne'])]
  | minor D =>
    have hg := Dgood_of (D:=D) ht
    rw [lowR]
    split
    next hh =>
      rw [lastOnly,decide_eq_true_eq] at hh
      exact mul_nonneg (ip_nn _) (minor_pos _ h.herm h.prod hg (last_aligned a D hh.2))
    next => exact minor_pos _ h.herm h.prod hg (aligned_refl _ D)
  | fixed i j =>
    rw [lowOK,decide_eq_true_eq] at ht
    exact mul_nonneg (ip_nn _) (mixed_pos _ h.herm h.prod (basis_perp ht.1 a) (basis_perp ht.2 a) _)
  | vary i p =>
    rw [lowOK,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact mixed_pos _ h.herm h.prod (basis_perp ht.1 a) (ly_perp ht.2 a) _
theorem high_pos (h : EdgeTest k X Q a) (t : High) (ht : orthoZ t.1) : 0 ≤ highR X Q t a :=
  mixed_pos _ h.herm h.prod (ly_perp ht _) (ly_perp ht _) _

theorem low_cast (k : ℕ) (X Q : Op) (b : Z3) (t : Low) :
    valF X Q (lowForm k (den k) (cut k) b t) = lowR k X Q t (lift3 b) := by
  cases t with
  | spectral => exact spec_ok _ _ _ _
  | minor D =>
    rw [lowForm,lowR]
    split
    · rw [val_times,minor_cast,show dotZ b b=dot3 b b from rfl,cast_dot]
      rfl
    · rw [minor_cast]
  | fixed i j =>
    rw [lowForm,lowR,val_times,pairF_cast,show dotZ b b=dot3 b b from rfl,cast_dot]
    rfl
  | vary i p => rw [lowForm,lowR,pairF_cast,ly_cast]; rfl
theorem high_cast (X Q : Op) (b : Z3) (t : High) :
    valF X Q (highForm b t) = highR X Q t (lift3 b) := by
  rw [highForm,pairF_cast,ly_cast,highR]

end
end Wave.SOS

#print axioms Wave.SOS.low_pos
#print axioms Wave.SOS.high_pos
#print axioms Wave.SOS.low_cast
