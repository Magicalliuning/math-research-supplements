import LexTetra
import Exact

/-!
Integer implementation of the pulling test. Each exchange is multiplied
by the square of its nonzero determinant, so ties are unchanged even if the
tetrahedron orientation is reversed.
-/
open V13.Tet
namespace V13.Partition

def detI (x y z : P) : ℤ := (Face.mk x y z).detZ

theorem detICast (x y z : P) :
    (detI x y z:ℝ) = delta x.vec y.vec z.vec :=
  (Face.weight ⟨x,y,z⟩).symm

theorem coordInt (x y z w : P) :
    cofactor (delta x.vec y.vec z.vec) y.vec z.vec w.vec =
      (detI x y z:ℝ)⁻¹ * (detI w y z:ℝ) := by
  rw [detICast,detICast,detCross w.vec]
  rfl

end V13.Partition

namespace V13.Partition
open V13.Tet
variable {ι : Type} [DecidableEq ι]

def kr (i j : ι) : ℤ := if j=i then 1 else 0

def exchangeI (w : ι → P) (r a b c i j : ι) :=
  let m := detI (w a) (w b) (w c)
  m * (m * (kr i j - kr r j) -
    detI (w i) (w b) (w c) * (kr a j-kr r j) -
    detI (w i) (w c) (w a) * (kr b j-kr r j) -
    detI (w i) (w a) (w b) * (kr c j-kr r j))

theorem krCast (i j : ι) : (kr i j:ℝ) = spike i j := by
  simp [kr,spike,Pi.single_apply]

theorem exchangeCast (w : ι → P) (r a b c i j : ι) (nz : detI (w a) (w b) (w c) ≠ 0) :
    (exchangeI w r a b c i j:ℝ) =
      (detI (w a) (w b) (w c):ℝ)^2 * (spike i - bary (labels w) r a b c i) j := by
  have n : (detI (w a) (w b) (w c):ℝ) ≠ 0 := by exact_mod_cast nz
  have e1 := coordInt (w a) (w b) (w c) (w i)
  have e2 := coordInt (w b) (w c) (w a) (w i)
  have e3 := coordInt (w c) (w a) (w b) (w i)
  have same (x y z : P) : detI y z x = detI x y z := by
    apply Int.cast_injective (α:=ℝ)
    rw [detICast,detICast,rotate x.vec y.vec z.vec]
  rw [rotate,same] at e2
  rw [rotate (w b).vec (w c).vec (w a).vec,rotate,same (w b) (w c) (w a),same] at e3
  simp only [exchangeI,bary,labels,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Int.cast_mul,Int.cast_sub,krCast,e1,e2,e3]
  field_simp
  ring

def noGainI : List ι → (ι → ℤ) → Bool
  | [],_ => true
  | i::l,d => decide (d i ≤ 0) && (decide (d i ≠ 0) || noGainI l d)

omit [DecidableEq ι] in
theorem noGainICast (l : List ι) {d : ι → ℤ} {e : ι → ℝ} {t : ℝ}
    (pos : 0 < t) (eq : ∀ i, (d i:ℝ)=t*e i) :
    noGainI l d = true ↔ noGain l e := by
  induction l with
  | nil => simp [noGainI,noGain]
  | cons i l ih =>
    have non : d i ≤ 0 ↔ e i ≤ 0 := by
      rw [← Int.cast_nonpos (R:=ℝ),eq]
      exact ⟨fun a => nonpos_of_mul_nonpos_right a pos,fun b => mul_nonpos_of_nonneg_of_nonpos pos.le b⟩
    have zero : d i = 0 ↔ e i = 0 := by
      rw [← Int.cast_eq_zero (α:=ℝ),eq,mul_eq_zero]
      simp [pos.ne']
    simp only [noGainI,noGain,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,non,ih,ne_eq,zero]
    tauto

end V13.Partition

namespace V13.Partition
open V13.Tet

variable {ι : Type} [LinearOrder ι] [Fintype ι] {r : ι}

def signedI (w : ι → P) (t : BaseFour r) :=
  detI (w (leg t 0)) (w (leg t 1)) (w (leg t 2))

def keepI (w : ι → P) (t : BaseFour r) : Bool :=
  decide (signedI w t ≠ 0) && decide (∀ i,
    noGainI (r::Finset.univ.sort (· ≤ ·)) (exchangeI w r (leg t 0) (leg t 1) (leg t 2) i) = true)

omit [Fintype ι] in
theorem signedICast (w : ι → P) (t : BaseFour r) :
    (signedI w t:ℝ) = signedWeight (labels w) t := detICast _ _ _

theorem keepI_iff (w : ι → P) (t : BaseFour r) :
    keepI w t = true ↔ selectedFour (labels w) t := by
  have iff : signedI w t = 0 ↔ signedWeight (labels w) t = 0 := by
    rw [← signedICast,Int.cast_eq_zero]
  simp only [keepI,Bool.and_eq_true,decide_eq_true_eq,selectedFour,ne_eq,← iff]
  refine and_congr_right fun nz => forall_congr' fun i => ?_
  exact noGainICast _ (t:=(signedI w t:ℝ)^2)
    (sq_pos_of_ne_zero (by exact_mod_cast nz)) (fun j => exchangeCast w _ _ _ _ i j nz)

end V13.Partition

#print axioms V13.Partition.exchangeCast
#print axioms V13.Partition.keepI_iff
