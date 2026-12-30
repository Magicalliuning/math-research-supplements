import ListDual
import Spectral

/-! Exact two-triple alternative in the spectral formulation of the
two-qutrit problem. The quantifiers over the complex frame and the
product-vector tests remain in force. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace Qutrit.CommonList

def prefixFee (w : Spec) : Fees := fun i => -∑ j, step i j * w j

theorem prefix_formula (w : Spec) (i : Fin 8) :
    prefixFee w i = -∑ j ∈ Finset.univ.filter (fun j : Fin 9 => j.val ≤ i.val), w j := by
  simp [prefixFee,step,Finset.sum_filter]

def Actual (V : Frame) (w : Spec) : Prop :=
  Unitary V ∧ Monotone w ∧ (∑ i, w i) = 1 ∧ Block V w

theorem prefix_price (x : Spec) {w : Spec} (h : (∑ i, w i) = 1) :
    ∑ i, x i * w i = x 8 - bill (prefixFee w) x := by
  calc
    _ = ∑ i, fromGaps (x 8) (gaps x) i * w i := by rw [fromGaps_gaps]
    _ = _ := by
      simp only [fromGaps,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,
        Finset.sum_apply,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,h,
        bill,prefixFee,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add]
      congr 1
      simp only [Finset.sum_mul,Finset.mul_sum,gaps,mul_assoc]
      exact Finset.sum_comm

/-- The two triples can depend on the witness. They do not depend on
the gap, the APPT spectrum or its multiplicities within the mask. -/
theorem mask_iff (S : Mask) :
    OnFace (usesGaps S) ↔ ∀ (V : Frame) (w : Spec), Actual V w → prefixFee w ∈ Envelope S := by
  constructor
  · intro h V w ha
    apply (exact_dual S _).mp
    intro x hx hm
    have hp := (spectral_iff hx).mp (h x hx hm) V w ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
    rwa [prefix_price x ha.2.2.1,sub_nonneg] at hp
  · intro h x hx hm
    apply (spectral_iff hx).mpr
    intro V w hv hw ht hb
    rw [prefix_price x ht,sub_nonneg]
    exact envelope_valid (h V w ⟨hv,hw,ht,hb⟩) x hx hm

theorem full_iff :
    Problem ↔ ∀ (V : Frame) (w : Spec), Actual V w →
      ∃ p : Param, both p = 1 ∧ (∀ j, 0 ≤ p.1 j ∧ 0 ≤ p.2 j) ∧
        ∀ i, prefixFee w i ≤ score p i := by
  have he : Problem ↔ OnFace (usesGaps Set.univ) := by
    rw [homogeneous]
    exact ⟨fun h x hx _ => h x hx, fun h x hx => h x hx (fun _ hi => (hi trivial).elim)⟩
  simp_rw [he,mask_iff,← exact_dual,valid_univ,all_gaps]

theorem tied_iff :
    OnFace (fun x => x 5 = x 6) ↔
      ∀ (V : Frame) (w : Spec), Actual V w →
        ∃ p : Triple, mass p = 1 ∧ (∀ j, 0 ≤ p j) ∧
          ∀ i : Fin 8, i ≠ 5 → prefixFee w i ≤ charge 5 6 p i := by
  let S : Mask := {i | i ≠ 5}
  have hS : (5 : Fin 8) ∉ S := fun h => h rfl
  have he : (fun x : Spec => x 5 = x 6) = usesGaps S := by
    funext x
    apply propext
    constructor
    · intro h i hi
      have heq : i = 5 := by by_contra hne; exact hi hne
      subst i
      change x 5 - x 6 = 0
      exact sub_eq_zero.mpr h
    · intro h
      exact sub_eq_zero.mp (show x 5 - x 6 = 0 from h 5 hS)
  rw [he,mask_iff]
  simp_rw [← exact_dual,absent_sixth S hS]
  rfl

/-- A failed joint certificate for an actual witness returns a
trace-normalized APPT spectrum with the requested ties. Its orientation
in the same frame fails separability with a strict negative pairing. -/
theorem return_orbit {S : Mask} {V : Frame} {w : Spec} (ha : Actual V w)
    (h : prefixFee w ∉ Envelope S) :
    ∃ y : Spec, Feasible y ∧ (∑ i, y i) = 1 ∧ usesGaps S y ∧ 0 < y 8 ∧
      (∑ i, y i * w i) < 0 ∧ ¬ Sep (orbit V y) := by
  obtain ⟨x,hx,hm,h8,hbad⟩ := return_spectrum h
  have ht : 0 < ∑ i, x i := Finset.sum_pos' (fun i _ => hx.2.1 i)
    ⟨8,Finset.mem_univ _,h8⟩
  let c := (∑ i, x i)⁻¹
  have hc : 0 < c := inv_pos.mpr ht
  have hn : (∑ i, (c • x) i * w i) < 0 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    exact mul_neg_of_pos_of_neg hc (by rw [prefix_price x ha.2.2.1]; exact sub_neg.mpr hbad)
  refine ⟨c • x, hx.scale hc.le, ?_, ?_, mul_pos hc h8, hn, returns_bad ha.1 ha.2.2.2 hn⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ ht.ne'
  · intro i hi
    change c * x i.castSucc - c * x i.succ = 0
    rw [← mul_sub, show x i.castSucc - x i.succ = 0 from hm i hi, mul_zero]

#print axioms prefix_price
#print axioms mask_iff
#print axioms full_iff
#print axioms tied_iff
#print axioms return_orbit
end Qutrit.CommonList
