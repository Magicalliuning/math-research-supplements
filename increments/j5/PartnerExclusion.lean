import PositiveTest
import CubeTail

/-! The strict scalar example in MomentLimit cannot be realized as the
spectrum of any block-positive witness, even with a different partner.
Use the partial-transpose bound together with the cubic inequality. -/
noncomputable section
namespace Qutrit.Cubic

theorem partner_small {z : Spec} (ho : Monotone z) (ht : total z = 1)
    (hp : squareSum z = 4837/5000) (hm : z 8 ≤ 97062/100000) :
    cubeSum z < 91823/100000 := by
  rcases le_total (z 8) (949/1000) with h|h
  · have h1 := upper_cube ho
    rw [hp] at h1
    linarith only [h,h1]
  rcases le_total (z 8) (967/1000) with k|k
  · apply (cover (b:=26/100) (c:=0) ht hp (by norm_num) h k
      (by norm_num) (by norm_num) le_rfl (by norm_num)).trans_lt
    norm_num [envelope]
  rcases le_total (z 8) (97/100) with j|j
  · apply (cover (b:=182/1000) (c:=0) ht hp (by norm_num) k j
      (by norm_num) (by norm_num) le_rfl (by norm_num)).trans_lt
    norm_num [envelope]
  apply (cover (b:=163/1000) (c:=18/1000) ht hp (by norm_num) j hm
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_lt
  norm_num [envelope]

def PartnerTest (w : Spec) : Prop :=
  ∃ z : Spec, Monotone z ∧ total z = 1 ∧ squareSum z = squareSum w ∧
    floor3 (squareSum w) ≤ cubeSum w + cubeSum z ∧
    ∀ r : ℝ, Feasible (reflected w r) → z 8 ≤ r

theorem filter_strict :
    (∃ z : Spec, TailSix.ScalarLaws z ∧ squareSum z = squareSum first ∧
      floor3 (squareSum first) < cubeSum first + cubeSum z) ∧ ¬ PartnerTest first := by
  refine ⟨⟨second,second_laws,exact_lists.2.2.2.1,exact_lists.2.2.2.2.1⟩,?_⟩
  rintro ⟨z,ho,ht,hp,hc,hr⟩
  have hsq := exact_lists.2.2.1
  have hz := partner_small ho ht (hp.trans hsq) (hr _ cap_first)
  have hh : cubeSum first = 141412/1000000 := by
    norm_num [cubeSum,first,Fin.sum_univ_succ]
  rw [hh,hsq,floor3] at hc
  linarith only [hc,hz]

theorem exclude_first (V : Frame) (hv : Unitary V) : ¬ Block V first :=
  fun hb => filter_strict.2 (partner hv first_laws.2.1 hb)

theorem eight_partner :
    DensityQuestion ↔ ∀ x : Spec, Feasible x → Eight x →
      ∀ (V : Frame) (w : Spec), Unitary V → Monotone w → total w = 1 →
      Block V w → PartnerTest w → 0 ≤ ∑ i, x i * w i := by
  rw [density_eight]
  exact ⟨fun h x hx he V w hv ho hw hb _ => h x hx he V w hv ho hw hb,
    fun h x hx he V w hv ho hw hb => h x hx he V w hv ho hw hb (partner hv hw hb)⟩

#check exclude_first
#print axioms partner_small
#print axioms exclude_first
#print axioms filter_strict
#print axioms eight_partner
end Qutrit.Cubic
