import CubicWitness
/-! Exact limits of scalar constraints imposed on two separate candidate
lists. The pair is not asserted to have a joint matrix realization. -/
noncomputable section
namespace Qutrit.Cubic
open Qutrit.TailSix Qutrit.U126

def first : Spec := fun i =>
  if i.val = 0 then -43/100 else if i.val = 1 then -25/100 else
  if i.val = 2 then -24/100 else if i.val = 8 then 52/100 else 28/100

def second : Spec := fun i =>
  if i.val = 0 then -21/1000 else if i.val ≤ 4 then 0 else if i.val = 5 then 2/1000
  else if i.val = 6 then 15/1000 else if i.val = 7 then 21/1000 else 983/1000

theorem first_laws : ScalarLaws first := by
  have hs : Monotone first := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i; fin_cases i <;> norm_num [first]
  refine ⟨hs,?_,?_,?_,?_⟩
  · norm_num [total,first,Fin.sum_univ_succ]
  · norm_num [squareSum,first,Fin.sum_univ_succ]
  · norm_num [negPart,first]
  · have he : tailLoss first = 49/100 := by norm_num [tailLoss,tailWeight,first,negPart,Fin.sum_univ_succ]
    intro b
    rw [he,show -first 0 = 43/100 by norm_num [first]]
    linarith [sq_nonneg (86*b-49)]

theorem second_laws : ScalarLaws second := by
  have hs : Monotone second := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i; fin_cases i <;> norm_num [second]
  refine ⟨hs,?_,?_,?_,?_⟩
  · norm_num [total,second,Fin.sum_univ_succ]
  · norm_num [squareSum,second,Fin.sum_univ_succ]
  · norm_num [negPart,second]
  · have he : tailLoss second = 0 := by
      norm_num [tailLoss,tailWeight,second,negPart,Fin.sum_univ_succ]
    intro b
    rw [he,show -second 0 = 21/1000 by norm_num [second]]
    linarith [sq_nonneg b]

theorem exact_lists :
    ScalarLaws first ∧ ScalarLaws second ∧
    squareSum first = 4837/5000 ∧ squareSum second = squareSum first ∧
    floor3 (squareSum first) < cubeSum first + cubeSum second ∧
    first 2 < 0 ∧ 2*(-first 0)*(-first 1) < -first 2 ∧
    1 < score3 (-first 0) (-first 1) (-first 2) := by
  refine ⟨first_laws,second_laws,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [total,squareSum,cubeSum,first,second,Fin.sum_univ_succ,floor3,score3]

theorem extra_cap : first 8 * (1-first 8) ≥ (-first 0)^2+(-first 1)^2 ∧
    second 8 * (1-second 8) ≥ (-second 0)^2+(-second 1)^2 := by
  norm_num [first,second]

#print axioms exact_lists
#print axioms extra_cap
end Qutrit.Cubic

namespace Qutrit.Cubic
open Qutrit.TailSix Qutrit.U126

/-- The trace cube of the *same* partial transpose must be used.
The partner here is merely a second ordered scalar list. -/
theorem separate_lists :
    (∃ w z, ScalarLaws w ∧ ScalarLaws z ∧ squareSum w = squareSum z ∧
      floor3 (squareSum w) < cubeSum w + cubeSum z ∧
      ∃ a b d, b ≤ a ∧ d ≤ b ∧ 0 < d ∧ Feasible (triple a b d) ∧ price (triple a b d) w < 0) := by
  obtain ⟨hfirst,hsecond,_,he,hc,_,hgate,hscore⟩ := exact_lists
  obtain ⟨a,b,d,ha,hb,hd,hdet,hp⟩ :=
    selected (m:=-first 0) (n:=-first 1) (l:=-first 2)
      (by norm_num [first]) (by norm_num [first]) (by norm_num [first]) hgate hscore
  refine ⟨first,second,hfirst,hsecond,he.symm,hc,a,b,d,ha,hb,hd,
    (triple_test ha hb hd.le).mpr hdet.le,?_⟩
  rw [triple_price,hfirst.2.1]
  linarith

/-- An explicit upper bound on the first list paired against the partial
transpose of a pure state in the associated Schmidt-ordered test. -/
theorem product_bound (p q r : ℝ) (hn : p^2+q^2+r^2=1) :
    (52*p^2+28*q^2+28*r^2+71*p*q+53*p*r+52*q*r)/100 ≤ 971/1000 := by
  have h2 := sq_nonneg r
  have ha : 0 ≤ 451*p^2+691*q^2+691*r^2-710*p*q-530*p*r-520*q*r := by
    have hs : (451*p-355*q-265*r)^2 +
        ((451*691-355^2)*q-(451*260+355*265)*r)^2/(451*691-355^2) +
        ((451*691-265^2) - (451*260+355*265)^2/(451*691-355^2))*r^2 =
        451*(451*p^2+691*q^2+691*r^2-710*p*q-530*p*r-520*q*r) := by ring
    have hp : (0 : ℝ) ≤ (451*691-265^2) - (451*260+355*265)^2/(451*691-355^2) := by norm_num
    have hh : 0 ≤ (451*p-355*q-265*r)^2 +
        ((451*691-355^2)*q-(451*260+355*265)*r)^2/(451*691-355^2) +
        ((451*691-265^2) - (451*260+355*265)^2/(451*691-355^2))*r^2 :=
      add_nonneg (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num)))
        (mul_nonneg hp h2)
    linarith only [hh,hs]
  linarith

#print axioms separate_lists
#print axioms product_bound
end Qutrit.Cubic
