import DelacorteFourData
import DelacorteDivisorVariance

/-! Specialization of the divisor variance to a centered 4 × 4 grid. -/
namespace DelacorteFour

def divisors : Finset ℕ := {2,3,4,5,6,7,8}
private def late : Finset ℕ := {9,10,11,12,13,14,15,16}
def multiples (d : ℕ) : Finset I := Finset.univ.filter (fun i => d ∣ i.val+1)
def moment (s : Finset I) (u : I → V) : ℤ :=
  (s.card : ℤ)*(∑ i ∈ s, N (u i)) - N (∑ i ∈ s, u i)
def radial (p : I ≃ I) : ℤ := ∑ i, w i * radius (p i)
def groupPenalty (p : I ≃ I) : ℤ :=
  ∑ d ∈ divisors, (Nat.totient d : ℤ)*N (∑ i ∈ multiples d, v (p i))
private def full (p : I ≃ I) : ℤ :=
  ∑ d ∈ Finset.range 17, (Nat.totient d : ℤ)*moment (multiples d) (fun i => v (p i))

private def coeff (d : ℕ) (i : I) : ℤ :=
  if d ∣ i.val+1 then (Nat.totient d : ℤ)*(multiples d).card else 0
private theorem coefficients : ∀ i : I, ∑ d ∈ divisors, coeff d i = w i := by decide +kernel

private theorem weighted (p : I ≃ I) (d : ℕ) :
    (Nat.totient d : ℤ)*((multiples d).card * ∑ i ∈ multiples d, radius (p i)) =
    ∑ i : I, coeff d i * radius (p i) := by
  rw [← mul_assoc, Finset.mul_sum]
  unfold multiples
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d ∣ i.val+1 <;> simp [coeff,multiples,h]

private theorem active_sum (p : I ≃ I) :
    (∑ d ∈ divisors, (Nat.totient d : ℤ)*moment (multiples d) (fun i => v (p i))) =
      radial p - groupPenalty p := by
  unfold moment groupPenalty radial
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  change (∑ d ∈ divisors, (Nat.totient d : ℤ)*((multiples d).card * ∑ i ∈ multiples d, radius (p i))) = _
  simp_rw [weighted p]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, coefficients]

private theorem full_eq (p : I ≃ I) : full p = 2560 + radial p - groupPenalty p := by
  have one : multiples 1 = Finset.univ := by decide +kernel
  have hU : (∑ i : I, v (p i)) = 0 := (p.sum_comp _).trans all_cells.1
  have hR : (∑ i : I, radius (p i)) = 160 := (p.sum_comp _).trans all_cells.2
  have base : moment (multiples 1) (fun i => v (p i)) = 2560 := by
    rw [one]
    change ((Finset.univ : Finset I).card : ℤ)*(∑ i : I, radius (p i)) - N (∑ i : I, v (p i)) = _
    rw [hR,hU]
    decide +kernel
  have single : ∀ d ∈ late, ∃ i : I, multiples d = {i} := by decide +kernel
  have tail : (∑ d ∈ late, (Nat.totient d : ℤ)*moment (multiples d) (fun i => v (p i))) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨i,hi⟩ := single _ hd
    simp [hi,moment]
  have parts : Finset.range 17 = {0,1} ∪ (divisors ∪ late) := by decide +kernel
  unfold full
  rw [parts, Finset.sum_union (by decide +kernel), Finset.sum_union (by decide +kernel), tail, active_sum]
  simp [base]
  ring

theorem radial_deficit (p : I ≃ I) : (∑ i, slack i (p i)) = 3036 - radial p := by
  unfold slack radial
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, p.sum_comp dualCell, dual_total]

private theorem fst_total (s : Finset I) (u : I → V) : (∑ i ∈ s, u i).1 = ∑ i ∈ s, (u i).1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

private theorem snd_total (s : Finset I) (u : I → V) : (∑ i ∈ s, u i).2 = ∑ i ∈ s, (u i).2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

def ordered (p : I ≃ I) : ℤ :=
  ∑ i : I, ∑ j : I, ((i.val+1).gcd (j.val+1) : ℤ)*N (v (p i)-v (p j))

theorem ordered_formula (p : I ≃ I) : ordered p = 2*(2560 + radial p - groupPenalty p) := by
  rw [← full_eq]
  let u (i : I) := v (p i)
  have hv := DelacorteVariance.divisor_variance (ι := I) Finset.univ
    (fun i => i.val+1) (fun i => (u i).1) (fun i => (u i).2) 16
    (fun i _ => ⟨by omega,by have := i.isLt; omega⟩)
  change (∑ i : I, ∑ j : I, ((i.val+1).gcd (j.val+1) : ℤ)*
    (((u i).1-(u j).1)^2 + ((u i).2-(u j).2)^2)) = _
  rw [hv]
  unfold full
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  change (Nat.totient d : ℤ) * (2 * (((multiples d).card : ℤ)*
    (∑ i ∈ multiples d, N (u i)) - ((∑ i ∈ multiples d, (u i).1)^2 + (∑ i ∈ multiples d, (u i).2)^2))) =
    2*((Nat.totient d : ℤ)*moment (multiples d) u)
  unfold moment
  rw [show N (∑ i ∈ multiples d, u i) = (∑ i ∈ multiples d, (u i).1)^2 + (∑ i ∈ multiples d, (u i).2)^2 by
    rw [N, fst_total, snd_total]]
  ring

private def distance (a b : Cell) : ℕ :=
  ((((a.1 : ℕ) : ℤ)-((b.1 : ℕ) : ℤ))^2 + (((a.2 : ℕ) : ℤ)-((b.2 : ℕ) : ℤ))^2).toNat
private theorem scale : ∀ a b : Cell,
    N (v (finProdFinEquiv a) - v (finProdFinEquiv b)) = 4*(distance a b : ℤ) := by decide +kernel

private theorem reindex (e : Cell ≃ I) (g : Cell → Cell → ℤ) :
    (∑ i : I, ∑ j : I, g (e.symm i) (e.symm j)) = ∑ a : Cell, ∑ b : Cell, g a b := by
  calc
    _ = ∑ i : I, ∑ b : Cell, g (e.symm i) b := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.symm.sum_comp (g (e.symm i))
    _ = _ := e.symm.sum_comp (fun a => ∑ b : Cell, g a b)

/-- Exact comparison of the upstream natural-number score with the centered formula.
The use of division on a natural number only needs its monotonic inequality. -/
theorem score_bound (e : Cell ≃ I) : 4*(OMA.S_oeis_a261177.val 4 (fun a => (e a).val+1) : ℤ)
    ≤ 2560 + radial (e.symm.trans finProdFinEquiv) - groupPenalty (e.symm.trans finProdFinEquiv) := by
  let p : I ≃ I := e.symm.trans finProdFinEquiv
  let g (a b : Cell) : ℕ := ((e a).val+1).gcd ((e b).val+1)*distance a b
  let raw : ℕ := ∑ a : Cell, ∑ b : Cell, g a b
  have ht : ordered p = 4*(raw : ℤ) := by
    rw [show (raw : ℤ) = ∑ a : Cell, ∑ b : Cell, (g a b : ℤ) by simp only [raw, Nat.cast_sum]]
    rw [← reindex e (fun a b => (g a b : ℤ)), Finset.mul_sum]
    unfold ordered
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [g,p,Equiv.trans_apply,Equiv.apply_symm_apply,Nat.cast_mul]
    rw [scale (e.symm i) (e.symm j)]
    ring
  have hh := ordered_formula p
  change 4*(((raw / 2 : ℕ) : ℤ)) ≤ 2560 + radial p - groupPenalty p
  omega

#print axioms score_bound
end DelacorteFour
