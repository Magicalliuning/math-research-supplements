import BabaiSeressForkCover

/-! # Short commutators from local return averages in an arithmetic progression -/

namespace BabaiSeressPeriodicReturns

open Finset Equiv Equiv.Perm Function BabaiSeressDiameterTransfer BabaiSeressSquareSurgery
open scoped Classical

def mean (L : ℕ) (f : ℕ → ℚ) : ℚ := (∑ v ∈ range L, f v)/L

private theorem shifted {L : ℕ} {f : ℕ → ℚ} (per : ∀ j, f (j+L)=f j) (j : ℕ) :
    mean L (fun v => f (j+v))=mean L f := by
  unfold mean
  congr 1
  induction j with
  | zero => simp
  | succ j ih =>
    have a := sum_range_succ (fun v => f (j+v)) L
    have b := sum_range_succ' (fun v => f (j+v)) L
    simp only [Nat.add_zero,per] at a b
    have eq := b.symm.trans a
    rw [←ih]; simpa only [Nat.succ_add,Nat.add_succ] using add_right_cancel eq

private theorem pick {L : ℕ} (pos : 0<L) (f : ℕ → ℚ) :
    ∃ v<L, f v ≤ mean L f := by
  by_contra! bad
  have lt := sum_lt_sum_of_nonempty (s := range L) (by simpa using pos.ne')
    (fun v hv => bad v (mem_range.mp hv))
  simp only [sum_const,card_range,nsmul_eq_mul,mean] at lt
  have nz : (L:ℚ)≠0 := by positivity
  rw [mul_comm (L:ℚ),div_mul_cancel₀ _ nz] at lt
  exact lt_irrefl _ lt

/-- The observables may have different periods and take different values.
One common shift attains their summed mean within the sum of their periods. -/
theorem short_shift {I : Type*} (s : Finset I) (L : I → ℕ) (pos : ∀ i, 0<L i)
    (f : I → ℕ → ℚ) (per : ∀ i j, f i (j+L i)=f i j) :
    ∃ j≤∑ i ∈ s, L i, (∑ i ∈ s, f i j)≤∑ i ∈ s, mean (L i) (f i) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert a s ha ih =>
    let F (i : I) (j : ℕ) := mean (L a) (fun v => f i (j+v))
    have periodic (i j) : F i (j+L i)=F i j := by
      unfold F; congr 1; funext v; rw [Nat.add_right_comm,per]
    have avg (i) : mean (L i) (F i)=mean (L i) (f i) := by
      unfold mean F mean
      rw [←sum_div,sum_comm]
      have row (v : ℕ) : (∑ x ∈ range (L i), f i (x+v))=∑ x ∈ range (L i), f i x := by
        have h := shifted (per i) v
        unfold mean at h
        exact (div_left_inj' (by exact_mod_cast (pos i).ne' : (L i:ℚ)≠0)).mp (by simpa only [Nat.add_comm v] using h)
      simp only [row,sum_const,card_range,nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast (pos a).ne')]
    obtain ⟨j,jc,good⟩ := ih F periodic
    let score (v : ℕ) := ∑ i ∈ insert a s, f i (j+v)
    have total : mean (L a) score=mean (L a) (f a)+∑ i ∈ s, F i j := by
      simp only [score,mean,sum_insert ha,sum_add_distrib,add_div,F]
      congr 1
      · exact shifted (per a) j
      · rw [sum_comm,sum_div]
    obtain ⟨v,vc,win⟩ := pick (pos a) score
    refine ⟨j+v,by rw [sum_insert ha]; omega,?_⟩
    rw [total] at win
    simp only [avg] at good
    exact win.trans (by rw [sum_insert ha]; exact add_le_add le_rfl good)

variable {X : Type*} [Fintype X] [DecidableEq X]

private noncomputable def localPeriod (d u : Perm X) (x : X) :=
  (minimalPeriod (d : X → X) x).lcm (minimalPeriod (d : X → X) (u x))

/-- Mean number of disagreements when the exponent ranges over one local
period at each input point. No global permutation order enters this cost. -/
noncomputable def returnErrors (d u : Perm X) (start step : ℕ) : ℚ :=
  ∑ x, mean (localPeriod d u x) (fun j =>
    if (d^(start+step*j)) (u x)=u ((d^(start+step*j)) x) then 0 else 1)

/-- Some exponent in the same progression achieves the local mean. -/
theorem short_return (d u : Perm X) (start step : ℕ) :
    ∃ j≤Fintype.card X^3,
      (distance ((d^(start+step*j))*u) (u*(d^(start+step*j))) : ℚ)≤returnErrors d u start step := by
  classical
  let L := localPeriod d u
  let obs (x : X) (j : ℕ) : ℚ := if (d^(start+step*j)) (u x)=u ((d^(start+step*j)) x) then 0 else 1
  have test (y : X) (e : ℕ) : minimalPeriod (d : X → X) y ∣ e ↔ (d^e) y=y := by
    rw [←isPeriodicPt_iff_minimalPeriod_dvd,Perm.coe_pow]; rfl
  have pos (x : X) : 0 < minimalPeriod (d : X → X) x :=
    Nat.pos_of_dvd_of_pos ((test x _).mpr (by rw [pow_orderOf_eq_one]; rfl)) (orderOf_pos d)
  have per (x : X) (j : ℕ) : obs x (j+L x)=obs x j := by
    have hit (y : X) (dv : minimalPeriod (d : X → X) y ∣ L x) :
        (d^(start+step*(j+L x))) y=(d^(start+step*j)) y := by
      rw [Nat.mul_add,←Nat.add_assoc,pow_add,mul_apply,(test y _).mp (dvd_mul_of_dvd_right dv step)]
    change (if _ then _ else _)=(if _ then _ else _)
    rw [hit (u x) (Nat.dvd_lcm_right ..),hit x (Nat.dvd_lcm_left ..)]
  obtain ⟨j,bound,win⟩ := short_shift univ L (fun x => Nat.lcm_pos (pos _) (pos _)) obs per
  have point (x : X) : L x≤Fintype.card X*Fintype.card X := by
    exact (Nat.lcm_le_mul (pos x) (pos (u x))).trans
      (Nat.mul_le_mul minimalPeriod_le_card minimalPeriod_le_card)
  have cap := sum_le_sum (s := univ) (fun x _ => point x)
  refine ⟨j,bound.trans (cap.trans_eq (by simp; ring)),?_⟩
  rw [distance_eq_card_filter,card_filter]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,mul_apply,ite_not]
  exact win

/-- A prescribed noncommuting action forces every comparison in the chosen
progression to give a nonidentity word. -/
theorem marked_return_word {M : Type*} (v : M ↪ X) (a b : Perm M) {start p : ℕ}
    (cycle : b^p=1) (apart : ¬Commute (b^start) a) {S : Set (alternatingGroup X)}
    (d u : alternatingGroup X) {D U : ℕ} (dc : Short S D d) (uc : Short S U u)
    (dp : ∀ i, d.val (v i)=v (b i)) (up : ∀ i, u.val (v i)=v (a i)) :
    ∃ w : alternatingGroup X, w≠1 ∧ Short S (2*U+2*((start+p*Fintype.card X^3)*D)) w ∧
      ((w.val.support.card : ℕ) : ℚ) ≤ returnErrors d.val u.val start p := by
  obtain ⟨j,jc,win⟩ := short_return d.val u.val start p
  let e := start+p*j
  let f := d^e*u
  let h := u*d^e
  have action (t : ℕ) (i : M) : (d^t).val (v i)=v ((b^t) i) := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih => simpa only [pow_succ,Subgroup.coe_mul,mul_apply,dp] using ih (b i)
  have cycle' : b^e=b^start := by simp [e,pow_add,pow_mul,cycle]
  have ne : f≠h := by
    intro eq; apply apart; change (b^start)*a=a*(b^start)
    ext1 i; apply v.injective
    have same := congrArg (fun z : alternatingGroup X => z.val (v i)) eq
    change (d^e).val (u.val (v i))=u.val ((d^e).val (v i)) at same
    simpa only [up,action,cycle',mul_apply] using same
  have powCost (t : ℕ) : Short S (t*D) (d^t) := by
    induction t with
    | zero => intro x; simp
    | succ t ih => simpa only [pow_succ,Nat.succ_mul] using short_mul ih dc
  have cost := short_mul (short_inv (short_mul (powCost e) uc)) (short_mul uc (powCost e))
  refine ⟨f⁻¹*h,fun eq => ne (inv_mul_eq_one.mp eq),short_mono ?_ cost,win⟩
  have upper := Nat.mul_le_mul_right D (Nat.add_le_add_left (Nat.mul_le_mul_left p jc) start)
  change e*D+U+(U+e*D)≤_; dsimp [e]; omega

/-- A bound on the average for one pair gives a polynomial diameter, uniformly
in the polynomially bounded start and step and in both ambient permutation orders. -/
theorem diameter_of_marked_returns (A B : ℕ) : ∃ C : ℕ, ∀ n : ℕ, 6≤n →
    ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S=⊤ →
    ∀ {M : Type} (v : M ↪ Fin n) (a b : Perm M) (start p : ℕ),
    start≤n^A → p≤n^A → b^p=1 → ¬Commute (b^start) a →
    ∀ d u : alternatingGroup (Fin n), Short S (n^B) d → Short S (n^B) u →
    (∀ i, d.val (v i)=v (b i)) → (∀ i, u.val (v i)=v (a i)) →
    4*returnErrors d.val u.val start p≤(n:ℚ) →
    (BabaiSeressConjectures.cayleyGraph S).diam≤n^C := by
  obtain ⟨C,finish⟩ := BabaiSeressBlockDiameter.uniform_seed_diameter.{0} (B+(A+4))
  refine ⟨C,fun n large S gen M v a b start p sc bound bp apart d u dc uc dp up low => ?_⟩
  obtain ⟨w,non,raw,small⟩ := marked_return_word v a b bp apart d u dc uc dp up
  have cap : 4*w.val.support.card ≤ n := by
    exact_mod_cast (show 4*(w.val.support.card:ℚ)≤n from (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℚ)≤4)).trans low)
  have cost : Short S (n^(B+(A+4))) w := by
    apply short_mono _ raw
    rw [Fintype.card_fin,pow_add n B]
    have pp := Nat.mul_le_mul_right (n^3) bound
    have fac : 2+2*(start+p*n^3)≤n^(A+4) := by
      have posA : 1≤n^A := Nat.pow_pos (by omega)
      have pos3 : 1≤n^3 := Nat.pow_pos (by omega)
      have inc : n^A≤n^A*n^3 := Nat.le_mul_of_pos_right _ pos3
      have grow := Nat.mul_le_mul_right (n^A*n^3) large
      rw [pow_add n A 4]
      nlinarith only [posA,sc,pp,inc,grow]
    calc
      _ = n^B*(2+2*(start+p*n^3)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ fac
  simpa using (finish (Fin n) S gen (by simp; omega) w non (by simpa using cost) (Or.inl (by simpa using cap)))

end BabaiSeressPeriodicReturns

#print axioms BabaiSeressPeriodicReturns.short_shift
#print axioms BabaiSeressPeriodicReturns.short_return
#print axioms BabaiSeressPeriodicReturns.marked_return_word
#print axioms BabaiSeressPeriodicReturns.diameter_of_marked_returns
