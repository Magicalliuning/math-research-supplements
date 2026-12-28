import BabaiSeressLeakingPeriods
import BabaiSeressPeriodicReturns

/-! # Averaging crossings along short powers with a prescribed marked action -/

namespace BabaiSeressColorPowers

open Equiv Equiv.Perm Finset Function BabaiSeressLayerRepair BabaiSeressLeakingPeriods
  BabaiSeressPeriodicReturns BabaiSeressDiameterTransfer BabaiSeressFivePointAction
  BabaiSeressMarkedKernels
open scoped Classical

variable {X : Type*} [Fintype X]

/-- Periods of equal length can share one averaging variable. Their distinct
lengths sum to at most the size of the domain, even for a permutation of
superpolynomial order. -/
theorem short_orbit_average (g : Perm X) (a b : ℕ) (F : X → X → ℚ) :
    ∃ j≤Fintype.card X, (∑ x, F x ((g^(a+b*j)) x))≤
      ∑ x, mean (minimalPeriod (g : X → X) x) (fun t => F x ((g^(a+b*t)) x)) := by
  classical
  let p (x : X) := minimalPeriod (g : X → X) x
  let Q := univ.image p
  let π (x : X) : ↥Q := ⟨p x,mem_image_of_mem _ (mem_univ _)⟩
  let fiber (q : ↥Q) := univ.filter fun x => π x=q
  let obs (x : X) (j : ℕ) := F x ((g^(a+b*j)) x)
  let row (q : ↥Q) (j : ℕ) := ∑ x ∈ fiber q, obs x j
  have periodic (x : X) : x ∈ periodicPts (g : X → X) := by
    rw [injective_iff_periodicPts_eq_univ.mp g.injective]; trivial
  have present (q : ↥Q) : ∃ x, π x=q := by
    obtain ⟨x,_,h⟩ := mem_image.mp q.2
    exact ⟨x,Subtype.ext h⟩
  have positive (q : ↥Q) : 0<q.val := by
    obtain ⟨x,rfl⟩ := present q
    exact minimalPeriod_pos_of_mem_periodicPts (periodic x)
  have same (x : X) (i : ℕ) : p ((g^i) x)=p x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ',mul_apply]; exact (minimalPeriod_apply (periodic _)).trans ih
  have size (q : ↥Q) : q.val≤(fiber q).card := by
    obtain ⟨x,rfl⟩ := present q
    let f (i : Fin (p x)) : ↥(fiber (π x)) :=
      ⟨(g^i.val) x,mem_filter.mpr ⟨mem_univ _,Subtype.ext (same _ _)⟩⟩
    have inj : Injective f := by
      intro i k eq
      have h : (g^i.val) x=(g^k.val) x := congrArg Subtype.val eq
      rw [Perm.coe_pow,Perm.coe_pow] at h
      exact Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt k.isLt h)
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f inj
  have masses : Fintype.card X=∑ q, (fiber q).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have per (q : ↥Q) (j : ℕ) : row q (j+q.val)=row q j := by
    apply sum_congr rfl
    intro x hx
    have pq : p x=q.val := congrArg Subtype.val (mem_filter.mp hx).2
    have ret : (g^(b*q.val)) x=x := by
      rw [Perm.coe_pow]; apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
      exact pq ▸ dvd_mul_left _ _
    simp only [obs,Nat.mul_add,pow_add,mul_apply,ret]
  have summed (u : X → ℚ) : (∑ q, ∑ x ∈ fiber q, u x)=∑ x, u x :=
    sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  have avg (q : ↥Q) : mean q.val (row q)=∑ x ∈ fiber q, mean (p x) (obs x) := by
    unfold mean row
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro x hx
    rw [show p x=q.val from congrArg Subtype.val (mem_filter.mp hx).2]
  obtain ⟨j,jc,h⟩ := short_shift univ Subtype.val positive row per
  refine ⟨j,jc.trans ((sum_le_sum (fun q _ => size q)).trans_eq masses.symm),?_⟩
  simp only [avg] at h
  exact (summed (fun x => obs x j)) ▸ (summed (fun x => mean (p x) (obs x))) ▸ h

/-- All omitted colors form a single class. The value zero denotes that class
when the selected colors are nonzero. -/
def selected (Q : Finset ℕ) (i : ℕ) := if i∈Q then i else 0

theorem crosses_selected (Q : Finset ℕ) (nz : 0∉Q) (i j : ℕ) :
    selected Q i≠selected Q j ↔ i≠j ∧ (i∈Q ∨ j∈Q) := by
  by_cases hi : i∈Q <;> by_cases hj : j∈Q
  · simp [selected,hi,hj]
  · have ne : i≠j := fun eq => hj (eq ▸ hi)
    have ni : i≠0 := fun eq => nz (eq ▸ hi)
    simp [selected,hi,hj,ne,ni]
  · have ne : i≠j := fun eq => hi (eq.symm ▸ hj)
    have nj : 0≠j := fun eq => nz (eq.symm ▸ hj)
    simp [selected,hi,hj,ne,nj]
  · simp [selected,hi,hj]

noncomputable def meanCrossings (r : X → ℕ) (g : Perm X) (a b : ℕ) : ℚ :=
  ∑ x, mean (minimalPeriod (g : X → X) x)
    (fun t => if r ((g^(a+b*t)) x)=r x then 0 else 1)

variable [DecidableEq X]

/-- The second word may be replaced by a power congruent to one on the
marks. Its length is controlled by the degree, even if its order is large. -/
theorem seed_of_mean_crossings (v : Fin 5 ↪ X) (d h : marked v) {S : Set (Alt X)}
    {K R p : ℕ} (pos : 0<R) (dc : Short S K (action v d)) (hc : Short S K (action v h))
    (gen : Subgroup.closure ({label v d,label v h} : Set Mark)=⊤) (cycle : label v h^p=1)
    (r : X → ℕ) (Q : Finset ℕ) (some : Q.Nonempty)
    (legit : ∀ q ∈ Q, q≤R ∧ ¬orderOf (label v d) ∣ q)
    (stable : ∀ x, r ((action v d).val x)=r x)
    (period : ∀ x, r x∈Q → minimalPeriod ((action v d).val : X → X) x ∣ r x) :
    let c := selected Q ∘ r
    ∃ z : marked v, label v z≠1 ∧ action v z≠1 ∧
      Short S ((K*(1+p*Fintype.card X)*R)*comparisons Q.card) (action v z) ∧
      ((action v z).val.support.card : ℚ)≤(univ.filter fun x => r x∉Q).card+
        (comparisons Q.card : ℚ)*meanCrossings c (action v h).val 1 p := by
  classical
  let c := selected Q ∘ r
  have nz : 0∉Q := fun h0 => (legit 0 h0).2 (dvd_zero _)
  have picked (x : X) : c x∈Q ↔ r x∈Q := by
    by_cases hx : r x∈Q <;> simp [c,selected,hx,nz]
  obtain ⟨j,jc,good⟩ := short_orbit_average (action v h).val 1 p
    (fun x y => if c y=c x then 0 else 1)
  let t := 1+p*j
  have labelpow : label v (h^t)=label v h := by simp [t,map_pow,pow_add,pow_mul,cycle]
  have cap : t≤1+p*Fintype.card X := Nat.add_le_add_left (Nat.mul_le_mul_left p jc) 1
  have cost (i : ℕ) : Short S (K*i) (action v h^i) := by
    induction i with
    | zero => intro x; simp
    | succ i ih => simpa only [pow_succ,Nat.mul_succ] using short_mul ih hc
  obtain ⟨z,mark,ne,bound,small⟩ := seed_of_crossings v d (h^t) pos
    (short_mono (Nat.le_mul_of_pos_right K (by omega : 0<1+p*Fintype.card X)) dc)
    (by rw [map_pow]; exact short_mono (Nat.mul_le_mul_left K cap) (cost t))
    (by rwa [labelpow]) c Q some legit (fun x => congrArg (selected Q) (stable x)) (by
      intro x hq
      have hx := (picked x).mp hq
      simpa [c,selected,hx] using period x hx)
  have err : ((crossings c (action v (h^t)).val).card : ℚ) ≤ meanCrossings c (action v h).val 1 p := by
    rw [map_pow,Subgroup.coe_pow]
    simpa only [crossings,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      ite_not,t,meanCrossings] using good
  simp only [picked] at small
  exact ⟨z,mark,ne,bound,(show ((action v z).val.support.card : ℚ)≤
    (univ.filter fun x => r x∉Q).card+(comparisons Q.card : ℚ)*(crossings c (action v (h^t)).val).card
      by exact_mod_cast small).trans (by gcongr)⟩

end BabaiSeressColorPowers

#print axioms BabaiSeressColorPowers.short_orbit_average
#print axioms BabaiSeressColorPowers.crosses_selected
#print axioms BabaiSeressColorPowers.seed_of_mean_crossings
