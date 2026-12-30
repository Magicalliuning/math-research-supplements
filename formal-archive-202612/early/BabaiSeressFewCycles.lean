import BabaiSeressInvariantSets

/-! # 用任意固定阈值控制同一短词的循环总数 -/

namespace BabaiSeressFewCycles

open Equiv Equiv.Perm Finset Function BabaiSeressIsolatedCycles BabaiSeressInvariantSets
  BabaiSeressDiameterTransfer
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- With k=B!, every nontrivial cycle length at most B divides k. For each such
length there are at most k cycles. Longer cycles cost at least B points apiece. -/
theorem cycles_of_few_invariant_sets (p : Perm X) (B : ℕ)
    (few : (univ.filter (fun A : Set.powersetCard X B.factorial => p • A=A)).card≤1) :
    B*p.cycleFactorsFinset.card≤Fintype.card X+B^2*B.factorial := by
  classical
  let C := p.cycleFactorsFinset
  let small := C.filter (fun c => c.support.card≤B)
  let A (i : ℕ) := C.filter (fun c => c.support.card=i+1)
  have count (i : ℕ) (hi : i ∈ range B) : (A i).card≤B.factorial := by
    have dv : i+1 ∣ B.factorial := Nat.dvd_factorial (by omega) (by simpa using hi)
    have eq : B.factorial/(i+1)*(i+1)=B.factorial := Nat.div_mul_cancel dv
    let Good (l : ℕ) := (univ.filter (fun A : Set.powersetCard X l => p • A=A)).card≤1
    have good : Good (B.factorial/(i+1)*(i+1)) := (congrArg Good eq).mpr few
    have pos : 0<B.factorial/(i+1) := Nat.div_pos (Nat.le_of_dvd B.factorial_pos dv) (by omega)
    exact (cycle_count_le (p := p) pos (Nat.succ_pos i) good).trans (Nat.div_le_self ..)
  have cover : small ⊆ (range B).biUnion A := by
    intro c hc
    obtain ⟨cf,limit⟩ := mem_filter.mp hc
    have two := (mem_cycleFactorsFinset_iff.mp cf).1.two_le_card_support
    exact mem_biUnion.mpr ⟨c.support.card-1,mem_range.mpr (by omega),mem_filter.mpr ⟨cf,by omega⟩⟩
  have smallCount : small.card≤B*B.factorial := calc
    _ ≤ ((range B).biUnion A).card := card_le_card cover
    _ ≤ ∑ i ∈ range B, (A i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range B, B.factorial := sum_le_sum count
    _ = _ := by simp
  have total : (∑ c ∈ C, c.support.card)≤Fintype.card X := by
    rw [← card_biUnion (fun a ha b hb ne => (p.cycleFactorsFinset_pairwise_disjoint ha hb ne).disjoint_support)]
    exact card_le_univ _
  have cost (c : Perm X) (_hc : c ∈ C) : B≤c.support.card+(if c.support.card≤B then B else 0) := by split_ifs <;> omega
  have all := sum_le_sum cost
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at all
  change C.card*B≤_+small.card*B at all
  have surcharge := Nat.mul_le_mul_right B smallCount
  rw [show B*B.factorial*B=B^2*B.factorial by ring] at surcharge
  change B*C.card≤_
  rw [Nat.mul_comm B C.card]
  omega

/-- The word is polynomially short for each fixed B and each fixed number of
pins. The threshold can be chosen before the degree or generating set. -/
theorem short_prescribed_few_cycles {P : Type*} [Fintype P] {S : Set (alternatingGroup X)}
    (gen : Subgroup.closure S=⊤) (v : P ↪ X) (σ : Perm P) (B : ℕ)
    (room : Fintype.card P+B.factorial+2≤Fintype.card X) :
    ∃ (g : alternatingGroup X) (p : Perm (Rest v)),
      Short S (Fintype.card X^Fintype.card P+2*Fintype.card X^(Fintype.card P+3*B.factorial)) g ∧
      (∀ i, g.val (v i)=v (σ i)) ∧ (∀ x : Rest v, g.val x=(p x).val) ∧
      B*p.cycleFactorsFinset.card≤Fintype.card (Rest v)+B^2*B.factorial := by
  obtain ⟨g,p,cost,pin,rest,few⟩ := prescribed_few_invariant_sets gen v σ B.factorial room
  exact ⟨g,p,cost,pin,rest,cycles_of_few_invariant_sets p B few⟩

/-- Distinct short cycles contribute distinct invariant subsets to the simultaneous
count. Every remaining cycle moves at least k points. -/
theorem cycles_of_simultaneous_count (p : Perm X) (k : ℕ)
    (few : (univ.filter (fun z : Σ i : Fin k, Set.powersetCard X (i.val+1) => p • z.2=z.2)).card≤2*k) :
    k*p.cycleFactorsFinset.card≤Fintype.card X+2*k^2 := by
  classical
  let C := p.cycleFactorsFinset
  let small := C.filter (fun c => c.support.card≤k)
  let Y := Σ i : Fin k, Set.powersetCard X (i.val+1)
  let hits := univ.filter (fun z : Y => p • z.2=z.2)
  have factor (c : small) : c.val ∈ C := (mem_filter.mp c.2).1
  have two (c : small) := (mem_cycleFactorsFinset_iff.mp (factor c)).1.two_le_card_support
  let index (c : small) : Fin k := ⟨c.val.support.card-1,by have := (mem_filter.mp c.2).2; have := two c; omega⟩
  let A (c : small) : Set.powersetCard X ((index c).val+1) :=
    ⟨c.val.support,by change c.val.support.card=c.val.support.card-1+1; have := two c; omega⟩
  have stable (c : small) : p • A c=A c := by
    apply Set.powersetCard.eq_iff_subset.mpr
    intro x hx
    rw [Set.powersetCard.coe_smul] at hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp hx
    change p y ∈ c.val.support
    rw [← (mem_cycleFactorsFinset_iff.mp (factor c)).2 y hy]
    exact apply_mem_support.mpr hy
  let label (c : small) : hits := ⟨⟨index c,A c⟩,mem_filter.mpr ⟨mem_univ _,stable c⟩⟩
  have inj : Injective label := by
    intro c d eq
    by_contra ne
    have dis := (p.cycleFactorsFinset_pairwise_disjoint (factor c) (factor d) (Subtype.coe_ne_coe.mpr ne)).disjoint_support
    have supp : c.val.support=d.val.support := congrArg (fun h : hits => h.val.2.val) eq
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<c.val.support.card by have := two c; omega)
    exact disjoint_left.mp dis hx (supp ▸ hx)
  have bound : small.card≤2*k := (by simpa using Fintype.card_le_of_injective label inj : small.card≤hits.card).trans few
  have total : (∑ c ∈ C, c.support.card)≤Fintype.card X := by
    rw [← card_biUnion (fun a ha b hb ne => (p.cycleFactorsFinset_pairwise_disjoint ha hb ne).disjoint_support)]
    exact card_le_univ _
  have cost (c : Perm X) (_hc : c ∈ C) : k≤c.support.card+(if c.support.card≤k then k else 0) := by split_ifs <;> omega
  have all := sum_le_sum cost
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] at all
  change C.card*k≤_+small.card*k at all
  have surcharge := Nat.mul_le_mul_right k bound
  rw [show 2*k*k=2*k^2 by ring] at surcharge
  change k*C.card≤_
  rw [Nat.mul_comm k C.card]
  omega

theorem short_prescribed_linear_cycle_bound {P : Type*} [Fintype P] {S : Set (alternatingGroup X)}
    (gen : Subgroup.closure S=⊤) (v : P ↪ X) (σ : Perm P) (k : ℕ)
    (room : Fintype.card P+k+2≤Fintype.card X) :
    ∃ (g : alternatingGroup X) (p : Perm (Rest v)),
      Short S (Fintype.card X^Fintype.card P+Fintype.card X^(Fintype.card P+3*k)) g ∧
      (∀ i, g.val (v i)=v (σ i)) ∧ (∀ x : Rest v, g.val x=(p x).val) ∧
      k*p.cycleFactorsFinset.card≤Fintype.card (Rest v)+2*k^2 := by
  obtain ⟨g,p,cost,pin,rest,few⟩ := prescribed_few_invariant_sizes gen v σ k room
  exact ⟨g,p,cost,pin,rest,cycles_of_simultaneous_count p k few⟩

/-- Any point fixed by the m-th power lies in an invariant subset of size at
most m, namely its orbit. All such orbits occur in the simultaneous count. -/
theorem support_of_small_power (p : Perm X) {m k : ℕ} (pos : 0 < m) (mk : m≤k)
    (few : (univ.filter (fun z : Σ i : Fin k, Set.powersetCard X (i.val+1) => p • z.2=z.2)).card≤2*k) :
    Fintype.card X≤(p^m).support.card+2*k*m := by
  classical
  let Y := Σ i : Fin k, Set.powersetCard X (i.val+1)
  let hits := univ.filter (fun z : Y => p • z.2=z.2)
  let H := hits.filter (fun z => z.1.val+1 ≤ m)
  let fixed := univ.filter (fun x => (p^m) x=x)
  have put (s : Finset X) (nonempty : 0 < s.card) (small : s.card ≤ m)
      (stable : ∀ x ∈ s, p x ∈ s) {x} (inside : x ∈ s) : x ∈ H.biUnion (fun z => z.2.val) := by
    let i : Fin k := ⟨s.card-1,by omega⟩
    let A : Set.powersetCard X (i.val+1) := ⟨s,by change s.card=s.card-1+1; omega⟩
    have eq : p • A=A := by
      apply Set.powersetCard.eq_iff_subset.mpr
      intro y hy
      rw [Set.powersetCard.coe_smul] at hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_smul_finset.mp hy
      exact stable z hz
    exact mem_biUnion.mpr ⟨⟨i,A⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq⟩,by dsimp [i]; omega⟩,inside⟩
  have sub : fixed ⊆ H.biUnion (fun z => z.2.val) := by
    intro x hx
    by_cases px : p x=x
    · apply put {x} (by simp) (by simp; omega) _ (mem_singleton_self _)
      intro y hy; simpa only [mem_singleton.mp hy,mem_singleton] using px
    · let c := p.cycleOf x
      have inside : x ∈ c.support := mem_support_cycleOf_iff.mpr ⟨SameCycle.rfl,mem_support.mpr px⟩
      have dv := ((p.isCycleOn_support_cycleOf x).pow_apply_eq inside).mp (mem_filter.mp hx).2
      apply put c.support (card_pos.mpr ⟨x,inside⟩) (Nat.le_of_dvd pos dv) _ inside
      intro y hy
      have cf : c ∈ p.cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr px)
      rw [← (mem_cycleFactorsFinset_iff.mp cf).2 y hy]
      exact apply_mem_support.mpr hy
  have hc : H.card≤2*k := (card_le_card (filter_subset ..)).trans few
  have count : fixed.card≤2*k*m := calc
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _z ∈ H, m := sum_le_sum (fun z hz => (Set.powersetCard.card_eq z.2).le.trans (mem_filter.mp hz).2)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right m hc
  have partition : fixed.card+(p^m).support.card=Fintype.card X := by
    simpa only [fixed,Perm.support,card_univ] using univ.card_filter_add_card_filter_not (fun x => (p^m) x=x)
  omega

end BabaiSeressFewCycles

#print axioms BabaiSeressFewCycles.short_prescribed_few_cycles

#print axioms BabaiSeressFewCycles.short_prescribed_linear_cycle_bound

#print axioms BabaiSeressFewCycles.support_of_small_power
