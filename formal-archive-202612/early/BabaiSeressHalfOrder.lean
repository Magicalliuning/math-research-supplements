import BabaiSeressElementOrder
import BabaiSeressBlockDiameter

/-!
# 偶数阶短词的循环长度与固定点

阶为 `M` 的置换取 `M/2` 次幂后，恰好固定循环长度的 2 进赋值小于
`v₂(M)` 的点。直径界的指数只依赖预先选定的固定点比例与词长、阶的指数。
-/

namespace BabaiSeressHalfOrder

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressElementOrder
  BabaiSeressBlockDiameter
open scoped Classical

universe u

variable {X : Type u} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem half_fixed_iff (g : Perm X) (even : 2 ∣ orderOf g) (x : X) :
    (g^(orderOf g/2)) x=x ↔
      (Function.minimalPeriod (g : X → X) x).factorization 2 < (orderOf g).factorization 2 := by
  let M := orderOf g
  let r := Function.minimalPeriod (g : X → X) x
  have test (j : ℕ) : r ∣ j ↔ (g^j) x=x := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Equiv.Perm.coe_pow]; rfl
  have dv : r ∣ M := (test M).mpr (by simp [M])
  have mp : 0<M := orderOf_pos g
  have half : 0<M/2 := Nat.div_pos (Nat.le_of_dvd mp even) (by decide)
  have rp : r≠0 := fun eq => mp.ne' (by simpa [eq] using dv)
  have restore : M/2*2=M := Nat.div_mul_cancel even
  change (g^(M/2)) x=x ↔ r.factorization 2 < M.factorization 2
  rw [← test]
  constructor
  · intro divides
    have le := ((Nat.factorization_le_iff_dvd rp half.ne').mpr divides) 2
    have eq : M.factorization 2=(M/2).factorization 2+1 := by
      conv_lhs => rw [← restore]
      simp [Nat.factorization_mul half.ne' (by decide : 2≠0), Nat.prime_two.factorization_self]
    omega
  · intro lt
    by_contra h
    exact lt.ne (valuation_on_moved rp mp.ne' dv h)

private theorem half_word {S : Set (alternatingGroup X)} {B D : ℕ}
    (g : alternatingGroup X) (cost : Short S (Fintype.card X^D) g)
    (cap : orderOf (g : Perm X) ≤ Fintype.card X^B) (even : 2 ∣ orderOf (g : Perm X)) :
    let t := g^(orderOf (g : Perm X)/2)
    t≠1 ∧ t*t=1 ∧ Short S (Fintype.card X^(D+B)) t := by
  let e := orderOf (g : Perm X)/2
  let t := g^e
  have ord : orderOf (t : Perm X)=2 :=
    orderOf_pow_orderOf_div (orderOf_pos (g : Perm X)).ne' even
  have powers (j : ℕ) : Short S (Fintype.card X^D*j) (g^j) := by
    induction j with
    | zero => intro x; simp
    | succ j ih => simpa [Nat.mul_succ,pow_succ] using short_mul ih cost
  refine ⟨fun eq => ?_, ?_, short_mono ?_ (powers e)⟩
  · change t=1 at eq
    simp [eq] at ord
  · apply Subtype.ext
    change (t : Perm X)*(t : Perm X)=1
    rw [← sq, ← ord, pow_orderOf_eq_one]
  · rw [pow_add]
    exact Nat.mul_le_mul_left _ ((Nat.div_le_self ..).trans cap)

private theorem density_of_fixed (p : Perm X) (F : ℕ)
    (mass : Fintype.card X ≤ F*Fintype.card {x : X // p x=x}) :
    F*p.support.card+Fintype.card X ≤ F*Fintype.card X := by
  classical
  have eq : Fintype.card {x : X // p x=x} = p.supportᶜ.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [mem_support]
  have add := card_compl_add_card p.support
  rw [eq] at mass
  calc
    _ ≤ F*p.support.card+F*p.supportᶜ.card := Nat.add_le_add_left mass _
    _ = _ := by rw [← Nat.mul_add, Nat.add_comm, add]

theorem diameter_of_cycle_valuations (F B D : ℕ) (fp : 0<F) :
    ∃ C : ℕ, ∀ (X : Type u) [Fintype X] [DecidableEq X],
    ∀ (S : Set (alternatingGroup X)), Subgroup.closure S=⊤ → 0<Fintype.card X →
    ∀ g : alternatingGroup X, Short S (Fintype.card X^D) g →
    orderOf (g : Perm X) ≤ Fintype.card X^B → 2 ∣ orderOf (g : Perm X) →
    Fintype.card X ≤ F*(univ.filter fun x : X =>
      (Function.minimalPeriod (g.val : X → X) x).factorization 2 <
        (orderOf g.val).factorization 2).card →
    (BabaiSeressConjectures.cayleyGraph S).diam ≤ Fintype.card X^C := by
  classical
  obtain ⟨C, valid⟩ := uniform_density_diameter.{u} F (D+B) fp
  refine ⟨C,?_⟩
  intro X _ _ S gen pos g cost cap even mass
  obtain ⟨ne,inv,tc⟩ := half_word g cost cap even
  apply valid X S gen pos _ ne tc (Or.inr ⟨inv, ?_⟩)
  apply density_of_fixed
  rw [Fintype.card_subtype]
  simpa only [SubgroupClass.coe_pow, half_fixed_iff g.val even] using mass

/-- Each selected odd fiber contains a fixed point or a point leaving that fiber. -/
theorem odd_fiber_bound {Y : Type*} [DecidableEq Y] (t : Perm X) (inv : t*t=1)
    (π : X → Y) (A : Finset Y) (odd : ∀ y ∈ A, Odd (Fintype.card {x : X // π x=y})) :
    A.card ≤ Fintype.card {x : X // t x=x} +
      (univ.filter fun x : X => π x ∈ A ∧ π (t x)≠π x).card := by
  classical
  have back (x : X) : t (t x)=x := congrArg (fun p : Perm X => p x) inv
  have get (y : A) : ∃ x : X, π x=y.val ∧ (t x=x ∨ π (t x)≠π x) := by
    by_contra! bad
    let Z := {x : X // π x=y.val}
    let f (z : Z) : Z := ⟨t z.val, ((bad z.val z.2).2).trans z.2⟩
    let p : Perm Z := ⟨f,f,fun z => Subtype.ext (back z.val),fun z => Subtype.ext (back z.val)⟩
    have square : p^2=1 := by ext z; change t (t z.val)=z.val; exact back _
    have all : p.support=univ := by
      ext z
      simpa only [mem_support,mem_univ,iff_true] using
        (fun h : p z=z => (bad z.val z.2).1 (congrArg Subtype.val h))
    have pairs := two_dvd_card_support square
    rw [all,card_univ] at pairs
    obtain ⟨k,hk⟩ := odd y.val y.2
    change 2 ∣ Fintype.card {x : X // π x=y.val} at pairs
    omega
  choose point fiber witness using get
  let fixed := univ.filter (fun x : X => t x=x)
  let exits := univ.filter (fun x : X => π x ∈ A ∧ π (t x)≠π x)
  let select (y : A) : ↥(fixed ∪ exits) := ⟨point y,by
    rcases witness y with fix|exit
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fix⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fiber y ▸ y.2,exit⟩)⟩
  have inj : Function.Injective select := by
    intro i j eq
    exact Subtype.ext ((fiber i).symm.trans ((congrArg π (congrArg Subtype.val eq)).trans (fiber j)))
  have counted := Fintype.card_le_of_injective select inj
  simp only [Fintype.card_coe] at counted
  rw [Fintype.card_subtype]
  exact counted.trans (card_union_le fixed exits)

/-- The odd fibers need not all be invariant. The error budget counts individual
points crossing a selected fiber boundary under the half-order power. -/
theorem diameter_of_odd_fibers (F B D : ℕ) (fp : 0<F) :
    ∃ C : ℕ, ∀ (X : Type u) [Fintype X] [DecidableEq X],
    ∀ (S : Set (alternatingGroup X)), Subgroup.closure S=⊤ → 0<Fintype.card X →
    ∀ g : alternatingGroup X, Short S (Fintype.card X^D) g →
    orderOf g.val ≤ Fintype.card X^B → 2 ∣ orderOf g.val →
    ∀ (Y : Type*) [DecidableEq Y] (π : X → Y) (A : Finset Y),
    (∀ y ∈ A, Odd (Fintype.card {x : X // π x=y})) →
    Fintype.card X + F*(univ.filter fun x : X =>
      π x ∈ A ∧ π ((g.val^(orderOf g.val/2)) x)≠π x).card ≤ F*A.card →
    (BabaiSeressConjectures.cayleyGraph S).diam ≤ Fintype.card X^C := by
  obtain ⟨C, valid⟩ := uniform_density_diameter.{u} F (D+B) fp
  refine ⟨C,?_⟩
  intro X _ _ S gen pos g cost cap even Y _ π A odd budget
  obtain ⟨ne,inv,tc⟩ := half_word g cost cap even
  apply valid X S gen pos _ ne tc (Or.inr ⟨inv, ?_⟩)
  apply density_of_fixed
  have bound := Nat.mul_le_mul_left F (odd_fiber_bound _ (congrArg Subtype.val inv) π A odd)
  rw [Nat.mul_add] at bound
  exact Nat.le_of_add_le_add_right (budget.trans bound)

omit [Fintype X] [DecidableEq X] in
private theorem stays_in_fiber {Y : Type*} (g : Perm X) (π : X → Y) (y : Y)
    (stable : ∀ x, π x=y → π (g x)=y) (j : ℕ) (x : X) (hx : π x=y) :
    π ((g^j) x)=y := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [pow_succ',mul_apply]; exact stable _ ih

omit [DecidableEq X] in
/-- On an invariant fiber of size at most `K`, every point is fixed by the
factorial power. The permutation on the rest of `X` is unrestricted. -/
private theorem factorial_fixes_fiber {Y : Type*} [DecidableEq Y] (g : Perm X) (π : X → Y)
    (y : Y) {K : ℕ} (size : Fintype.card {x : X // π x=y}≤K)
    (stable : ∀ x, π x=y → π (g x)=y) (x : X) (hx : π x=y) : (g^K.factorial) x=x := by
  let Z := {x : X // π x=y}
  let f (z : Z) : Z := ⟨g z.val,stable z.val z.2⟩
  let z : Z := ⟨x,hx⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (g.injective (congrArg Subtype.val h))
  have pos := Function.minimalPeriod_pos_of_mem_periodicPts (f := f) (x := z) (by
    rw [Function.injective_iff_periodicPts_eq_univ.mp inj]; exact Set.mem_univ _)
  have period := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
    (Nat.dvd_factorial pos (Function.minimalPeriod_le_card.trans size))
  have link : Function.Semiconj (Subtype.val : Z → X) f (g : X → X) := fun _ => rfl
  rw [Equiv.Perm.coe_pow]
  exact ((link.iterate_right K.factorial) z).symm.trans (congrArg Subtype.val period)

/-- A short element of even order suffices when at least three quarters of
the points belong to invariant odd fibers of bounded size. No bound on its
global order is assumed. -/
theorem diameter_of_bounded_odd_blocks (K D : ℕ) (kp : 0<K) :
    ∃ C : ℕ, ∀ (X : Type u) [Fintype X] [DecidableEq X],
    ∀ (S : Set (alternatingGroup X)), Subgroup.closure S=⊤ → K≤Fintype.card X →
    ∀ g : alternatingGroup X, Short S (Fintype.card X^D) g → 2 ∣ orderOf g.val →
    ∀ (Y : Type*) [DecidableEq Y] (π : X → Y) (A : Finset Y),
    (∀ y ∈ A, Odd (Fintype.card {x : X // π x=y}) ∧ Fintype.card {x : X // π x=y}≤K) →
    (∀ x, π x ∈ A → π (g.val x)=π x) →
    4*(univ.filter fun x : X => π x ∉ A).card≤Fintype.card X →
    (BabaiSeressConjectures.cayleyGraph S).diam ≤ Fintype.card X^C := by
  classical
  obtain ⟨C,valid⟩ := uniform_density_diameter.{u} (2*K) (D+K) (by omega)
  refine ⟨C,?_⟩
  intro X _ _ S gen kn g cost even Y _ π A fibers stable outside
  let n := Fintype.card X
  let E := K.factorial
  have cap : E≤n^K := K.factorial_le_pow.trans (Nat.pow_le_pow_left kn _)
  have stays (y : Y) (hy : y ∈ A) (x : X) (h : π x=y) : π (g.val x)=y :=
    (stable x (h ▸ hy)).trans h
  by_cases eq : g.val^E=1
  · have ord := (orderOf_le_of_pow_eq_one (Nat.factorial_pos _) eq).trans cap
    obtain ⟨ne,inv,tc⟩ := half_word g cost ord even
    apply valid X S gen (kp.trans_le kn) _ ne tc (Or.inr ⟨inv, ?_⟩)
    apply density_of_fixed
    let t := g.val^(orderOf g.val/2)
    have exits : (univ.filter fun x : X => π x ∈ A ∧ π (t x)≠π x)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hy,bad⟩ := (mem_filter.mp hx).2
      exact bad (stays_in_fiber g.val π (π x) (stays _ hy) _ x rfl)
    have fixed := odd_fiber_bound t (congrArg Subtype.val inv) π A (fun y hy => (fibers y hy).1)
    rw [exits,card_empty,Nat.add_zero] at fixed
    let inside := univ.filter (fun x : X => π x ∈ A)
    have parts := (univ : Finset X).card_filter_add_card_filter_not (fun x => π x ∈ A)
    rw [card_univ] at parts
    have count : inside.card≤K*A.card := by
      calc
        _ = ∑ y ∈ A, (inside.filter fun x => π x=y).card :=
          card_eq_sum_card_fiberwise (fun x hx => (mem_filter.mp hx).2)
        _ ≤ ∑ _y ∈ A, K := sum_le_sum fun y hy => by
          have inc : (inside.filter fun x => π x=y) ⊆ univ.filter (fun x => π x=y) :=
            fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
          exact (card_le_card inc).trans (by simpa [Fintype.card_subtype] using (fibers y hy).2)
        _ = _ := by simp [mul_comm]
    change inside.card+_=Fintype.card X at parts
    calc
      _ ≤ 2*inside.card := by omega
      _ ≤ 2*(K*Fintype.card {x : X // t x=x}) :=
        Nat.mul_le_mul_left _ (count.trans (Nat.mul_le_mul_left _ fixed))
      _ = _ := by rw [← Nat.mul_assoc]; rfl
  · have sub : (g.val^E).support ⊆ univ.filter (fun x : X => π x ∉ A) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,fun ha => mem_support.mp hx
        (factorial_fixes_fiber g.val π (π x) (fibers _ ha).2 (stays _ ha) x rfl)⟩
    have powers (j : ℕ) : Short S (n^D*j) (g^j) := by
      induction j with
      | zero => intro x; simp
      | succ j ih => simpa [Nat.mul_succ,pow_succ] using short_mul ih cost
    apply valid X S gen (kp.trans_le kn) (g^E) (fun h => eq (congrArg Subtype.val h))
      (short_mono (by rw [pow_add]; exact Nat.mul_le_mul_left _ cap) (powers E))
      (Or.inl ((Nat.mul_le_mul_left 4 (card_le_card sub)).trans outside))

end BabaiSeressHalfOrder

#print axioms BabaiSeressHalfOrder.half_fixed_iff
#print axioms BabaiSeressHalfOrder.diameter_of_cycle_valuations
#print axioms BabaiSeressHalfOrder.odd_fiber_bound
#print axioms BabaiSeressHalfOrder.diameter_of_odd_fibers
#print axioms BabaiSeressHalfOrder.diameter_of_bounded_odd_blocks
