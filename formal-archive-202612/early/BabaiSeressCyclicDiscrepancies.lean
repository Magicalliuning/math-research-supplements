import BabaiSeressCyclicTupleSpan
import BabaiSeressPrimeFreeGenerators
import BabaiSeressPowerBarrier

/-! # Realizing sampled cyclic powers as discrepancies with one common base -/

namespace BabaiSeressCyclicDiscrepancies

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressConjugacyProfiles
  BabaiSeressTupleDiscrepancies BabaiSeressCyclicTupleSpan
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev Domain (X : Type*) := Fin 5 ⊕ (Fin 3 × X)
private def cycle : Perm (Fin 5) := swap 0 1*swap 1 2
private def flip : Perm (Fin 5) := swap 0 1*swap 3 4
private def turn : Perm (Fin 3) := finRotate 3

def base (X : Type*) [Fintype X] [DecidableEq X] : Alt (Domain X) :=
  ⟨cycle.sumCongr (prodCongrLeft (fun _ : X => turn)),mem_alternatingGroup.mpr (by
    rw [sign_sumCongr,sign_prodCongrLeft]
    simp [show sign cycle=1 by decide,show sign turn=1 by decide])⟩

private def shift (a : Alt X) (j : Fin 3) : Perm X := ![1,a.val,a.val^2] j
private def speed (a : Alt X) (j : Fin 3) : Perm X := ![a.val,a.val,(a.val^2)⁻¹] j

def lift (a : Alt X) : Alt (Domain X) :=
  ⟨flip.sumCongr (prodCongrRight (shift a)),mem_alternatingGroup.mpr (by
    rw [sign_sumCongr,sign_prodCongrRight,show sign flip=1 by decide,one_mul]
    exact prod_eq_one (fun i _ => by fin_cases i <;> simp [shift,mem_alternatingGroup.mp a.2]))⟩

theorem base_cube : (base X)^3=1 := by
  apply Subtype.ext
  apply Equiv.ext
  rintro (i|⟨j,x⟩)
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl

def word (a : Alt X) := errorWord (base X) ((base X)^4) (lift a)

private theorem mark_action (a : Alt X) (i : Fin 5) :
    (word a).val (.inl i)=.inl (cycle i) := by fin_cases i <;> rfl

private theorem tail_action (a : Alt X) (j : Fin 3) (x : X) :
    (word a).val (.inr (j,x))=.inr (j,speed a j x) := by
  have fourth : (base X)^4=base X := by rw [show 4=3+1 by decide,pow_succ,base_cube,one_mul]
  have diff : shift a (turn j)*(shift a j)⁻¹=speed a j := by
    fin_cases j
    · change a.val*1⁻¹=a.val; simp
    · change a.val^2*a.val⁻¹=a.val; group
    · change 1*(a.val^2)⁻¹=(a.val^2)⁻¹; simp
  unfold word
  rw [fourth]
  change Sum.inr (turn.symm (turn j),shift a (turn j) ((shift a j).symm x))=_
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun y => (Sum.inr (j,y) : Domain X)) (DFunLike.congr_fun diff x)

private theorem mark_pow (a : Alt X) (r : ℕ) (i : Fin 5) :
    ((word a)^r).val (.inl i)=.inl ((cycle^r) i) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => rw [pow_succ,pow_succ cycle,Subgroup.coe_mul,mul_apply,mark_action,ih,mul_apply]

theorem tail_pow (a : Alt X) (r : ℕ) (j : Fin 3) (x : X) :
    ((word a)^r).val (.inr (j,x))=.inr (j,(speed a j^r) x) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => rw [pow_succ,pow_succ (speed a j),Subgroup.coe_mul,mul_apply,tail_action,ih,mul_apply]

theorem sampled (a : Alt X) (t : ℕ) : (word a)^(3*t+1)=word (a^(3*t+1)) := by
  apply Subtype.ext
  apply Equiv.ext
  rintro (i|⟨j,x⟩)
  · rw [mark_pow,mark_action,pow_succ,pow_mul,show cycle^3=1 by decide,one_pow,one_mul]
  · rw [tail_pow,tail_action]
    have powers (e : ℕ) : speed a j^e=speed (a^e) j := by
      fin_cases j
      · rfl
      · rfl
      · change (a.val^2)⁻¹^e=( (a.val^e)^2 )⁻¹
        rw [inv_pow,←pow_mul,←pow_mul,Nat.mul_comm 2]
    rw [powers]

theorem marked_target : (word (1 : Alt X)).val.support.card=3 := by
  let pins : Fin 5 ↪ Domain X := ⟨Sum.inl,Sum.inl_injective⟩
  have eq : (word (1 : Alt X)).val.support=cycle.support.map pins := by
    ext v
    cases v with
    | inl i =>
      rw [mem_support,mark_action,mem_map]
      change Sum.inl (β := Fin 3 × X) (cycle i)≠.inl i ↔ _
      constructor
      · exact fun h => ⟨i,mem_support.mpr (fun eq => h (congrArg Sum.inl eq)),rfl⟩
      · rintro ⟨j,hj,h⟩
        obtain rfl := Sum.inl.inj h
        exact fun eq => mem_support.mp hj (Sum.inl.inj eq)
    | inr q =>
      rcases q with ⟨j,x⟩
      have still : speed (1 : Alt X) j=1 := by fin_cases j <;> simp [speed]
      rw [mem_support,tail_action,still,mem_map]
      simp [pins]
  rw [eq,card_map]
  decide

/-- Using the conjugator itself recovers the target on this entire family.
The obstruction below applies specifically to products of discrepancies. -/
theorem parent_commutator (a : Alt X) :
    lift a*word a*(lift a)⁻¹*(word a)⁻¹=word (1 : Alt X) := by
  have step : lift a*word a=word (1 : Alt X)*word a*lift a := by
    apply Subtype.ext
    apply Equiv.ext
    rintro (i|⟨j,x⟩)
    · have liftMark (y : Fin 5) : (lift a).val (.inl y)=.inl (flip y) := rfl
      simp only [Subgroup.coe_mul,mul_apply,mark_action,liftMark]
      fin_cases i <;> rfl
    · have liftTail (y : X) : (lift a).val (.inr (j,y))=.inr (j,shift a j y) := rfl
      have still : speed (1 : Alt X) j=1 := by fin_cases j <;> simp [speed]
      have comm : shift a j*speed a j=speed a j*shift a j := by
        fin_cases j
        · change 1*a.val=a.val*1; simp
        · rfl
        · change a.val^2*(a.val^2)⁻¹=(a.val^2)⁻¹*a.val^2; group
      simp only [Subgroup.coe_mul,mul_apply,tail_action,liftTail,still,one_apply]
      exact congrArg (fun y => (Sum.inr (j,y) : Domain X)) (DFunLike.congr_fun comm x)
  rw [step]
  group

theorem parent_cost {S : Set (Alt (Domain X))} {D L : ℕ} (a : Alt X)
    (dc : Short S D (base X)) (hc : Short S L (lift a)) : Short S (4*D+6*L) (word (1 : Alt X)) := by
  have wc : Short S (D+(L+D+L)) (word a) := by
    unfold word errorWord
    rw [show 4=3+1 by decide,pow_succ,base_cube,one_mul]
    exact short_mul (short_inv dc) (short_mul (short_mul hc dc) (short_inv hc))
  rw [←parent_commutator a]
  exact short_mono (by omega) (short_mul (short_mul (short_mul hc wc) (short_inv hc)) (short_inv wc))

/-- The same integral certificate holds on every ordered `k`-tuple and all
terms are actual discrepancies. The conjugation on the five pins is fixed. -/
theorem target_power (a : Alt X) (free : ¬3∣orderOf a) :
    ∃ t : ℕ, (word a)^(3*t+1)=word (1 : Alt X) := by
  let q := orderOf a
  have rem : q%3=1 ∨ q%3=2 := by change ¬3∣q at free; omega
  have square : (q*q)%3=1 := by rw [Nat.mul_mod]; rcases rem with h|h <;> rw [h]
  have e : 3*((q*q)/3)+1=q*q := by omega
  have kill : a^(q*q)=1 := by rw [pow_mul,pow_orderOf_eq_one,one_pow]
  exact ⟨(q*q)/3,by rw [sampled,e,kill]⟩

theorem exact_tuple_certificate (a : Alt X) (k : ℕ) (free : ¬3∣orderOf a) :
    ∃ c : Fin (Fintype.card (Fin k → Domain X)) → ℤ,
      (∑ i, c i • tupleGraph ℤ k (word (a^(3*i.val+1))))=tupleGraph ℤ k (word (1 : Alt X)) := by
  obtain ⟨t,target⟩ := target_power a free
  obtain ⟨c,eq⟩ := progression_span (word a) k 3 t
  rw [target] at eq
  simp only [sampled] at eq
  exact ⟨c,eq⟩

private theorem support_lower (a : Alt X) (e : ℕ) (odd : Odd (orderOf a)) :
    3*(a.val^e).support.card≤((word a)^e).val.support.card := by
  let b := a.val^e
  have evenFree : Odd (orderOf a.val) := by simpa only [Subgroup.orderOf_coe] using odd
  have cop : Nat.Coprime 2 (orderOf b) := (evenFree.of_dvd_nat (orderOf_pow_dvd e)).coprime_two_left
  obtain ⟨m,back⟩ := exists_pow_eq_self_of_coprime (x := b) cop
  have inc := support_pow_le (b^2) m
  rw [back] at inc
  have moved (j : Fin 3) (x : b.support) : x.val∈(speed a j^e).support := by
    fin_cases j
    · exact x.property
    · exact x.property
    · change x.val∈((a.val^2)⁻¹^e).support
      rw [inv_pow,support_inv,←pow_mul,Nat.mul_comm 2,pow_mul]
      exact inc x.property
  let slot (q : Fin 3 × b.support) : ((word a)^e).val.support :=
    ⟨.inr (q.1,q.2.val),mem_support.mpr (by
      rw [tail_pow]
      intro eq
      exact mem_support.mp (moved q.1 q.2) (congrArg Prod.snd (Sum.inr.inj eq)))⟩
  have inj : Function.Injective slot := by
    intro i j eq
    have p := Sum.inr.inj (congrArg Subtype.val eq)
    exact Prod.ext (congrArg (fun q : Fin 3 × X => q.1) p)
      (Subtype.ext (congrArg (fun q : Fin 3 × X => q.2) p))
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,b] using Fintype.card_le_of_injective slot inj

private theorem abs_support {Y : Type*} [Fintype Y] [DecidableEq Y] (g : Alt Y) (e : ℤ) :
    (g^e).val.support=(g^e.natAbs).val.support := by
  cases e with
  | ofNat => rfl
  | negSucc j => simp [zpow_negSucc,Int.natAbs]

/-- For any fixed tuple order and polynomial length budget, an integral
certificate can consist entirely of powers whose short signed products move
more than three quarters of the domain. This concerns the sampled discrepancies. -/
theorem polynomial_obstruction (k D N : ℕ) :
    ∃ n : ℕ, N≤n ∧ ∃ a : Alt (Fin n), (¬3∣orderOf a) ∧
      (∃ c : Fin (Fintype.card (Fin k → Domain (Fin n))) → ℤ,
        (∑ i, c i • tupleGraph ℤ k (word (a^(3*i.val+1))))=tupleGraph ℤ k (word (1 : Alt (Fin n)))) ∧
      (word (1 : Alt (Fin n))).val.support.card=3 ∧
      ∀ L : List (Alt (Domain (Fin n))), L.length≤(5+3*n)^D →
        (∀ b∈L, ∃ j<Fintype.card (Fin k → Domain (Fin n)),
          b=word (a^(3*j+1)) ∨ b=(word (a^(3*j+1)))⁻¹) →
        L.prod≠1 → 3*(5+3*n)<4*L.prod.val.support.card := by
  classical
  obtain ⟨n,large,g,odd,_,few⟩ := BabaiSeressPowerBarrier.polynomial_powers_few_fixed
    (2*D+2*k+1) (max N 50) 8
  have big : 50≤n := (le_max_right ..).trans large
  let f := 3^(orderOf g).factorization 3
  have fp : 0<f := pow_pos (by decide) _
  have fc : f≤n := by
    simpa only [f,Subgroup.orderOf_coe,Fintype.card_fin] using
      BabaiSeressPrimeFreeGenerators.prime_part_le_degree g.val 3 (by simp; omega)
  let a := g^f
  have ao : orderOf a=orderOf g/f := orderOf_pow_of_dvd fp.ne' (Nat.ordProj_dvd ..)
  have af : ¬3∣orderOf a := by rw [ao]; exact Nat.not_dvd_ordCompl (by decide) (orderOf_pos g).ne'
  refine ⟨n,(le_max_left ..).trans large,a,af,exact_tuple_certificate a k af,marked_target,?_⟩
  intro L len letters ne
  let m := 5+3*n
  have degree : Fintype.card (Domain (Fin n))=m := by simp [Domain,m]
  have mlim : m≤n^2 := by dsimp [m]; nlinarith
  have size : Fintype.card (Fin k → Domain (Fin n))=m^k := by simp [degree]
  have repr (b) (hb : b∈L) : ∃ j : ℤ, j.natAbs≤3*m^k+1 ∧ b=(word a)^j := by
    obtain ⟨i,hi,h|h⟩ := letters b hb
    · refine ⟨((3*i+1:ℕ):ℤ),?_,?_⟩
      · rw [size] at hi; change 3*i+1≤3*m^k+1; omega
      · simpa only [zpow_natCast,sampled] using h
    · refine ⟨-((3*i+1:ℕ):ℤ),?_,?_⟩
      · rw [size] at hi
        rw [Int.natAbs_neg]; change 3*i+1≤3*m^k+1; omega
      · simpa only [zpow_neg,zpow_natCast,sampled] using h
  obtain ⟨j,jc,eq⟩ := product_exponent (word a) (3*m^k+1) L repr
  have pos : 0<j.natAbs := by
    by_contra! zero
    have zj : j=0 := Int.natAbs_eq_zero.mp (by omega)
    exact ne (by simpa [zj] using eq)
  have mp : 0 < m := by dsimp [m]; omega
  have mk : 1 ≤ m^k := Nat.succ_le_of_lt (pow_pos mp k)
  have expbound : f*j.natAbs≤255*n^(2*D+2*k+1) := calc
    _ ≤ n*(m^D*(4*m^k)) := by
      apply Nat.mul_le_mul fc
      exact jc.trans (Nat.mul_le_mul len (by omega))
    _ ≤ n*((n^2)^D*(4*(n^2)^k)) := by gcongr
    _ = 4*n^(2*D+2*k+1) := by rw [pow_add,pow_add,pow_mul,pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have hard := few (f*j.natAbs) (Nat.mul_pos fp pos) expbound
  have comp : (a.val^j.natAbs).support=(g.val^(f*j.natAbs)).support := by simp [a,pow_mul]
  have lower := support_lower a j.natAbs (odd.of_dvd_nat (orderOf_pow_dvd f))
  rw [comp] at lower
  rw [eq,abs_support]
  omega

end BabaiSeressCyclicDiscrepancies

#print axioms BabaiSeressCyclicDiscrepancies.exact_tuple_certificate
#print axioms BabaiSeressCyclicDiscrepancies.marked_target
#print axioms BabaiSeressCyclicDiscrepancies.polynomial_obstruction
