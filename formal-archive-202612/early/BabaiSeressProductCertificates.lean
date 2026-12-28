import BabaiSeressPureProduct
import BabaiSeressNestedKernels

/-! # Short conjugacy-error certificates in arbitrary direct-product generators -/

namespace BabaiSeressProductCertificates

open Equiv Equiv.Perm Finset Submodule Module BabaiSeressDiameterTransfer
  BabaiSeressMarkedKernels BabaiSeressNonabelianDiscrepancies BabaiSeressPureProduct
open scoped Classical

variable {G Y : Type*} [Group G] [Fintype Y] [MulAction G Y]

noncomputable def graph (g : G) : (Y × Y) → ℚ :=
  fun p => if g • p.1=p.2 then 1 else 0

/-- A polynomial-dimensional linear action tracks the conjugator's label
and the error on every input/output pair at the same time. -/
theorem tagged_combination {T : Set G} (gen : Subgroup.closure T=⊤)
    (mark : G →* Mark) (d e u : G) :
    ∃ l≤(Fintype.card Y)^2, ∃ (h : Fin l → G) (c : Fin l → ℚ),
      (∀ i, Short T (60*(Fintype.card Y)^2) (h i) ∧ mark (h i)=mark u) ∧
      (∑ i, c i • graph (Y := Y) (e⁻¹*(h i*d*(h i)⁻¹))) =
        graph (e⁻¹*(u*d*u⁻¹)) := by
  classical
  let V := (Mark × (Y × Y)) → ℚ
  let v (g : G) (p : Mark × (Y × Y)) : ℚ :=
    if mark g*p.1=1 ∧ d • (g • p.2.1)=g • (e • p.2.2) then 1 else 0
  let shift (h : G) : V →ₗ[ℚ] V :=
    { toFun := fun f p => f (mark h*p.1,h • p.2.1,e⁻¹ • (h • (e • p.2.2)))
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have right (h g : G) : shift h (v g)=v (g*h) := by
    funext p
    simp only [shift,v,LinearMap.coe_mk,AddHom.coe_mk,map_mul,mul_assoc,smul_inv_smul,mul_smul]
  let proj : V →ₗ[ℚ] ((Y × Y) → ℚ) :=
    { toFun := fun f p => f (mark u,p),map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl }
  let W := {A : (Y × Y) → ℚ | ∃ h, Short T (60*(Fintype.card Y)^2) h ∧
    mark h=mark u ∧ graph (e⁻¹*(h*d*h⁻¹))=A}
  have rel (g : G) (x y : Y) : (e⁻¹*(g⁻¹*d*(g⁻¹)⁻¹)) • x=y ↔
      d • (g • x)=g • (e • y) := by
    constructor
    · intro h; simpa [mul_smul] using congrArg (fun z => g • (e • z)) h
    · intro h; simpa [mul_smul] using congrArg (fun z => e⁻¹ • (g⁻¹ • z)) h
  have projection (g : G) (ok : mark g*mark u=1) :
      proj (v g)=graph (e⁻¹*(g⁻¹*d*(g⁻¹)⁻¹)) := by
    funext p
    simp only [proj,LinearMap.coe_mk,AddHom.coe_mk,v,graph,ok,true_and,rel]
  have cm : Fintype.card Mark=60 := by rw [card_alternatingGroup,Fintype.card_fin]; decide
  have localSpan : span ℚ {b | ∃ g, Short T (finrank ℚ V) g ∧ v g=b} ≤ (span ℚ W).comap proj := by
    apply span_le.mpr
    rintro _ ⟨g,gc,rfl⟩
    change proj (v g)∈span ℚ W
    by_cases ok : mark g*mark u=1
    · rw [projection g ok]
      apply subset_span
      refine ⟨g⁻¹,?_,?_,rfl⟩
      · simpa only [V,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,cm,sq]
          using short_inv gc
      · rw [map_inv]; exact inv_eq_of_mul_eq_one_right ok
    · have zero : proj (v g)=0 := by funext p; simp [proj,v,ok]
      rw [zero]; exact zero_mem _
  have member := localSpan (BabaiSeressMarkedObservations.short_span gen v shift right u⁻¹)
  change proj (v u⁻¹)∈span ℚ W at member
  rw [projection u⁻¹ (by simp),inv_inv] at member
  obtain ⟨b,sel,cover,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ W
  rw [← cover] at member
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp member
  choose h cheap tag eq using sel
  refine ⟨_,(span ℚ W).finrank_le.trans_eq (by simp [Module.finrank_fintype_fun_eq_card,sq]),
    h,c,fun i => ⟨cheap i,tag i⟩,?_⟩
  simpa only [eq] using hc

private theorem short_power {T : Set G} {g : G} {r : ℕ} (h : Short T r g) (j : ℕ) :
    Short T (r*j) (g^j) := by
  induction j with
  | zero => intro x; simp
  | succ j ih => simpa [pow_succ,Nat.mul_succ] using short_mul ih h

/-- The anchor is chosen before the tuple length or the conjugator label. -/
theorem common_anchor {m : ℕ} (pos : 0 < m) {T : Set (Mark × A m)} (gen : Subgroup.closure T=⊤) :
    ∃ d : Mark × A m, Short T (59*m) d ∧ d.1≠1 ∧ d.1^4=d.1 ∧ Odd (orderOf d.2.val) := by
  let a := BabaiSeressNestedKernels.cycle
  have ord : orderOf a=3 := orderOf_eq_prime (by decide : a^3=1) (by decide : a≠1)
  obtain ⟨u,um,_,uc⟩ := short_mark_fixing_tuple gen (Fin.elim0 : Fin 0 → Fin m) a
  have raw : Short T 59 u := by simpa using uc
  let z := orderOf u.2.val
  let j := 2^z.factorization 2
  have jm : j ≤ m := by
    simpa only [Fintype.card_fin] using
      BabaiSeressPrimeFreeGenerators.prime_part_le_degree u.2.val 2 (by simpa using pos)
  have jd : j ∣ z := Nat.ordProj_dvd ..
  have live : ¬ 3 ∣ j := by
    intro div
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow div)
  have first : (u^j).1=a^j := by simp [um]
  refine ⟨u^j,short_mono (Nat.mul_le_mul_left _ jm) (short_power raw j),?_,?_,?_⟩
  · rw [first]
    exact fun eq => live (ord ▸ orderOf_dvd_of_pow_eq_one eq)
  · rw [first,show 4=3+1 by decide,pow_succ,← pow_mul,Nat.mul_comm j 3,pow_mul,
      show a^3=1 by decide,one_pow,one_mul]
  · have ordPow : orderOf (u.2.val^j)=z/j :=
      orderOf_pow_of_dvd (pow_ne_zero _ (by decide : (2 : ℕ)≠0)) jd
    change Odd (orderOf (u.2.val^j))
    rw [ordPow]
    exact Nat.not_even_iff_odd.mp (fun even =>
      Nat.not_dvd_ordCompl Nat.prime_two (orderOf_pos u.2.val).ne' (even_iff_two_dvd.mp even))

/-- Once a common odd-order anchor has been chosen, every generating set of
the direct product supplies a certificate for every label and every finite
action, including the action on mixed tuples of marked and tail points. -/
theorem pure_error_certificates {m : ℕ} {T : Set (Mark × A m)} (gen : Subgroup.closure T=⊤)
    (d : Mark × A m) (odd : Odd (orderOf d.2.val)) (four : d.1^4=d.1)
    (Y : Type*) [Fintype Y] [MulAction (Mark × A m) Y] (t : Mark) :
    ∃ l≤(Fintype.card Y)^2, ∃ (h : Fin l → Mark × A m) (c : Fin l → ℚ),
      (∀ i, Short T (60*(Fintype.card Y)^2) (h i) ∧ (h i).1=t) ∧
      (∑ i, c i • graph (Y := Y) ((d^4)⁻¹*(h i*d*(h i)⁻¹)))=
        graph (discrepancy d.1 t,(1 : A m)) := by
  obtain ⟨q,hq⟩ := BabaiSeressPowerConjugacy.even_power_conjugator d.2 2 odd.coprime_two_left
  let u : Mark × A m := (t,q)
  have eq : (d^4)⁻¹*(u*d*u⁻¹)=(discrepancy d.1 t,1) := by
    apply Prod.ext
    · change (d.1^4)⁻¹*(t*d.1*t⁻¹)=_; rw [four]; rfl
    · change (d.2^4)⁻¹*(q*d.2*q⁻¹)=1
      rw [hq]; exact inv_mul_cancel _
  exact eq ▸ tagged_combination (Y := Y) gen (MonoidHom.fst ..) d (d^4) u

/-- The anchor is common to all finite observations. For a `k`-tuple action
on `n` points this gives at most `n^(2*k)` conjugators for each label. -/
theorem certificates_for_every_generating_set {m : ℕ} (pos : 0 < m) {T : Set (Mark × A m)}
    (gen : Subgroup.closure T=⊤) :
    ∃ d : Mark × A m, Short T (59*m) d ∧ Odd (orderOf d) ∧ d.1^4=d.1 ∧
      Subgroup.closure (Set.range (discrepancy d.1))=⊤ ∧
      ∀ (Y : Type*) [Fintype Y] [MulAction (Mark × A m) Y] (t : Mark),
      ∃ l≤(Fintype.card Y)^2, ∃ (h : Fin l → Mark × A m) (c : Fin l → ℚ),
        (∀ i, Short T (60*(Fintype.card Y)^2) (h i) ∧ (h i).1=t) ∧
        (∑ i, c i • graph (Y := Y) ((d^4)⁻¹*(h i*d*(h i)⁻¹)))=
          graph (discrepancy d.1 t,(1 : A m)) := by
  obtain ⟨d,dc,bn,four,odd⟩ := common_anchor pos gen
  have cube : d.1^3=1 := by
    have h : d.1^3*d.1=1*d.1 := by rw [one_mul,← pow_succ]; exact four
    exact mul_right_cancel h
  have power : d^(3*orderOf d.2.val)=1 := by
    apply Prod.ext
    · change d.1^(3*orderOf d.2.val)=1; rw [pow_mul,cube,one_pow]
    · apply Subtype.ext
      change d.2.val^(3*orderOf d.2.val)=1
      rw [Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
  exact ⟨d,dc,((by decide : Odd 3).mul odd).of_dvd_nat (orderOf_dvd_of_pow_eq_one power),
    four,discrepancies_generate bn,fun Y _ _ t => pure_error_certificates gen d odd four Y t⟩

end BabaiSeressProductCertificates
