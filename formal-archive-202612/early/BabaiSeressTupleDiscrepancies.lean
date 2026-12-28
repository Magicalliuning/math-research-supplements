import BabaiSeressFiniteModuleSpan

/-! # Simultaneous ordered-tuple matrices of short discrepancies -/

namespace BabaiSeressTupleDiscrepancies

open Equiv Equiv.Perm Finset Submodule Module BabaiSeressDiameterTransfer
  BabaiSeressConjugacyProfiles BabaiSeressMarkedObservations
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}

def tupleGraph (K : Type*) [Semiring K] (k : ℕ) (a : Alt X)
    (t : (Fin k → X) × (Fin k → X)) : K := if a • t.1=t.2 then 1 else 0

private abbrev Coordinates (K X : Type*) (k m : ℕ) := ((Fin m → X) × ((Fin k → X) × (Fin k → X))) → K

private def candidates (K : Type*) [CommRing K] (S : Set (Alt X)) (k m radius : ℕ)
    (pin : Fin m → X) (d e u : Alt X) : Set (((Fin k → X) × (Fin k → X)) → K) :=
  {A | ∃ h, Short S radius h ∧ (∀ j, h.val (pin j)=u.val (pin j)) ∧ tupleGraph K k (errorWord d e h)=A}

private theorem projected_span (K : Type*) [CommRing K] (k m radius : ℕ) (pin : Fin m → X) (d e u : Alt X)
    (reachable : ∀ (v : Alt X → Coordinates K X k m)
      (shift : Alt X → Coordinates K X k m →ₗ[K] Coordinates K X k m),
      (∀ h g, shift h (v g)=v (g*h)) → ∀ g, v g∈span K {b | ∃ h, Short S radius h ∧ v h=b}) :
    tupleGraph K k (errorWord d e u)∈span K (candidates K S k m radius pin d e u) := by
  classical
  let Y := Fin k → X
  let Z := (Fin m → X) × (Y × Y)
  let V := Z → K
  let v (g : Alt X) (t : Z) : K :=
    if g • t.1=pin ∧ d • (g • t.2.1)=g • (e • t.2.2) then 1 else 0
  let shift (h : Alt X) : V →ₗ[K] V :=
    { toFun := fun f t => f (h • t.1,h • t.2.1,e⁻¹ • (h • (e • t.2.2)))
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have right (h g : Alt X) : shift h (v g)=v (g*h) := by
    funext t; simp only [shift,v,LinearMap.coe_mk,AddHom.coe_mk,smul_inv_smul,mul_smul]
  let proj : V →ₗ[K] ((Y × Y) → K) :=
    { toFun := fun f t => f (u • pin,t), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have rel (g : Alt X) (x y : Y) :
      errorWord d e g⁻¹ • x=y ↔ d • (g • x)=g • (e • y) := by
    constructor
    · intro eq
      simpa [errorWord,mul_smul] using congrArg (fun q => g • (e • q)) eq
    · intro eq
      simpa [errorWord,mul_smul] using congrArg (fun q => e⁻¹ • (g⁻¹ • q)) eq
  let T := candidates K S k m radius pin d e u
  have localSpan : span K {b | ∃ g, Short S radius g ∧ v g=b} ≤ (span K T).comap proj := by
    apply span_le.mpr
    rintro _ ⟨g,gc,rfl⟩
    change proj (v g)∈span K T
    by_cases ok : g • (u • pin)=pin
    · have matchPin (j : Fin m) : (g⁻¹).val (pin j)=u.val (pin j) := by
        have orig : g.val (u.val (pin j))=pin j := congrFun ok j
        exact g.val.symm_apply_eq.mpr orig.symm
      apply subset_span
      refine ⟨g⁻¹,?_,matchPin,?_⟩
      · exact short_inv gc
      · funext t; change (if _ then _ else _)=(if _ then _ else _)
        simp only [ok,true_and,rel]
    · have zero : proj (v g)=0 := by funext t; simp [proj,v,ok]
      rw [zero]; exact zero_mem _
  have membership := localSpan (reachable v shift right u⁻¹)
  have eq : proj (v u⁻¹)=tupleGraph K k (errorWord d e u) := by
    funext t
    have compare := rel u⁻¹ t.1 t.2
    rw [inv_inv] at compare
    simp [proj,v,tupleGraph,compare]
  exact eq ▸ (show proj (v u⁻¹)∈span K T from membership)

/-- All entries, including repeated inputs, have the same coefficients. A
fixed tuple length costs a fixed power of the ambient degree. -/
theorem tuple_combination (K : Type*) [Field K] (gen : Subgroup.closure S=⊤)
    (k m : ℕ) (pin : Fin m → X) (d e u : Alt X) :
    ∃ l≤Fintype.card X^(2*k), ∃ (h : Fin l → Alt X) (c : Fin l → K),
      (∀ i, Short S (Fintype.card X^(m+2*k)) (h i) ∧ ∀ j, (h i).val (pin j)=u.val (pin j)) ∧
      (∑ i, c i • tupleGraph K k (errorWord d e (h i)))=tupleGraph K k (errorWord d e u) := by
  classical
  let T := candidates K S k m (Fintype.card X^(m+2*k)) pin d e u
  have target : tupleGraph K k (errorWord d e u)∈span K T := by
    apply projected_span
    intro v shift right g
    simpa [Coordinates,Module.finrank_fintype_fun_eq_card,two_mul,pow_add] using short_span gen v shift right g
  obtain ⟨b,selected,cover,_⟩ := Submodule.exists_fun_fin_finrank_span_eq K T
  rw [←cover] at target
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp target
  choose h short pins values using selected
  refine ⟨_,(span K T).finrank_le.trans_eq (by simp [Module.finrank_fintype_fun_eq_card,two_mul,pow_add]),
    h,c,fun i => ⟨short i,pins i⟩,?_⟩
  simpa only [values] using hc

private theorem function_size (K J : Type*) [Fintype K] [Fintype J] {s : ℕ}
    (size : Fintype.card K≤2^s) : Nat.card (J → K)<2^(s*Fintype.card J+1) := by
  calc
    Nat.card (J → K) = (Fintype.card K)^(Fintype.card J) := by simp [Nat.card_eq_fintype_card]
    _ ≤ (2^s)^(Fintype.card J) := Nat.pow_le_pow_left size _
    _ = 2^(s*Fintype.card J) := (pow_mul ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

/-- The cost for a finite coefficient ring depends on its bit length. This
includes congruences modulo prime powers and composite moduli. -/
theorem ring_combination (K : Type*) [CommRing K] [Fintype K] (s : ℕ) (size : Fintype.card K≤2^s)
    (gen : Subgroup.closure S=⊤) (k m : ℕ) (pin : Fin m → X) (d e u : Alt X) :
    ∃ l ≤ s*Fintype.card X^(2*k), ∃ (h : Fin l → Alt X) (c : Fin l → K),
      (∀ i, Short S (s*Fintype.card X^(m+2*k)) (h i) ∧ ∀ j, (h i).val (pin j)=u.val (pin j)) ∧
      (∑ i, c i • tupleGraph K k (errorWord d e (h i)))=tupleGraph K k (errorWord d e u) := by
  classical
  let Y := Fin k → X
  let T := candidates K S k m (s*Fintype.card X^(m+2*k)) pin d e u
  have target : tupleGraph K k (errorWord d e u)∈span K T := by
    apply projected_span
    intro v shift right g
    apply BabaiSeressFiniteModuleSpan.finite_word_span gen v shift right _ g
    simpa [Coordinates,Y,two_mul,pow_add] using function_size K ((Fin m → X) × (Y × Y)) (s := s) size
  obtain ⟨I,ic,sub,cover⟩ := BabaiSeressFiniteModuleSpan.sparse_span (R := K) T
    (D := s*Fintype.card X^(2*k)) (by
      simpa [Y,two_mul,pow_add] using function_size K (Y × Y) size)
  let b (i : Fin (Fintype.card I)) := ((Fintype.equivFin I).symm i).val
  have ran : Set.range b=(↑I : Set ((Y × Y) → K)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact ((Fintype.equivFin I).symm i).property
    · intro hx; refine ⟨(Fintype.equivFin I) ⟨x,hx⟩,?_⟩; simp [b]
  rw [←cover,←ran] at target
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp target
  have selected (i) : b i∈T := sub ((Fintype.equivFin I).symm i).property
  choose h short marks values using selected
  refine ⟨_,by simpa using ic,h,c,fun i => ⟨short i,marks i⟩,?_⟩
  simpa only [values] using hc

/-- A linear statistic taking a common value on the short words must take
that value on the target. This includes characters recovered from local
input/output observations. -/
theorem constant_observation {K : Type*} [CommRing K] [Nonempty X] {l k : ℕ}
    (a : Fin l → Alt X) (c : Fin l → K) (z : Alt X)
    (mat : (∑ i, c i • tupleGraph K k (a i))=tupleGraph K k z)
    (read : (((Fin k → X) × (Fin k → X)) → K) →ₗ[K] K) (v : K)
    (known : ∀ i, read (tupleGraph K k (a i))=v) : read (tupleGraph K k z)=v := by
  classical
  let x : Fin k → X := fun _ => Classical.choice ‹Nonempty X›
  let row : (((Fin k → X) × (Fin k → X)) → K) →ₗ[K] K :=
    { toFun := fun f => ∑ y, f (x,y)
      map_add' := by intro f g; simp only [Pi.add_apply,sum_add_distrib]
      map_smul' := by intro r f; simp only [Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply] }
  have one (g : Alt X) : row (tupleGraph K k g)=1 := by simp [row,tupleGraph]
  have coeff : (∑ i, c i)=1 := by simpa only [map_sum,map_smul,one,smul_eq_mul,mul_one] using congrArg row mat
  have eq := congrArg read mat
  simpa only [map_sum,map_smul,known,←sum_smul,coeff,one_smul] using eq.symm

end BabaiSeressTupleDiscrepancies

#print axioms BabaiSeressTupleDiscrepancies.tuple_combination
#print axioms BabaiSeressTupleDiscrepancies.ring_combination
#print axioms BabaiSeressTupleDiscrepancies.constant_observation
