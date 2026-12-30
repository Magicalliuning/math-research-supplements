import BabaiSeressTupleDiscrepancies
import BabaiSeressOrbitQuotients

/-! # Five-point discrepancies with a common odd-order word -/

namespace BabaiSeressNonabelianDiscrepancies

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressConjugacyProfiles
  BabaiSeressExactMarker BabaiSeressTupleDiscrepancies BabaiSeressMarkedKernels
open BabaiSeressFivePointAction hiding Alt
open scoped Classical

def discrepancy (b t : Mark) : Mark := b⁻¹ * (t*b*t⁻¹)

theorem discrepancies_generate {b : Mark} (ne : b ≠ 1) :
    Subgroup.closure (Set.range (discrepancy b)) = ⊤ := by
  let H := Subgroup.closure (Set.range (discrepancy b))
  have mem (t : Mark) : discrepancy b t ∈ H :=
    Subgroup.subset_closure (Set.mem_range_self t)
  have normal : H.Normal := by
    constructor
    intro a ha g
    change a ∈ Subgroup.closure _ at ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨t,rfl⟩ := ha
      have eq : g * discrepancy b t * g⁻¹ = (discrepancy b g)⁻¹ * discrepancy b (g*t) := by
        unfold discrepancy
        group
      rw [eq]
      exact H.mul_mem (H.inv_mem (mem g)) (mem (g*t))
    | one => simp
    | mul a c _ _ ha hc => convert H.mul_mem ha hc using 1; group
    | inv a _ ha => convert H.inv_mem ha using 1; group
  have : IsSimpleGroup Mark := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  apply normal.eq_bot_or_eq_top.resolve_left
  intro bot
  obtain ⟨t,_,nc⟩ := BabaiSeressBlockProjection.other_letter (S := Set.univ)
    Subgroup.closure_univ (by decide) b ne
  have eq : discrepancy b t = 1 := Subgroup.mem_bot.mp (bot ▸ mem t)
  apply nc
  change b*t=t*b
  have comm := inv_mul_eq_one.mp eq
  change b=t*b*t⁻¹ at comm
  exact (congrArg (fun q : Mark => q*t) comm).trans (by group)

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}

private def turn : Mark := ⟨swap 0 1 * swap 1 2, by
  rw [mem_alternatingGroup,map_mul,sign_swap (by decide : (0 : Fin 5) ≠ 1),
    sign_swap (by decide : (1 : Fin 5) ≠ 2)]
  decide⟩

private theorem odd_lift (gen : Subgroup.closure S = ⊤) (v : Fin 5 ↪ X)
    (room : 7 ≤ Fintype.card X) :
    ∃ (d : Alt X) (b : Mark), Short S (Fintype.card X ^ 6) d ∧ Odd (orderOf d) ∧
      b ≠ 1 ∧ b ^ 4 = b ∧ (d,b) ∈ marked v := by
  have ord : orderOf turn.val = 3 :=
    orderOf_eq_prime (by decide : turn.val ^ 3 = 1) (by decide : turn.val ≠ 1)
  obtain ⟨d,cost,free,_,e,ep,pin⟩ := BabaiSeressPrimeFreeGenerators.short_prime_free_pins
    gen 2 3 (by decide) (by decide) (by decide) v turn.val ord room
  have cube : (turn ^ e) ^ 3 = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,show turn ^ 3 = 1 by decide,one_pow]
  refine ⟨d,turn^e,cost,Nat.not_even_iff_odd.mp (fun h => free (even_iff_two_dvd.mp h)),?_,?_,pin⟩
  · intro eq
    have powEq : turn.val^e = 1 := congrArg Subtype.val eq
    exact ep (ord ▸ orderOf_dvd_of_pow_eq_one powEq)
  · rw [show 4=3+1 by decide,pow_succ,cube,one_mul]

/-- The prescribed permutation on the pins acts trivially everywhere else. -/
noncomputable def pureMark (v : Fin 5 ↪ X) (a : Mark) : Alt X :=
  ⟨blocks v (a.val,1),mem_alternatingGroup.mpr (by
    change sign ((splitPins v).permCongr (a.val.sumCongr 1))=1
    rw [sign_permCongr,sign_sumCongr,mem_alternatingGroup.mp a.2,map_one,one_mul])⟩

/-- Each family is chosen before the input tuple. Every member has the same
marked action, including those members with zero coefficient. -/
structure Certificate (S : Set (Alt X)) (v : Fin 5 ↪ X) (d : Alt X) (b t : Mark) (k : ℕ) where
  count : ℕ
  size : count ≤ Fintype.card X ^ (2*k)
  conjugator : Fin count → Alt X
  cost : ∀ i, Short S (Fintype.card X ^ (5+2*k)) (conjugator i)
  pins : ∀ i, (conjugator i,t) ∈ marked v
  coeff : Fin count → ℚ
  matrix : (∑ i, coeff i • tupleGraph ℚ k (errorWord d (d^4) (conjugator i))) =
    tupleGraph ℚ k (pureMark v (discrepancy b t))

theorem sparse_certificates (gen : Subgroup.closure S = ⊤) (v : Fin 5 ↪ X)
    (room : 7 ≤ Fintype.card X) :
    ∃ (d : Alt X) (b : Mark), Short S (Fintype.card X ^ 6) d ∧ Odd (orderOf d) ∧
      (d,b) ∈ marked v ∧ b ^ 4 = b ∧ Subgroup.closure (Set.range (discrepancy b)) = ⊤ ∧
      ∀ k t, Nonempty (Certificate S v d b t k) := by
  obtain ⟨d,b,dc,odd,bn,bfour,dp⟩ := odd_lift gen v room
  refine ⟨d,b,dc,odd,dp,bfour,discrepancies_generate bn,fun k t => ?_⟩
  obtain ⟨u,up,err⟩ := error_on_pins_with_action v d b.val dp odd t
  obtain ⟨l,cap,h,c,good,mat⟩ := tuple_combination ℚ gen k 5 v d (d^4) u
  have eq : errorWord d (d^4) u = pureMark v (discrepancy b t) := by
    apply Subtype.ext
    exact err.trans (by rw [show b.val^4 = b.val from congrArg Subtype.val bfour]; rfl)
  exact ⟨⟨l,cap,h,fun i => (good i).1,fun i j => ((good i).2 j).trans (up j),c,eq ▸ mat⟩⟩

theorem pureMark_rest (v : Fin 5 ↪ X) (a : Mark) (x : BabaiSeressIsolatedCycles.Rest v) :
    (pureMark v a).val x.val = x.val := by
  let z : Fin 5 ⊕ BabaiSeressIsolatedCycles.Rest v := .inr x
  have h : (pureMark v a).val (splitPins v z) = splitPins v ((a.val.sumCongr 1) z) := by
    change (splitPins v).permCongr (a.val.sumCongr 1) (splitPins v z) = _
    simp
  exact h

variable {v : Fin 5 ↪ X} {d : Alt X} {b t : Mark} {k : ℕ}

def Certificate.letter (F : Certificate S v d b t k) (dp : (d,b) ∈ marked v)
    (four : b^4=b) (i : Fin F.count) : marked v := by
  have mem := (marked v).mul_mem ((marked v).inv_mem ((marked v).pow_mem dp 4))
    ((marked v).mul_mem ((marked v).mul_mem (F.pins i) dp) ((marked v).inv_mem (F.pins i)))
  change (errorWord d (d^4) (F.conjugator i),(b^4)⁻¹*(t*b*t⁻¹)) ∈ marked v at mem
  exact ⟨(errorWord d (d^4) (F.conjugator i),discrepancy b t),four ▸ mem⟩

def letterCost (n k : ℕ) := 5*n^6 + 2*n^(5+2*k)

theorem Certificate.short_letter (F : Certificate S v d b t k) (dp : (d,b) ∈ marked v)
    (four : b^4=b) (dc : Short S (Fintype.card X^6) d) (i : Fin F.count) :
    Short S (letterCost (Fintype.card X) k) (action v (F.letter dp four i)) := by
  have square := short_mul dc dc
  have fourth := short_mul square square
  rw [← sq,← sq,← pow_mul] at fourth
  exact short_mono (by unfold letterCost; omega) (short_mul (short_inv fourth)
    (short_mul (short_mul (F.cost i) dc) (short_inv (F.cost i))))

/-- A single member fixes the entire tuple. The same stored family works for
every tuple, and the chosen member always has marked value `discrepancy b t`. -/
theorem Certificate.fix_tuple (F : Certificate S v d b t k) (dp : (d,b) ∈ marked v)
    (four : b^4=b) (x : Fin k → BabaiSeressIsolatedCycles.Rest v) :
    ∃ i, ∀ j, (action v (F.letter dp four i)).val (x j).val = (x j).val := by
  let y : Fin k → X := fun j => (x j).val
  have fixed : pureMark v (discrepancy b t) • y = y := funext (fun j => pureMark_rest v _ (x j))
  have entry := congrFun F.matrix (y,y)
  have hit : ∃ i, errorWord d (d^4) (F.conjugator i) • y = y := by
    by_contra! miss
    simp [Finset.sum_apply,tupleGraph,fixed,miss] at entry
  obtain ⟨i,hi⟩ := hit
  exact ⟨i,fun j => congrFun hi j⟩

def sampleGroup (F : ∀ t : Mark, Certificate S v d b t k) (dp : (d,b) ∈ marked v)
    (four : b^4=b) : Subgroup (marked v) :=
  Subgroup.closure (Set.range (fun p : (t : Mark) × Fin (F t).count => (F p.1).letter dp four p.2))

/-- Every marked permutation has a lift in the same sample group fixing the
prescribed tail tuple. The path traverses at most 59 edges in `A₅`. -/
theorem lifts_fixing_tuple (F : ∀ t : Mark, Certificate S v d b t k) (dp : (d,b) ∈ marked v)
    (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤)
    (x : Fin k → BabaiSeressIsolatedCycles.Rest v) (a : Mark) :
    ∃ w ∈ sampleGroup F dp four, label v w=a ∧
      Short S (letterCost (Fintype.card X) k * 59) (action v w) ∧
      ∀ j, (action v w).val (x j).val=(x j).val := by
  classical
  choose i fixed using fun t => (F t).fix_tuple dp four x
  let pick (t : Mark) := (F t).letter dp four (i t)
  let J := Subgroup.closure (Set.range pick)
  let phi := (label v).comp J.subtype
  have onto : phi.range=⊤ := by
    rw [show phi=(label v).comp J.subtype from rfl,MonoidHom.range_comp,Subgroup.range_subtype,
      show J=Subgroup.closure _ from rfl,MonoidHom.map_closure,← Set.range_comp]
    exact gen
  obtain ⟨u,hu⟩ := MonoidHom.range_eq_top.mp onto a
  let : MulAction J Mark := MulAction.compHom Mark phi
  obtain ⟨w,wc,eq⟩ := short_transporter_pred (Subgroup.closure_preimage_eq_top (Set.range pick)) (1 : Mark) u
  change phi w*1=phi u*1 at eq
  have sub : J ≤ sampleGroup F dp four := by
    apply Subgroup.closure_mono
    rintro _ ⟨t,rfl⟩
    exact ⟨⟨t,i t⟩,rfl⟩
  refine ⟨w.val,sub w.property,(by simpa using eq : phi w=phi u).trans hu,?_,?_⟩
  · have sz : Fintype.card Mark=60 := by rw [card_alternatingGroup,Fintype.card_fin]; decide
    rw [sz] at wc
    apply BabaiSeressOrbitQuotients.map_short_word ((action v).comp J.subtype) _ wc
    rintro q ⟨t,ht⟩
    change Short S _ (action v q.val)
    change pick t=q.val at ht
    rw [← ht]
    exact (F t).short_letter dp four dc _
  · intro j
    have keeps : J ≤ (MulAction.stabilizer (Alt X) (x j).val).comap (action v) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨t,rfl⟩
      exact fixed t j
    exact keeps w.property

end BabaiSeressNonabelianDiscrepancies
