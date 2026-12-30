import BabaiSeressNonabelianDiscrepancies

/-! # Combining regions with soluble tuple stabilizers -/

namespace BabaiSeressSolvableStabilizers

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressMarkedKernels
  BabaiSeressFivePointAction BabaiSeressNonabelianDiscrepancies
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {S : Set (Alt X)}
  {v : Fin 5 ↪ X} {d : Alt X} {b : Mark} {k : ℕ}

abbrev Tail (v : Fin 5 ↪ X) := BabaiSeressIsolatedCycles.Rest v

def fixesTuple (H : Subgroup (marked v)) (x : Fin k → Tail v) : Subgroup H :=
  (MulAction.stabilizer (Alt X) (fun j => (x j).val)).comap ((action v).comp H.subtype)

private theorem tuple_lifts (F : ∀ t : Mark, Certificate S v d b t k)
    (dp : (d,b) ∈ marked v) (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤) (x : Fin k → Tail v) (a : Mark) :
    ∃ w : fixesTuple (sampleGroup F dp four) x, label v w.val.val=a ∧
      Short S (letterCost (Fintype.card X) k*59) (action v w.val.val) := by
  obtain ⟨w,wm,wa,wc,wf⟩ := lifts_fixing_tuple F dp four dc gen x a
  exact ⟨⟨⟨w,wm⟩,funext wf⟩,wa,wc⟩

/-- The local model describes only the subgroup fixing the chosen tuple. The
rest of the sample group can act nonsolvably on every region. -/
theorem quarter_of_solvable_stabilizers (F : ∀ t : Mark, Certificate S v d b t k)
    (dp : (d,b) ∈ marked v) (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤) {m : ℕ} (pos : 0 < m)
    (B : Fin m → Finset X) (x : Fin m → Fin k → Tail v)
    (covers : 4*(univ.filter (fun z => ∀ i, z∉B i)).card≤Fintype.card X)
    (stable : ∀ i (h : sampleGroup F dp four) z, z∈B i → (action v h.val).val z∈B i)
    (Q : Fin m → Type*) [∀ i, Group (Q i)]
    (model : ∀ i, fixesTuple (sampleGroup F dp four) (x i) →* Q i) (depth : ℕ)
    (soluble : ∀ i, derivedSeries (Q i) depth=⊥)
    (kernel : ∀ i w, model i w=1 → ∀ z∈B i, (action v w.val.val).val z=z) :
    ∃ z : Alt X, z≠1 ∧
      Short S (4*m^2*((3*4^depth+2)*(letterCost (Fintype.card X) k*59))) z ∧
      4*z.val.support.card≤Fintype.card X := by
  let H := sampleGroup F dp four
  let act := (action v).comp H.subtype
  let mark := (label v).comp H.subtype
  let D := letterCost (Fintype.card X) k*59
  have lifts (a : Mark) : ∃ w : H, mark w=a ∧ Short S D (act w) := by
    obtain ⟨w,eq,cost⟩ := tuple_lifts F dp four dc gen (x ⟨0,pos⟩) a
    exact ⟨w.val,eq,cost⟩
  have : Nontrivial Mark := alternatingGroup.nontrivial_of_three_le_card (by simp)
  obtain ⟨a,an⟩ := exists_ne (1 : Mark)
  have each (i : Fin m) : ∃ w : H, mark w≠1 ∧ Short S (3*4^depth*D) (act w) ∧
      ∀ (h : H) z, z∈B i → (act w).val ((act h).val z)=(act h).val z := by
    let U := fixesTuple H (x i)
    let f := act.comp U.subtype
    let phi := mark.comp U.subtype
    have localLifts (g : Mark) : ∃ h : U, phi h=g ∧ Short S D (f h) :=
      tuple_lifts F dp four dc gen (x i) g
    obtain ⟨w,wa,wc⟩ := localLifts a
    obtain ⟨u,um,un,uc⟩ := derived_witness f phi localLifts (wa ▸ an) wc depth
    have kill := map_derivedSeries_le_derivedSeries (model i) depth (Subgroup.mem_map_of_mem (model i) um)
    rw [soluble i,Subgroup.mem_bot] at kill
    exact ⟨u.val,un,short_mono (le_of_eq (by ring)) uc,fun h z hz =>
      kernel i u kill _ (stable i h z hz)⟩
  obtain ⟨z,zn,zc,supp⟩ := quarter_of_regions act mark
    (fun w eq => faithful_label v (w := w.val) eq) pos lifts B covers each
  exact ⟨z,zn,short_mono (le_of_eq (by dsimp only [D]; ring)) zc,supp⟩

private theorem derived_at_log (Q : Type*) [Group Q] [Finite Q] [Group.IsSolvable Q]
    {s : ℕ} (small : Nat.card Q ≤ s) : derivedSeries Q (Nat.log 2 s)=⊥ := by
  have shrink (j : ℕ) (live : derivedSeries Q j ≠ ⊥) :
      2^j*Nat.card (derivedSeries Q j) ≤ Nat.card Q := by
    induction j with
    | zero => simpa only [pow_zero,one_mul] using
        Nat.card_le_card_of_injective (derivedSeries Q 0).subtype Subtype.val_injective
    | succ j ih =>
      have inc := derivedSeries_antitone (G := Q) (Nat.le_succ j)
      have before : derivedSeries Q j ≠ ⊥ := fun eq => live (le_bot_iff.mp (inc.trans_eq eq))
      have strict : derivedSeries Q (j+1) < derivedSeries Q j :=
        Group.IsSolvable.commutator_lt_of_ne_bot before
      have less : Nat.card (derivedSeries Q (j+1)) < Nat.card (derivedSeries Q j) :=
        Set.ncard_lt_ncard (show (derivedSeries Q (j+1) : Set Q) ⊂ (derivedSeries Q j : Set Q) from strict)
      obtain ⟨r,er⟩ := Subgroup.card_dvd_of_le inc
      have two : 2 ≤ r := by
        by_contra! low
        interval_cases r <;> simp_all
      have step : 2*Nat.card (derivedSeries Q (j+1)) ≤ Nat.card (derivedSeries Q j) := by
        rw [er,Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ two
      calc
        _ = 2^j*(2*Nat.card (derivedSeries Q (j+1))) := by rw [pow_succ,Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left (2^j) step
        _ ≤ _ := ih before
  by_contra live
  have : Nontrivial (derivedSeries Q (Nat.log 2 s)) := (Subgroup.nontrivial_iff_ne_bot _).mpr live
  have card : 1 < Nat.card (derivedSeries Q (Nat.log 2 s)) := by
    let := Fintype.ofFinite (derivedSeries Q (Nat.log 2 s))
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have bound := (Nat.mul_le_mul_left (2^(Nat.log 2 s)) (show 2 ≤ _ from card)).trans ((shrink _ live).trans small)
  exact (Nat.lt_pow_succ_log_self (b := 2) (by decide) s).not_ge (by simpa only [pow_succ] using bound)

/-- On each region the tuple stabilizer can be detected by arbitrarily many
solvable projections of order at most `s`. Their product order does not enter
the bound. The cost grows quadratically in `s`. -/
theorem quarter_of_local_solvable_factors (F : ∀ t : Mark, Certificate S v d b t k)
    (dp : (d,b) ∈ marked v) (four : b^4=b) (dc : Short S (Fintype.card X^6) d)
    (gen : Subgroup.closure (Set.range (discrepancy b))=⊤) {m s : ℕ} (pos : 0 < m) (hs : 0 < s)
    (B : Fin m → Finset X) (x : Fin m → Fin k → Tail v)
    (covers : 4*(univ.filter (fun z => ∀ i, z∉B i)).card≤Fintype.card X)
    (stable : ∀ i (h : sampleGroup F dp four) z, z∈B i → (action v h.val).val z∈B i)
    (J : Fin m → Type*) (Q : ∀ i, J i → Type*) [∀ i j, Group (Q i j)]
    [∀ i j, Finite (Q i j)] [∀ i j, Group.IsSolvable (Q i j)]
    (size : ∀ i j, Nat.card (Q i j) ≤ s)
    (model : ∀ i j, fixesTuple (sampleGroup F dp four) (x i) →* Q i j)
    (detect : ∀ i w, (∀ j, model i j w=1) → ∀ z∈B i, (action v w.val.val).val z=z) :
    ∃ z : Alt X, z≠1 ∧
      Short S (4*m^2*((3*s^2+2)*(letterCost (Fintype.card X) k*59))) z ∧
      4*z.val.support.card≤Fintype.card X := by
  let P (i : Fin m) := ∀ j, Q i j
  let f (i : Fin m) : fixesTuple (sampleGroup F dp four) (x i) →* P i := MonoidHom.pi (model i)
  let r := Nat.log 2 s
  have depth (i : Fin m) : derivedSeries (P i) r = ⊥ := by
    apply le_bot_iff.mp
    intro w hw
    apply funext
    intro j
    let ev : P i →* Q i j := Pi.evalMonoidHom _ j
    have u := map_derivedSeries_le_derivedSeries ev r (Subgroup.mem_map_of_mem ev hw)
    rw [show derivedSeries (Q i j) r=⊥ from derived_at_log _ (size i j),Subgroup.mem_bot] at u
    exact u
  obtain ⟨z,zn,zc,supp⟩ := quarter_of_solvable_stabilizers F dp four dc gen pos B x covers
    stable P f r depth (fun i w eq => detect i w (fun j => congrFun eq j))
  have power : 4^r ≤ s^2 := calc
    _ = (2^r)^2 := by
      change (2^2)^r = (2^r)^2
      rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hs.ne') 2
  exact ⟨z,zn,short_mono (by gcongr) zc,supp⟩

end BabaiSeressSolvableStabilizers
