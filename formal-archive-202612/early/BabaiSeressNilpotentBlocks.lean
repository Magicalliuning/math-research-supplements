import BabaiSeressBlockProjection
import Mathlib.GroupTheory.Nilpotent

/-!
# 从点对标号的幂零模型构造短词

在下中心列的每一层，选取一个与当前实际词不交换的原字母。
实际交换子保持非恒等，模型交换子落入下一层。每个字母只计其对点对
标号的误差。若模型的幂零类至多 `c`，至多 `3*2^c-2` 个字母就能
得到一个非恒等词，其模型值为恒等。
-/

namespace BabaiSeressNilpotentBlocks

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressBlockProjection
  BabaiSeressPairEscape BabaiSeressMatchingPinned BabaiSeressQuarterSupport
open scoped Classical commutatorElement

variable {K : Type*} [Fintype K] [DecidableEq K]
private abbrev G (K : Type*) [Fintype K] [DecidableEq K] := alternatingGroup (Points K)

def commutatorLength : ℕ → ℕ
  | 0 => 1
  | c+1 => 2*commutatorLength c+2

theorem commutatorLength_add_two (c : ℕ) : commutatorLength c+2=3*2^c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [commutatorLength,pow_succ,← Nat.mul_assoc,← ih]; omega

private theorem generator_ne_one {S : Set (G K)} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card (Points K)) : ∃ r ∈ S, r≠1 := by
  classical
  have : Nontrivial (G K) := alternatingGroup.nontrivial_of_three_le_card
    (by rw [Nat.card_eq_fintype_card]; omega)
  by_contra! same
  have h : Subgroup.closure S≤⊥ :=
    (Subgroup.closure_le _).mpr fun r hr => Subgroup.mem_bot.mpr (same r hr)
  rw [gen] at h
  exact top_ne_bot (le_antisymm h bot_le)

private theorem commutator_errors (w r : Perm (Points K)) (a b : Perm K) :
    (projectionErrors ⁅w,r⁆ ⁅a,b⁆).card ≤
      2*(projectionErrors w a).card+2*(projectionErrors r b).card := by
  have h₁ := product_bound w r a b
  have h₂ := product_bound (w*r) w⁻¹ (a*b) a⁻¹
  have h₃ := product_bound (w*r*w⁻¹) r⁻¹ (a*b*a⁻¹) b⁻¹
  have hw := inverse_bound w a
  have hr := inverse_bound r b
  rw [commutatorElement_def,commutatorElement_def]
  omega

theorem word_in_lower_central_series {S : Set (G K)} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card (Points K)) (M : Subgroup (Perm K)) {A : ℕ}
    (letters : ∀ r ∈ S, ∃ a : M, (projectionErrors (r : Perm (Points K)) a.val).card≤A)
    (c : ℕ) : ∃ (w : G K) (a : Perm K), w≠1 ∧ Short S (commutatorLength c) w ∧
      a ∈ M.lowerCentralSeries c ∧
      (projectionErrors (w : Perm (Points K)) a).card≤commutatorLength c*A := by
  induction c with
  | zero =>
    obtain ⟨r,rs,ne⟩ := generator_ne_one gen room
    obtain ⟨a,ha⟩ := letters r rs
    exact ⟨r,a.val,ne,short_generator rs,a.property,by simpa [commutatorLength] using ha⟩
  | succ c ih =>
    obtain ⟨w,a,wn,wc,am,err⟩ := ih
    obtain ⟨r,rs,esc⟩ := other_letter gen room w wn
    obtain ⟨b,hb⟩ := letters r rs
    have rc := short_generator rs
    refine ⟨⁅w,r⁆,⁅a,b.val⁆,fun e => esc (commutatorElement_eq_one_iff_commute.mp e),?_,
      Subgroup.commutator_mem_commutator am b.property,?_⟩
    · exact short_mono (by rw [commutatorLength]; omega)
        (short_mul (short_mul (short_mul wc rc) (short_inv wc)) (short_inv rc))
    · have h := commutator_errors (w : Perm (Points K)) (r : Perm (Points K)) a b.val
      change (projectionErrors ⁅(w : Perm (Points K)),(r : Perm (Points K))⁆ ⁅a,b.val⁆).card≤_
      rw [commutatorLength,Nat.add_mul,Nat.mul_assoc]
      omega

/-- The sufficient condition depends on the nilpotency class, independently of
the cardinality of the model or the number of different short original words. -/
theorem seed_of_nilpotent_projection {S : Set (G K)} (gen : Subgroup.closure S=⊤)
    (room : 4≤Fintype.card (Points K)) (M : Subgroup (Perm K)) {A c : ℕ}
    (terminal : M.lowerCentralSeries c=⊥)
    (letters : ∀ r ∈ S, ∃ a : M, (projectionErrors (r : Perm (Points K)) a.val).card≤A)
    (budget : 16*(commutatorLength c+1)*A≤Fintype.card (Points K)) :
    ∃ z : G K, z≠1 ∧ Short S (2*(commutatorLength c+1)) z ∧
      (4*(z : Perm (Points K)).support.card≤Fintype.card (Points K) ∨
       z*z=1 ∧ 16*(z : Perm (Points K)).support.card+Fintype.card (Points K)≤16*Fintype.card (Points K)) := by
  obtain ⟨w,a,ne,wc,am,err⟩ := word_in_lower_central_series gen room M letters c
  rw [terminal,Subgroup.mem_bot] at am
  subst a
  obtain ⟨r,rs,esc⟩ := other_letter gen room w ne
  obtain ⟨b,hb⟩ := letters r rs
  have errw := (card_le_card (fiber_errors (w : Perm (Points K)))).trans err
  have errr := generator_defect (r : Perm (Points K)) b.val
  have square : mate K*mate K=1 := by
    ext ⟨x,i⟩
    · rfl
    · exact (by decide : ∀ j : ZMod 2, j+1+1=j) i
  have budget' : 16*(commutatorLength c*A)+16*A≤Fintype.card (Points K) := by
    convert budget using 1
    ring
  rcases quarter_or_dense w r wc (short_generator rs) esc (mate K) square (by omega) with
    ⟨z,zn,zc,small⟩|⟨_,ww,den⟩
  · exact ⟨z,zn,zc,Or.inl small⟩
  · exact ⟨w,ne,short_mono (by omega) wc,Or.inr ⟨ww,den⟩⟩

private theorem escaping_generator {H : Type*} [Group H] {T : Set H}
    (gen : Subgroup.closure T=⊤) {k : ℕ} {w : H}
    (out : w∉Subgroup.upperCentralSeries H (k+1)) :
    ∃ r ∈ T, ⁅w,r⁆∉Subgroup.upperCentralSeries H k := by
  let U := Subgroup.upperCentralSeries H k
  let f := QuotientGroup.mk' U
  have iff (r : H) : ⁅w,r⁆∈U ↔ Commute (f w) (f r) := by
    rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).symm
  by_contra! all
  apply out
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro y
  apply (iff y).mpr
  have mem : y∈Subgroup.closure T := gen ▸ Subgroup.mem_top y
  induction mem using Subgroup.closure_induction with
  | mem x hx => exact (iff x).mp (all x hx)
  | one => simp only [map_one]; exact Commute.one_right _
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_right hy
  | inv x _ hx => rw [map_inv]; exact hx.inv_right

/-- Only the generators of `H` are required to fit the model. They can be
words of length `D` in an arbitrary ambient alphabet `S`. A discrepancy of
one step between the two central series supplies the last noncommuting word. -/
theorem seed_of_subgroup {S : Set (G K)} (H : Subgroup (G K)) (T : Set H)
    (gen : Subgroup.closure T=⊤) (M : Subgroup (Perm K)) {A D c : ℕ}
    (deep : Subgroup.upperCentralSeries H (c+1)≠⊤) (terminal : M.lowerCentralSeries c=⊥)
    (letters : ∀ r ∈ T, Short S D r.val ∧
      ∃ a : M, (projectionErrors (r.val : Perm (Points K)) a.val).card≤A)
    (budget : 16*(commutatorLength c+1)*A≤Fintype.card (Points K)) :
    ∃ z : G K, z≠1 ∧ Short S ((2*(commutatorLength c+1))*D) z ∧
      (4*(z : Perm (Points K)).support.card≤Fintype.card (Points K) ∨
       z*z=1 ∧ 16*(z : Perm (Points K)).support.card+Fintype.card (Points K)≤16*Fintype.card (Points K)) := by
  have trace (i k : ℕ) (long : Subgroup.upperCentralSeries H (i+k+1)≠⊤) :
      ∃ (w : H) (a : Perm K), w∉Subgroup.upperCentralSeries H (k+1) ∧
        Short S (commutatorLength i*D) w.val ∧ a∈M.lowerCentralSeries i ∧
        (projectionErrors (w.val : Perm (Points K)) a).card≤commutatorLength i*A := by
    induction i generalizing k with
    | zero =>
      have existsLetter : ∃ r ∈ T, r∉Subgroup.upperCentralSeries H (k+1) := by
        by_contra! inside
        have le := (Subgroup.closure_le (Subgroup.upperCentralSeries H (k+1))).mpr
          (show T ⊆ Subgroup.upperCentralSeries H (k+1) from fun x hx => inside x hx)
        rw [gen] at le
        exact long (by simpa using top_le_iff.mp le)
      obtain ⟨r,rt,out⟩ := existsLetter
      obtain ⟨rc,a,err⟩ := letters r rt
      exact ⟨r,a.val,out,by simpa [commutatorLength] using rc,a.property,
        by simpa [commutatorLength] using err⟩
    | succ i ih =>
      obtain ⟨w,a,out,wc,am,err⟩ := ih (k+1) (by convert long using 2; omega)
      obtain ⟨r,rt,next⟩ := escaping_generator gen out
      obtain ⟨rc,b,rb⟩ := letters r rt
      refine ⟨⁅w,r⁆,⁅a,b.val⁆,next,?_,Subgroup.commutator_mem_commutator am b.property,?_⟩
      · apply short_mono _ (short_mul (short_mul (short_mul wc rc) (short_inv wc)) (short_inv rc))
        rw [commutatorLength,Nat.add_mul,Nat.mul_assoc]
        omega
      · have rel := commutator_errors (w.val : Perm (Points K)) (r.val : Perm (Points K)) a b.val
        change (projectionErrors ⁅(w.val : Perm (Points K)),(r.val : Perm (Points K))⁆ ⁅a,b.val⁆).card≤_
        rw [commutatorLength,Nat.add_mul,Nat.mul_assoc]
        omega
  obtain ⟨w,a,out,wc,am,err⟩ := trace c 0 (by simpa using deep)
  rw [terminal,Subgroup.mem_bot] at am
  subst a
  obtain ⟨r,rt,last⟩ := escaping_generator gen out
  obtain ⟨rc,b,rb⟩ := letters r rt
  have esc : ¬Commute w.val r.val := by
    intro co
    apply last
    rw [Subgroup.upperCentralSeries_zero,Subgroup.mem_bot,commutatorElement_eq_one_iff_commute]
    exact Subtype.ext co.eq
  have defect := generator_defect (r.val : Perm (Points K)) b.val
  have within := (card_le_card (fiber_errors (w.val : Perm (Points K)))).trans err
  have bound : 16*(commutatorLength c*A)+16*A≤Fintype.card (Points K) := by
    convert budget using 1
    ring
  have tt : mate K*mate K=1 := by
    ext ⟨x,i⟩
    · rfl
    · exact (by decide : ∀ j : ZMod 2, j+1+1=j) i
  have len : 2*(commutatorLength c*D+D)=(2*(commutatorLength c+1))*D := by ring
  rcases quarter_or_dense w.val r.val wc rc esc (mate K) tt (by omega) with
    ⟨z,zn,zc,small⟩|⟨ne,ww,den⟩
  · exact ⟨z,zn,len ▸ zc,Or.inl small⟩
  · exact ⟨w.val,ne,short_mono (by rw [← len]; omega) wc,Or.inr ⟨ww,den⟩⟩

end BabaiSeressNilpotentBlocks

#print axioms BabaiSeressNilpotentBlocks.word_in_lower_central_series
#print axioms BabaiSeressNilpotentBlocks.seed_of_nilpotent_projection
#print axioms BabaiSeressNilpotentBlocks.seed_of_subgroup
