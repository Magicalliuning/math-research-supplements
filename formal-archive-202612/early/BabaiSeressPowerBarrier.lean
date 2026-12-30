import BabaiSeressSeventeen
import Mathlib.Data.Nat.Prime.Factorial

/-! # Positive polynomial powers of a single marked odd word can all have large support -/

namespace BabaiSeressPowerBarrier

open Equiv Equiv.Perm Finset Function

private def lengthAt (m T : ℕ) (i : Fin m) := (T+i.val)*m.factorial+1

private theorem lengths_coprime {m T : ℕ} {i j : Fin m} (ij : i≠j) :
    (lengthAt m T i).Coprime (lengthAt m T j) := by
  by_contra bad
  obtain ⟨p,prime,pi,pj⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have impossible {a b : Fin m} (lt : a.val<b.val) (pa : p∣lengthAt m T a) (pb : p∣lengthAt m T b) : False := by
    have sum : lengthAt m T a+(b.val-a.val)*m.factorial=lengthAt m T b := by
      unfold lengthAt
      have h : T+a.val+(b.val-a.val)=T+b.val := by omega
      linear_combination (norm := ring_nf) congrArg (· * m.factorial) h
    have diff : p∣(b.val-a.val)*m.factorial := (Nat.dvd_add_right pa).mp (sum.symm ▸ pb)
    have pf : p∣m.factorial := by
      rcases prime.dvd_mul.mp diff with d|d
      · exact d.trans (Nat.dvd_factorial (by omega) (by have := b.isLt; omega))
      · exact d
    have div : p∣(T+a.val)*m.factorial := dvd_mul_of_dvd_right pf _
    exact prime.not_dvd_one ((Nat.dvd_add_right div).mp pa)
  rcases lt_or_gt_of_ne (fun e : i.val=j.val => ij (Fin.ext e)) with lt|lt
  · exact impossible lt pi pj
  · exact impossible lt pj pi

private theorem product_divides {m : ℕ} (f : Fin m → ℕ)
    (cop : ∀ {i j}, i≠j → (f i).Coprime (f j)) (s : Finset (Fin m)) (e : ℕ)
    (kills : ∀ i ∈ s, f i ∣ e) : (∏ i ∈ s, f i) ∣ e := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s miss ih =>
    rw [prod_insert miss]
    have ok : (f i).Coprime (∏ j ∈ s, f j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      exact cop (fun same => miss (same ▸ hj))
    exact ok.mul_dvd_of_dvd_of_dvd (kills i (mem_insert_self ..)) (ih (fun j hj => kills j (mem_insert_of_mem hj)))

private theorem few_dead {m B D e : ℕ} (f : Fin m → ℕ) (low : ∀ i, B≤f i)
    (cop : ∀ {i j}, i≠j → (f i).Coprime (f j)) (pos : 0<e) (base : 0<B) (small : e<B^(D+1)) :
    (univ.filter fun i => f i∣e).card≤D := by
  let s := univ.filter fun i => f i∣e
  by_contra! many
  have bigger : B^(D+1)≤B^s.card := Nat.pow_le_pow_right base (by exact many)
  have lower : B^s.card≤∏ i ∈ s, f i := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod' (s := s) (fun i _ => low i)
  have upper := Nat.le_of_dvd pos (product_divides f cop s e (fun _ hi => (mem_filter.mp hi).2))
  omega

private abbrev Space {m : ℕ} (f : Fin m → ℕ) := Fin 7 ⊕ (Σ i, Fin (f i))

private def permutation {m : ℕ} (f : Fin m → ℕ) : Perm (Space f) :=
  (finRotate 7).sumCongr (Equiv.sigmaCongrRight (fun i => finRotate (f i)))

private theorem rotates {n : ℕ} (a : Fin n) (e : ℕ) :
    ((finRotate n^e) a).val=(a.val+e)%n := by
  have := a.neZero
  induction e with
  | zero => simp [Nat.mod_eq_of_lt a.isLt]
  | succ e ih =>
    rw [pow_succ',mul_apply,finRotate_apply,Fin.val_add,ih]
    change ((a.val+e)%n+1%n)%n=(a.val+(e+1))%n
    rw [←Nat.add_mod,Nat.add_assoc]

private theorem fixed_iff {n : ℕ} (a : Fin n) (e : ℕ) : (finRotate n^e) a=a ↔ n∣e := by
  rw [Fin.ext_iff,rotates]
  have h := Nat.mod_eq_of_lt a.isLt
  constructor
  · intro eq
    have modEq : Nat.ModEq n (a.val+e) (a.val+0) := by simpa only [Nat.add_zero,Nat.ModEq,h] using eq
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' a.val modEq)
  · intro dv
    simpa only [Nat.ModEq,Nat.add_zero,h] using (Nat.modEq_zero_iff_dvd.mpr dv).add_left a.val

private theorem power_on_right {m : ℕ} (f : Fin m → ℕ) (i : Fin m) (z : Fin (f i)) (e : ℕ) :
    (permutation f^e) (.inr ⟨i,z⟩)=.inr ⟨i,(finRotate (f i)^e) z⟩ := by
  induction e generalizing z with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ,pow_succ (finRotate _),mul_apply,mul_apply]
    exact ih _

private theorem moving_blocks {m B e : ℕ} (f : Fin m → ℕ) (low : ∀ i, B≤f i) :
    (univ.filter fun i => ¬f i∣e).card*B ≤ (permutation f^e).support.card := by
  classical
  let alive := univ.filter fun i => ¬f i∣e
  let send (z : alive × Fin B) : (permutation f^e).support :=
    ⟨.inr ⟨z.1.val,z.2.castLE (low _)⟩, mem_support.mpr (by
      rw [power_on_right]; intro eq
      have same := (Sigma.mk.inj_iff.mp (Sum.inr.inj eq)).2
      exact (mem_filter.mp z.1.2).2 ((fixed_iff _ _).mp (eq_of_heq same)))⟩
  have injective : Injective send := by
    rintro ⟨⟨i,hi⟩,a⟩ ⟨⟨j,hj⟩,b⟩ eq
    have same := Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val eq))
    obtain rfl := same.1
    have raw : a.castLE (low i)=b.castLE (low i) := eq_of_heq same.2
    have k : a=b := Fin.ext (congrArg (fun t : Fin (f i) => t.val) raw)
    cases k; rfl
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,alive] using Fintype.card_le_of_injective send injective

private theorem power_on_left {m : ℕ} (f : Fin m → ℕ) (z : Fin 7) (e : ℕ) :
    (permutation f^e) (.inl z)=.inl ((finRotate 7^e) z) := by
  induction e generalizing z with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ,pow_succ (finRotate _),mul_apply,mul_apply]
    exact ih _

private theorem odd_order {m : ℕ} (f : Fin m → ℕ) (odd : ∀ i, Odd (f i)) :
    Odd (orderOf (permutation f)) := by
  let M := 7*∏ i, f i
  have seven : 7∣M := dvd_mul_right ..
  have all (i) : f i∣M := (dvd_prod_of_mem f (mem_univ i)).trans (dvd_mul_left ..)
  have kill : permutation f^M=1 := by
    ext1 x
    rcases x with i|⟨i,j⟩
    · exact (power_on_left f i M).trans (congrArg Sum.inl ((fixed_iff i M).mpr seven))
    · exact (power_on_right f i j M).trans (congrArg (fun z : Fin (f i) => (Sum.inr (Sigma.mk i z) : Space f)) ((fixed_iff j M).mpr (all i)))
  have oddM : Odd M := Odd.mul (by decide : Odd 7) (by
    have h (t : Finset (Fin m)) : Odd (∏ i ∈ t, f i) := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih => rw [prod_insert hi]; exact (odd i).mul ih
    exact h univ)
  exact oddM.of_dvd_nat (orderOf_dvd_of_pow_eq_one kill)

/-- Up to any polynomial exponent, the fraction of fixed points can be made
uniformly as small as desired while preserving a marked seven-cycle. -/
theorem polynomial_powers_few_fixed (D N F : ℕ) :
    ∃ n : ℕ, N≤n ∧ ∃ g : alternatingGroup (Fin n), Odd (orderOf g) ∧
      (∃ v : Fin 7 ↪ Fin n, ∀ i, g.val (v i)=v (finRotate 7 i)) ∧
      ∀ e : ℕ, 0<e → e≤255*n^D → F*(n-(g.val^e).support.card)≤n := by
  let m := 8+F*(D+1)
  let A := m.factorial
  let T := N + m*m + 8 + 255*(m+1)^D
  let B := T*A+1
  let f := lengthAt m T
  have apos : 1≤A := Nat.factorial_pos _
  have base : 0<B := Nat.succ_pos _
  have tbound : T≤T*A := Nat.le_mul_of_pos_right _ apos
  have low (i : Fin m) : B≤f i := by dsimp [f,B,lengthAt,A]; gcongr; omega
  have high (i : Fin m) : f i ≤ B+m*A := by
    change (T+i.val)*A+1≤T*A+1+m*A
    rw [Nat.add_mul]; have := Nat.mul_le_mul_right A i.isLt.le; omega
  let n := Fintype.card (Space f)
  have total : n=7+∑ i, f i := by simp [n]
  have smallSum : m*B≤∑ i, f i := by simpa using sum_le_sum (s := univ) (fun i _ => low i)
  have largeSum : (∑ i, f i)≤ m*(B+m*A) := by simpa using sum_le_sum (s := univ) (fun i _ => high i)
  have mass : 7+m*m*A≤B := by
    have gap : m*m+7≤T := by dsimp [T]; omega
    have aux := Nat.mul_le_mul_right A gap
    rw [Nat.add_mul] at aux
    dsimp [B]; omega
  have nmax : n≤(m+1)*B := by
    rw [total,Nat.add_mul,one_mul]; rw [Nat.mul_add,←Nat.mul_assoc] at largeSum; omega
  have deg : N≤n := by
    have nb : N≤B := by dsimp [T] at tbound; dsimp [B,T]; omega
    have lower : B≤ m*B := Nat.le_mul_of_pos_left _ (by dsimp [m]; omega)
    omega
  have two : 2∣A := Nat.dvd_factorial (by decide) (by dsimp [m]; omega)
  have odd (i : Fin m) : Odd (f i) := by
    obtain ⟨a,ha⟩ := two
    refine ⟨(T+i.val)*a,?_⟩; change (T+i.val)*A+1=_; rw [ha]; ring
  let eqv := Fintype.equivFin (Space f)
  let a : Perm (Fin n) := eqv.permCongr (permutation f)
  have oa : Odd (orderOf a) := by
    change Odd (orderOf (eqv.permCongrHom (permutation f)))
    rw [eqv.permCongrHom.orderOf_eq]; exact odd_order f odd
  let g : alternatingGroup (Fin n) := ⟨a,mem_alternatingGroup.mpr (by
    rcases Int.units_eq_one_or (sign a) with yes|no
    · exact yes
    · have bad := congrArg sign (pow_orderOf_eq_one a)
      simp only [map_pow,map_one,no,oa.neg_one_pow] at bad
      exact (by decide : (-1 : ℤˣ)≠1) bad |>.elim)⟩
  let slot : Fin 7 ↪ Space f := ⟨Sum.inl, Sum.inl_injective⟩
  let pin := slot.trans eqv.toEmbedding
  have mark (i) : a (pin i)=pin (finRotate 7 i) := by
    change eqv.permCongr (permutation f) (eqv (.inl i))=eqv (.inl (finRotate 7 i))
    simp [permutation]
  refine ⟨n,deg,g,by simpa only [←Subgroup.orderOf_coe] using oa,⟨pin,mark⟩,?_⟩
  intro e pos limit
  have expensive : 255*(m+1)^D<B := by dsimp [B,T] at *; omega
  have threshold : e<B^(D+1) := calc
    e ≤ 255*((m+1)*B)^D := limit.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nmax D))
    _ = (255*(m+1)^D)*B^D := by rw [mul_pow,mul_assoc]
    _ < B*B^D := Nat.mul_lt_mul_of_pos_right expensive (pow_pos base _)
    _ = B^(D+1) := (pow_succ' ..).symm
  have dead := few_dead f low (fun h => lengths_coprime h) pos base threshold
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun i => f i∣e)
  simp only [card_univ,Fintype.card_fin] at split
  let live := (univ.filter fun i => ¬f i∣e).card
  have survivors : m+1≤live+(D+1) := by dsimp [live]; omega
  let h := permutation f^e
  have moves : live*B≤h.support.card := moving_blocks (e := e) f low
  have missing : n-h.support.card≤(D+1)*B := by
    have a := Nat.mul_le_mul_right B survivors
    rw [Nat.add_mul live] at a; omega
  have fit : F*(D+1)≤ m := by dsimp [m]; omega
  have bound : F*(n-h.support.card)≤n := calc
    F*(n-h.support.card) ≤ F*((D+1)*B) := Nat.mul_le_mul_left F missing
    _ ≤ m*B := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right B fit
    _ ≤ n := by omega
  change F*(n-((eqv.permCongrHom (permutation f))^e).support.card)≤n
  rw [←map_pow]; change F*(n-(eqv.permCongr h).support.card)≤n
  have mapped : (eqv.permCongr h).support=h.support.map eqv.toEmbedding := by
    ext x
    obtain ⟨z,rfl⟩ := eqv.surjective x
    change eqv.toEmbedding z ∈ _ ↔ eqv.toEmbedding z ∈ _
    rw [Finset.mem_map',Perm.mem_support,Perm.mem_support]
    change eqv.permCongr h (eqv z) ≠ eqv z ↔ h z≠z
    simp
  simpa only [mapped,card_map] using bound

/-- The three-quarter version is convenient for applying the ambient comparison estimate. -/
theorem polynomial_power_obstruction (D N : ℕ) :
    ∃ n : ℕ, N≤n ∧ ∃ g : alternatingGroup (Fin n), Odd (orderOf g) ∧
      (∃ v : Fin 7 ↪ Fin n, ∀ i, g.val (v i)=v (finRotate 7 i)) ∧
      ∀ e : ℕ, 0<e → e≤255*n^D → 3*n≤4*(g.val^e).support.card := by
  obtain ⟨n,deg,g,odd,mark,small⟩ := polynomial_powers_few_fixed D N 4
  exact ⟨n,deg,g,odd,mark,fun e pos bound => by have := small e pos bound; omega⟩

/-- Even allowing a different ambient permutation for each exponent, the comparison score
stays at least three times the degree for the whole polynomial range. -/
theorem all_comparisons_obstructed (D N : ℕ) :
    ∃ n : ℕ, max N 400≤n ∧ ∃ g : alternatingGroup (Fin n), Odd (orderOf g) ∧
      (∃ v : Fin 7 ↪ Fin n, ∀ i, g.val (v i)=v (finRotate 7 i)) ∧
      ∀ e : ℕ, 0<e → e≤n^D → ∀ h : Perm (Fin n),
        3*n ≤ 20*(BabaiSeressBrokenEdges.breaks ((g.val^e)^4) (h*(g.val^e)*h⁻¹)).card+
          8*(h^2).support.card := by
  obtain ⟨n,large,g,odd,pins,barrier⟩ := polynomial_power_obstruction D (max N 400)
  refine ⟨n,large,g,odd,pins,?_⟩
  intro e pos bound h
  let p := g.val^e
  have po : Odd (orderOf p) := (show Odd (orderOf g.val) by simpa only [Subgroup.orderOf_coe] using odd).of_dvd_nat (orderOf_pow_dvd (x := g.val) e)
  obtain ⟨k,hk⟩ := exists_pow_eq_self_of_coprime (x := p) po.coprime_two_left
  have nt : BabaiSeressLetterPeriods.NoTwo p := by
    intro x ht
    have a := IsFixedPt.perm_pow (show IsFixedPt (p^2 : Perm (Fin n)) x from ht) k
    rwa [hk] at a
  have lower := barrier (e*255) (Nat.mul_pos pos (by decide)) (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 255 bound)
  rw [pow_mul] at lower
  have upper := BabaiSeressLetterPeriods.support_power_255 h p nt
  change 3*n≤4*(p^255).support.card at lower
  change 3*n≤20*(BabaiSeressBrokenEdges.breaks (p^4) (h*p*h⁻¹)).card+8*(h^2).support.card
  omega

end BabaiSeressPowerBarrier

#print axioms BabaiSeressPowerBarrier.polynomial_powers_few_fixed
#print axioms BabaiSeressPowerBarrier.polynomial_power_obstruction
#print axioms BabaiSeressPowerBarrier.all_comparisons_obstructed
