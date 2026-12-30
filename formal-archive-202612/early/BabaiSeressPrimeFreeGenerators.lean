import BabaiSeressMarkedSquare
import BabaiSeressConjugateGrowth
import BabaiSeressOrderWindow
import Mathlib.Data.Nat.Factorization.Basic

/-! # 从任意生成集取得原字长可控的奇阶生成元 -/

namespace BabaiSeressPrimeFreeGenerators

open Equiv Equiv.Perm Function Finset BabaiSeressDiameterTransfer BabaiSeressMatchingAverage
  BabaiSeressMarkedSquare BabaiSeressConjugateGrowth

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Each prime-power part of a permutation order fits inside a single cycle. -/
theorem prime_part_le_degree (g : Perm X) (p : ℕ) (pos : 0<Fintype.card X) :
    p^(orderOf g).factorization p≤Fintype.card X := by
  induction g using cycle_induction_on with
  | base_one => simpa using (Nat.succ_le_of_lt pos)
  | base_cycles g cyc => rw [cyc.orderOf]; exact (Nat.ordProj_le p (by have := cyc.two_le_card_support; omega)).trans (card_le_univ _)
  | induction_disjoint a b dis _ ha hb =>
    rw [dis.orderOf,Nat.factorization_lcm (orderOf_pos a).ne' (orderOf_pos b).ne',Finsupp.sup_apply]
    rcases le_total ((orderOf a).factorization p) ((orderOf b).factorization p) with ab|ba
    · simpa [sup_eq_right.mpr ab] using hb
    · simpa [sup_eq_left.mpr ba] using ha

private theorem powers {G : Type*} [Group G] {S : Set G} {g : G} {L : ℕ} (gc : Short S L g) (j : ℕ) :
    Short S (j*L) (g^j) := by
  induction j with
  | zero => intro x; simp
  | succ j ih => simpa [pow_succ,Nat.succ_mul] using short_mul ih gc

/-- If q and p are different primes, every original generating set admits a
short p-free order divisible by q. The prescribed q-cycle forces q to survive removing the p-part. -/
theorem short_prime_free_pins {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (p q : ℕ) (pp : Nat.Prime p) (qp : Nat.Prime q) (diff : q≠p)
    {m : ℕ} (v : Fin m ↪ X) (σ : Perm (Fin m)) (ord : orderOf σ=q) (room : m+2≤Fintype.card X) :
    ∃ g : alternatingGroup X, Short S (Fintype.card X^(m+1)) g ∧
      ¬p ∣ orderOf g ∧ q ∣ orderOf g ∧
      ∃ e : ℕ, ¬q ∣ e ∧ ∀ i, g.val (v i)=v ((σ^e) i) := by
  obtain ⟨b,hit⟩ := tuple_transporter (by simpa using room) v (σ.toEmbedding.trans v)
  obtain ⟨a,ac,same⟩ := short_transporter gen v b
  have pin (i) : a.val (v i)=v (σ i) := DFunLike.congr_fun (same.trans hit) i
  have qa : q ∣ orderOf a := ord ▸ order_dvd_of_pins v a σ pin
  let e := p^(orderOf a).factorization p
  have cv : Short S (Fintype.card X^m) a := short_mono (by rw [Fintype.card_embedding_eq,Fintype.card_fin]; exact Nat.descFactorial_le_pow ..) ac
  have limit : e≤Fintype.card X := by
    simpa only [e,Subgroup.orderOf_coe] using prime_part_le_degree a.val p (by omega)
  have dv : e ∣ orderOf a := Nat.ordProj_dvd ..
  have ordg : orderOf (a^e)=orderOf a/e := orderOf_pow_of_dvd (pow_ne_zero _ pp.ne_zero) dv
  have prod : e*(orderOf a/e)=orderOf a := Nat.mul_div_cancel' dv
  have no : ¬q ∣ e := fun h => diff ((Nat.dvd_prime pp).mp (qp.dvd_of_dvd_pow h) |>.resolve_left qp.ne_one)
  refine ⟨a^e,short_mono ?_ (powers cv e),?_,?_,e,no,?_⟩
  · rw [pow_succ']; exact Nat.mul_le_mul_right _ limit
  · rw [ordg]; exact Nat.not_dvd_ordCompl pp (orderOf_pos a).ne'
  · rw [← prod] at qa
    exact ordg ▸ (qp.dvd_mul.mp qa).resolve_left no

  · intro i
    have acts (j : ℕ) (x : Fin m) : (a^j).val (v x)=v ((σ^j) x) := by
      induction j generalizing x with
      | zero => rfl
      | succ j ih => simpa only [pow_succ,Subgroup.coe_mul,mul_apply,pin] using ih (σ x)
    exact acts e i

/-- All replacement letters belong to one odd-order conjugacy class, and each
one has length at most n⁴+2n² in the input generating set. -/
theorem odd_conjugate_generators {n : ℕ} (large : 5≤n) {S : Set (alternatingGroup (Fin n))}
    (gen : Subgroup.closure S=⊤) :
    ∃ (a : alternatingGroup (Fin n)) (T : Set (alternatingGroup (Fin n))),
      Odd (orderOf a) ∧ 3 ∣ orderOf a ∧ Subgroup.closure T=⊤ ∧
      ∀ t ∈ T, IsConj a t ∧ Short S (n^4+2*n^2) t := by
  let σ : Perm (Fin 3) := finRotate 3
  have ord : orderOf σ=3 := orderOf_eq_prime (by decide : σ^3=1) (by decide : σ≠1)
  obtain ⟨v⟩ := Embedding.nonempty_of_card_le (show Fintype.card (Fin 3)≤Fintype.card (Fin n) by simp; omega)
  obtain ⟨a,ac,odd,three,_⟩ := short_prime_free_pins gen 2 3 (by decide) (by decide) (by decide) v σ ord (by simp; omega)
  have ne : a≠1 := by rintro rfl; simp at three
  have := alternatingGroup.isSimpleGroup (α := Fin n) (by simpa)
  have bound : Nat.card (alternatingGroup (Fin n))<2^(n^2) := calc
    _ ≤ Nat.card (Perm (Fin n)) := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = n.factorial := by rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    _ ≤ n^n := n.factorial_le_pow
    _ < (2^n)^n := Nat.pow_lt_pow_left n.lt_two_pow_self (by omega)
    _ = _ := by rw [← pow_mul,sq]
  refine ⟨a,_,Nat.not_even_iff_odd.mp (fun ev => odd (even_iff_two_dvd.mp ev)),three,
    short_conjugates_generate gen ne (n^2) bound,?_⟩
  rintro _ ⟨h,hc,rfl⟩
  rw [Fintype.card_fin] at ac
  exact ⟨isConj_iff.mpr ⟨h,rfl⟩,short_mono (show n^2+n^4+n^2≤n^4+2*n^2 by omega)
    (short_mul (short_mul hc ac) (short_inv hc))⟩

/-- The odd class may vary with the generating set. The diameter exponent is
chosen before either the degree or the class. -/
theorem conjecture_iff_odd_conjugate_generators :
    (type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating) ↔
    ∃ D : ℕ, ∀ n : ℕ, 5≤n → ∀ (a : alternatingGroup (Fin n)) (T : Set (alternatingGroup (Fin n))),
      Odd (orderOf a) → 3 ∣ orderOf a → (∀ t ∈ T, IsConj a t) → Subgroup.closure T=⊤ →
      (BabaiSeressConjectures.cayleyGraph T).diam≤n^D := by
  constructor
  · rintro ⟨D,bound⟩
    refine ⟨D,fun n _ _ T _ _ _ gen => ?_⟩
    have le : (BabaiSeressConjectures.cayleyGraph T).diam≤BabaiSeressConjectures.groupDiam (alternatingGroup (Fin n)) := by
      apply le_csSup
      · apply (Set.finite_range (fun U : Set (alternatingGroup (Fin n)) => (BabaiSeressConjectures.cayleyGraph U).diam)).bddAbove.mono
        rintro _ ⟨U,_,rfl⟩; exact ⟨U,rfl⟩
      · exact ⟨T,gen,rfl⟩
    exact le.trans (by exact_mod_cast bound n)
  · rintro ⟨D,bound⟩
    apply BabaiSeressOrderWindow.conjecture_iff_short_order_window.mpr
    refine ⟨D+5,fun n big S gen => ?_⟩
    obtain ⟨a,T,odd,three,tg,letters⟩ := odd_conjugate_generators (by omega) gen
    have diam := diameter_transfer tg (fun t ht => (letters t ht).2)
    have td := bound n (by omega) a T odd three (fun t ht => (letters t ht).1) tg
    have budget : n^4+2*n^2≤n^5 := calc
      _ ≤ 3*n^4 := by have : n^2≤n^4 := Nat.pow_le_pow_right (by omega) (by decide); omega
      _ ≤ n*n^4 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_succ' ..).symm
    have cap := diam.trans (Nat.mul_le_mul budget td)
    rw [← pow_add,Nat.add_comm 5 D] at cap
    obtain ⟨g,lo,hi⟩ := BabaiSeressOrderWindow.exists_order_in_window n big
    exact ⟨g,BabaiSeressOrderWindow.short_of_cayley_diameter gen cap g,lo,hi⟩

end BabaiSeressPrimeFreeGenerators

#print axioms BabaiSeressPrimeFreeGenerators.short_prime_free_pins

#print axioms BabaiSeressPrimeFreeGenerators.conjecture_iff_odd_conjugate_generators
