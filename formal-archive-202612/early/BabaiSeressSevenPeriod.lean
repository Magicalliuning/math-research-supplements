import BabaiSeressLetterPeriods

/-! # 带七循环的短词与环境对合 -/

namespace BabaiSeressSevenPeriod

open Equiv Equiv.Perm Finset BabaiSeressBrokenEdges BabaiSeressLetterPeriods
  BabaiSeressDiameterTransfer BabaiSeressPrimeFreeGenerators
open scoped Classical

universe u
variable {X : Type u} [Fintype X] [DecidableEq X]

private theorem word_power {G : Type*} [Group G] {T : Set G} {L : ℕ} {g : G}
    (gc : Short T L g) (j : ℕ) : Short T (j*L) (g^j) := by
  induction j with
  | zero => intro x; simp
  | succ j ih => simpa only [Nat.succ_mul,pow_succ] using short_mul ih gc

omit [Fintype X] [DecidableEq X] in
private theorem no_two_of_odd {g : Perm X} (odd : Odd (orderOf g)) : NoTwo g := by
  obtain ⟨k,hk⟩ := exists_pow_eq_self_of_coprime (x := g) odd.coprime_two_left
  intro x h
  have powFix := Function.IsFixedPt.perm_pow (show Function.IsFixedPt (g^2 : Perm X) x from h) k
  rw [hk] at powFix
  exact powFix

/-- Discarding the two-primary part always costs at most one factor of the degree. -/
theorem odd_power_of_short_word {S : Set (alternatingGroup X)} {u : alternatingGroup X}
    {L : ℕ} (cost : Short S L u) (pos : 0<Fintype.card X) (part : 7∣orderOf u) :
    ∃ e : ℕ, 0<e ∧ e≤Fintype.card X ∧ ¬3∣e ∧ ¬7∣e ∧ Odd (orderOf (u^e)) ∧
      7∣orderOf (u^e) ∧ Short S (Fintype.card X*L) (u^e) := by
  let e := 2^(orderOf u).factorization 2
  have ep : 0<e := pow_pos (by decide) _
  have cap : e≤Fintype.card X := by
    simpa only [e,Subgroup.orderOf_coe] using prime_part_le_degree u.val 2 pos
  have dv : e∣orderOf u := Nat.ordProj_dvd ..
  have ord : orderOf (u^e)=orderOf u/e := orderOf_pow_of_dvd ep.ne' dv
  have prime : Nat.Prime 7 := by decide
  have no : ¬7∣e := fun h => (by decide : ¬7∣2) (prime.dvd_of_dvd_pow h)
  refine ⟨e,ep,cap,fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h),
    no,?_,?_,short_mono (Nat.mul_le_mul_right L cap) (word_power cost _)⟩
  · rw [ord,← Nat.not_even_iff_odd,even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two (orderOf_pos u).ne'
  · rw [ord]
    have h : 7∣e*(orderOf u/e) := by rw [Nat.mul_div_cancel' dv]; exact part
    exact (prime.dvd_mul.mp h).resolve_left no

/-- The length of the permutation `s` is unrestricted. -/
theorem supported_power {S : Set (alternatingGroup X)} {g : alternatingGroup X} {L : ℕ}
    (cost : Short S L g) (odd : Odd (orderOf g)) (seven : 7 ∣ orderOf g) :
    g^255≠1 ∧ Short S (255*L) (g^255) ∧ ∀ s : Perm X,
      (g^255).val.support.card ≤ 5*(breaks (g.val^4) (s*g.val*s⁻¹)).card+2*(s^2).support.card := by
  refine ⟨fun h => (by decide : ¬7∣255) (seven.trans (orderOf_dvd_of_pow_eq_one h)),
    word_power cost 255,fun s => support_power_255 s g.val (no_two_of_odd ?_)⟩
  simpa only [Subgroup.orderOf_coe] using odd

/-- The short odd word and its nonidentity 255th power are chosen first.
Their support inequality holds simultaneously for all ambient permutations. -/
theorem seven_marked_power {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    (v : Fin 7 ↪ X) (room : 9≤Fintype.card X) :
    ∃ g : alternatingGroup X, Short S (Fintype.card X^8) g ∧ Odd (orderOf g) ∧
      (∃ j : ℕ, ¬7∣j ∧ ∀ i, g.val (v i)=v ((finRotate 7^j) i)) ∧
      g^255≠1 ∧ Short S (255*Fintype.card X^8) (g^255) ∧
      ∀ s : Perm X, (g^255).val.support.card ≤
        5*(breaks (g.val^4) (s*g.val*s⁻¹)).card+2*(s^2).support.card := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ord : orderOf (finRotate 7)=7 := orderOf_eq_prime
    (by decide : finRotate 7 ^ 7=1) (by decide : finRotate 7≠1)
  obtain ⟨g,gc,two,seven,mark⟩ := short_prime_free_pins gen 2 7 (by decide) (by decide) (by decide)
    v (finRotate 7) ord room
  have odd : Odd (orderOf g) := Nat.not_even_iff_odd.mp (fun h => two (even_iff_two_dvd.mp h))
  exact ⟨g,gc,odd,mark,supported_power gc odd seven⟩

/-- A Hamming approximation by an ambient permutation with many fixed points
in its square yields a polynomial diameter, using only the original word for `g`. -/
theorem diameter_of_ambient_letter (D : ℕ) : ∃ C : ℕ, ∀ (X : Type u) [Fintype X] [DecidableEq X],
    ∀ (S : Set (alternatingGroup X)), Subgroup.closure S=⊤ → 2≤Fintype.card X →
    ∀ g : alternatingGroup X, Short S (Fintype.card X^D) g → Odd (orderOf g) → 7 ∣ orderOf g →
    ∀ s : Perm X, 20*(breaks (g.val^4) (s*g.val*s⁻¹)).card+8*(s^2).support.card≤Fintype.card X →
    (BabaiSeressConjectures.cayleyGraph S).diam≤Fintype.card X^C := by
  obtain ⟨C,finish⟩ := BabaiSeressBlockDiameter.uniform_seed_diameter.{u} (D+8)
  refine ⟨C,?_⟩
  intro X _ _ S gen n g cost odd seven s cap
  obtain ⟨ne,cp,bound⟩ := supported_power cost odd seven
  have charge : 255≤Fintype.card X^8 := (by decide : 255≤2^8).trans (Nat.pow_le_pow_left n _)
  have short := short_mono (Nat.mul_le_mul_right (Fintype.card X^D) charge) cp
  rw [Nat.mul_comm,← pow_add] at short
  exact finish X S gen (by omega) _ ne short (Or.inl (by have := bound s; omega))

end BabaiSeressSevenPeriod

#print axioms BabaiSeressSevenPeriod.supported_power
#print axioms BabaiSeressSevenPeriod.seven_marked_power
#print axioms BabaiSeressSevenPeriod.diameter_of_ambient_letter
