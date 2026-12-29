import Window
import Propagate

/-!
# A unified growth criterion for the A301743 permutation question

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Original question by Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
Uses the guarded cut argument from Left to Solve PR 385781, as adapted
in Window. No shift closure of the intermediate family is assumed.
-/

namespace Sum301
open OMA.S_oeis_a301743
open OMA.R_oeis_a301743_R1_H2_R1_H2_R1
open scoped Classical

/-- A failed deletion removes the first digit and normalizes leading
zeroes. The exponent is forced when membership actually fails. -/
def Loss (P : ℕ → Prop) (x : ℕ) : Prop :=
  P x ∧ ∃ d, x < 10^(d+1) ∧ ¬ P (x % 10^d)

/-- No prefix closure, injective enumeration, or density limit needed. -/
theorem lost_growth {P : ℕ → Prop} (full : FullGrowth P)
    (p : ℕ) (missing : ∀ x, P x → ∀ n : ℕ, x / 10^n ≠ p) :
    FullGrowth (Loss P) := by
  apply propagate full
  intro K
  let k := p+K+1
  have hp : k < 10^k := Nat.lt_pow_self (by decide)
  refine ⟨10^k,by unfold k at *;omega,by unfold k at *;omega,k*10^k,?_⟩
  intro j
  let n := k*j
  have bound := missing_block P n k p (by unfold k at *;omega) (fun x hx => missing x hx n)
  let A := fun t : ℕ => (Finset.range (10^t)).filter P
  let B := fun t : ℕ => (A t).filter (fun y => ∃ d, y < 10^(d+1) ∧ ¬ P (y%10^d))
  change (A (n+k)).card ≤ (10^k-1)*(A n).card + k*10^k*(B (n+k)).card at bound
  have sub : B (n+k) ⊆ below (Loss P) (10^(n+k)) := by
    intro x hx
    simp only [B,A,Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨hx.1.1,hx.1.2,hx.2⟩
  rw [←pow_mul,←pow_mul,Nat.mul_succ]
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card sub)) _)

def Between (a : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  P 0 ∧ (∀ i, P (a i)) ∧
    ∀ x, P x → ∃ i, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse

theorem quotient_prefix {p n x : ℕ} (hp : 0 < p) (he : x / 10^n = p) :
    (Nat.digits 10 p).reverse <+: (Nat.digits 10 x).reverse := by
  have hlen : (Nat.digits 10 (x % 10^n)).length ≤ n :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have hh := Nat.digits_append_zeroes_append_digits (b:=10)
    (k:=n-(Nat.digits 10 (x%10^n)).length) (n:=x%10^n) (by decide) hp
  rw [Nat.add_sub_of_le hlen, ←he, Nat.mod_add_div,he] at hh
  rw [←hh,List.reverse_append]
  exact ⟨_,rfl⟩

/-- The added digit 1 guards the cut and the zeroes clear the seed. -/
theorem forbidden {a : ℕ → ℕ} (ha : IsLexEarliest a) {P : ℕ → Prop}
    (between : Between a P) {m : ℕ} (hm : 0 < m) (miss : ¬ ∃ i, a i = m) :
    ∃ p, ∀ x, P x → ∀ n : ℕ, x / 10^n ≠ p := by
  let h := (Finset.range 12).sup a
  let p := 10^h*(1+10*m)
  have big : h < p := (Nat.lt_pow_self (by decide : 1 < 10)).trans_le
    (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨p,?_⟩
  intro x hx n eq
  obtain ⟨i,hi⟩ := between.2.2 x hx
  have hit := (quotient_prefix (by omega : 0 < p) eq).trans hi
  obtain ⟨v,hv⟩ := hit
  have hj : 12 ≤ i := by
    by_contra! lt
    have hle : a i ≤ h := Finset.le_sup (f:=a) (Finset.mem_range.mpr lt)
    have val := congrArg (fun w : List ℕ => Nat.ofDigits 10 w.reverse) hv
    simp only [List.reverse_append,List.reverse_reverse,Nat.ofDigits_append,
      Nat.ofDigits_digits,List.length_reverse] at val
    have ht : p ≤ 10^v.length*p := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hd := Nat.digits_append_zeroes_append_digits (b:=10) (n:=0) (k:=h)
    (by decide) (show 0 < 1+10*m by omega)
  simp only [Nat.digits_zero,List.length_nil,Nat.zero_add,List.nil_append] at hd
  rw [Nat.digits_add 10 (by decide) 1 m (by decide) (Or.inl (by decide))] at hd
  change _ = Nat.digits 10 p at hd
  rw [←hd,List.reverse_append,List.reverse_cons,List.append_assoc,List.append_assoc] at hv
  obtain ⟨j,_,he⟩ := guarded_cut ha (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
    hj hm (d:=1) (by decide) hv.symm
  exact miss ⟨j,he⟩

/-- Every family between the actual terms and all their prefixes,
including zero, gives the very same test for the full conjecture. -/
theorem permutation_test {a : ℕ → ℕ} (ha : IsLexEarliest a) {P : ℕ → Prop}
    (between : Between a P) :
    (Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i = m) ↔
      FullGrowth P ∧ ¬ FullGrowth (Loss P) := by
  constructor
  · intro h
    have all (x : ℕ) : P x := by
      rcases Nat.eq_zero_or_pos x with hx|hx
      · exact hx.symm ▸ between.1
      obtain ⟨i,hi⟩ := h.2.2 x hx
      rw [←hi]
      exact between.2.1 _
    constructor
    · intro b hb
      refine ⟨1,?_⟩
      intro S hs
      have sub : Finset.range b ⊆ S := by
        intro x hx
        exact hs x (by simpa using Finset.mem_range.mp hx) (all x)
      have ht := Finset.card_le_card sub
      rw [Finset.card_range] at ht
      rw [pow_one]
      omega
    · intro g
      obtain ⟨j,hj⟩ := g 2 (by decide)
      have he := hj ∅ (by
        rintro x _ ⟨_,d,_,hd⟩
        exact (hd (all _)).elim)
      simp at he
  · rintro ⟨full,thin⟩
    have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
    refine ⟨hv.2.1,hv.1,?_⟩
    intro m hm
    by_contra miss
    obtain ⟨p,hp⟩ := forbidden ha between hm miss
    exact thin (lost_growth full p hp)

theorem terms_between (a : ℕ → ℕ) : Between a (fun x => x=0 ∨ x ∈ Set.range a) := by
  refine ⟨Or.inl rfl,fun i => Or.inr ⟨i,rfl⟩,?_⟩
  rintro x (rfl|⟨i,rfl⟩)
  · exact ⟨0,by simp⟩
  · exact ⟨i,⟨[],by simp⟩⟩

theorem prefixes_between (a : ℕ → ℕ) :
    Between a (fun x => ∃ i, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse) :=
  ⟨⟨0,by simp⟩,fun i => ⟨i,⟨[],by simp⟩⟩,fun _ h => h⟩

end Sum301
