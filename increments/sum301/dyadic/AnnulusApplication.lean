import AnnulusRigidity
import DyadicCompanion

/-!
# Consecutive interval counts, exact suffix recurrence and insertion

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
See DirectDyadic.lean for the original sources of the guarded cut.
-/

namespace Sum301.Annulus
open Filter Topology Sum301.Dyadic
open OMA.S_oeis_a301743 OMA.R_oeis_a301743_R2
open scoped Classical
noncomputable section

def amount (a : ℕ → ℕ) (x : ℕ) : ℝ := hits a x

/-- Every positive leading block reappears arbitrarily late. This part
uses no special property of the parser. -/
theorem frequent_prefix {a : ℕ → ℕ} {q : ℝ} (reg : Regular (amount a) q)
    {p : ℕ} (hp : 0 < p) (N : ℕ) :
    ∃ i ≥ N, (Nat.digits 10 p).reverse <+: (Nat.digits 10 (a i)).reverse := by
  let E := (Finset.range N).sup a
  have mono : Monotone (amount a) := by
    intro x y le
    unfold amount
    exact_mod_cast hits_mono a le
  obtain ⟨k,hk,g⟩ := increases mono reg p hp E
  have h : hits a (p*10^k) < hits a ((p+1)*10^k) := by
    unfold amount at g
    exact_mod_cast g
  let P := fun x : ℕ => ∃ i ≥ N, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
  have closed (x : ℕ) (hx : P x) : P (x/10) := by
    by_cases hz : x=0
    · simpa [hz] using hx
    obtain ⟨i,hi,pre⟩ := hx
    have hd : Nat.digits 10 x = x%10 :: Nat.digits 10 (x/10) := by
      have e := Nat.digits_add 10 (by decide) (x%10) (x/10) (by omega) (by omega)
      rwa [Nat.mod_add_div] at e
    rw [hd,List.reverse_cons] at pre
    exact ⟨i,hi,(List.prefix_append _ _).trans pre⟩
  change P p
  by_contra hole
  apply h.not_ge
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter,Finset.mem_range] at hx ⊢
  refine ⟨?_,hx.2⟩
  by_contra! lo
  obtain ⟨i,hi⟩ := hx.2
  have big : E < x := by
    calc
      E ≤ k := hk
      _ < 10^k := Nat.lt_pow_self (by decide)
      _ ≤ p*10^k := Nat.le_mul_of_pos_left _ hp
      _ ≤ x := lo
  have ni : N ≤ i := by
    by_contra! lt
    have sm : a i ≤ E := Finset.le_sup (f:=a) (Finset.mem_range.mpr lt)
    omega
  have px : P x := ⟨i,ni,by rw [hi]⟩
  have l := (Nat.le_div_iff_mul_le (by positivity : 0<10^k)).mpr lo
  have r := (Nat.div_lt_iff_lt_mul (by positivity : 0<10^k)).mpr hx.1
  have eq : x/10^k = p := by omega
  have d := discard closed px k
  rw [eq] at d
  exact hole d

/-- Every suffix starting in a nonzero digit, including the full
suffix at the second nonzero digit, is exposed at arbitrarily late
term boundaries. The zeroes inside the suffix stay in place. -/
theorem frequent_suffix {a : ℕ → ℕ} {q : ℝ} (reg : Regular (amount a) q)
    (i : ℕ) (w : List ℕ) (e : ℕ) (u : List ℕ)
    (he : (Nat.digits 10 (a i)).reverse = w ++ e::u) (hn : e ≠ 0) (N : ℕ) :
    ∃ j ≥ N, e::u <+: (Nat.digits 10 (a j)).reverse := by
  have digit (v : ℕ) (hv : v ∈ e::u) : v < 10 := by
    have hx : v ∈ (Nat.digits 10 (a i)).reverse := by rw [he]; exact List.mem_append_right w hv
    exact Nat.digits_lt_base (by decide : 1<10) (List.mem_reverse.mp hx)
  let p := Nat.ofDigits 10 (e::u).reverse
  have eq : (Nat.digits 10 p).reverse = e::u := by
    unfold p
    rw [Nat.digits_ofDigits 10 (by decide) _ (fun v hv => digit v (List.mem_reverse.mp hv)) ?_,
      List.reverse_reverse]
    intro h
    rw [List.getLast_eq_head_reverse h]
    simpa using hn
  have hp : 0 < p := by
    by_contra! h
    simp [show p=0 by omega] at eq
  rw [←eq]
  exact frequent_prefix reg hp N

theorem hits_all {a : ℕ → ℕ} (ha : IsLexEarliest a) {q : ℝ}
    (reg : Regular (amount a) q) :
    Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i=m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  refine ⟨hv.2.1,hv.1,?_⟩
  intro m hm
  obtain ⟨i,hi,w,he⟩ := frequent_prefix reg (show 0 < 10*m+1 by omega) 12
  rw [Nat.add_comm (10*m),Nat.digits_add 10 (by decide) 1 m (by decide)
    (Or.inl (by decide)),List.reverse_cons,List.append_assoc] at he
  obtain ⟨j,_,e⟩ := guarded_cut ha hv hi hm (d:=1) (by decide) (u:=w) he.symm
  exact ⟨j,e⟩

theorem regular_of_onto {a : ℕ → ℕ} (pos : ∀ i, 0 < a i)
    (onto : ∀ m, 0 < m → ∃ i, a i=m) : Regular (amount a) 2 := by
  have count (x : ℕ) (hx : 0<x) : inc (amount a) x = (x:ℝ) := by
    have h : hits a (2*x) = hits a x+x := by
      rw [all_hits pos onto (by positivity),all_hits pos onto hx]
      omega
    unfold inc amount
    rw [h,Nat.cast_add]
    ring
  refine ⟨by norm_num,?_⟩
  intro b hb
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [count _ (by positivity),count _ (by positivity),Nat.cast_mul,Nat.cast_ofNat]
  field_simp

/-- The positive number q is not specified in the hypothesis. -/
theorem regular_iff {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i=m) ↔
     ∃ q, Regular (amount a) q :=
  ⟨fun h => ⟨2,regular_of_onto h.2.1 h.2.2⟩,fun ⟨_,reg⟩ => hits_all ha reg⟩

end
end Sum301.Annulus
