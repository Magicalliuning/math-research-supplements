import Marker
import LocalTest
import Crossings

/-!
# Unmarked decimal words, terminal congruences, and failed returns

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Original question: https://oeis.org/A301743.
-/

namespace Sum301
open OMA.S_oeis_a301743
open Crossings

def Disjunctive (a : ℕ → ℕ) : Prop :=
  ∀ w : List ℕ, (∀ d ∈ w, d < 10) → ∃ n, w <:+: digitStr a n

def AllEndings (a : ℕ → ℕ) : Prop :=
  ∀ k r : ℕ, r < 10^k → ∀ N, ∃ i ≥ N, a i % 10^k = r

theorem render {d : ℕ} {w : List ℕ} (hd : d ≠ 0) (hw : ∀ t ∈ d::w, t < 10) :
    ∃ p, 0 < p ∧ D p = d::w := by
  let p := V (d::w)
  have h : D p = d::w := by
    unfold p D V
    rw [Nat.digits_ofDigits 10 (by decide) _ (fun v hv => hw _ (List.mem_reverse.mp hv)) ?_,
      List.reverse_reverse]
    intro h
    rw [List.getLast_eq_head_reverse h]
    simpa using hd
  exact ⟨p,by
    by_contra! hp
    rw [show p = 0 by omega] at h
    simp [D] at h,h⟩

theorem suffix_of_mod {x r n : ℕ} (h : x%10^n=r) :
    ∃ u, D x = u ++ D r := by
  by_cases hx : x/10^n = 0
  · have eq := Nat.mod_add_div x (10^n)
    rw [hx,h] at eq
    exact ⟨[],by rw [show x=r by omega,List.nil_append]⟩
  have hl : (Nat.digits 10 (x%10^n)).length ≤ n :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have he := Nat.digits_append_zeroes_append_digits (b:=10)
    (k:=n-(Nat.digits 10 (x%10^n)).length) (n:=x%10^n)
    (by decide) (Nat.pos_of_ne_zero hx)
  rw [Nat.add_sub_of_le hl,Nat.mod_add_div,h] at he
  unfold D
  rw [←he,List.reverse_append,List.reverse_append,← List.append_assoc]
  exact ⟨_,rfl⟩

/-- Density in a single terminal class, even for a family of prefixes,
forces every word to occur somewhere in the raw stream. -/
theorem dense_to_words {a : ℕ → ℕ} {P : ℕ → Prop} (between : Between a P)
    {k c : ℕ} (hc : c < 10^k) (hd : DenseAt 10 P k c) : Disjunctive a := by
  intro w hw
  obtain ⟨y,hy,hY⟩ := render (w:=w) (by decide : (1:ℕ) ≠ 0) (by
    intro t ht
    rcases List.mem_cons.mp ht with h|h
    · omega
    · exact hw t h)
  let r := c + 10^k*y
  have hr : 0 < r := by unfold r; positivity
  have hmod : r % 10^k = c := by unfold r;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
  have high : r < 10^(k+r) := (Nat.lt_pow_self (by decide : 1 < 10)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  obtain ⟨x,hx,ex⟩ := hd (k+r) (by omega) r high hmod
  obtain ⟨i,t,he⟩ := between.2.2 _ hx
  obtain ⟨u,hu⟩ := suffix_of_mod ex
  have hq : r / 10^k = y := by
    unfold r;rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hc,Nat.zero_add]
  obtain ⟨v,hv⟩ := quotient_prefix hy hq
  change D y ++ v = D r at hv
  change D x ++ t = D (a i) at he
  refine ⟨i+1,digitStr a i ++ u ++ [1],v ++ t,?_⟩
  rw [step,←he,hu,←hv,hY]
  simp

/-- Term lengths diverge. A padded double occurrence lies wholly inside
a term at least once, and a guard makes the desired suffix an exact ending. -/
theorem words_to_endings {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (words : Disjunctive a) : AllEndings a := by
  have valid := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  intro k r hr N
  let H := (Finset.range N).sup a
  let q := r + 10^k*(H+1)
  have big : H < q := by
    have h := Nat.le_mul_of_pos_left (H+1) (by positivity : 0 < 10^k)
    unfold q;omega
  have pos : 0 < q := by omega
  have qmod : q % 10^k = r := by
    unfold q;rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  have legal : ∀ t ∈ D q ++ [1], t < 10 := by
    intro t ht
    rcases List.mem_append.mp ht with h|h
    · exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp h)
    · simp at h;omega
  obtain ⟨i,hi,l,v,he⟩ := OMA.R_oeis_a301743_R1_H2_R3.inside_term valid.2.1
    words _ legal (by simp) 12
  have ht : D (a i) = (l ++ D q) ++ 1::v := by
    change _ = D (a i) at he
    rw [←he];simp
  have norm : ∃ z, 0 < z ∧ D z = l ++ D q := by
    obtain ⟨d,w,hd,hne⟩ := starts (valid.1 i)
    cases h : l ++ D q with
    | nil =>
      have hh := (List.append_eq_nil_iff.mp h).2
      obtain ⟨b,v,hb,_⟩ := starts pos
      rw [hb] at hh
      contradiction
    | cons b u =>
      rw [h] at ht
      rw [ht] at hd
      have hb : b ≠ 0 := fun h => hne ((List.cons.inj hd).1.symm.trans h)
      apply render hb
      intro t mt
      have hh : t ∈ D (a i) := by rw [ht];exact List.mem_append_left _ mt
      exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hh)
  obtain ⟨z,hz,he'⟩ := norm
  rw [←he'] at ht
  obtain ⟨j,_,hj⟩ := OMA.R_oeis_a301743_R1_H2_R3.guarded_cut ha valid hi hz
    (by decide : (1:ℕ) ≠ 0) ht
  have eq := congrArg V he'
  rw [eval_digits,concat,eval_digits] at eq
  have hN : N ≤ j := by
    by_contra! h
    have hle : a j ≤ H := Finset.le_sup (f:=a) (Finset.mem_range.mpr h)
    omega
  have len : k ≤ (D q).length := by
    have hq : 10^k ≤ q := (Nat.le_mul_of_pos_right _ (by omega : 0 < H+1)).trans
      (Nat.le_add_left _ _)
    simp only [D,List.length_reverse]
    exact ((Nat.lt_digits_length_iff (by decide : 1 < 10) q).mpr hq).le
  obtain ⟨b,hb⟩ := Nat.pow_dvd_pow 10 len
  refine ⟨j,hN,?_⟩
  rw [hj,eq,hb,Nat.mul_assoc,Nat.add_mul_mod_self_left,qmod]

theorem words_iff_dense {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {P : ℕ → Prop} (between : Between a P) :
    Disjunctive a ↔ ∃ k c, c < 10^k ∧ DenseAt 10 P k c := by
  constructor
  · intro h
    refine ⟨0,0,by decide,?_⟩
    intro n _ r hr _
    obtain ⟨i,_,hi⟩ := words_to_endings ha h n r hr 0
    exact ⟨a i,between.2.1 _,hi⟩
  · rintro ⟨k,c,hc,hd⟩
    exact dense_to_words between hc hd

theorem failure_everywhere {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {P : ℕ → Prop} (between : Between a P) (words : Disjunctive a)
    {m : ℕ} (hm : 0 < m) (miss : ¬ ∃ i, a i = m)
    (k r N : ℕ) (hr : r < 10^k) :
    ∃ x ≥ N, Loss P x ∧ x%10^k = r := by
  have hd : DenseAt 10 P 0 0 := by
    intro n _ s hs _
    obtain ⟨i,_,hi⟩ := words_to_endings ha words n s hs 0
    exact ⟨a i,between.2.1 _,hi⟩
  let y := r+10^k*N
  have high : y < 10^(k+y) := (Nat.lt_pow_self (by decide : 1 < 10)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  obtain ⟨x,hx,he⟩ := (omission_density ha between hm miss 0 0).mp hd
    (k+y) (Nat.zero_le _) y high (by rw [pow_zero,Nat.mod_one])
  have hN : N ≤ y := (Nat.le_mul_of_pos_left N (by positivity : 0 < 10^k)).trans
    (Nat.le_add_left _ _)
  refine ⟨x,hN.trans (he ▸ Nat.mod_le x (10^(k+y))),hx,?_⟩
  rw [← Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 10 (Nat.le_add_right k y)),he]
  unfold y
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]


/-- If even one residue class is locally dense, all residue classes
occur at arbitrarily late term endings. -/
theorem words_iff_endings {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    Disjunctive a ↔ AllEndings a := by
  refine ⟨words_to_endings ha,?_⟩
  intro h
  apply dense_to_words (terms_between a) (by decide : 0 < 10^(0:ℕ))
  intro n _ r hr _
  obtain ⟨i,_,he⟩ := h n r hr 0
  exact ⟨a i,Or.inr ⟨i,rfl⟩,he⟩

/-- One can discard any finite set of failed shifts in a single
class. This formulation is independent of the intermediate family. -/
theorem word_test {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {P : ℕ → Prop} (between : Between a P) :
    (Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m, 0 < m → ∃ i, a i = m) ↔
      Disjunctive a ∧ ∃ k r N : ℕ, r < 10^k ∧ ∀ x ≥ N, x%10^k = r → ¬ Loss P x := by
  constructor
  · intro h
    obtain ⟨k,r,hr,hd,ok⟩ := (clean_class ha between).mp h
    refine ⟨dense_to_words between hr hd,k,r,0,hr,?_⟩
    rintro x _ ex ⟨hx,d,hl,hf⟩
    exact hf (ok x hx ex d hl)
  · rintro ⟨words,k,r,N,hr,none⟩
    have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
    refine ⟨hv.2.1,hv.1,?_⟩
    intro m hm
    by_contra miss
    obtain ⟨x,hx,hf,he⟩ := failure_everywhere ha between words hm miss k r N hr
    exact none x hx he hf

end Sum301
