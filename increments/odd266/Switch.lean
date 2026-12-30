import Growth

/-!
# A266191. A transition criterion for the permutation conjecture
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
Sources: https://oeis.org/A266191 and PR #344571 on
https://github.com/lefttosolve2/open-math-agents .
-/

namespace Odd266

open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2

def Returns (u : ℕ) : Prop := ∀ B : ℕ, ∃ i : ℕ, B ≤ i ∧ Ray i u

def Entries (u : ℕ) : Prop :=
  ∀ B : ℕ, ∃ i : ℕ, B ≤ i ∧ Ray i u ∧ ¬ Ray (i-3) u

/-- At arbitrarily late choices u is compatible with the pair and the
term three places before the choice is on a different ray. -/
def Cross (u : ℕ) : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ ¬ Ray (m+1) u ∧
    IsFibbinary (u * (terms m).getLastD 0 * (terms m).dropLast.getLastD 0)

/-- No late entries means that every late visit must copy its predecessor. -/
lemma back_of_no_entries {u : ℕ} (h : ¬ Entries u) :
    ∃ B : ℕ, 5 ≤ B ∧ ∀ i : ℕ, B ≤ i → Ray i u → Ray (i-3) u := by
  unfold Entries at h
  push Not at h
  obtain ⟨b,hb⟩ := h
  exact ⟨b+5,by omega, fun i hi => hb i (by omega)⟩

lemma double_le {i j u : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hx : Ray i u) (hy : Ray j u) : 2 * a i ≤ a j := by
  obtain ⟨e,he⟩ := hx
  obtain ⟨f,hf⟩ := hy
  have hef : e < f := by
    by_contra! h
    rcases h.eq_or_lt with h | h
    · have := injection i j hi (by omega) (by rw [he,hf,h])
      omega
    · apply pow_two_mul_a_not_mem_prev (n := j) (e := e-f)
        (by omega) (by omega) i hi hij.le
      rw [he,hf,← mul_assoc,← pow_add,Nat.sub_add_cancel h.le]
  rw [he,hf,← mul_assoc,← pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hef)

/-- Cubing keeps the three-step rate integral. -/
lemma trapped_growth {u B : ℕ} (hB : 5 ≤ B)
    (back : ∀ i : ℕ, B ≤ i → Ray i u → Ray (i-3) u)
    (i : ℕ) (hi : 1 ≤ i) (h : Ray i u) : 2^i ≤ (a i)^3 * 2^B := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hlt : i < B
    · exact (Nat.pow_le_pow_right (by decide : 0 < 2) hlt.le).trans
        (Nat.le_mul_of_pos_left _ (by have := a_pos hi; positivity))
    have hy := back i (by omega) h
    have hd := double_le (i := i-3) (j := i) (by omega) (by omega) hy h
    calc
      2^i = 2^3 * 2^(i-3) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      _ ≤ 2^3 * ((a (i-3))^3 * 2^B) :=
        Nat.mul_le_mul_left _ (ih (i-3) (by omega) (by omega) hy)
      _ = (2 * a (i-3))^3 * 2^B := by rw [mul_pow,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 3)

/-- A returning ray without late entries meets every late length-three window. -/
lemma trapped_dense {u B : ℕ} (hr : Returns u)
    (back : ∀ i : ℕ, B ≤ i → Ray i u → Ray (i-3) u)
    (n : ℕ) (hn : B ≤ n) : ∃ i : ℕ, n ≤ i ∧ i ≤ n+2 ∧ Ray i u := by
  obtain ⟨m,hm,hm'⟩ := hr n
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hle : m ≤ n+2
    · exact ⟨m,hm,hle,hm'⟩
    exact ih (m-3) (by omega) (by omega) (back m (by omega) hm')

/-- Unconditional obstruction. If a ray returns but eventually only via
copies three places apart, every sufficiently late adjacent pair has a
core larger than the cube of its shifted starting index. -/
theorem trap_excludes_pairs {u : ℕ} (hr : Returns u) (hne : ¬ Entries u) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x y : ℕ, Odd x → Odd y → Ray n x → Ray (n+1) y →
      (n+4)^3 < x ∨ (n+4)^3 < y := by
  obtain ⟨B,hB,back⟩ := back_of_no_entries hne
  obtain ⟨N,hN⟩ := escape_scale B
  refine ⟨N+B, fun n hn x y hx hy rx ry => ?_⟩
  by_contra! h
  obtain ⟨i,hi,hi',ri⟩ := trapped_dense hr back (n+2) (by omega)
  exact (hN n (by omega) x y hx hy rx ry h.1 h.2 i hi hi').not_ge
    (trapped_growth hB back i (by omega) ri)

lemma distinct {u v i : ℕ} (hu : Odd u) (hv : Odd v) (h : u ≠ v)
    (hx : Ray i u) (hy : Ray i v) : False := by
  obtain ⟨e,he⟩ := hx
  obtain ⟨f,hf⟩ := hy
  have heq := congrArg (fun k => k) (he.symm.trans hf)
  have h' := oddPart_pow_two_mul e u
  rw [oddPart_of_odd hu,show 2^e*u = 2^f*v from heq,oddPart_pow_two_mul,oddPart_of_odd hv] at h'
  exact h h'.symm

/-- As soon as a second odd ray returns, the first has arbitrarily
late genuine entries. This does not assume surjectivity. -/
theorem entries_of_two {u v : ℕ} (hu : Odd u) (hv : Odd v) (hne : u ≠ v)
    (hr : Returns u) (hs : Returns v) : Entries u := by
  by_contra h
  obtain ⟨N,hN⟩ := trap_excludes_pairs hr h
  obtain ⟨B,_,back⟩ := back_of_no_entries h
  obtain ⟨j,hj,rj⟩ := hs (N+B+u+v+2)
  obtain ⟨i,hi,hi',ri⟩ := trapped_dense hr back (j-1) (by omega)
  have hpow (k : ℕ) : k+4 ≤ (k+4)^3 :=
    Nat.le_self_pow (by decide) _
  rcases (show i+1 = j ∨ i = j ∨ i = j+1 by omega) with he|he|he
  · subst j
    have := hN i (by omega) u v hu hv ri rj
    have := hpow i
    omega
  · subst i
    exact distinct hu hv hne ri rj
  · subst i
    have := hN j (by omega) v u hv hu rj ri
    have := hpow j
    omega

lemma cross_of_entries {u : ℕ} (h : Entries u) : Cross u := by
  intro B
  obtain ⟨i,hi,⟨e,he⟩,hn⟩ := h (B+4)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ i by omega)
  refine ⟨m,by omega,by simpa only [show m+4-3 = m+1 by omega] using hn,?_⟩
  rw [terms_getLastD,terms_dropLast_getLastD]
  have hf := triple_fibbinary (n := m+1) (by omega)
  rw [he,mul_assoc,mul_assoc] at hf
  rw [mul_assoc]
  exact (fibbinary_pow_two_mul_iff _ _).mp hf

lemma returns_of_full_ray {u : ℕ} (hu : 0 < u)
    (h : ∀ e : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = 2^e * u) : Returns u := by
  intro B
  choose f hf he using h
  have inj : Function.Injective f := by
    intro i j hij
    have eq : 2^i*u = 2^j*u := by rw [← he i,← he j,hij]
    exact Nat.pow_right_injective (by decide : 1 < 2) (Nat.eq_of_mul_eq_mul_right hu eq)
  obtain ⟨n,⟨e,rfl⟩,hgt⟩ := Set.infinite_iff_exists_gt.mp (Set.infinite_range_of_injective inj) B
  exact ⟨f e,hgt.le,e,he e⟩

theorem cross_full_ray {u : ℕ} (hu : 0 < u) (h : Cross u) :
    ∀ e : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = 2^e*u := by
  intro e
  have hrec : ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (u * (terms m).getLastD 0 *
      (terms m).dropLast.getLastD 0) := by
    intro B
    obtain ⟨m,hm,_,hf⟩ := h B
    exact ⟨m,hm,hf⟩
  obtain ⟨m,hm⟩ := all_powers_of_cofinally_fibbinary hu hrec e
  obtain ⟨i,hi,_,he⟩ := mem_terms_iff_exists_a.mp hm
  exact ⟨i,hi,he⟩

/-- Exact permutation criterion using only cross-ray tests. -/
theorem permutation_iff :
    ((∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k)) ↔
    ∀ u : ℕ, Odd u → Cross u := by
  constructor
  · rintro ⟨_,all⟩
    have hr (u : ℕ) (hu : Odd u) : Returns u := by
      have hp := hu.pos
      exact returns_of_full_ray hp (fun e => all (2^e*u) (show 0 < 2^e*u by positivity))
    intro u hu
    apply cross_of_entries
    exact entries_of_two hu (show Odd (u+2) by exact hu.add_even (by decide))
      (by omega) (hr u hu) (hr (u+2) (hu.add_even (by decide)))
  · intro h
    refine ⟨injection, fun k hk => ?_⟩
    obtain ⟨e,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
    exact cross_full_ray hu.pos (h u hu) e

end Odd266
