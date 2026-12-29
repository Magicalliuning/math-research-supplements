import Ratios

/-!
# Reflection of the fibbinary test through a shifted copy
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
In the notation of OEIS A003714 and A266191.

For B = 2^(n+1), F((B+1)z) implies F(z) all the way up to B(B-1)/2,
including the region where the two copies of z overlap. For n >= 2
the very next integer is a counterexample to extending the range.
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2

-- Bit criterion adapted from @MonMothma1ABY, lefttosolve2/open-math-agents #392646.
lemma fib_bits (x : ℕ) : IsFibbinary x ↔
    ∀ i : ℕ, (x.testBit i && x.testBit (i+1)) = false := by
  constructor
  · intro hf i
    have h := congrArg (fun v : ℕ => v.testBit i) hf
    change (x &&& (x >>> 1)).testBit i = (0 : ℕ).testBit i at h
    rwa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i]
    exact h i

/-- Exact boundary condition on the two blocks. -/
lemma blocks {n b : ℕ} (q : ℕ) (hb : b < 2^(n+1)) :
    IsFibbinary (b + 2^(n+1)*q) ↔
    IsFibbinary b ∧ IsFibbinary q ∧ (b < 2^n ∨ q%2 = 0) := by
  let z := b + 2^(n+1)*q
  have low (i : ℕ) (hi : i ≤ n) : z.testBit i = b.testBit i := by
    have h := Nat.testBit_mod_two_pow z (n+1) i
    have hmod : z % 2^(n+1) = b := by
      unfold z; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
    rw [hmod] at h
    simpa only [show i < n+1 by omega, decide_true, Bool.true_and] using h.symm
  have high (i : ℕ) : z.testBit (i+(n+1)) = q.testBit i := by
    unfold z
    rw [Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hb,zero_add]
  have seam : (z.testBit n && z.testBit (n+1)) = false ↔ b < 2^n ∨ q%2 = 0 := by
    rw [low n le_rfl,show z.testBit (n+1) = q.testBit 0 by simpa using high 0,
      Nat.testBit_zero, Nat.testBit_eq_decide_div_mod_eq]
    by_cases he : b < 2^n
    · simp [Nat.div_eq_of_lt he,he]
    · have hd : b / 2^n = 1 := Nat.div_eq_of_lt_le (by omega)
        (by rw [pow_succ] at hb; omega)
      simp [hd,he]
  rw [fib_bits, fib_bits, fib_bits]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, seam.mp (h n)⟩
    · by_cases hi : i+1 ≤ n
      · rw [← low i (by omega), ← low _ hi]
        exact h i
      · have hlt : b < 2^(i+1) := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt,Bool.and_false]
    · rw [← high,← high,show i+1+(n+1) = i+(n+1)+1 by omega]
      exact h _
  · rintro ⟨hl,hh,hs⟩ i
    change (z.testBit i && z.testBit (i+1)) = false
    rcases lt_trichotomy i n with h|h|h
    · rw [low i h.le,low _ h]; exact hl i
    · subst i; exact seam.mpr hs
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show n+1 ≤ i by omega)
      rw [high,show j+(n+1)+1 = j+1+(n+1) by omega,high]
      exact hh j

/-- The usual leading-bit bound, with a strict endpoint. -/
lemma leading (k x : ℕ) (hx : x < 2^k) (hf : IsFibbinary x) : 3*x < 2*2^k := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    match k with
    | 0 => simp at hx; omega
    | 1 => norm_num at hx ⊢; omega
    | k+2 =>
      rw [pow_succ,pow_succ] at hx ⊢
      obtain ⟨hh,hbit⟩ := Odd266.Ratio.drop_bit hf
      rcases Nat.mod_two_eq_zero_or_one x with he|ho
      · have h := ih (k+1) (by omega) (x/2) (by rw [pow_succ]; omega) hh
        rw [pow_succ] at h
        omega
      · have h := ih k (by omega) (x/2/2) (by omega) (Odd266.Ratio.drop_bit hh).1
        omega

/-- No middle carry is possible in the stated range. -/
lemma no_carry {n a b : ℕ} (hb : b < 2^(n+1))
    (hsize : b + 2^(n+1)*a + 2^n ≤ 2^(n+1)*2^n)
    (hf : IsFibbinary ((2^(n+1)+1) * (b + 2^(n+1)*a))) :
    b+a < 2^(n+1) := by
  let B := 2^(n+1)
  let D := 2^n
  have hB : B = 2*D := pow_succ' 2 n
  have hD : 0 < D := by unfold D; positivity
  change b < B at hb
  change b + B*a + D ≤ B*D at hsize
  have ha : a < D := by
    by_contra! h
    have := Nat.mul_le_mul_left B h
    omega
  rw [show (2^(n+1)+1) * (b + 2^(n+1)*a) =
        b + 2^(n+1) * (b+a + 2^(n+1)*a) by ring] at hf
  obtain ⟨hfb,hhigh,_⟩ := (blocks _ hb).mp hf
  change b+a < B
  by_contra! hc
  have hu : a+1 < D := by
    by_contra! h
    have he : B*D = B*a+B := by rw [show D = a+1 by omega,mul_add,mul_one]
    omega
  have hr : b+a-B < B := by omega
  have heq : b+a+B*a = (b+a-B)+B*(a+1) := by rw [mul_add,mul_one];omega
  change IsFibbinary (b+a+B*a) at hhigh
  rw [heq] at hhigh
  have hfa := ((blocks (a+1) hr).mp hhigh).2.1
  have h1 : 3*b < 2*B := leading _ _ hb hfb
  have h2 : 3*(a+1) < 2*D := leading _ _ hu hfa
  omega

theorem reflect {n z : ℕ} (hs : z + 2^n ≤ 2^(n+1)*2^n)
    (hf : IsFibbinary ((2^(n+1)+1)*z)) : IsFibbinary z := by
  let a := z / 2^(n+1)
  let b := z % 2^(n+1)
  have hb : b < 2^(n+1) := Nat.mod_lt _ (by positivity)
  have hz : z = b + 2^(n+1)*a := (Nat.mod_add_div z _).symm
  rw [hz] at hs hf ⊢
  have hc := no_carry hb hs hf
  rw [show (2^(n+1)+1) * (b + 2^(n+1)*a) =
    b + 2^(n+1) * (b+a + 2^(n+1)*a) by ring] at hf
  obtain ⟨hl,hh,_⟩ := (blocks _ hb).mp hf
  obtain ⟨_,ha,hseam⟩ := (blocks _ hc).mp hh
  exact (blocks _ hb).mpr ⟨hl,ha,hseam.imp_left (lt_of_le_of_lt (Nat.le_add_right b a))⟩

lemma one_fib : IsFibbinary 1 := by unfold IsFibbinary; decide

lemma spaced (k b : ℕ) (hk : 1 ≤ k) (hb : b < 2^(k-1)) (hf : IsFibbinary b) :
    IsFibbinary (b + 2^k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel] at hb
  have hl : b < 2^(j+1) := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  simpa only [mul_one] using (blocks 1 hl).mpr ⟨hf,one_fib,Or.inl hb⟩

/-- Sharpness. The first possible failure really occurs for B ≥ 8.
The product has just three set bits, at positions 0, n, and 3n+2. -/
theorem sharp (n : ℕ) (hn : 2 ≤ n) :
    let z := (2^(n+1)-1)*2^n + 1
    z + 2^n = 2^(n+1)*2^n + 1 ∧ ¬ IsFibbinary z ∧
    IsFibbinary ((2^(n+1)+1)*z) := by
  let z := (2^(n+1)-1)*2^n + 1
  have hd : 4 ≤ 2^n := Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) hn
  have he : z + 2^n = 2^(n+1)*2^n + 1 := by
    unfold z
    have h : 1 ≤ 2^(n+1) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right (2^n) h
    omega
  refine ⟨he,?_,?_⟩
  · intro hf
    have hl : z < 2^(n+1+n) := by rw [pow_add]; omega
    have hh := leading _ _ hl hf
    rw [pow_add] at hh
    rw [pow_succ] at he hh
    nlinarith
  · have hmul : (2^(n+1)+1)*z = (1+2^n) + 2^(3*n+2) := by
      rw [pow_succ] at he
      rw [pow_succ,pow_add,show 3*n=n*3 by omega,pow_mul]
      nlinarith [congrArg (fun x => 2^n*x) he]
    change IsFibbinary ((2^(n+1)+1)*z)
    rw [hmul]
    apply spaced (3*n+2) _ (by omega)
    · have ht : 2^(n+1) ≤ 2^(3*n+2-1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at ht
      omega
    · exact spaced n 1 (by omega) (Nat.one_lt_pow (by omega) (by decide)) one_fib

end Odd266.Reflect
