import PrefixGrowth
import Residue

/-!
# The greedy A301743 stream cannot settle into Fibonacci continuation
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/

namespace Sum301

/-- A final nonzero digit before t trailing zeroes exposes the quotient
obtained by removing t+1 places. -/
theorem cut_quotient {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    {i t y : ℕ} (hi : r ≤ i) (he : a i = 10^t*y)
    (hy : y % 10 ≠ 0) (large : 0 < y / 10) :
    ∃ j < i, a j = y / 10 := by
  have hp : 0 < y := by omega
  have h := Nat.digits_append_zeroes_append_digits (b:=10) (k:=t) (n:=0) (by decide) hp
  simp only [Nat.digits_zero, List.length_nil, Nat.zero_add, List.nil_append] at h
  have e := Nat.digits_add 10 (by decide) (y%10) (y/10) (by omega) (Or.inl hy)
  rw [Nat.mod_add_div] at e
  refine cut i hi (y/10) (y%10) (List.replicate t 0).reverse large hy ?_
  rw [he,←h,e,List.reverse_append,List.reverse_cons,List.append_assoc]
  rfl


/-- Multiples in an eventual tail pull back through the reversible recurrence. -/
theorem pull_back {f : ℕ → ℕ} (law : ∀ i, f (i+2) = f i + f (i+1))
    (D K : ℕ) (late : ∀ i ≥ K, D ∣ f i) : ∀ i, D ∣ f i := by
  induction K with
  | zero => exact fun i => late i (Nat.zero_le _)
  | succ K ih =>
    apply ih
    intro i hi
    rcases hi.eq_or_lt with rfl|h
    · have h := late (K+2) (by omega)
      rw [law K] at h
      exact (Nat.dvd_add_iff_left (late (K+1) le_rfl)).mpr h
    · exact late i h

/-- After a fixed warmup, division by ten falls strictly between the
terms five and four positions back. -/
theorem quotient_gap {f : ℕ → ℕ} (pos : ∀ i, 0 < f i)
    (law : ∀ i, f (i+2) = f i + f (i+1)) (k : ℕ) (big : 20 ≤ f (k+3)) :
    f (k+3) < f (k+8) / 10 ∧ f (k+8) / 10 < f (k+4) := by
  have h0 := law k
  have h1 := law (k+1)
  have h2 := law (k+2)
  have h3 := law (k+3)
  have h4 := law (k+4)
  have h5 := law (k+5)
  have h6 := law (k+6)
  have := pos k
  norm_num [Nat.add_assoc] at h1 h2 h3 h4 h5 h6
  omega

/-- A statement using only positivity and the guarded cut property. -/
theorem no_fibonacci {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    (pos : ∀ i, 0 < a i) (N : ℕ) :
    ∃ i ≥ N, a (i+2) ≠ a i + a (i+1) := by
  by_contra! h
  let s := max r N
  let f := fun i => a (s+i)
  have fp (i) : 0 < f i := pos _
  have law (i : ℕ) : f (i+2) = f i + f (i+1) :=
    h (s+i) (by unfold s; omega)
  let H := (Finset.range (s+1)).sup a
  have old (i : ℕ) (hi : i ≤ s) : a i ≤ H :=
    Finset.le_sup (Finset.mem_range.mpr (by omega : i < s+1))
  have mono : StrictMono (fun i => f (i+1)) := strictMono_nat_of_lt_succ (by
    intro i
    change f (i+1) < f (i+2)
    rw [law]
    exact Nat.lt_add_of_pos_left (fp i))
  have grows (i : ℕ) : i ≤ f (i+1) := mono.id_le i
  have unit : ∀ i, 10 ∣ f i := by
    apply pull_back law 10 (H+30)
    intro i hi
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 8 ≤ i by omega)
    rw [Nat.add_comm] at hk
    subst i
    have large : H+20 ≤ f (k+3) := by have ht : k+2 ≤ f (k+3) := grows (k+2);omega
    obtain ⟨lo,up⟩ := quotient_gap fp law k (by omega)
    by_contra hn
    have nz : f (k+8)%10 ≠ 0 := fun h0 => hn (Nat.dvd_of_mod_eq_zero h0)
    obtain ⟨j,_,he⟩ := cut_quotient cut (i:=s+(k+8)) (t:=0) (y:=f (k+8))
      (by unfold s;omega) (by rw [pow_zero,one_mul]) nz (by omega)
    by_cases hj : j ≤ s
    · have := old j hj; omega
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ j by omega)
    have hh : f (l+1) = f (k+8)/10 := by
      unfold f
      rw [show s+(l+1)=j by omega]
      exact he
    rcases le_or_gt l (k+2) with hle|hgt
    · have ht : f (l+1) ≤ f (k+3) := mono.monotone hle
      omega
    · have ht : f (k+4) ≤ f (l+1) := mono.monotone hgt
      omega
  have powers (t : ℕ) : ∀ i, 10^(t+1) ∣ f i := by
    induction t with
    | zero => simpa using unit
    | succ t ih =>
      let D := 10^(t+1)
      have dp : 0 < D := by unfold D;positivity
      let g := fun i => f i / D
      have fe (i : ℕ) : f i = D*g i := (Nat.mul_div_cancel' (ih i)).symm
      have glaw (i : ℕ) : g (i+2) = g i+g (i+1) := by
        apply Nat.eq_of_mul_eq_mul_left dp
        rw [Nat.mul_add,←fe,←fe,←fe,law]
      let K := D*(10*(H+1))+1
      have spacing (i : ℕ) (hi : K ≤ i) : Spaced (g i) := by
        by_cases hz : g i % 10 = 0
        · exact Or.inl hz
        have hg : H < g i / 10 := by
          apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
          apply (Nat.le_div_iff_mul_le dp).mpr
          rw [Nat.mul_comm _ D,Nat.mul_comm (H+1)]
          have h1 := grows (i-1)
          rw [Nat.sub_add_cancel (show 1 ≤ i by unfold K at hi; omega)] at h1
          unfold K at hi
          omega
        obtain ⟨j,_,he⟩ := cut_quotient cut (i:=s+i) (t:=t+1)
          (by unfold s;omega) (fe i) hz (by omega)
        have hj : s ≤ j := by
          by_contra! hearly
          have := old j hearly.le
          omega
        obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hj
        have hm' : f m = g i/10 := by unfold f; rw [←hm,he]
        have hd := unit m
        rw [hm'] at hd
        exact Or.inr (by omega)
      apply pull_back law _ K
      intro i hi
      have mod := no_spaced_tail (fun j => g (i+j))
        (fun j => glaw (i+j)) (fun j => spacing (i+j) (by omega))
      rw [pow_succ,fe i]
      exact Nat.mul_dvd_mul_left D (Nat.dvd_of_mod_eq_zero mod)
  have lower := Nat.le_of_dvd (fp 0) (powers (f 0) 0)
  have high : f 0+1 < 10^(f 0+1) := Nat.lt_pow_self (by decide)
  omega

end Sum301
