import Absorb
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Finset.Prod

/-!
# Prefix growth and growth of attained values
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
A guarded cut means a cut immediately before a nonzero digit.
-/

namespace Sum301

def Prefixes (a : ℕ → ℕ) (r x : ℕ) : Prop :=
  ∃ i ≥ r, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse

def Guarded (a : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ i ≥ r, ∀ m d : ℕ, ∀ w : List ℕ, 0 < m → d ≠ 0 →
    (Nat.digits 10 (a i)).reverse = (Nat.digits 10 m).reverse ++ d :: w →
    ∃ j < i, a j = m

/-- Delete trailing zeroes, then the final nonzero. The remaining
integer is zero or an earlier term. The upper time bound is preserved. -/
theorem decode_prefix {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    {i : ℕ} (hi : r ≤ i) {n x : ℕ} (hx : 0 < x) (hl : x < 10^n)
    (hp : (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse) :
    ∃ t < n, ∃ d < 10, ∃ q < x, (q = 0 ∨ ∃ j < i, a j = q) ∧
      d ≠ 0 ∧ x = 10^t * (d + 10*q) := by
  induction n generalizing x with
  | zero => simp only [pow_zero] at hl;omega
  | succ n ih =>
    have e : Nat.digits 10 x = x%10 :: Nat.digits 10 (x/10) := by
      have h := Nat.digits_add 10 (by decide) (x%10) (x/10) (by omega) (by omega)
      rwa [Nat.mod_add_div] at h
    rw [e,List.reverse_cons] at hp
    by_cases hz : x%10 = 0
    · have hh : x / 10 < 10^n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
        (by rw [← pow_succ];exact hl)
      obtain ⟨t,ht,d,hd,q,hq,hval,hnz,he⟩ := ih (x:=x/10) (by omega) hh
        (List.IsPrefix.trans ⟨_,rfl⟩ hp)
      refine ⟨t+1,by omega,d,hd,q,by omega,hval,hnz,?_⟩
      rw [pow_succ',Nat.mul_assoc,←he]
      omega
    · refine ⟨0,by omega,x%10,by omega,x/10,by omega,?_,hz,?_⟩
      · by_cases h0 : x/10 = 0
        · exact Or.inl h0
        obtain ⟨w,hw⟩ := hp
        exact Or.inr (cut i hi (x/10) (x%10) w (by omega) hz
          (by rw [←hw,List.append_assoc];rfl))
      · rw [pow_zero,one_mul,Nat.mod_add_div]

/-- A finite counting bound with no restriction on the lengths of the
terms in which the prefixes occur. -/
theorem prefix_cover {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    {X n : ℕ} (hX : X ≤ 10^n) (S : Finset ℕ)
    (hs : ∀ y, y < X → y ∈ Set.range a → y ∈ S) :
    ∃ T : Finset ℕ, (∀ x, x < X → Prefixes a r x → x ∈ T) ∧
      T.card ≤ 1 + n*9*(S.card+1) := by
  let U := (Finset.range n ×ˢ Finset.Ico 1 10) ×ˢ insert 0 S
  let V := U.image (fun z => 10^z.1.1 * (z.1.2 + 10*z.2))
  refine ⟨insert 0 V,?_,?_⟩
  · rintro x hx ⟨i,hi,hp⟩
    by_cases hz : x=0
    · simp [hz]
    obtain ⟨t,ht,d,hd,q,hq,hmem,hd0,he⟩ :=
      decode_prefix cut hi (by omega : 0 < x) (hx.trans_le hX) hp
    have hq' : q ∈ insert 0 S := by
      rcases hmem with h|⟨j,_,hj⟩
      · simp [h]
      · exact Finset.mem_insert_of_mem (hs q (hq.trans hx) ⟨j,hj⟩)
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨((t,d),q), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ht,
          Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hd0,hd⟩⟩,hq'⟩,he.symm⟩)
  · have h : V.card ≤ n*9*(S.card+1) := by
      refine Finset.card_image_le.trans ?_
      unfold U
      rw [Finset.card_product,Finset.card_product,Finset.card_range,Nat.card_Ico]
      exact Nat.mul_le_mul_left _ (Finset.card_insert_le _ _)
    have := Finset.card_insert_le 0 V
    omega

/-- Full growth of the set of ordinary prefixes, even after discarding
an arbitrary fixed seed, is equivalent to full growth of the terms. -/
theorem prefix_growth_iff {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r) :
    FullGrowth (Prefixes a r) ↔ FullGrowth (Set.range a) := by
  constructor
  · apply growth_transfer 10
    intro b hb k hk S hs
    have hX : b^k ≤ 10^(b*k) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 10)).le _
    obtain ⟨T,ht,hc⟩ := prefix_cover cut hX S hs
    refine ⟨T,ht,hc.trans ?_⟩
    have hp : 0 < b*k*(S.card+1) := by positivity
    nlinarith
  · apply growth_transfer (r+1)
    intro b hb k hk S hs
    let T := (Finset.range r).image a
    refine ⟨T ∪ S,?_,?_⟩
    · rintro x hx ⟨i,rfl⟩
      by_cases h : i < r
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr h,rfl⟩)
      · exact Finset.mem_union_right _ (hs _ hx ⟨i,by omega,⟨[],by simp⟩⟩)
    · have hT : T.card ≤ r := Finset.card_image_le.trans (by simp)
      have hbase : r+1 ≤ (r+1)*b*k :=
        (Nat.le_mul_of_pos_right _ (by omega : 0 < b)).trans (Nat.le_mul_of_pos_right _ hk)
      refine (Finset.card_union_le _ _).trans (le_trans ?_
        (Nat.mul_le_mul_right (S.card+1) hbase))
      nlinarith

end Sum301
