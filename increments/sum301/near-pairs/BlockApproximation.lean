import TermDensityDichotomy
import LocalResidue

/-!
# One finite initial dictionary approximates every larger value cutoff

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Uses the term and prefix comparison by Liuning Peng with Antigravity.
There is no density input. The approximations are one-sided and their
error is relative to the cutoff, not to the number of attained values.
-/

namespace Sum301.BlockApproximation
open OMA.S_oeis_a301743
open OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R2
open Sum301.StuckTransfer Sum301.PrefixDensityClosure Sum301.TermDensityDichotomy
open scoped Classical
noncomputable section

def sample (a : ℕ → ℕ) (M k : ℕ) : Finset ℕ :=
  (Finset.range (10^k)).filter fun x =>
    ∃ i, 12 ≤ i ∧ i < M ∧ (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse

def blocks (B : Finset ℕ) (D : ℕ) : Finset ℕ :=
  (B ×ˢ Finset.range D).image fun t => t.1*D+t.2

def seed (a : ℕ → ℕ) : Finset ℕ := (Finset.range 12).image a

def cover (a : ℕ → ℕ) (M k n : ℕ) : Finset ℕ :=
  seed a ∪ blocks (sample a M k) (10^(n-k))

theorem at_finite_time (a : ℕ → ℕ) (k : ℕ) :
    ∃ M ≥ 12, sample a M k = prefSet (postSeedPref a) k := by
  have every (S : Finset ℕ) (h : ∀ x ∈ S, postSeedPref a x) :
      ∃ M ≥ 12, ∀ x ∈ S, ∃ i, 12 ≤ i ∧ i < M ∧
        (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse := by
    induction S using Finset.induction_on with
    | empty => exact ⟨12,le_rfl,by simp⟩
    | @insert x S _ ih =>
      obtain ⟨i,hi,e⟩ := h x (Finset.mem_insert_self _ _)
      obtain ⟨T,t,g⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      refine ⟨T+i+1,by omega,?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|r
      · exact ⟨i,hi,by omega,e⟩
      obtain ⟨j,hj,q,f⟩ := g y r
      exact ⟨j,hj,by omega,f⟩
  obtain ⟨M,hm,h⟩ := every (prefSet (postSeedPref a) k) (fun _ e => (Finset.mem_filter.mp e).2)
  refine ⟨M,hm,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨lo,i,hi,_,e⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨lo,i,hi,e⟩
  · intro hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,h x hx⟩

/-- Floor the normalized counts and take a minimum on the entire
tail. This requires neither division of real numbers nor a convergence rate. -/
theorem near_infimum (A : ℕ → ℕ) (L N : ℕ) :
    ∃ k ≥ N, ∀ n ≥ k, L*(A k*10^(n-k)) ≤ L*A n + 10^n := by
  have ex : ∃ m : ℕ, ∃ k ≥ N, L*A k / 10^k = m :=
    ⟨_,N,le_rfl,rfl⟩
  let m := Nat.find ex
  obtain ⟨k,hk,e⟩ := Nat.find_spec ex
  refine ⟨k,hk,?_⟩
  intro n hn
  have low : m*10^n ≤ L*A n := (Nat.le_div_iff_mul_le (by positivity)).mp
    (Nat.find_min' ex ⟨n,hk.trans hn,rfl⟩)
  have hi : L*A k < (m+1)*10^k := (Nat.div_lt_iff_lt_mul (by positivity)).mp
    (by rw [e];exact Nat.lt_succ_self m)
  have h := Nat.mul_le_mul_right (10^(n-k)) hi.le
  rw [Nat.mul_assoc L,Nat.mul_assoc (m+1),←pow_add,Nat.add_sub_of_le hn,
    Nat.add_mul m 1,one_mul] at h
  exact h.trans (Nat.add_le_add_right low _)

theorem seed_bound (a : ℕ → ℕ) : (seed a).card ≤ 12 :=
  Finset.card_image_le.trans (Finset.card_range _).le

theorem cover_bound (a : ℕ → ℕ) (M k n : ℕ) :
    (cover a M k n).card ≤ 12 + (sample a M k).card*10^(n-k) := by
  unfold cover blocks
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (seed_bound a)
    (Finset.card_image_le.trans ?_))
  rw [Finset.card_product,Finset.card_range]

theorem included (a : ℕ → ℕ) {M k : ℕ}
    (eq : sample a M k = prefSet (postSeedPref a) k) {n : ℕ} (kn : k ≤ n) :
    termsBelow a n ⊆ cover a M k n := by
  intro x hx
  obtain ⟨lt,i,hi⟩ := Finset.mem_filter.mp hx
  rcases lt_or_ge i 12 with short|late
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr short,hi⟩)
  have pres : postSeedPref a x := ⟨i,late,by rw [hi]⟩
  have small : x/10^(n-k) < 10^k := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [←pow_add,Nat.add_sub_of_le kn]
    exact Finset.mem_range.mp lt
  have p : x/10^(n-k) ∈ sample a M k := by
    rw [eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,trunc (pref_closed a) pres _⟩
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨(x/10^(n-k),x%10^(n-k)), Finset.mem_product.mpr
    ⟨p,Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))⟩, by
      change x/10^(n-k)*10^(n-k)+x%10^(n-k)=x
      rw [Nat.add_comm,Nat.mul_comm (x/10^(n-k)),Nat.mod_add_div]⟩

/-- The same M and k work simultaneously at every larger scale.
All seed values are included, even if they exceed the current cutoff. -/
theorem finite_approx {a : ℕ → ℕ} (ha : IsLexEarliest a) (K N : ℕ) :
    ∃ k ≥ N, ∃ M ≥ 12, ∀ n ≥ k, termsBelow a n ⊆ cover a M k n ∧
      K * (cover a M k n \ termsBelow a n).card ≤ 10^n := by
  let A := fun n => (prefSet (postSeedPref a) n).card
  obtain ⟨J,hJ⟩ := term_prefix_gap_vanishing ha (3*K)
  obtain ⟨k,hk,small⟩ := near_infimum A (3*K) (N+J+3*K*12)
  obtain ⟨M,hm,eq⟩ := at_finite_time a k
  refine ⟨k,by omega,M,hm,?_⟩
  intro n hn
  have sub := included a eq hn
  refine ⟨sub,?_⟩
  rw [Finset.card_sdiff_of_subset sub]
  have high := cover_bound a M k n
  rw [eq] at high
  change (cover a M k n).card ≤ 12 + A k*10^(n-k) at high
  have c := Nat.mul_le_mul_left (3*K) high
  rw [Nat.mul_add] at c
  have d := small n hn
  have b : 3*K*(A n-(termsBelow a n).card) ≤ 10^n := (hJ n (by omega)).1
  have e : 3*K*12 ≤ 10^n :=
    le_trans (by omega : 3*K*12 ≤ n) (Nat.lt_pow_self (by decide : 1 < 10)).le
  rw [Nat.mul_sub] at b ⊢
  simp only [Nat.mul_assoc 3] at b c d e
  omega

end
end Sum301.BlockApproximation
