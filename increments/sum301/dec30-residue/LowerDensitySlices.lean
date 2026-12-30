import SigPartClosure
import LocalResidue

/-!
# From one thin arithmetic slice to pointwise coverage in A301743
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).

This file specializes the finite inequalities in ResidueEscape to the
density results of Liuning Peng with Antigravity (2026-12-30).
They are used with their original post-seed prefix set and hypotheses.
-/
namespace Sum301.LowerDensitySlices
open OMA.S_oeis_a301743
open OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R2
open Sum301.StuckTransfer Sum301.PrefixDensityClosure Sum301.TermDensityDichotomy
open Sum301.CesaroDensityBridge Sum301.HarmonicLogDensity Sum301.SigPartClosure
open scoped Classical

/-- Minimal representatives below the cutoff, in an arbitrary arithmetic progression. -/
noncomputable def slice (a : ℕ → ℕ) (n q r : ℕ) : Finset ℕ :=
  (stBelow (postSeedPref a) n).filter fun x => x%q = r

def Dense (a : ℕ → ℕ) : Prop :=
  ∃ c > 0, ∀ n : ℕ, 10^n ≤ c * (prefSet (postSeedPref a) n).card

/-- The saving can be tested on a different progression at each
accuracy. The residue can change again at each selected cutoff. -/
def Thin (a : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, ∃ q > 0, ∀ N, ∃ n ≥ N, ∃ r < q,
    L*q*(slice a n q r).card ≤ 10^n

theorem slice_eq (a : ℕ → ℕ) (n q r : ℕ) :
    let P := postSeedPref a
    let A := fun j : ℕ => (Finset.range (10^j)).filter P
    let S := fun j : ℕ => (A j).filter fun x => ∃ d, 10^d ≤ x ∧ x < 10^(d+1) ∧
      ∀ y < x, y%10^d = x%10^d → ¬ P y
    slice a n q r = (S n).filter fun x => x%q=r := by
  intro P A S
  ext x
  simp only [slice,stBelow,isMinStuck,S,A,P,Finset.mem_filter]
  constructor
  · rintro ⟨⟨h,d,hp,hd⟩,hr⟩
    exact ⟨⟨⟨h,hp⟩,d,hd⟩,hr⟩
  · rintro ⟨⟨⟨h,hp⟩,d,hd⟩,hr⟩
    exact ⟨⟨h,d,hp,hd⟩,hr⟩

/-- The obstruction holds at all sufficiently large widths for each
modulus. The factor multiplying q is fixed before the modulus. -/
theorem uniform_price {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hd : ∀ n, 10^n ≤ c * (prefSet (postSeedPref a) n).card)
    {m : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) {k : ℕ} (hk : 10*m+1 < 10^k) :
    ∀ q : ℕ, 0 < q → ∃ N, ∀ n ≥ N, ∀ r < q,
      10^n < (c*(20*10^k*10^k))*q*(slice a n q r).card := by
  let P := postSeedPref a
  have hclosed : ∀ x, P x → P (x/10) := pref_closed a
  have hzero : P 0 := ⟨12,le_rfl,by simp⟩
  have hc : 0 < c := by
    by_contra! hc
    have h := hd 0
    rw [show c=0 by omega,zero_mul,pow_zero] at h
    omega
  have kpos : 0 < k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at hk
    omega
  have hole : ¬ P (10*m+1) :=
    missing_term_forbids_nz_ext ha hm miss (by decide : 1 ≤ 1) (by decide)
  have growth := pos_density_implies_eventual_growth_windows P hclosed hzero hd
  intro q hq
  obtain ⟨N,hN⟩ := uniform_obstruction P hclosed k _ kpos hk hole growth q hq
  refine ⟨N,?_⟩
  intro n hn r hr
  rw [slice_eq, Nat.mul_assoc (c*(20*10^k*10^k)),Nat.mul_assoc c,← Nat.mul_assoc (20*10^k*10^k)]
  exact (hd n).trans_lt (Nat.mul_lt_mul_of_pos_left (hN n hn r hr) hc)

theorem pointwise {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hd : Dense a) (thin : Thin a) :
    Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  refine ⟨hv.2.1,hv.1,?_⟩
  intro m hm
  by_contra! miss
  obtain ⟨c,_,h⟩ := hd
  let k := (Nat.digits 10 (10*m+1)).length
  have hk : 10*m+1 < 10^k := (Nat.digits_length_le_iff (by decide : 1<10) _).mp le_rfl
  obtain ⟨q,hq,small⟩ := thin (c*(20*10^k*10^k))
  obtain ⟨N,big⟩ := uniform_price ha h hm miss hk q hq
  obtain ⟨n,hn,r,hr,le⟩ := small N
  exact (big n hn r hr).not_ge le

theorem exact_test {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i = m) ↔
    Dense a ∧ Thin a := by
  refine ⟨?_, fun h => pointwise ha h.1 h.2⟩
  intro perm
  have eq := permutation_implies_all_prefixes_present perm.2.2
  refine ⟨⟨1,by decide,fun n => by rw [one_mul,eq]⟩,?_⟩
  have all (x : ℕ) : postSeedPref a x := by
    have ht : prefSet (postSeedPref a) x = Finset.range (10^x) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [eq,Finset.card_range])
    have mem : x ∈ prefSet (postSeedPref a) x :=
      ht.symm ▸ Finset.mem_range.mpr (Nat.lt_pow_self (by decide : 1 < 10))
    exact (Finset.mem_filter.mp mem).2
  intro L
  refine ⟨1,by decide,fun N => ⟨N,le_rfl,0,by decide,?_⟩⟩
  have empty : slice a N 1 0 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hs := (Finset.mem_filter.mp hx).1
    obtain ⟨_,d,_,lo,_,st⟩ := Finset.mem_filter.mp hs
    exact st _ ((Nat.mod_lt x (by positivity)).trans_le lo) (Nat.mod_mod x _) (all _)
  simp [empty]

/-- One theorem accepts any one of the three input routes. -/
theorem bridge {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (source :
      (∃ C > 0, ∀ N, ∃ M ≥ N, ∑ i ∈ Finset.range M, a i ≤ C * M^2) ∨
      (∃ c : ℕ, 0 < c ∧ ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧
        (N : ℚ) ≤ (c : ℚ) * harmHits a (10^N)) ∨
      (∃ c > 0, ∀ N, ∃ n ≥ N, 10^n ≤ c * (sigBelow a n).card))
    (thin : Thin a) :
    Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i = m := by
  apply pointwise ha _ thin
  rcases source with ⟨C,hC,h⟩|h|h
  · have inj := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1.2.1
    exact (pos_upper_term_density_iff_pos_lower_prefix_density ha).mp
      (markov_cesaro_implies_pos_upper_term_density inj hC h)
  · exact (pos_upper_log_density_iff_pos_lower_prefix_density ha).mp h
  · exact (pos_upper_sigPart_density_iff_pos_lower_prefix_density ha).mp h

end Sum301.LowerDensitySlices
