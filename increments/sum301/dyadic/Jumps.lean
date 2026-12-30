import DyadicCompanion
import LowerDensitySlices

/-!
# If there is a missing value, large upward jumps have bounded gaps

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
The density input is a hypothesis. In return, it is enough to have
arbitrarily long intervals of quiet dyadic scales, with no global
bound on upward jumps outside those intervals.
-/

namespace Sum301.Jumps
open Sum301.Dyadic Sum301.LowerDensitySlices Sum301.PrefixDensityClosure
open Sum301.TermDensityDichotomy Sum301.StuckTransfer
open OMA.S_oeis_a301743
open OMA.R_oeis_a301743_R2
open scoped Classical

def Quiet (F : ℕ → ℕ) : Prop :=
  ∀ K R N : ℕ, ∃ t ≥ N, ∀ j, t ≤ j → j < t+R →
    K * F (2^(j+1)) ≤ (2*K+1)*F (2^j)

theorem bounded_chain (F : ℕ → ℕ) (u L : ℕ) :
    ∃ K : ℕ, ∀ j, (∀ i, j ≤ i → i < j+u →
      K*F (2^(i+1)) ≤ (2*K+1)*F (2^i)) →
      L*F (2^(j+u)) ≤ (L*2^u+1)*F (2^j) := by
  induction u generalizing L with
  | zero =>
    refine ⟨0,fun j _ => ?_⟩
    rw [Nat.add_zero,pow_zero,mul_one]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  | succ u ih =>
    let C := 3*L*2^u+1
    obtain ⟨M,hM⟩ := ih (3*L)
    let K := M+C
    have weaken (x y d : ℕ) (hd : d ≤ K) (he : K*y ≤ (2*K+1)*x) :
        d*y ≤ (2*d+1)*x := by
      rcases le_or_gt y (2*x) with small|large
      · exact (Nat.mul_le_mul_left _ small).trans (by nlinarith)
      · have diff := Nat.mul_le_mul_right (y-2*x) hd
        rw [Nat.mul_sub,Nat.mul_sub] at diff
        have h1 := Nat.mul_le_mul_left d large.le
        have h2 := Nat.mul_le_mul_left K large.le
        rw [Nat.add_mul (2*K) 1,one_mul] at he
        rw [Nat.add_mul (2*d) 1,one_mul]
        rw [show 2*K*x = K*(2*x) by ring] at he
        rw [show 2*d*x = d*(2*x) by ring]
        omega
    refine ⟨K,?_⟩
    intro j quiet
    have h : 3*L*F (2^(j+u)) ≤ C*F (2^j) :=
      hM j (fun i ji iu => weaken _ _ M (Nat.le_add_right _ _) (quiet i ji (by omega)))
    have g := weaken _ _ C (Nat.le_add_left _ _) (quiet (j+u) (by omega) (by omega))
    rw [←Nat.add_assoc j u 1]
    apply Nat.le_of_mul_le_mul_left _ (by unfold C;positivity : 0 < 3*C)
    calc
      3*C*(L*F (2^(j+u+1))) = 3*L*(C*F (2^(j+u+1))) := by ring
      _ ≤ 3*L*((2*C+1)*F (2^(j+u))) := Nat.mul_le_mul_left _ g
      _ = (2*C+1)*(3*L*F (2^(j+u))) := by ring
      _ ≤ (2*C+1)*(C*F (2^j)) := Nat.mul_le_mul_left _ h
      _ = 3*C*((L*2^(u+1)+1)*F (2^j)) := by unfold C;ring

/-- Locate a translated dyadic interval inside a bounded number of
doublings immediately above any prescribed exponent t. -/
theorem locate (t M w : ℕ) (ht : 4*M ≤ t) :
    ∃ n ≥ M, ∀ j : ℕ, 10^n ≤ 2^j → 2^j ≤ 10^(n+w) →
      t ≤ j ∧ j ≤ t+4*(w+1) := by
  let l := Nat.log 10 (2^t)
  have spec : 10^l ≤ 2^t ∧ 2^t < 10^(l+1) :=
    (Nat.log_eq_iff (.inr ⟨by decide,by positivity⟩)).mp rfl
  have compare (s : ℕ) : 10^s ≤ 2^(4*s) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have ml : M ≤ l+1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp
    exact (compare M).trans ((Nat.pow_le_pow_right (by decide) ht).trans spec.2.le)
  refine ⟨l+1,ml,?_⟩
  intro j low high
  constructor
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (spec.2.le.trans low)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine high.trans ?_
  rw [show l+1+w=l+(w+1) by omega,pow_add,pow_add 2 t]
  exact Nat.mul_le_mul spec.1 (compare _)

theorem long_quiet_implies_onto {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hd : Dense a) (quiet : Quiet (hits a)) : ∀ m, 0 < m → ∃ i, a i=m := by
  intro m hm
  let P := postSeedPref a
  let Q := fun x : ℕ => ∃ i, a i=x
  let A := fun X : ℕ => ((Finset.range X).filter P).card
  have closed : ∀ x, P x → P (x/10) := OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R2.pref_closed a
  have zero : P 0 := ⟨12,le_rfl,by simp⟩
  have right (x : ℕ) (h : P (10*x+9)) : x=0 ∨ Q x := by
    rcases Nat.eq_zero_or_pos x with z|pos
    · exact Or.inl z
    exact Or.inr (guarded_nz_ext_implies_mem_range ha pos (by decide : 1≤9) (by decide) h)
  have early (X : ℕ) : hits a X ≤ A X + 12 := by
    have sub : (Finset.range X).filter Q ⊆ (Finset.range X).filter P ∪
        (Finset.range 12).image a := by
      intro x hx
      obtain ⟨h,i,e⟩ := Finset.mem_filter.mp hx
      rcases lt_or_ge i 12 with lo|hi
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr lo,e⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,i,hi,by rw [e]⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_range _).le) _))
  obtain ⟨c,hc,den⟩ := hd
  let p := 10*m+1
  obtain ⟨u,v,_,lt,near⟩ := near_square p
  obtain ⟨w,grid⟩ := align p u v (by unfold p;omega) lt near
  obtain ⟨J,hJ⟩ := pos_density_implies_eventual_growth_windows P closed zero den
    (w+(v+1)) (by omega)
  let R := (4*2^u+1)*12+4
  obtain ⟨K,hK⟩ := bounded_chain (hits a) u 4
  obtain ⟨t,ht,calm⟩ := quiet K (4*(w+1)+u) (4*(J+c*R))
  obtain ⟨n,hn,place⟩ := locate t (J+c*R) w ht
  obtain ⟨j,k,_,low,high,lo,hi⟩ := grid n
  obtain ⟨tj,jt⟩ := place j low high
  have wide : R ≤ A (2^j) := by
    apply Nat.le_of_mul_le_mul_left _ hc
    calc
      c*R ≤ n := by omega
      _ ≤ 10^n := (Nat.lt_pow_self (by decide : 1 < 10)).le
      _ ≤ c*A (10^n) := den n
      _ ≤ c*A (2^j) := Nat.mul_le_mul_left _ (count_mono P low)
  have chain_le := hK j fun i left last => calm i (by omega) (by omega)
  have mem := finite_test P Q 12 closed right n w u v p j k lt low high lo hi
    (early _) wide (hJ n (by omega)) chain_le
  exact guarded_nz_ext_implies_mem_range ha hm (by decide : 1 ≤ 1) (by decide) mem

theorem syndetic {a : ℕ → ℕ} (ha : IsLexEarliest a) (hd : Dense a)
    {m : ℕ} (hm : 0 < m) (miss : ∀ i, a i≠m) :
    ∃ K R N : ℕ, ∀ t ≥ N, ∃ j, t ≤ j ∧ j < t+R ∧
      (2*K+1)*hits a (2^j) < K*hits a (2^(j+1)) := by
  have bad : ¬ Quiet (hits a) := by
    intro h
    obtain ⟨i,e⟩ := long_quiet_implies_onto ha hd h m hm
    exact miss i e
  unfold Quiet at bad
  push Not at bad
  exact bad

open Sum301.CesaroDensityBridge Sum301.HarmonicLogDensity Sum301.SigPartClosure

/-- A quadratic subsequence, harmonic lower bound or significant-part
count coupled with arbitrarily long quiet intervals suffices. -/
theorem sources_and_quiet {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (source :
      (∃ C > 0, ∀ N, ∃ M ≥ N, ∑ i ∈ Finset.range M, a i ≤ C * M^2) ∨
      (∃ c : ℕ, 0 < c ∧ ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧
        (N : ℚ) ≤ (c : ℚ) * harmHits a (10^N)) ∨
      (∃ c > 0, ∀ N, ∃ n ≥ N, 10^n ≤ c * (sigBelow a n).card))
    (quiet : Quiet (hits a)) :
    Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m, 0 < m → ∃ i, a i = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  refine ⟨hv.2.1,hv.1,long_quiet_implies_onto ha ?_ quiet⟩
  rcases source with ⟨C,hC,h⟩|h|h
  · have inj := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1.2.1
    exact (pos_upper_term_density_iff_pos_lower_prefix_density ha).mp
      (markov_cesaro_implies_pos_upper_term_density inj hC h)
  · exact (pos_upper_log_density_iff_pos_lower_prefix_density ha).mp h
  · exact (pos_upper_sigPart_density_iff_pos_lower_prefix_density ha).mp h

end Sum301.Jumps
