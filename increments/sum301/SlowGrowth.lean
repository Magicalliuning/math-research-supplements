import ZeroCost
import EndActual

/-!
# A quantitative dichotomy for stabilizing terminal residues
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Original problem by Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
-/

namespace Sum301.ZeroCost
open OMA.S_oeis_a301743
open scoped Classical

theorem few_exceptions {a : ℕ → ℕ} {N t : ℕ} (h : ∀ i ≥ N, 10^t ∣ a i) (k : ℕ) :
    (levels (fun x => x ∈ Set.range a ∧ ¬10^t ∣ x) k).card ≤ N := by
  have sub : levels (fun x => x ∈ Set.range a ∧ ¬10^t ∣ x) k ⊆
      (Finset.range N).image a := by
    intro x hx
    obtain ⟨_,⟨i,he⟩,bad⟩ := at_level.mp hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr
      (lt_of_not_ge (fun hi => bad (he ▸ h i hi))),he⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

theorem power_estimate {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r)
    {t N : ℕ} (h : ∀ i ≥ N, 10^t ∣ a i) (j : ℕ) :
    (levels (Prefixes a r) (t*j)).card + (r+N+1) ≤ (1+9*t)^j*(r+N+2) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,pow_zero,one_mul]
    have b : (levels (Prefixes a r) 0).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range,pow_zero])
    omega
  | succ j ih =>
    rw [Nat.mul_succ,pow_succ',Nat.mul_assoc (1+9*t)]
    refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
    have ub := width_bound cut (t*j) t
    have he := few_exceptions h (t*j+t)
    have le := Nat.mul_le_mul_left (9*t) (show
      (levels (Prefixes a r) (t*j)).card+r+
      (levels (fun x => x ∈ Set.range a ∧ ¬10^t ∣ x) (t*j+t)).card+1 ≤
      (levels (Prefixes a r) (t*j)).card+(r+N+1) by omega)
    rw [Nat.add_mul,one_mul]
    omega

theorem cover_terms (a : ℕ → ℕ) (r n : ℕ) :
    (levels (Set.range a) n).card ≤ (levels (Prefixes a r) n).card + r := by
  have sub : levels (Set.range a) n ⊆ levels (Prefixes a r) n ∪ (Finset.range r).image a := by
    intro x hx
    obtain ⟨hl,i,hi⟩ := at_level.mp hx
    by_cases h : i < r
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr h,hi⟩)
    exact Finset.mem_union_left _ (at_level.mpr ⟨hl,i,by omega,by rw [hi]⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add le_rfl (Finset.card_image_le.trans (Finset.card_range _).le)))

/-- Width t can be chosen so that even the d-th power of the growth
factor per block is dominated by 10^t. -/
theorem choose_width (d : ℕ) : ∃ t, 0<t ∧ (1+9*t)^d ≤ 10^t := by
  let n := d+1
  let t := 10^n
  have hn : 0 < n := by unfold n;omega
  have h : (n+1)*n ≤ 10^n := by
    clear hn
    induction n with
    | zero => simp
    | succ i ih =>
      have : 0 < 10^i := by positivity
      rw [pow_succ];nlinarith
  have ht : 0 < t := by unfold t;positivity
  refine ⟨t,ht,?_⟩
  have lim : 1+9*t ≤ 10^(n+1) := by rw [pow_succ];unfold t at *;omega
  refine (Nat.pow_le_pow_left lim d).trans ?_
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left (n+1)
    (show d ≤ n by unfold n;omega)).trans h)

/-- If all terminal residues stabilize, the count at every decimal
cutoff is subpolynomial, simultaneously in the sense of all positive
integer powers d. -/
theorem subpower {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (conv : ∀ k, ∃ r N, ∀ i ≥ N, a i % 10^k = r) (d : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, (levels (Set.range a) n).card^d ≤ C*10^n := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  have cut : Guarded a 12 := fun _ hi _ _ _ hp hd e =>
    OMA.R_oeis_a301743_R1_H2_R1_H2_R1.guarded_cut ha hv hi hp hd e
  obtain ⟨t,ht,hpow⟩ := choose_width d
  obtain ⟨N,hN⟩ := Ends.only_zero_limit ha conv t
  let B := 12+N+2
  refine ⟨10^t*B^d,?_⟩
  intro n
  let j := n/t+1
  have ge : n ≤ t*j := by
    have eq := Nat.mod_add_div n t
    have bound := Nat.mod_lt n ht
    unfold j;rw [Nat.mul_succ];omega
  have le : (levels (Set.range a) n).card ≤ (1+9*t)^j*B := by
    have h := (cover_terms a 12 n).trans (Nat.add_le_add
      (level_mono (Prefixes a 12) ge) le_rfl)
    have add := power_estimate cut hN j
    unfold B;omega
  refine (Nat.pow_le_pow_left le d).trans ?_
  rw [mul_pow, pow_right_comm,show 10^t*B^d*10^n=10^(n+t)*B^d by rw [pow_add];ring]
  apply Nat.mul_le_mul_right
  refine (Nat.pow_le_pow_left hpow j).trans ?_
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold j;rw [Nat.mul_succ];exact Nat.add_le_add_right (Nat.mul_div_le n t) _

end Sum301.ZeroCost
