import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# From power-scale growth to finite right branching

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The input cardinal inequality is the one proposed by @bjquinn
in Left to Solve PR 385781 for A301743.
-/

namespace Sum301

open scoped Classical

noncomputable def levels (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (Finset.range (10^n)).filter P

noncomputable def incomplete (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (levels P n).filter (fun x => ∃ d < 10, ¬ P (10*x+d))

theorem children (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10)) (n : ℕ) :
    (incomplete P n).card + (levels P (n+1)).card ≤ 10*(levels P n).card := by
  let U := levels P n ×ˢ Finset.range 10
  let V := U.filter (fun z => P (10*z.1+z.2))
  have h1 : incomplete P n ⊆ (U \ V).image Prod.fst := by
    intro x hx
    simp only [incomplete,Finset.mem_filter] at hx
    obtain ⟨h,d,hd,hno⟩ := hx
    exact Finset.mem_image.mpr ⟨(x,d), Finset.mem_sdiff.mpr
      ⟨Finset.mem_product.mpr ⟨h,Finset.mem_range.mpr hd⟩,
        fun hv => hno (Finset.mem_filter.mp hv).2⟩,rfl⟩
  have h2 : levels P (n+1) ⊆ V.image (fun z => 10*z.1+z.2) := by
    intro x hx
    obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hx
    have he : 10*(x/10)+x%10=x := by omega
    have hq : x/10 < 10^n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by
      rw [← pow_succ];exact Finset.mem_range.mp hr)
    refine Finset.mem_image.mpr ⟨(x/10,x%10),Finset.mem_filter.mpr ⟨?_,?_⟩,he⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hq,closed x hp⟩, Finset.mem_range.mpr (by omega)⟩
    · change P (10*(x/10)+x%10)
      rwa [he]
  have h := Nat.add_le_add ((Finset.card_le_card h1).trans Finset.card_image_le)
    ((Finset.card_le_card h2).trans Finset.card_image_le)
  rw [Finset.card_sdiff_add_card_eq_card (show V ⊆ U from Finset.filter_subset _ _)] at h
  simpa only [U,Finset.card_product,Finset.card_range,Nat.mul_comm 10] using h

theorem capacity (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10)) (n t : ℕ) :
    (levels P (n+t)).card ≤ 10^t * (levels P n).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc,pow_succ',Nat.mul_assoc]
    exact (Nat.le_trans (Nat.le_add_left _ _) (children P closed (n+t))).trans
      (Nat.mul_le_mul_left 10 ih)

/-- A gap of w at each scale covers an arbitrary finite seed loss.
Choose h once, independently of the sample. -/
theorem block_gap (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10))
    (L h w : ℕ) (hwpos : 0 < w) (large : L*w+w ≤ 10^h)
    (poor : ∀ n ≥ h, (levels P n).card ≤ L*((incomplete P n).card+1)) :
    ∀ j : ℕ, (levels P ((h+1)*(j+1))).card + w ≤ (10^(h+1)-1)^(j+1) + 1 := by
  have power (j : ℕ) : 0 < (10^(h+1)-1)^j := by
    have : 1 < 10^(h+1) := Nat.one_lt_pow (by omega) (by decide)
    exact Nat.pow_pos (by omega)
  have step (j : ℕ)
      (prev : (levels P ((h+1)*j)).card ≤ (10^(h+1)-1)^j) :
      (levels P ((h+1)*(j+1))).card + w ≤ (10^(h+1)-1)^(j+1) + 1 := by
    let J := (10^(h+1)-1)^j
    let n := (h+1)*j + h
    have hj : 0 < J := power j
    have cap : (levels P n).card ≤ 10^h*J :=
      (capacity P closed _ _).trans (Nat.mul_le_mul_left _ prev)
    have limit : (levels P (n+1)).card + w*J ≤ 10*(10^h*J) := by
      have hc := children P closed n
      by_cases ok : w*J ≤ (incomplete P n).card
      · omega
      · have hr := Nat.mul_le_mul_left L
          (show (incomplete P n).card+1 ≤ w*J by omega)
        have low := (poor n (by unfold n;omega)).trans hr
        have top := Nat.mul_le_mul_right J large
        rw [Nat.add_mul,Nat.mul_assoc] at top
        omega
    have eq : (10^(h+1)-1)^(j+1) + J = 10*(10^h*J) := by
      have ep : (10^(h+1)-1).succ = 10^(h+1) :=
        Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 10))
      rw [pow_succ',show (10^(h+1)-1)^j = J from rfl,← Nat.succ_mul,
        ep,
        pow_succ',Nat.mul_assoc]
    have hw : w + J ≤ w*J + 1 := by
      have hmul := Nat.mul_le_mul_right J (show 1 ≤ w by omega)
      have hsub := Nat.mul_le_mul_left (w-1) (show 1 ≤ J by omega)
      rw [Nat.mul_one, Nat.sub_mul, Nat.one_mul] at hsub
      omega
    rw [Nat.mul_succ,show (h+1)*j+(h+1) = n+1 by unfold n;omega]
    omega
  intro j
  induction j with
  | zero =>
    apply step
    simpa [levels] using Finset.card_filter_le (Finset.range (10^((h+1)*0))) P
  | succ j ih =>
    apply step
    omega

def sample (a : ℕ → ℕ) (r N x : ℕ) : Prop :=
  ∃ i, r ≤ i ∧ i < N ∧ (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse

theorem sample_closed (a : ℕ → ℕ) (r N x : ℕ) (h : sample a r N x) :
    sample a r N (x/10) := by
  by_cases hx : x=0
  · simpa only [hx, Nat.zero_div] using h
  obtain ⟨i,hi,hiN,hw⟩ := h
  have e : Nat.digits 10 x = x%10 :: Nat.digits 10 (x/10) := by
    have eq := Nat.digits_add 10 (by decide) (x%10) (x/10) (by omega) (by omega)
    rwa [Nat.mod_add_div] at eq
  refine ⟨i,hi,hiN, List.IsPrefix.trans ?_ hw⟩
  rw [e,List.reverse_cons]
  exact ⟨_,rfl⟩

/-- A finite sample can account for every small value attained after r.
No effectivity of the last occurrence is assumed. -/
theorem sample_cutoff (a : ℕ → ℕ) (r D : ℕ) :
    ∃ N, ∀ i ≥ r, a i < D → sample a r N (a i) := by
  have find (x : ℕ) : ∃ j, (∃ i ≥ r, a i = x) → r ≤ j ∧ a j = x := by
    by_cases h : ∃ i ≥ r, a i = x
    · obtain ⟨j,hj,hx⟩ := h
      exact ⟨j,fun _ => ⟨hj,hx⟩⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose f hf using find
  refine ⟨(Finset.range D).sup f + 1,?_⟩
  intro i hi ha
  obtain ⟨hj,hf'⟩ := hf (a i) ⟨i,hi,rfl⟩
  exact ⟨f (a i),hj,Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr ha)),by rw [hf']⟩

/-- The power-scale hypothesis on attained values implies nearly complete
one-step right branching for finite samples, after discarding any seed. -/
theorem growth_to_branching (a : ℕ → ℕ)
    (growth : ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ i, a i < b^k → a i ∈ S) → (b-1)^k < S.card)
    (r L K : ℕ) :
    ∃ n ≥ K, ∃ N, L * ((incomplete (sample a r N) n).card + 1) <
      (levels (sample a r N) n).card := by
  by_contra! bad
  let w := r+1
  let h := K + (L*w+w)
  have large : L*w+w ≤ 10^h :=
    le_trans (Nat.le_add_left _ K) (Nat.lt_pow_self (by decide : 1 < 10)).le
  have base : 1 < 10^(h+1) := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨k,hk⟩ := growth _ base
  cases k with
  | zero =>
    have hn := hk {0} (by intro i hi; simp at hi; simp [show a i=0 by omega])
    simp at hn
  | succ j =>
    let t := (h+1)*(j+1)
    obtain ⟨N,hN⟩ := sample_cutoff a r (10^t)
    let P := sample a r N
    let T := (Finset.range r).image a
    have count : T.card ≤ r := Finset.card_image_le.trans (by simp)
    have hs : (10^(h+1)-1)^(j+1) < (T ∪ levels P t).card := by
      apply hk
      intro i hi
      rw [← pow_mul] at hi
      by_cases hri : i < r
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hri,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hi,hN i (by omega) hi⟩)
    have cap := (Finset.card_union_le T (levels P t)).trans (Nat.add_le_add_left
      (le_refl (levels P t).card) T.card)
    have ub := block_gap P (sample_closed a r N) L h w (by unfold w;omega) large
      (fun n hn => bad n (le_trans (Nat.le_add_right K _) hn) N) j
    change (levels P t).card + (r+1) ≤ (10^(h+1)-1)^(j+1) + 1 at ub
    omega

end Sum301
