import Block
/-!
# Matched block diameters control every time
Liuning Peng (Magicalliuning) with OpenAI Codex, GPT-6.
-/

noncomputable section
namespace RotorBlock
open OMA.S_oeis_a402155 RotorOdometer RotorTrace Finset

lemma by_color {ι : Type} (f : ℕ → ℤ) (color : ℕ → ι) (B : ℕ)
    (step : ∀ n, |f (n+1)-f n| ≤ 1)
    (inside : ∀ i j, color i = color j → |f i-f j| ≤ B)
    (S : Finset ι) (p q : ℕ) (hp : p ≤ q)
    (seen : ∀ i, p ≤ i → i ≤ q → color i ∈ S) :
    |f q - f p| ≤ (S.card:ℤ) * (B+1) := by
  classical
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    have h0 := seen p le_rfl hp
    let A := (Icc p q).filter (fun i => color i = color p)
    have ha : A.Nonempty := ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hp⟩,rfl⟩⟩
    let t := A.max' ha
    have ht : t ∈ A := max'_mem _ _
    obtain ⟨htb,htc⟩ := mem_filter.mp ht
    obtain ⟨l,r⟩ := mem_Icc.mp htb
    have base := inside t p htc
    have dec : (S.card:ℤ) = (S.erase (color p)).card + (1:ℤ) := by
      have h := card_erase_add_one h0
      exact_mod_cast h.symm
    rcases r.eq_or_lt with e|e
    · rw [←e]
      apply base.trans
      rw [dec,add_mul,one_mul]
      have z : (0:ℤ) ≤ ((S.erase (color p)).card:ℤ) * (B+1) := by positivity
      linarith
    have sub : S.erase (color p) ⊂ S := erase_ssubset h0
    have cover (j : ℕ) (a : t+1 ≤ j) (b : j ≤ q) : color j ∈ S.erase (color p) := by
      refine mem_erase.mpr ⟨?_,seen j (by omega) b⟩
      intro h
      have hu : j ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,b⟩,h⟩
      have : j ≤ t := le_max' A j hu
      omega
    have tail := ih (S.erase (color p)) sub (t+1) e cover
    have mid := step t
    rw [abs_le] at *
    rw [dec,add_mul,one_mul]
    constructor <;> linarith

lemma rot_lt_four (t : ℕ) (p : Point) : (st t).rot p < 4 := by
  induction t with
  | zero => exact Nat.zero_lt_succ _
  | succ t ih =>
    rw [RotorDepartures.next_eq]
    by_cases e : (st t).pos.2 = 0
    · simpa [step,e] using ih
    by_cases f : p=(st t).pos
    · rw [f]; simp only [step,e,if_false,Function.update_self]
      omega
    · simpa [step,e,Function.update_of_ne f] using ih

abbrev Palette (F : Finset Point) := (F → Fin 4) × (F → Fin 4)

def color (F : Finset Point) (h n : ℕ) : Palette F :=
  (fun p => ⟨(st (stopTime n)).rot p.val,rot_lt_four _ _⟩,
   fun p => ⟨(st (stopTime (n+h))).rot p.val,rot_lt_four _ _⟩)

lemma same_color (F : Finset Point) (h a b : ℕ) (e : color F h a = color F h b) :
    both F a b h := by
  constructor
  · intro v hv
    exact congrArg Fin.val (congrFun (congrArg Prod.fst e) ⟨v,hv⟩)
  · intro v hv
    exact congrArg Fin.val (congrFun (congrArg Prod.snd e) ⟨v,hv⟩)

lemma moving_window (h i : ℕ) :
    |count (i+1) h 0 - count i h 0| ≤ 1 := by
  have a := increase 0 i (i+1) (by omega)
  have b := increase 0 (i+h) (i+1+h) (by omega)
  unfold RotorSpectrum.profile at a b
  unfold count
  rw [abs_le]
  omega

def boundedAmbiguity (A : Finset ℤ) : Prop :=
  ∃ (F : Finset Point) (B : ℕ), ∀ a b h : ℕ, both F a b h →
    |flux A b h - flux A a h| ≤ B

lemma local_to_doubling (F : Finset Point) (B : ℕ)
    (hf : ∀ a b h : ℕ, both F a b h → |count a h 0 - count b h 0| ≤ B) :
    ∃ D : ℕ, ∀ n : ℕ, |(c (2*n) 0 : ℤ) - 2 * (c n 0 : ℤ)| ≤ D := by
  classical
  refine ⟨Fintype.card (Palette F) * (B+1), fun n => ?_⟩
  have q := by_color (fun i => count i n 0) (color F n) B (moving_window n)
    (fun i j he => hf i j n (same_color F n i j he)) univ 0 n (Nat.zero_le _)
    (fun i _ _ => mem_univ _)
  have eq : count n n 0 - count 0 n 0 = (c (2*n) 0:ℤ)-2*c n 0 := by
    unfold count
    rw [two_mul,zero_add,show c 0 0 = 0 by simp [c]]
    ring
  change |count n n 0 - count 0 n 0| ≤ _ at q
  rw [eq,card_univ] at q
  push_cast
  exact q

theorem criterion (A : Finset ℤ) (ha : A.Nonempty) :
    Four ↔ boundedAmbiguity A := by
  constructor
  · intro h
    obtain ⟨F,hF⟩ := finite_translation A
    obtain ⟨b,hb⟩ := (RotorVerifiedClaims.only_discrepancy_remains.mp h) 0
    obtain ⟨k,hk⟩ := exists_nat_gt (4*b)
    refine ⟨F,A.card*k,fun i j l e => ?_⟩
    rw [flux_translation hF e,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ A.card),
      Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have b1 := abs_le.mp (hb i)
    have b2 := abs_le.mp (hb (i+l))
    have b3 := abs_le.mp (hb j)
    have b4 := abs_le.mp (hb (j+l))
    have d : |((count i l 0 - count j l 0:ℤ):ℝ)| ≤ k := by
      unfold count
      rw [abs_le]
      push_cast at *
      constructor <;> linarith
    exact_mod_cast d
  · rintro ⟨F,B,hF⟩
    obtain ⟨G,hG⟩ := finite_translation A
    apply RotorBridge.four_iff.mpr
    apply local_to_doubling (F ∪ G) B
    intro i j h he
    have e := hF i j h (both_of_subset subset_union_left he)
    rw [flux_translation hG (both_of_subset subset_union_right he),
      abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ A.card)] at e
    have p : (1:ℤ) ≤ A.card := by exact_mod_cast card_pos.mpr ha
    exact (le_mul_of_one_le_left (abs_nonneg _) p).trans e

end RotorBlock
end
#print axioms RotorBlock.by_color
#print axioms RotorBlock.criterion
