import Intervals

/-!
# Quantitative cost of a tail of multiples of a power of ten
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Question by Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
-/

namespace Sum301.ZeroCost
open scoped Classical

theorem at_level {P : ℕ → Prop} {x n : ℕ} : x ∈ levels P n ↔ x < 10^n ∧ P x := by
  simp only [levels, Finset.mem_filter, Finset.mem_range]

/-- Ordinary prefixes are closed under right truncation. A child
ending in a nonzero digit has an attained parent or the empty word. -/
theorem prefix_step {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r) (n : ℕ) :
    (levels (Prefixes a r) (n+1)).card ≤ (levels (Prefixes a r) n).card +
      9*((levels (Set.range a) n).card+1) := by
  let P := levels (Prefixes a r) n
  let A := levels (Set.range a) n
  let T := P.image (fun x => 10*x)
  let U := (Finset.Ico 1 10 ×ˢ insert 0 A).image (fun z => z.1+10*z.2)
  have sub : levels (Prefixes a r) (n+1) ⊆ T ∪ U := by
    intro x hx
    obtain ⟨hl,hp⟩ := Finset.mem_filter.mp hx
    have lt := Finset.mem_range.mp hl
    have hq : x / 10 < 10^n := (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr
      (by rw [←pow_succ];exact lt)
    by_cases hz : x%10=0
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨x/10,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,pref_strip _ hp⟩,by
          omega⟩)
    · obtain ⟨i,hi,p⟩ := hp
      have e := Nat.digits_add 10 (by decide) (x%10) (x/10) (by omega) (Or.inl hz)
      rw [Nat.mod_add_div] at e
      obtain ⟨w,hw⟩ := p
      rw [e,List.reverse_cons,List.append_assoc] at hw
      have mem : x/10 ∈ insert 0 A := by
        by_cases h : x/10=0
        · simp [h]
        obtain ⟨j,_,he⟩ := cut i hi (x/10) _ w (by omega) hz hw.symm
        exact Finset.mem_insert_of_mem (at_level.mpr
          ⟨hq,j,he⟩)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(x%10,x/10),Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,mem⟩,Nat.mod_add_div x _⟩)
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le ?_))
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Nat.card_Ico]
  exact Nat.mul_le_mul_left 9 (Finset.card_insert_le _ _)

/-- At most one value per earlier prefix can be a given multiple.
The remaining terms have a nonzero residue or lie in the seed. -/
theorem multiple_bound (a : ℕ → ℕ) (r n t : ℕ) :
    (levels (Set.range a) (n+t)).card ≤
      (levels (Prefixes a r) n).card + r +
      (levels (fun x => x ∈ Set.range a ∧ ¬10^t ∣ x) (n+t)).card := by
  let B := levels (fun x => x ∈ Set.range a ∧ ¬10^t ∣ x) (n+t)
  let T := (levels (Prefixes a r) n).image (fun x => 10^t*x)
  let U := (Finset.range r).image a
  have sub : levels (Set.range a) (n+t) ⊆ T ∪ U ∪ B := by
    intro x hx
    obtain ⟨hl,i,hi⟩ := at_level.mp hx
    by_cases dv : 10^t ∣ x
    · apply Finset.mem_union_left
      by_cases early : i<r
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr early,hi⟩)
      have p : Prefixes a r x := ⟨i,by omega,by rw [hi]⟩
      have hq : x/10^t < 10^n := (Nat.div_lt_iff_lt_mul (by positivity : 0<10^t)).mpr
        (by rw [←pow_add];exact hl)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x/10^t, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hq,strip _ pref_strip p t⟩,Nat.mul_div_cancel' dv⟩)
    · exact Finset.mem_union_right _ (at_level.mpr ⟨hl,⟨i,hi⟩,dv⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add
      Finset.card_image_le (Finset.card_image_le.trans (Finset.card_range _).le))) le_rfl))

theorem level_mono (P : ℕ → Prop) {i j : ℕ} (h : i ≤ j) :
    (levels P i).card ≤ (levels P j).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hl,hp⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hl).trans_le
    (Nat.pow_le_pow_right (by decide) h)),hp⟩

theorem width_bound {a : ℕ → ℕ} {r : ℕ} (cut : Guarded a r) (n t : ℕ) :
    (levels (Prefixes a r) (n+t)).card ≤ (levels (Prefixes a r) n).card +
      9*t*((levels (Prefixes a r) n).card+r+
        (levels (fun x => x ∈ Set.range a ∧ ¬10^t ∣ x) (n+t)).card + 1) := by
  let P := Prefixes a r
  let X := (levels P n).card+r+(levels (fun x => x ∈ Set.range a ∧ ¬10^t ∣ x) (n+t)).card+1
  suffices claim : ∀ i ≤ t, (levels P (n+i)).card ≤ (levels P n).card + 9*i*X from claim t le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have cost : (levels (Set.range a) (n+i)).card+1 ≤ X :=
      Nat.succ_le_succ ((level_mono (Set.range a) (show n+i ≤ n+t by omega)).trans
          (multiple_bound a r n t))
    have le := Nat.mul_le_mul_left 9 cost
    have this := ih (by omega)
    have child := prefix_step cut (n+i)
    rw [← Nat.add_assoc n i 1,Nat.mul_succ 9 i,Nat.add_mul]
    unfold P at *
    omega

end Sum301.ZeroCost
