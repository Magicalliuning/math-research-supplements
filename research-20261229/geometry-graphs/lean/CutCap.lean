import CutFlower

/-! The cut fiber bound and a uniform quadratic inequality for two terminals.
No enumeration or bound on the number of vertices is needed. -/
noncomputable section
open SimpleGraph CubeFlower Finset
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ}

def crossing (G : Graph n) (S : Set (Fin n)) : Graph n where
  Adj x y := G.Adj x y ∧ ¬(x ∈ S ↔ y ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun _ h => h.2 Iff.rfl⟩

def CutAtLeast (G : Graph n) (s t : Fin n) (r : ℕ) : Prop :=
  ∀ S : Set (Fin n), s ∈ S → t ∉ S → r ≤ (crossing G S).edgeSet.ncard

lemma disjoint_cross {H G : Graph n} {s t : Fin n} {S : Set (Fin n)}
    (h : H ∈ piece G s t S) : Disjoint H (crossing G S) := by
  rw [SimpleGraph.disjoint_left]
  intro x y hx hy
  apply hy.2
  rw [← h.2.2.2]
  exact reach_iff s hx

theorem fiber (G : Graph n) (s t : Fin n) (S : Set (Fin n)) :
    (piece G s t S).ncard * 2^(crossing G S).edgeSet.ncard ≤
      connectingCount G + (piece G s t S).ncard := by
  let C := {H : Graph n | H ≤ G ∧ H.Connected}
  let D := {K : Graph n | K ≤ crossing G S}
  let B := piece G s t S
  have h : (B ×ˢ D).ncard ≤ (C ∪ B).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun q => q.1 ⊔ q.2)
    · rintro ⟨H,K⟩ ⟨hH,hK⟩
      have hg : H ⊔ K ≤ G := sup_le hH.1 (le_trans hK fun _ _ e => e.1)
      by_cases hc : (H ⊔ K).Connected
      · exact Or.inl ⟨hg,hc⟩
      · exact Or.inr ⟨hg,hc,touches_mono le_sup_left hH.2.2.1,
          (same_side le_sup_left hH.2.2.1 hc).symm.trans hH.2.2.2⟩
    · rintro ⟨H,K⟩ ⟨hH,hK⟩ ⟨J,L⟩ ⟨hJ,hL⟩ he
      change H ⊔ K = J ⊔ L at he
      have h₁ := congrArg (fun X => X ⊓ crossing G S) he
      rw [inf_sup_right, inf_sup_right, (disjoint_cross hH).eq_bot,
        (disjoint_cross hJ).eq_bot, inf_eq_left.mpr hK, inf_eq_left.mpr hL,
        bot_sup_eq, bot_sup_eq] at h₁
      have h₂ : H ≤ J := by
        have hh : H ≤ J ⊔ L := he ▸ le_sup_left
        calc H = H ⊓ (J ⊔ L) := (inf_eq_left.mpr hh).symm
             _ = H ⊓ J := by rw [inf_sup_left, ((disjoint_cross hH).mono_right hL).eq_bot, sup_bot_eq]
             _ ≤ J := inf_le_right
      have h₃ : J ≤ H := by
        have hj : J ≤ H ⊔ K := he.symm ▸ le_sup_left
        calc J = J ⊓ (H ⊔ K) := (inf_eq_left.mpr hj).symm
             _ = J ⊓ H := by rw [inf_sup_left, ((disjoint_cross hJ).mono_right hK).eq_bot, sup_bot_eq]
             _ ≤ H := inf_le_right
      exact Prod.ext (le_antisymm h₂ h₃) h₁
  rw [Set.ncard_prod, show D.ncard = 2^(crossing G S).edgeSet.ncard from all_count _] at h
  exact h.trans (Set.ncard_union_le C B)

lemma parts_nonneg (G : Graph n) (s t : Fin n) (S : Set (Fin n)) :
    0 ≤ parts G s t S := Nat.cast_nonneg _

theorem cap (G : Graph n) (s t : Fin n) (S : Set (Fin n)) {r : ℕ}
    (hc : CutAtLeast G s t r) :
    ((2:ℚ)^r-1) * parts G s t S ≤ connectingCount G := by
  by_cases hz : (piece G s t S).ncard = 0
  · simp [parts, hz]
  obtain ⟨H,hh⟩ := Set.nonempty_of_ncard_ne_zero hz
  have hs : s ∈ S := by rw [← hh.2.2.2]; exact Reachable.refl _
  have ht : t ∉ S := by
    rw [← hh.2.2.2]
    intro h
    apply hh.2.1
    rw [connected_iff_exists_forall_reachable]
    exact ⟨s, fun i => (hh.2.2.1 i).elim id ((show H.Reachable s t from h).trans)⟩
  have hle : (piece G s t S).ncard * 2^r ≤ connectingCount G + (piece G s t S).ncard :=
    (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (hc S hs ht))).trans
      (fiber G s t S)
  have hq : parts G s t S * (2:ℚ)^r ≤ connectingCount G + parts G s t S := by
    unfold parts
    exact_mod_cast hle
  linarith

/-- C = connected count, B = split count, N = total count. -/
theorem quadratic (G : Graph n) (s t : Fin n) {r : ℕ} (hc : CutAtLeast G s t r) :
    let C : ℚ := connectingCount G
    let B : ℚ := (splitSet G s t).ncard
    let N : ℚ := 2^G.edgeSet.ncard
    let d : ℚ := 2^r-1
    d * ((C+B)^2 + C^2 - 2*N*C) ≤ C*B := by
  dsimp only
  have h := cut_flower G s t
  unfold Good at h
  rw [split_mass] at h
  have hd : 0 ≤ (2:ℚ)^r-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hsum : ((2:ℚ)^r-1) * ∑ S, (parts G s t S)^2 ≤
      (connectingCount G:ℚ) * ((splitSet G s t).ncard:ℚ) := by
    rw [← split_mass, mul_sum, mul_sum]
    apply sum_le_sum
    intro S _
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cap G s t S hc) (parts_nonneg G s t S)
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h) hd).trans hsum

#print axioms fiber
#print axioms cap
#print axioms quadratic
end OMA.S_half_connected_spanning_subgraphs.CutFlower
