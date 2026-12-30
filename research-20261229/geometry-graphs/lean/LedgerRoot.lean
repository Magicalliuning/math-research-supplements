import LedgerStep

/-! Rooting at an already open region. The upper bound has an exact deletion-contraction recurrence. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ} {R W : Edges n} {s i j : Fin n}

def shield (R : Edges n) (S : Set (Fin n)) : ℝ := 1-1/2^(cut R S).card

def cover (s : Fin n) (R W : Edges n) : ℝ :=
  ∏ S ∈ (regions W).erase (side s (g W)), shield R S

lemma shield_nonneg (R : Edges n) (S : Set (Fin n)) : 0 ≤ shield R S := by
  unfold shield
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
    (by rw [one_mul]; exact one_le_pow₀ (by norm_num)))

lemma cover_bit (he : s(i,j) ∈ R) (hn : ¬ (g W).Reachable i j) :
    cover i (R.erase s(i,j)) W + cover i (R.erase s(i,j)) (insert s(i,j) W) =
       2 * cover i R W := by
  let F := (regions W).erase (side i (g W))
  let T := side j (g W)
  have hj : T ∈ F := mem_erase.mpr ⟨fun h => hn (region_eq.mp h.symm),here W j⟩
  have hg : s(i,j) ∈ cut R T := by
    refine mem_inter.mpr ⟨he,cross_iff.mpr ⟨?_,?_⟩⟩
    · rintro rfl
      exact hn (Reachable.refl _)
    intro h
    exact hn (Reachable.symm (show (g W).Reachable j i from h.mpr (side_self W j)))
  have hF : ∏ S ∈ F.erase T, shield (R.erase s(i,j)) S =
      ∏ S ∈ F.erase T, shield R S := by
    apply prod_congr rfl
    intro S hS
    obtain ⟨ht,hs⟩ := mem_erase.mp hS
    obtain ⟨hi,hm⟩ := mem_erase.mp hs
    have hx : s(i,j) ∉ allcross S :=
      fun h => (cross_iff.mp h).2 (iff_of_false
        (fun h => hi ((region_mem hm).mp h)) (fun h => ht ((region_mem hm).mp h)))
    have ha : cut (R.erase s(i,j)) S = cut R S := by
      ext e
      by_cases hh : e = s(i,j)
      · simp [cut,hh,hx]
      simp [cut,hh]
    rw [shield,shield,ha]
  have hT : shield (R.erase s(i,j)) T + 1 = 2 * shield R T := by
    have ha : cut (R.erase s(i,j)) T = (cut R T).erase s(i,j) := by
      ext e
      simp [cut]
    rw [shield,shield,ha,← card_erase_add_one hg,pow_succ]
    field_simp
    ring
  unfold cover
  rw [merge hn]
  change (∏ S ∈ F, shield (R.erase s(i,j)) S) +
      (∏ S ∈ F.erase T, shield (R.erase s(i,j)) S) = 2 * ∏ S ∈ F, shield R S
  rw [← mul_prod_erase _ _ hj,← mul_prod_erase F (shield R) hj,hF]
  linarith only [congrArg (· * ∏ S ∈ F.erase T, shield R S) hT]


lemma root_pair (hn : (cut R (side s (g W))).Nonempty) :
    ∃ i j, s(i,j) ∈ R ∧ (g W).Reachable s i ∧ ¬(g W).Reachable i j := by
  obtain ⟨e,he⟩ := hn
  revert he
  refine Sym2.inductionOn e ?_
  intro i j he
  obtain ⟨hm,hne⟩ := cut_iff.mp he
  by_cases hi : i ∈ side s (g W)
  · exact ⟨i,j,(adj_iff.mp hm).1,hi,fun h => hne ((side_ok W s).reach h)⟩
  have hj : j ∈ side s (g W) := by_contra fun hj => hne (iff_of_false hi hj)
  exact ⟨j,i,(adj_iff.mp hm.symm).1,hj,fun h => hne ((side_ok W s).reach h.symm)⟩

theorem product_bound (s : Fin n) (R W : Edges n) : conn R W ≤ cover s R W := by
  induction R using Finset.strongInductionOn generalizing W s with
  | _ R ih =>
    rcases ((regions W).erase (side s (g W))).eq_empty_or_nonempty with h|⟨T,hT⟩
    · unfold cover
      rw [h,prod_empty]
      exact (mark_bounds _ _ _).2
    rcases (cut R (side s (g W))).eq_empty_or_nonempty with h|h
    · apply le_trans (b := 0) _ (prod_nonneg (fun S _ => shield_nonneg R S))
      apply upper
      intro x hx
      have ht := retained_if_missed (here W s) hx (by simp [h])
      have hv : ¬ components (W ∪ x) ≤ 1 := by
        intro hc
        have hs := (one_region s _).mp hc
        obtain ⟨hT,hT'⟩ := mem_erase.mp hT
        obtain ⟨v,rfl⟩ := from_region hT'
        exact hT (region_eq.mpr (Reachable.symm (show (g W).Reachable s v from
          (region_mem ht).mpr (((region_mem ht).mp (side_self W s)).trans
            (region_eq.mpr (hs s v))))))
      simp [level,mark,hv]
    obtain ⟨i,j,he,hi,hj⟩ := root_pair h
    have hs : cover s R W = cover i R W := by rw [cover,cover,region_eq.mpr hi]
    rw [hs]
    have ha := add_le_add (ih _ (erase_ssubset he) i W)
      (ih _ (erase_ssubset he) i (insert s(i,j) W))
    unfold conn at ha ⊢
    rw [FairCube.split W _ he,cover_bit he hj] at ha
    linarith only [ha]

#print axioms cover_bit
#print axioms product_bound

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
