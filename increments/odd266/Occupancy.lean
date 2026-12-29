import Trace

/-!
# A266191. A finite occupancy inequality with no frequency assumptions
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
The right hand side sums once per actual odd value. No even visits are
included in this sum. The greedy sequence and all terms come from
https://oeis.org/A266191 as formalized by Left to Solve.
-/

namespace Odd266.Trace
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2 Odd266.Count

noncomputable def idx (x : ℕ) := sInf {j : ℕ | 1 ≤ j ∧ a j = x}

lemma idx_at {j : ℕ} (hj : 1 ≤ j) : idx (a j) = j := by
  have hs : {k : ℕ | 1 ≤ k ∧ a k = a j}.Nonempty := ⟨j,hj,rfl⟩
  obtain ⟨hk,he⟩ := Nat.sInf_mem hs
  exact injection _ _ hk hj he

noncomputable def block (M u : ℕ) :=
  ((Finset.range (2 * cost u + 2)) ×ˢ (Finset.range (2 * (depth u - depth M) + 1))).image
    (fun p : ℕ × ℕ => idx (2^p.1 * u) + p.2)

lemma block_card (M u : ℕ) : (block M u).card ≤ weight M u := by
  unfold block weight
  exact Finset.card_image_le.trans (by rw [Finset.card_product,Finset.card_range,Finset.card_range])

noncomputable def large (n M : ℕ) :=
  (terms n).toFinset.filter (fun u => Odd u ∧ M ≤ u)

noncomputable def mass (n M : ℕ) := ∑ u ∈ large n M, weight M u

noncomputable def visits (n M : ℕ) :=
  (Finset.Icc 1 (n+3)).filter (fun i => M ≤ c i)

lemma cover {n M : ℕ} (hm : 4 ≤ M) (hn : n+3 ≤ M) :
    visits n M ⊆ (large n M).biUnion (block M) := by
  intro i h
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp h
  obtain ⟨hi,hmax⟩ := Finset.mem_Icc.mp hi
  obtain ⟨j,hj,hji,hcj,he,hd⟩ := trace hm i hi (hmax.trans hn) hc
  refine Finset.mem_biUnion.mpr ⟨c j,?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (core_mem hj (hji.trans hmax)),
      core_odd (a_pos hj),hc.trans hcj⟩
  · apply Finset.mem_image.mpr
    refine ⟨(e j,i-j),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
      Finset.mem_range.mpr (by have := depth_mono hc; dsimp; omega)⟩,?_⟩
    change idx (2 ^ e j * c j) + (i-j) = i
    have hval : 2 ^ e j * c j = a j := (core_spec _).symm
    rw [hval,idx_at hj,Nat.add_sub_of_le hji]

theorem occupancy {n M : ℕ} (hm : 4 ≤ M) (hn : n+3 ≤ M) :
    (visits n M).card ≤ mass n M := by
  exact (Finset.card_le_card (cover hm hn)).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun u _ => block_card M u)))

/-- High exponents force a large predecessor, even when their own
odd part is tiny. -/
lemma large_before {i M : ℕ} (hi : 1 ≤ i) (hit : i ≤ M)
    (he : cost M + 2 ≤ e i) :
    4 ≤ i ∧ (M ≤ c (i-2) ∨ M ≤ c (i-1)) := by
  have hn : 4 ≤ i := by
    by_contra! h
    have hd : 2^e i ≤ a i := Nat.le_of_dvd (a_pos hi) ⟨c i,core_spec _⟩
    have hb : 4 ≤ 2^e i := Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega)
    rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl
    · rw [a_one] at hd; omega
    · rw [a_two] at hd; omega
    · rw [a_three] at hd; omega
  refine ⟨hn,?_⟩
  by_contra! h
  exact he.not_gt (step hn hit h.1.le h.2.le)

theorem high_exponents {n M : ℕ} (hm : 4 ≤ M) (hn : n+3 ≤ M) :
    ((Finset.Icc 1 (n+3)).filter (fun i => cost M + 2 ≤ e i)).card ≤ 2 * mass n M := by
  let S := visits n M
  have hsub : ((Finset.Icc 1 (n+3)).filter (fun i => cost M + 2 ≤ e i)) ⊆
      S.image (· + 2) ∪ S.image (· + 1) := by
    intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
    obtain ⟨h4,h|h⟩ := large_before hi (hi'.trans hn) he
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i-2,Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h⟩,by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i-1,Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h⟩,by omega⟩)
  rw [two_mul]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans (occupancy hm hn))
      (Finset.card_image_le.trans (occupancy hm hn))))

end Odd266.Trace
