import InnerVertices

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone
open OMA.S_finance_convex_body_complete_mixability
namespace Wang
variable {d k : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (V d))

lemma tiny_caps {ε : ℝ} (he : 0 < ε) (hd : 2 ≤ d) :
    ∃ (a : Vec (d+1)) (s : ℝ),
      (∀ j, 0 < a j) ∧ (∀ j, a j < ((d+1:ℕ):ℝ)⁻¹) ∧
      (∑ j, a j) < 1 ∧ (∑ j, a j) < s ∧ (∑ j, a j) < ((d+1:ℕ):ℝ) * a 0 ∧
      0 < s ∧ ((d+1:ℕ):ℝ) * s < 1 ∧ 1-ε < (1-((d+1:ℕ):ℝ)*s)^d := by
  let n : ℝ := ((d+1:ℕ):ℝ)
  have hn : 1 < n := by unfold n; exact_mod_cast (by omega : 1 < d+1)
  have hn' : 0 < n := by linarith
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), n * ((n+2)*t) < 1 :=
    (show ContinuousAt (fun t : ℝ => n * ((n+2)*t)) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp)
  have hl : ∀ᶠ t in 𝓝 (0:ℝ), 1-ε < (1-n*((n+2)*t))^d :=
    continuousAt_const.eventually_lt
      (show ContinuousAt (fun t : ℝ => (1-n*((n+2)*t))^d) 0 by fun_prop) (by simp [he])
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨ht,ht'⟩,hp⟩ := (((hh.and hl).filter_mono nhdsWithin_le_nhds).and hpos).exists
  let a : Vec (d+1) := fun j => t + (if j = 0 then t else 0)
  let s := (n+2)*t
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < n⁻¹ := by rw [← one_div, lt_div_iff₀ hn',mul_comm]; exact ht
  have ha (i) : a i ≤ 2*t := by unfold a; split <;> linarith
  have hl' : 2*t < s := by unfold s; nlinarith
  have hsum : ∑ i, a i = (n+1)*t := by
    simp [a,Finset.sum_add_distrib,n,add_mul]
  have hb : (n+1)*t < s := by unfold s; linarith
  refine ⟨a,s,fun i => ?_,fun i => (ha i).trans_lt (hl'.trans hs'),?_,hsum.trans_lt hb,
    ?_,hs,ht,ht'⟩
  · unfold a
    split <;> linarith
  · rw [hsum]
    exact hb.trans (lt_of_le_of_lt (le_mul_of_one_le_left hs.le hn.le) ht)
  · rw [hsum]
    change (n+1)*t < n*(t+if (0:Fin (d+1)) = 0 then t else 0)
    rw [if_pos rfl]
    nlinarith

theorem simplex_sparse (hd : 2 ≤ d) (he : k+2 = d+1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Finset (V d)) (B : Set (V d)), InteriorSimplex (body b) A ∧
      IsCompact B ∧ (A : Set (V d)) ⊆ B ∧ B ⊆ body b ∧
      1-ε < (uniformOn (body b)).real B ∧
      ∀ u : Fin (k+2) → V d, (∀ i, u i ∈ B) → (∑ i, u i) = (k+2) • center (body b) →
        ∀ i, u i ∉ A := by
  have := uniformOn_probability (simplex_body b)
  obtain ⟨a,s,ha,hu,hs,hsa,hbias,hpos,hsize,hlarge⟩ := tiny_caps hε hd
  obtain ⟨A,hA,hm⟩ := inner_vertices b (by omega) a ha hu hs
  let D := core b (fun _ => s)
  let B := D ∪ (A : Set (V d))
  have hD : IsCompact D := (simplex_body b).1.inter_left
    (isClosed_Ici.preimage (cont_coords b))
  have hsub : B ⊆ body b := union_subset inter_subset_right hA.contact.inside
  have hv : 1-ε < (uniformOn (body b)).real D := by
    have hsum : ∑ _ : Fin (d+1), s = ((d+1:ℕ):ℝ) * s := by simp
    unfold D
    rw [core_measure b (fun _ => hpos.le) (hsum.trans_le hsize.le),hsum]
    exact hlarge
  refine ⟨A,B,hA,hD.union A.finite_toSet.isCompact,subset_union_right,hsub,
    hv.trans_le (measureReal_mono subset_union_left),?_⟩
  intro u hub hut i hui
  obtain ⟨j,hj⟩ := hm (u i) hui
  have hbig := hj j
  rw [if_pos rfl,mul_one] at hbig
  have heq (j) := simplex_coord_total b (by omega) j he u hut
  have hmem (l : Fin (k+2)) : u l ∈ A := by
    by_cases hli : i = l
    · exact hli ▸ hui
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => coords b (u r) j)
      (Finset.subset_univ {i,l}) (fun q _ _ => (coords_mem b (hsub (hub q))).1 j)
    rw [Finset.sum_pair hli,heq] at hsum
    rcases hub l with h|h
    · have hlow : s ≤ coords b (u l) j := h.1 j
      linarith [ha j]
    · exact h
  have hchoice (z : V d) (hz : z ∈ A) :
      coords b z 0 = a 0 ∨ coords b z 0 = a 0 + (1-∑ t, a t) := by
    obtain ⟨j,hj⟩ := hm z hz
    rw [hj]
    split <;> simp
  let r := 1 - ∑ t, a t
  have hr : 0 < r := sub_pos.mpr hs
  have htot := heq 0
  have hbase : ((k+2:ℕ):ℝ) * a 0 < 1 := by
    rw [he]
    have h := hu 0
    have hh : (0:ℝ) < (↑(d+1:ℕ):ℝ) := by positivity
    rw [← one_div,lt_div_iff₀ hh,mul_comm] at h
    exact h
  by_cases hall : ∀ l, coords b (u l) 0 = a 0
  · simp only [hall,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at htot
    exact hbase.ne htot
  push Not at hall
  obtain ⟨l,hl⟩ := hall
  have hle (q) : 0 ≤ coords b (u q) 0 - a 0 := by
    rcases hchoice _ (hmem q) with h|h <;> unfold r at hr <;> linarith
  have hh := Finset.single_le_sum (fun q _ => hle q) (Finset.mem_univ l)
  rw [(hchoice _ (hmem l)).resolve_left hl,Finset.sum_sub_distrib,htot,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,he] at hh
  linarith

theorem sparse_pair_free {K B : Set (V d)} {A : Finset (V d)} (hk : 0 < k)
    (ha : (A : Set (V d)) ⊆ B) (hb : B ⊆ K)
    (h : ∀ u : Fin (k+2) → V d, (∀ i, u i ∈ B) → (∑ i, u i) = (k+2) • center K →
      ∀ i, u i ∉ A) : PairFree k K A B := by
  intro p hp x hx hy
  let u := Fin.append p ![x,remainder K p - x]
  have hut : (∑ i, u i) = (k+2) • center K :=
    (pair_completion (K := K) (p := p) (fun i => hb (ha (hp i)))
      (x := x) ⟨hb hx,hb hy⟩).2
  have hub (i) : u i ∈ B := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · unfold u
      rw [Fin.append_left]; exact ha (hp j)
    · unfold u
      rw [Fin.append_right]
      refine Fin.cases hx (fun j => ?_) j
      rw [Subsingleton.elim j 0]
      exact hy
  let j : Fin k := ⟨0,hk⟩
  apply h u hub hut (Fin.castAdd 2 j)
  rw [show u (Fin.castAdd 2 j) = p j from Fin.append_left _ _ j]
  exact hp _

end Wang
