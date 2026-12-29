import ChromaticJoin
import GeneralStructure

/-! Bipartite parity dichotomy, unconditional average-degree order bounds,
power-of-two joins with arbitrary connected bipartite graphs, and the universal
apex mod-4 formula resolving all complete tripartite graphs `K_{1,b,c}`.

Main results:
* `bipartite_connCount_odd`: every connected bipartite graph on `n ≥ 1` vertices
  has an odd number of connected spanning subgraphs.
* `bipartite_not_half`: no bipartite graph on `n ≥ 3` vertices is half-connected.
* `half_connected_bipartite_order_eq_two`: a bipartite graph on `Fin n` is
  half-connected only when `n = 2` and `G = ⊤` (`K_2`).
* `pow2_sub_two_join_bipartite_not_half` and `k2_join_bipartite_not_half`:
  `K_{2^s - 2} ∨ B` is not half-connected for all `s ≥ 2` and every connected
  bipartite graph `B` on `m ≥ 2` vertices.
* `avg_degree_order_bound` and `edge_density_order_bound`: unconditionally
  (without any degeneracy or colorability hypothesis), if `2 * |E(G)| ≤ d * n`
  and `IsHalfConnected G`, then `n < (d + 1) ^ 2 * 2 ^ d`; sharp corollaries
  give `n ≤ 3` for `2 * |E| ≤ 2 * n`, `n ≤ 80` for `2 * |E| ≤ 3 * n`, and
  `n ≤ 250` for `2 * |E| ≤ 4 * n`.
* `apex_connCount_eq` and `apex_connCount_mod_four`: for every graph `H` on
  `Fin m`, `C(K_1 ∨ H) = ∑_{F ≤ H} ∏_{C ∈ comp(F)} (2 ^ |C| - 1)` and
  `C(K_1 ∨ H) ≡ 2 ^ |E(H)| - 2 * ∑_{|S| ≥ 2} connCount(H[S]) * 2 ^ |E(H[Sᶜ])| [ZMOD 4]`.
* `apex_bipartite_v2_one_not_half`: whenever `H` is bipartite with `|E(H)| ≥ 2`
  and an odd number of independent sets `I` leave `H - I` connected of size `≥ 2`,
  `v_2(C(K_1 ∨ H)) = 1` and `¬ IsHalfConnected (K_1 ∨ H)`.
* `complete_tripartite_one_v2` and `complete_tripartite_one_not_half`: for all
  `b ≥ 1` and `c ≥ 2`, `v_2(C(K_{1,b,c})) = 1` and `¬ IsHalfConnected K_{1,b,c}`. -/
namespace OMA.S_half_connected_spanning_subgraphs.BipartiteApex
open SimpleGraph Finset Colors Stars Joins ChromaticJoin Degenerate Structure
open scoped Classical

/-! ### Part 1: Bipartite parity dichotomy & uniqueness of `K_2` -/

/-- A finite simple graph is bipartite if it admits a proper 2-coloring into `Bool`. -/
def IsBipartite {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ col : Fin n → Bool, ∀ u v, G.Adj u v → col u ≠ col v

private lemma exists_adj_of_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 ≤ n) (hconn : G.Connected) : ∃ u v : Fin n, G.Adj u v := by
  have hreach : G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ := hconn _ _
  obtain ⟨w⟩ := hreach
  cases w with
  | cons hadj _ => exact ⟨_, _, hadj⟩

lemma bipartite_atLeast_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 ≤ n) (hconn : G.Connected) : AtLeast G 2 := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_connected hn hconn
  intro V _ c hc
  have hne : c u ≠ c v := hc u v huv
  have hle : ({c u, c v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_pair hne] at hle
  exact hle

private lemma walk_col_parity {n : ℕ} {G : SimpleGraph (Fin n)}
    (p : Partition n) (hp2 : blocks p = 2) (hpi : ∀ x y, G.Adj x y → ¬ p.r x y)
    (col : Fin n → Bool) (hcol : ∀ x y, G.Adj x y → col x ≠ col y) :
    ∀ {a c : Fin n}, G.Walk a c → (p.r a c ↔ col a = col c) := by
  have hnot_trans : ∀ a b c : Fin n, ¬ p.r a b → ¬ p.r b c → p.r a c := by
    intro a b c hab hbc
    by_contra hac
    let : Fintype (Quotient p) := Fintype.ofFinite _
    have hcard : Fintype.card (Quotient p) = 2 := by
      unfold blocks at hp2
      rwa [Nat.card_eq_fintype_card] at hp2
    let qa : Quotient p := Quotient.mk p a
    let qb : Quotient p := Quotient.mk p b
    let qc : Quotient p := Quotient.mk p c
    have hab' : qa ≠ qb := fun h => hab (Quotient.exact h)
    have hbc' : qb ≠ qc := fun h => hbc (Quotient.exact h)
    have hac' : qa ≠ qc := fun h => hac (Quotient.exact h)
    have h3 : ({qa, qb, qc} : Finset (Quotient p)).card ≤ Fintype.card (Quotient p) :=
      Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc'] at h3
    · omega
    · simp [hab', hac']
  intro a c w
  induction w with
  | nil => simp
  | @cons a b c hab w' ih =>
    have hpab : ¬ p.r a b := hpi a b hab
    have hcab : col a ≠ col b := hcol a b hab
    constructor
    · intro hpac
      have hnpbc : ¬ p.r b c := fun h => hpab (p.trans hpac (p.symm h))
      have hcbc : col b ≠ col c := fun h => hnpbc (ih.mpr h)
      cases ha : col a <;> cases hb : col b <;> cases hc : col c <;> simp_all
    · intro hcac
      have hcbc : col b ≠ col c := fun h => hcab (hcac.trans h.symm)
      have hnpbc : ¬ p.r b c := fun h => hcbc (ih.mp h)
      exact hnot_trans a b c hpab hnpbc

lemma bipartite_properCount_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 2 ≤ n) (hconn : G.Connected) (hbip : IsBipartite G) :
    properCount G 2 = 1 := by
  obtain ⟨col, hcol⟩ := hbip
  obtain ⟨u0, v0, huv0⟩ := exists_adj_of_connected hn hconn
  let cfin : Fin n → Fin 2 := fun x => if col x then 1 else 0
  have hker_eq : Setoid.ker cfin = Setoid.ker col := by
    apply Setoid.ext; intro x y
    change (if col x then (1 : Fin 2) else 0) = (if col y then 1 else 0) ↔ col x = col y
    cases col x <;> cases col y <;> decide
  have hsurj : Function.Surjective cfin := by
    intro y
    have hne : col u0 ≠ col v0 := hcol u0 v0 huv0
    fin_cases y
    · cases hu : col u0
      · exact ⟨u0, by simp [cfin, hu]⟩
      · have hv : col v0 = false := by cases hv : col v0 <;> simp_all
        exact ⟨v0, by simp [cfin, hv]⟩
    · cases hu : col u0
      · have hv : col v0 = true := by cases hv : col v0 <;> simp_all
        exact ⟨v0, by simp [cfin, hv]⟩
      · exact ⟨u0, by simp [cfin, hu]⟩
  unfold properCount
  have hset : {p : Partition n | blocks p = 2 ∧ internal G p = 0} = {Setoid.ker col} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hpb, hpi⟩
      have hpi' := (internal_eq_zero_iff G p).mp hpi
      apply Setoid.ext
      intro a c
      obtain ⟨w⟩ := hconn a c
      exact walk_col_parity p hpb hpi' col hcol w
    · rintro rfl
      refine ⟨blocks_of_surj (Setoid.ker col) cfin hker_eq hsurj, ?_⟩
      exact (internal_eq_zero_iff G _).mpr (fun x y hxy h => hcol x y hxy h)
  rw [hset, Set.ncard_singleton]

/-- Every connected bipartite graph on `n ≥ 1` vertices has an odd number of
connected spanning subgraphs. -/
theorem bipartite_connCount_odd {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 1 ≤ n) (hconn : G.Connected) (hbip : IsBipartite G) :
    Odd (connectingCount G) := by
  by_cases h1 : n = 1
  · subst h1
    have hcc : connectingCount G = 1 := by
      unfold connectingCount
      have he : {H : SimpleGraph (Fin 1) | H ≤ G ∧ H.Connected} = {G} := by
        ext H
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _⟩
          ext x y
          exact ⟨fun h => (h.ne (Subsingleton.elim x y)).elim,
                 fun h => (h.ne (Subsingleton.elim x y)).elim⟩
        · rintro rfl
          exact ⟨le_rfl, hconn⟩
      rw [he, Set.ncard_singleton]
    rw [hcc]
    exact ⟨0, rfl⟩
  · have h2 : 2 ≤ n := by omega
    have hat : AtLeast G 2 := bipartite_atLeast_two h2 hconn
    have hpc : properCount G 2 = 1 := bipartite_properCount_two h2 hconn hbip
    have hmb := more_bit (r := (⟨0, by omega⟩ : Fin n)) (s := 1) (k := 1)
      (by decide : 0 < 1) (by decide : 1 + 1 = 2 ^ 1) hat
    have hcost1 : cost 1 = 0 := by simp [cost]
    rw [hcost1, hpc] at hmb
    have hndvd : ¬ 2 ∣ connectingCount G := by
      intro hd
      have h1dvd : 2 ∣ 1 := hmb.mp (by simpa using hd)
      omega
    exact Nat.odd_iff.mpr (by omega)

/-- No bipartite graph on `n ≥ 3` vertices is half-connected. -/
theorem bipartite_not_half {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hbip : IsBipartite G) : ¬ IsHalfConnected G := by
  intro hhalf
  have hconn : G.Connected := by
    by_contra hdisc
    have h0 : connectingCount G = 0 := by
      unfold connectingCount
      have he : {H : SimpleGraph (Fin n) | H ≤ G ∧ H.Connected} = ∅ := by
        ext H
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hHG hHc
        exact hdisc (hHc.mono hHG)
      rw [he, Set.ncard_empty]
    unfold IsHalfConnected at hhalf
    rw [h0, mul_zero] at hhalf
    exact absurd hhalf.symm (Nat.two_pow_pos _).ne'
  have hodd : Odd (connectingCount G) := bipartite_connCount_odd (by omega) hconn hbip
  have hmindeg : ∀ v : Fin n, 2 ≤ G.degree v := half_min_deg_ge_two hn hhalf
  have hsum_deg : ∑ v : Fin n, G.degree v = 2 * G.edgeSet.ncard := by
    have h := G.sum_degrees_eq_twice_card_edges
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    exact h
  have hge6 : 2 * n ≤ 2 * G.edgeSet.ncard := by
    rw [← hsum_deg]
    calc
      2 * n = ∑ _v : Fin n, 2 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum (fun v _ => hmindeg v)
  have hedge2 : 2 ≤ G.edgeSet.ncard := by omega
  have hdvd : 2 ∣ connectingCount G := by
    have heq : 2 * connectingCount G = 2 * (2 * 2 ^ (G.edgeSet.ncard - 2)) := by
      rw [hhalf, ← pow_succ', ← pow_succ']
      congr 1; omega
    have hcc : connectingCount G = 2 * 2 ^ (G.edgeSet.ncard - 2) := by omega
    exact ⟨2 ^ (G.edgeSet.ncard - 2), hcc⟩
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨j, hj⟩ := hdvd
  omega

/-- The only half-connected bipartite graph is `K_2` (order `2`, complete). -/
theorem half_connected_bipartite_order_eq_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hbip : IsBipartite G) (hhalf : IsHalfConnected G) :
    n = 2 ∧ G = ⊤ := by
  have h2 : 2 ≤ n := half_connected_two_le_order hhalf
  have hle2 : n ≤ 2 := by
    by_contra hgt
    exact bipartite_not_half (by omega) hbip hhalf
  have hn : n = 2 := by omega
  subst hn
  refine ⟨rfl, ?_⟩
  have hconn : G.Connected := by
    by_contra hdisc
    have h0 : connectingCount G = 0 := by
      unfold connectingCount
      have he : {H : SimpleGraph (Fin 2) | H ≤ G ∧ H.Connected} = ∅ := by
        ext H
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hHG hHc
        exact hdisc (hHc.mono hHG)
      rw [he, Set.ncard_empty]
    unfold IsHalfConnected at hhalf
    rw [h0, mul_zero] at hhalf
    exact absurd hhalf.symm (Nat.two_pow_pos _).ne'
  obtain ⟨u, v, huv⟩ := exists_adj_of_connected (le_refl 2) hconn
  ext x y
  simp only [top_adj]
  constructor
  · exact fun h => h.ne
  · intro hne
    fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> first
      | exact huv
      | exact huv.symm
      | exact (huv.ne rfl).elim
      | exact (hne rfl).elim

/-! ### Part 2: Power-of-two joins with arbitrary connected bipartite graphs -/

/-- `K_{2^s - 2} ∨ B` is not half-connected for any `s ≥ 2` and any connected
bipartite graph `B` on `m ≥ 2` vertices. -/
theorem pow2_sub_two_join_bipartite_not_half {s m : ℕ} {B : SimpleGraph (Fin m)}
    (hs : 2 ≤ s) (hm : 2 ≤ m) (hconn : B.Connected) (hbip : IsBipartite B) :
    ¬ IsHalfConnected (graphJoin (⊤ : SimpleGraph (Fin (2 ^ s - 2))) B) := by
  have hpow : 4 ≤ 2 ^ s :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
  refine odd_join_pair_not_half (⊤ : SimpleGraph (Fin (2 ^ s - 2))) B
    hs (by omega)
    (clique_atLeast id (fun _ _ h => h))
    (bipartite_atLeast_two hm hconn) ?_ ?_
  · rw [top_properCount]; exact ⟨0, rfl⟩
  · rw [bipartite_properCount_two hm hconn hbip]; exact ⟨0, rfl⟩

/-- `K_2 ∨ B` is not half-connected for any connected bipartite graph `B` on `m ≥ 2`
vertices (covering `K_{1,1,b,c}`, `K_2 ∨ C_{2t}`, `K_2 ∨ P_m`, `K_2 ∨ Q_d`, etc.). -/
theorem k2_join_bipartite_not_half {m : ℕ} {B : SimpleGraph (Fin m)}
    (hm : 2 ≤ m) (hconn : B.Connected) (hbip : IsBipartite B) :
    ¬ IsHalfConnected (graphJoin (⊤ : SimpleGraph (Fin 2)) B) :=
  pow2_sub_two_join_bipartite_not_half (s := 2) (le_refl 2) hm hconn hbip

/-! ### Part 3: Unconditional average-degree and edge-density order bounds -/

/-- Any vertex subset `S` whose vertices all have degree `≤ d` in `G` contains an
independent subset `I ⊆ S` with `S.card ≤ (d + 1) * I.card`. -/
lemma exists_maximal_indep_subset {n d : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ S : Finset (Fin n), (∀ v ∈ S, G.degree v ≤ d) →
      ∃ I : Finset (Fin n), I ⊆ S ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
        S.card ≤ (d + 1) * I.card := by
  intro S
  induction hk : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro hdeg
    by_cases hne : S.Nonempty
    · obtain ⟨v, hv⟩ := hne
      let closedNb : Finset (Fin n) := insert v (G.neighborFinset v)
      let S' : Finset (Fin n) := S \ closedNb
      have hsub : S' ⊆ S := sdiff_subset
      have hv_not : v ∉ S' := fun h => (mem_sdiff.mp h).2 (mem_insert_self v _)
      have hlt : S'.card < k := by
        rw [← hk]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hv_not (he.symm ▸ hv)⟩)
      have hdeg' : ∀ u ∈ S', G.degree u ≤ d := fun u hu => hdeg u (hsub hu)
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih S'.card hlt S' rfl hdeg'
      have hv_not_I' : v ∉ I' := fun h => hv_not (hI'sub h)
      refine ⟨insert v I', insert_subset hv (hI'sub.trans hsub), ?_, ?_⟩
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hx' <;>
        rcases mem_insert.mp hy with rfl | hy'
        · exact hxy.ne rfl
        · exact (mem_sdiff.mp (hI'sub hy')).2
            (mem_insert_of_mem ((mem_neighborFinset G _ y).mpr hxy))
        · exact (mem_sdiff.mp (hI'sub hx')).2
            (mem_insert_of_mem ((mem_neighborFinset G _ x).mpr hxy.symm))
        · exact hI'ind x hx' y hy' hxy
      · have hcov : S ⊆ S' ∪ closedNb := fun x hx => by
          by_cases hxc : x ∈ closedNb
          · exact mem_union_right _ hxc
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxc⟩)
        have hScard : S.card ≤ S'.card + closedNb.card :=
          (card_le_card hcov).trans (card_union_le S' closedNb)
        have hclosed : closedNb.card ≤ d + 1 := by
          calc
            closedNb.card ≤ (G.neighborFinset v).card + 1 := card_insert_le v _
            _ = G.degree v + 1 := by rw [card_neighborFinset_eq_degree]
            _ ≤ d + 1 := Nat.add_le_add_right (hdeg v hv) 1
        rw [card_insert_of_notMem hv_not_I', Nat.mul_add, Nat.mul_one]
        omega
    · rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Subset.refl _, fun _ h => (Finset.notMem_empty _ h).elim, by simp at hk; omega⟩

private lemma exists_low_deg_indep_of_avg {n d : ℕ} {G : SimpleGraph (Fin n)}
    (havg : 2 * G.edgeSet.ncard ≤ d * n) :
    ∃ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      (∀ v ∈ I, G.degree v ≤ d) ∧ n ≤ (d + 1) ^ 2 * I.card := by
  let S := univ.filter (fun v : Fin n => G.degree v ≤ d)
  let T := univ.filter (fun v : Fin n => ¬ G.degree v ≤ d)
  have hpart : S.card + T.card = n := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (p := fun v => G.degree v ≤ d)
    rwa [card_univ, Fintype.card_fin] at this
  have hsum_deg : ∑ v : Fin n, G.degree v = 2 * G.edgeSet.ncard := by
    have h := G.sum_degrees_eq_twice_card_edges
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    exact h
  have hT_bound : (d + 1) * T.card ≤ d * n := by
    calc
      (d + 1) * T.card = ∑ _v ∈ T, (d + 1) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ T, G.degree v :=
        Finset.sum_le_sum (fun v hv => by have := (mem_filter.mp hv).2; omega)
      _ ≤ ∑ v : Fin n, G.degree v :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = 2 * G.edgeSet.ncard := hsum_deg
      _ ≤ d * n := havg
  have hS_bound : n ≤ (d + 1) * S.card := by
    have hmul : (d + 1) * S.card + (d + 1) * T.card = (d + 1) * n := by
      rw [← Nat.mul_add, hpart]
    nlinarith
  obtain ⟨I, hIS, hIind, hIcard⟩ := exists_maximal_indep_subset G S
    (fun v hv => (mem_filter.mp hv).2)
  refine ⟨I, hIind, fun v hv => (mem_filter.mp (hIS hv)).2, ?_⟩
  calc
    n ≤ (d + 1) * S.card := hS_bound
    _ ≤ (d + 1) * ((d + 1) * I.card) := Nat.mul_le_mul_left (d + 1) hIcard
    _ = (d + 1) ^ 2 * I.card := by ring

/-- Unconditional global order upper bound from average degree alone (no
degeneracy or colorability assumption): if `2 * |E(G)| ≤ d * n` and
`IsHalfConnected G`, then `n < (d + 1) ^ 2 * 2 ^ d`. -/
theorem avg_degree_order_bound {n d : ℕ} {G : SimpleGraph (Fin n)}
    (havg : 2 * G.edgeSet.ncard ≤ d * n) (hhalf : IsHalfConnected G) :
    n < (d + 1) ^ 2 * 2 ^ d := by
  obtain ⟨I, hIind, hIdeg, hn_le⟩ := exists_low_deg_indep_of_avg havg
  have hI_lt : I.card < 2 ^ d := indep_card_lt_pow2 hhalf I hIind hIdeg
  have hpos : 0 < (d + 1) ^ 2 := by positivity
  exact lt_of_le_of_lt hn_le (Nat.mul_lt_mul_of_pos_left hI_lt hpos)

/-- Unconditional global order upper bound from edge density `|E(G)| ≤ c * n`:
`n < (2 * c + 1) ^ 2 * 2 ^ (2 * c)`. -/
theorem edge_density_order_bound {n c : ℕ} {G : SimpleGraph (Fin n)}
    (hedge : G.edgeSet.ncard ≤ c * n) (hhalf : IsHalfConnected G) :
    n < (2 * c + 1) ^ 2 * 2 ^ (2 * c) :=
  avg_degree_order_bound (d := 2 * c) (by nlinarith) hhalf

/-- Every half-connected graph with average degree `≤ 2` (`|E(G)| ≤ n`) has at
most `3` vertices (so only `K_2` and `K_3`). -/
theorem avg_deg_le_two_order_le_three {n : ℕ} {G : SimpleGraph (Fin n)}
    (havg : 2 * G.edgeSet.ncard ≤ 2 * n) (hhalf : IsHalfConnected G) : n ≤ 3 := by
  by_contra hgt
  have hn4 : 4 ≤ n := by omega
  have hmindeg : ∀ v : Fin n, 2 ≤ G.degree v := half_min_deg_ge_two (by omega) hhalf
  have hsum_deg : ∑ v : Fin n, G.degree v = 2 * G.edgeSet.ncard := by
    have h := G.sum_degrees_eq_twice_card_edges
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    exact h
  have hsum_le : ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, 2 := by
    rw [hsum_deg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    omega
  have hall2 : ∀ v : Fin n, G.degree v = 2 := by
    intro v
    by_contra hne
    have hge3 : 3 ≤ G.degree v := by have := hmindeg v; omega
    have hsplit := Finset.add_sum_erase (univ : Finset (Fin n)) (fun w => G.degree w) (mem_univ v)
    have hsplit2 := Finset.add_sum_erase (univ : Finset (Fin n)) (fun _ : Fin n => 2) (mem_univ v)
    have hrest : ∑ w ∈ univ.erase v, 2 ≤ ∑ w ∈ univ.erase v, G.degree w :=
      Finset.sum_le_sum (fun w _ => hmindeg w)
    omega
  have hcard2 : (univ.filter (fun v : Fin n => G.degree v = 2)).card = n := by
    rw [Finset.filter_true_of_mem (fun v _ => hall2 v), card_univ, Fintype.card_fin]
  have hle2 := half_at_most_two_deg2 hn4 hhalf
  omega

/-- Every half-connected graph with average degree `≤ 3` has at most `80` vertices. -/
theorem avg_deg_le_three_order_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (havg : 2 * G.edgeSet.ncard ≤ 3 * n) (hhalf : IsHalfConnected G) : n ≤ 80 := by
  obtain ⟨I, hIind, hIdeg, hn_le⟩ := exists_low_deg_indep_of_avg havg
  have hI5 : I.card ≤ 5 := half_indep_deg3_card_le hhalf I hIind hIdeg
  calc
    n ≤ (3 + 1) ^ 2 * I.card := hn_le
    _ ≤ (3 + 1) ^ 2 * 5 := Nat.mul_le_mul_left _ hI5
    _ = 80 := by decide

/-- Every half-connected graph with average degree `≤ 4` has at most `250` vertices. -/
theorem avg_deg_le_four_order_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (havg : 2 * G.edgeSet.ncard ≤ 4 * n) (hhalf : IsHalfConnected G) : n ≤ 250 := by
  obtain ⟨I, hIind, hIdeg, hn_le⟩ := exists_low_deg_indep_of_avg havg
  have hI10 : I.card ≤ 10 := half_indep_deg4_card_le hhalf I hIind hIdeg
  calc
    n ≤ (4 + 1) ^ 2 * I.card := hn_le
    _ ≤ (4 + 1) ^ 2 * 10 := Nat.mul_le_mul_left _ hI10
    _ = 250 := by decide

/-! ### Part 4: Universal apex mod-4 formula & complete tripartite `K_{1,b,c}` -/

private noncomputable instance instFintypeCC {m : ℕ} (F : SimpleGraph (Fin m)) :
    Fintype F.ConnectedComponent :=
  Fintype.ofFinite _

/-- Vertex finset of a connected component of `F : SimpleGraph (Fin m)`. -/
noncomputable def compFinset {m : ℕ} (F : SimpleGraph (Fin m))
    (C : F.ConnectedComponent) : Finset (Fin m) :=
  univ.filter (fun x : Fin m => F.connectedComponentMk x = C)

private lemma compFinset_nonempty {m : ℕ} (F : SimpleGraph (Fin m))
    (C : F.ConnectedComponent) : (compFinset F C).Nonempty := by
  obtain ⟨x, rfl⟩ := C.exists_rep
  exact ⟨x, mem_filter.mpr ⟨mem_univ x, rfl⟩⟩

private lemma mem_compFinset_iff {m : ℕ} (F : SimpleGraph (Fin m))
    (C : F.ConnectedComponent) (x : Fin m) :
    x ∈ compFinset F C ↔ F.connectedComponentMk x = C := by
  simp [compFinset]

private lemma compFinset_disjoint {m : ℕ} (F : SimpleGraph (Fin m))
    {C₁ C₂ : F.ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (compFinset F C₁) (compFinset F C₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  exact hne (((mem_compFinset_iff F C₁ x).mp hx1).symm.trans ((mem_compFinset_iff F C₂ x).mp hx2))

private lemma attach_one_adj_old_old {m : ℕ} (F : SimpleGraph (Fin m)) (A : Finset (Fin m))
    (x y : Fin m) :
    (Stars.attach F (fun _ : Fin 1 => A)).Adj (old m 1 x) (old m 1 y) ↔ F.Adj x y := by
  constructor
  · rintro (he | he)
    · exact SimpleGraph.map_adj_apply.mp he
    · obtain ⟨z, _, h | h⟩ := Bundle.at_link he
      · exact (apart _ _ h.2).elim
      · exact (apart _ _ h.2).elim
  · exact fun he => Or.inl (SimpleGraph.map_adj_apply.mpr he)

private lemma attach_one_adj_tip_old {m : ℕ} (F : SimpleGraph (Fin m)) (A : Finset (Fin m))
    (x : Fin m) :
    (Stars.attach F (fun _ : Fin 1 => A)).Adj (tip m 1 ⟨0, by decide⟩) (old m 1 x) ↔ x ∈ A := by
  rw [attach_adj_tip]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (old m 1).injective hxy ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private lemma fin_succ_cases {m : ℕ} (v : Fin (m + 1)) :
    (∃ x : Fin m, old m 1 x = v) ∨ v = tip m 1 ⟨0, by decide⟩ := by
  rcases h : finSumFinEquiv.symm v with x | i
  · left
    exact ⟨x, by
      change finSumFinEquiv (Sum.inl x) = v
      rw [← h, Equiv.apply_symm_apply]⟩
  · right
    have hi : i = ⟨0, by decide⟩ := Subsingleton.elim i _
    subst hi
    change v = finSumFinEquiv (Sum.inr ⟨0, by decide⟩)
    rw [← h, Equiv.apply_symm_apply]

private lemma attach_one_le_joinInd_iff {m : ℕ} {H F : SimpleGraph (Fin m)}
    (A : Finset (Fin m)) :
    Stars.attach F (fun _ : Fin 1 => A) ≤ joinInd H 1 ↔ F ≤ H := by
  constructor
  · intro hle x y hxy
    exact (joinInd_adj_old_old H x y).mp (hle ((attach_one_adj_old_old F A x y).mpr hxy))
  · intro hFH u v huv
    rcases fin_succ_cases u with ⟨x, rfl⟩ | rfl <;>
    rcases fin_succ_cases v with ⟨y, rfl⟩ | rfl
    · exact (joinInd_adj_old_old H x y).mpr (hFH ((attach_one_adj_old_old F A x y).mp huv))
    · exact (joinInd_adj_tip_old H ⟨0, by decide⟩ x).symm
    · exact joinInd_adj_tip_old H ⟨0, by decide⟩ y
    · exact (huv.ne rfl).elim

private lemma attach_one_connected_iff {m : ℕ} (F : SimpleGraph (Fin m)) (A : Finset (Fin m)) :
    (Stars.attach F (fun _ : Fin 1 => A)).Connected ↔
      ∀ x : Fin m, ∃ a ∈ A, F.Reachable x a := by
  let K := Stars.attach F (fun _ : Fin 1 => A)
  let apexV : Fin (m + 1) := tip m 1 ⟨0, by decide⟩
  constructor
  · intro hconn x
    have hwalk : ∀ {u w0 : Fin (m + 1)}, K.Walk u w0 → w0 = apexV →
        ∀ x : Fin m, u = old m 1 x → ∃ a ∈ A, F.Reachable x a := by
      intro u w0 w
      induction w with
      | nil =>
        intro hw0 x hx
        exact (apart x ⟨0, by decide⟩ (hx.symm.trans hw0)).elim
      | @cons u v _ huv w' ih =>
        intro hw0 x hx
        subst hx
        rcases fin_succ_cases v with ⟨y, rfl⟩ | rfl
        · have hFxy : F.Adj x y := (attach_one_adj_old_old F A x y).mp huv
          obtain ⟨a, ha, hya⟩ := ih hw0 y rfl
          exact ⟨a, ha, hFxy.reachable.trans hya⟩
        · have hxA : x ∈ A := (attach_one_adj_tip_old F A x).mp huv.symm
          exact ⟨x, hxA, Reachable.refl x⟩
    obtain ⟨w⟩ := hconn (old m 1 x) apexV
    exact hwalk w rfl x rfl
  · intro hall
    refine (connected_iff_exists_forall_reachable K).mpr ⟨apexV, fun v => ?_⟩
    rcases fin_succ_cases v with ⟨x, rfl⟩ | rfl
    · obtain ⟨a, ha, hxa⟩ := hall x
      have h1 : K.Reachable apexV (old m 1 a) :=
        ((attach_one_adj_tip_old F A a).mpr ha).reachable
      have h2 : K.Reachable (old m 1 a) (old m 1 x) := by
        obtain ⟨w⟩ := hxa.symm
        exact ⟨w.map (Hom.ofLE (le_refl K) |>.comp ⟨old m 1, fun h => (attach_one_adj_old_old F A _ _).mpr h⟩)⟩
      exact h1.trans h2
    · exact Reachable.refl apexV

private lemma hit_all_comps_card {m : ℕ} (F : SimpleGraph (Fin m)) :
    (univ.filter (fun A : Finset (Fin m) => ∀ x : Fin m, ∃ a ∈ A, F.Reachable x a)).card =
      ∏ C : F.ConnectedComponent, (2 ^ (compFinset F C).card - 1) := by
  let S := univ.filter (fun A : Finset (Fin m) => ∀ x : Fin m, ∃ a ∈ A, F.Reachable x a)
  let T : Finset (∀ C : F.ConnectedComponent, Finset (Fin m)) :=
    Fintype.piFinset (fun C : F.ConnectedComponent => (compFinset F C).powerset.erase ∅)
  have hcardT : T.card = ∏ C : F.ConnectedComponent, (2 ^ (compFinset F C).card - 1) := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl (fun C _ => ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (empty_subset _)), Finset.card_powerset]
  rw [← hcardT]
  refine Finset.card_bij (fun A _ C => A ∩ compFinset F C) ?_ ?_ ?_
  · intro A hA
    have hall := (mem_filter.mp hA).2
    rw [Fintype.mem_piFinset]
    intro C
    rw [mem_erase, mem_powerset]
    refine ⟨?_, inter_subset_right⟩
    obtain ⟨x, hx⟩ := compFinset_nonempty F C
    obtain ⟨a, haA, hxa⟩ := hall x
    have haC : a ∈ compFinset F C := by
      rw [mem_compFinset_iff] at hx ⊢
      exact (ConnectedComponent.eq.mpr hxa.symm).trans hx
    exact Finset.Nonempty.ne_empty ⟨a, mem_inter.mpr ⟨haA, haC⟩⟩
  · intro A₁ _ A₂ _ heq
    ext x
    have hxC : x ∈ compFinset F (F.connectedComponentMk x) :=
      (mem_compFinset_iff F _ x).mpr rfl
    have h := congrFun heq (F.connectedComponentMk x)
    have hmem := Finset.ext_iff.mp h x
    simpa [mem_inter, hxC] using hmem
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    let A : Finset (Fin m) := univ.biUnion f
    refine ⟨A, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ A, fun x => ?_⟩
      let C := F.connectedComponentMk x
      have hne : (f C).Nonempty := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp (hf C)).1
      have hsub : f C ⊆ compFinset F C := mem_powerset.mp (mem_erase.mp (hf C)).2
      obtain ⟨a, ha⟩ := hne
      have haA : a ∈ A := mem_biUnion.mpr ⟨C, mem_univ C, ha⟩
      have hxa : F.Reachable x a := by
        have hmk : F.connectedComponentMk a = F.connectedComponentMk x :=
          (mem_compFinset_iff F C a).mp (hsub ha)
        exact (ConnectedComponent.eq.mp hmk).symm
      exact ⟨a, haA, hxa⟩
    · funext C
      ext x
      simp only [A, mem_inter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨C', hxC'⟩, hxC⟩
        have hsub' : f C' ⊆ compFinset F C' := mem_powerset.mp (mem_erase.mp (hf C')).2
        have hCC' : C' = C :=
          ((mem_compFinset_iff F C' x).mp (hsub' hxC')).symm.trans
            ((mem_compFinset_iff F C x).mp hxC)
        exact hCC' ▸ hxC'
      · intro hx
        have hsub : f C ⊆ compFinset F C := mem_powerset.mp (mem_erase.mp (hf C)).2
        exact ⟨⟨C, hx⟩, hsub hx⟩

/-- Exact component-product formula for the apex graph `K_1 ∨ H = joinInd H 1`. -/
theorem apex_connCount_eq {m : ℕ} (H : SimpleGraph (Fin m)) :
    connectingCount (joinInd H 1) =
      ∑ F ∈ univ.filter (fun F : SimpleGraph (Fin m) => F ≤ H),
        ∏ C : F.ConnectedComponent, (2 ^ (compFinset F C).card - 1) := by
  let subH := univ.filter (fun F : SimpleGraph (Fin m) => F ≤ H)
  let pairs := subH.sigma (fun F =>
    univ.filter (fun A : Finset (Fin m) => ∀ x : Fin m, ∃ a ∈ A, F.Reachable x a))
  have hpairs_card : pairs.card =
      ∑ F ∈ subH, ∏ C : F.ConnectedComponent, (2 ^ (compFinset F C).card - 1) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl (fun F _ => hit_all_comps_card F)
  rw [← hpairs_card]
  unfold connectingCount
  rw [Set.ncard_eq_toFinset_card']
  symm
  refine Finset.card_bij (fun p _ => Stars.attach p.1 (fun _ : Fin 1 => p.2)) ?_ ?_ ?_
  · rintro ⟨F, A⟩ hp
    rw [mem_sigma] at hp
    have hFH : F ≤ H := (mem_filter.mp hp.1).2
    have hall := (mem_filter.mp hp.2).2
    rw [Set.mem_toFinset]
    exact ⟨(attach_one_le_joinInd_iff A).mpr hFH, (attach_one_connected_iff F A).mpr hall⟩
  · rintro ⟨F₁, A₁⟩ _ ⟨F₂, A₂⟩ _ heq
    have hF : F₁ = F₂ := by
      ext x y
      rw [← attach_one_adj_old_old F₁ A₁ x y, ← attach_one_adj_old_old F₂ A₂ x y, heq]
    have hA : A₁ = A₂ := by
      ext x
      rw [← attach_one_adj_tip_old F₁ A₁ x, ← attach_one_adj_tip_old F₂ A₂ x, heq]
    exact Sigma.ext hF (heq_of_eq hA)
  · intro K hK
    rw [Set.mem_toFinset] at hK
    obtain ⟨hKG, hKc⟩ := hK
    let F : SimpleGraph (Fin m) := K.comap (old m 1)
    let A : Finset (Fin m) := univ.filter (fun x : Fin m => K.Adj (tip m 1 ⟨0, by decide⟩) (old m 1 x))
    have hKeq : Stars.attach F (fun _ : Fin 1 => A) = K := by
      ext u v
      rcases fin_succ_cases u with ⟨x, rfl⟩ | rfl <;>
      rcases fin_succ_cases v with ⟨y, rfl⟩ | rfl
      · rw [attach_one_adj_old_old]; rfl
      · rw [SimpleGraph.adj_comm, attach_one_adj_tip_old, SimpleGraph.adj_comm]
        simp [A]
      · rw [attach_one_adj_tip_old]
        simp [A]
      · simp [SimpleGraph.irrefl]
    refine ⟨⟨F, A⟩, ?_, hKeq⟩
    rw [mem_sigma]
    refine ⟨mem_filter.mpr ⟨mem_univ F, (attach_one_le_joinInd_iff A).mp (hKeq ▸ hKG)⟩,
      mem_filter.mpr ⟨mem_univ A, (attach_one_connected_iff F A).mp (hKeq ▸ hKc)⟩⟩

/-- Non-singleton connected components of `F`, represented by their vertex finsets. -/
noncomputable def nonSingComps {m : ℕ} (F : SimpleGraph (Fin m)) : Finset (Finset (Fin m)) :=
  univ.filter (fun S : Finset (Fin m) =>
    2 ≤ S.card ∧ (F.induce (S : Set (Fin m))).Connected ∧ ∀ u ∈ S, ∀ v ∉ S, ¬ F.Adj u v)

private lemma comp_induce_connected {m : ℕ} (F : SimpleGraph (Fin m))
    (C : F.ConnectedComponent) :
    (F.induce (compFinset F C : Set (Fin m))).Connected := by
  obtain ⟨x0, hx0⟩ := compFinset_nonempty F C
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x0, hx0⟩, ?_⟩
  rintro ⟨x, hx⟩
  have hreach : F.Reachable x0 x :=
    ConnectedComponent.eq.mp (((mem_compFinset_iff F C x0).mp hx0).trans
      ((mem_compFinset_iff F C x).mp hx).symm)
  obtain ⟨w⟩ := hreach
  have hsub : ∀ v ∈ w.support, v ∈ (compFinset F C : Set (Fin m)) := by
    intro v hv
    have hxv : F.Reachable x0 v := w.takeUntil v hv |>.reachable
    rw [Finset.mem_coe, mem_compFinset_iff]
    exact (ConnectedComponent.eq.mpr hxv.symm).trans ((mem_compFinset_iff F C x0).mp hx0)
  exact ⟨w.induce (compFinset F C : Set (Fin m)) hsub⟩

private lemma nonSingComps_card_eq {m : ℕ} (F : SimpleGraph (Fin m)) :
    (nonSingComps F).card =
      (univ.filter (fun C : F.ConnectedComponent => 2 ≤ (compFinset F C).card)).card := by
  symm
  refine Finset.card_bij (fun C _ => compFinset F C) ?_ ?_ ?_
  · intro C hC
    rw [nonSingComps, mem_filter]
    refine ⟨mem_univ _, (mem_filter.mp hC).2, comp_induce_connected F C, ?_⟩
    intro u hu v hv huv
    apply hv
    rw [mem_compFinset_iff] at hu ⊢
    exact (ConnectedComponent.eq.mpr huv.reachable.symm).trans hu
  · intro C₁ _ C₂ _ heq
    obtain ⟨x, hx⟩ := compFinset_nonempty F C₁
    have hx2 : x ∈ compFinset F C₂ := heq ▸ hx
    exact ((mem_compFinset_iff F C₁ x).mp hx).symm.trans ((mem_compFinset_iff F C₂ x).mp hx2)
  · intro S hS
    obtain ⟨_, hS2, hSconn, hScut⟩ := mem_filter.mp hS
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let C := F.connectedComponentMk x0
    have hSC : compFinset F C = S := by
      ext y
      rw [mem_compFinset_iff]
      constructor
      · intro hy
        have hreach : F.Reachable x0 y := ConnectedComponent.eq.mp hy.symm
        obtain ⟨w⟩ := hreach
        have hstay : ∀ {a b : Fin m}, F.Walk a b → a ∈ S → b ∈ S := by
          intro a b w'
          induction w' with
          | nil => exact id
          | @cons u' v' _ hab _ ih =>
            intro ha
            have hb : v' ∈ S := by
              by_contra hnb
              exact hScut u' ha v' hnb hab
            exact ih hb
        exact hstay w hx0
      · intro hy
        obtain ⟨w⟩ := hSconn ⟨y, hy⟩ ⟨x0, hx0⟩
        exact ConnectedComponent.eq.mpr ⟨w.map (Embedding.induce (S : Set (Fin m))).toHom⟩
    refine ⟨C, mem_filter.mpr ⟨mem_univ C, hSC ▸ hS2⟩, hSC⟩

private lemma neg_one_pow_mod_four (k : ℕ) :
    ((-1 : ℤ) ^ k) ≡ 1 - 2 * (k : ℤ) [ZMOD 4] := by
  induction k with
  | zero => simp [Int.ModEq]
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (-1 : ℤ) ^ k * (-1) ≡ (1 - 2 * (k : ℤ)) * (-1) [ZMOD 4] := ih.mul_right (-1)
    refine h1.trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨-(k : ℤ), ?_⟩
    ring

private lemma comp_prod_mod_four {m : ℕ} (F : SimpleGraph (Fin m)) :
    ((∏ C : F.ConnectedComponent, (2 ^ (compFinset F C).card - 1) : ℕ) : ℤ) ≡
      1 - 2 * ((nonSingComps F).card : ℤ) [ZMOD 4] := by
  rw [Nat.cast_prod]
  let big := univ.filter (fun C : F.ConnectedComponent => 2 ≤ (compFinset F C).card)
  have hterm : ∀ C : F.ConnectedComponent,
      ((2 ^ (compFinset F C).card - 1 : ℕ) : ℤ) ≡ (if C ∈ big then (-1 : ℤ) else 1) [ZMOD 4] := by
    intro C
    have hpos : 1 ≤ (compFinset F C).card := Finset.card_pos.mpr (compFinset_nonempty F C)
    have hpow : 1 ≤ 2 ^ (compFinset F C).card := Nat.one_le_two_pow
    rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    by_cases h2 : 2 ≤ (compFinset F C).card
    · simp only [big, mem_filter, mem_univ, true_and, h2, ↓reduceIte]
      rw [Int.modEq_iff_dvd]
      have hdvd : (4 : ℤ) ∣ (2 : ℤ) ^ (compFinset F C).card := by
        have hsplit : (compFinset F C).card = 2 + ((compFinset F C).card - 2) := by omega
        rw [hsplit, pow_add]
        exact ⟨(2 : ℤ) ^ ((compFinset F C).card - 2), by ring⟩
      rw [show (-1 : ℤ) - ((2 : ℤ) ^ (compFinset F C).card - 1) =
          -((2 : ℤ) ^ (compFinset F C).card) by ring]
      exact hdvd.neg_right
    · have h1 : (compFinset F C).card = 1 := by omega
      simp only [big, mem_filter, mem_univ, true_and, h1]
      norm_num [Int.ModEq]
  have hprod : ∏ C : F.ConnectedComponent, ((2 ^ (compFinset F C).card - 1 : ℕ) : ℤ) ≡
      ∏ C : F.ConnectedComponent, (if C ∈ big then (-1 : ℤ) else 1) [ZMOD 4] := by
    exact Stars.int_prod univ hterm
  have heval : ∏ C : F.ConnectedComponent, (if C ∈ big then (-1 : ℤ) else 1) =
      (-1 : ℤ) ^ big.card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2
    ext C
    simp [big]
  rw [heval, ← nonSingComps_card_eq F] at hprod
  exact hprod.trans (neg_one_pow_mod_four (nonSingComps F).card)

private lemma nonSing_fiber_card {m : ℕ} (H : SimpleGraph (Fin m))
    (S : Finset (Fin m)) (hS2 : 2 ≤ S.card) :
    (univ.filter (fun F : SimpleGraph (Fin m) => F ≤ H ∧ S ∈ nonSingComps F)).card =
      connCount (H.induce (S : Set (Fin m))) *
        2 ^ (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))).edgeSet.ncard := by
  let L := ({F₁ : SimpleGraph (S : Set (Fin m)) |
    F₁ ≤ H.induce (S : Set (Fin m)) ∧ F₁.Connected}).toFinset
  let R := ({F₂ : SimpleGraph ((Sᶜ : Finset (Fin m)) : Set (Fin m)) |
    F₂ ≤ H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))}).toFinset
  have hL : L.card = connCount (H.induce (S : Set (Fin m))) := by
    unfold connCount L
    rw [Set.ncard_eq_toFinset_card']
  have hR : R.card = 2 ^ (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))).edgeSet.ncard := by
    rw [← all_subgraphs_card (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m)))]
    unfold R
    rw [Set.ncard_eq_toFinset_card']
  rw [← hL, ← hR, ← Finset.card_product]
  refine Finset.card_bij
    (fun F _ => (F.induce (S : Set (Fin m)), F.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))))
    ?_ ?_ ?_
  · intro F hF
    obtain ⟨_, hFH, hSn⟩ := mem_filter.mp hF
    obtain ⟨_, _, hSconn, _⟩ := mem_filter.mp hSn
    refine mem_product.mpr ⟨?_, ?_⟩
    · rw [Set.mem_toFinset]
      exact ⟨fun x y h => hFH h, hSconn⟩
    · rw [Set.mem_toFinset]
      exact fun x y h => hFH h
  · intro F₁ hF₁ F₂ hF₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have hcut₁ := (mem_filter.mp (mem_filter.mp hF₁).2.2).2.2.2
    have hcut₂ := (mem_filter.mp (mem_filter.mp hF₂).2.2).2.2.2
    ext u v
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · have := congrArg (fun G : SimpleGraph (S : Set (Fin m)) => G.Adj ⟨u, hu⟩ ⟨v, hv⟩) h1
      simpa using this
    · simp [hcut₁ u hu v hv, hcut₂ u hu v hv]
    · have h1' : ¬ F₁.Adj u v := fun h => hcut₁ v hv u hu h.symm
      have h2' : ¬ F₂.Adj u v := fun h => hcut₂ v hv u hu h.symm
      simp [h1', h2']
    · have hu' : u ∈ Sᶜ := mem_compl.mpr hu
      have hv' : v ∈ Sᶜ := mem_compl.mpr hv
      have := congrArg (fun G : SimpleGraph ((Sᶜ : Finset (Fin m)) : Set (Fin m)) =>
        G.Adj ⟨u, hu'⟩ ⟨v, hv'⟩) h2
      simpa using this
  · rintro ⟨F₁, F₂⟩ hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    rw [Set.mem_toFinset] at h1 h2
    let F : SimpleGraph (Fin m) :=
      { Adj := fun u v =>
          (∃ hu : u ∈ S, ∃ hv : v ∈ S, F₁.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
          (∃ hu : u ∈ Sᶜ, ∃ hv : v ∈ Sᶜ, F₂.Adj ⟨u, hu⟩ ⟨v, hv⟩)
        symm := ⟨by
          rintro u v (⟨hu, hv, h⟩ | ⟨hu, hv, h⟩)
          · exact Or.inl ⟨hv, hu, h.symm⟩
          · exact Or.inr ⟨hv, hu, h.symm⟩⟩
        loopless := ⟨by
          rintro u (⟨hu, _, h⟩ | ⟨hu, _, h⟩)
          · exact h.ne rfl
          · exact h.ne rfl⟩ }
    have hF1 : F.induce (S : Set (Fin m)) = F₁ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [comap_adj, Function.Embedding.coe_subtype, F]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨huc, _, _⟩)
        · exact h
        · exact (mem_compl.mp huc hu).elim
      · intro h; exact Or.inl ⟨hu, hv, h⟩
    have hF2 : F.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m)) = F₂ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [comap_adj, Function.Embedding.coe_subtype, F]
      constructor
      · rintro (⟨hus, _, _⟩ | ⟨_, _, h⟩)
        · exact (mem_compl.mp hu hus).elim
        · exact h
      · intro h; exact Or.inr ⟨hu, hv, h⟩
    refine ⟨F, ?_, Prod.ext hF1 hF2⟩
    rw [mem_filter]
    refine ⟨mem_univ F, ?_, ?_⟩
    · rintro u v (⟨hu, hv, h⟩ | ⟨hu, hv, h⟩)
      · exact h1.1 h
      · exact h2 h
    · simp only [nonSingComps, mem_filter, mem_univ, true_and]
      refine ⟨hS2, hF1 ▸ h1.2, ?_⟩
      rintro u hu v hv (⟨_, hv', _⟩ | ⟨hu', _, _⟩)
      · exact hv hv'
      · exact mem_compl.mp hu' hu

/-- Universal mod-4 congruence for the apex graph `K_1 ∨ H = joinInd H 1`. -/
theorem apex_connCount_mod_four {m : ℕ} (H : SimpleGraph (Fin m)) :
    (connectingCount (joinInd H 1) : ℤ) ≡
      (2 ^ H.edgeSet.ncard : ℤ) -
        2 * ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 ≤ S.card),
          (connCount (H.induce (S : Set (Fin m))) *
            2 ^ (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))).edgeSet.ncard : ℤ) [ZMOD 4] := by
  let subH := univ.filter (fun F : SimpleGraph (Fin m) => F ≤ H)
  have hsubH_card : subH.card = 2 ^ H.edgeSet.ncard := by
    rw [← all_subgraphs_card H, Set.ncard_eq_toFinset_card']
    congr 1; ext F; simp [subH]
  rw [apex_connCount_eq H, Nat.cast_sum]
  have hstep1 : ∑ F ∈ subH, ((∏ C : F.ConnectedComponent, (2 ^ (compFinset F C).card - 1) : ℕ) : ℤ) ≡
      ∑ F ∈ subH, (1 - 2 * ((nonSingComps F).card : ℤ)) [ZMOD 4] :=
    Stars.int_sum subH (fun F => comp_prod_mod_four F)
  have hsum_swap : ∑ F ∈ subH, (nonSingComps F).card =
      ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 ≤ S.card),
        connCount (H.induce (S : Set (Fin m))) *
          2 ^ (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))).edgeSet.ncard := by
    calc
      ∑ F ∈ subH, (nonSingComps F).card
          = ∑ F ∈ subH, ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 ≤ S.card),
              if S ∈ nonSingComps F then 1 else 0 := by
            refine Finset.sum_congr rfl (fun F _ => ?_)
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext S
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun hS => ⟨(mem_filter.mp hS).2.1, hS⟩, fun h => h.2⟩
      _ = ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 ≤ S.card),
            ∑ F ∈ subH, if S ∈ nonSingComps F then 1 else 0 := Finset.sum_comm
      _ = ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 ≤ S.card),
            (univ.filter (fun F : SimpleGraph (Fin m) => F ≤ H ∧ S ∈ nonSingComps F)).card := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext F
            simp [subH]
      _ = _ := by
            refine Finset.sum_congr rfl (fun S hS => ?_)
            exact nonSing_fiber_card H S (mem_filter.mp hS).2
  have hstep2 : ∑ F ∈ subH, (1 - 2 * ((nonSingComps F).card : ℤ)) =
      (2 ^ H.edgeSet.ncard : ℤ) -
        2 * ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 ≤ S.card),
          (connCount (H.induce (S : Set (Fin m))) *
            2 ^ (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))).edgeSet.ncard : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, hsubH_card]
    have hcast : (∑ x ∈ subH, ((nonSingComps x).card : ℤ)) =
        ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 ≤ S.card),
          (connCount (H.induce (S : Set (Fin m))) *
            2 ^ (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))).edgeSet.ncard : ℤ) := by
      exact_mod_cast hsum_swap
    rw [hcast]
    norm_cast
  rw [hstep2] at hstep1
  exact hstep1

private lemma connCount_congr {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) (G' : SimpleGraph W)
    (hadj : ∀ u v, G.Adj u v ↔ G'.Adj (e u) (e v)) :
    connCount G = connCount G' := by
  let iso : G ≃g G' := ⟨e, fun {u v} => (hadj u v).symm⟩
  unfold connCount
  refine Set.ncard_congr (fun H _ => H.map e.toEmbedding) ?_ ?_ ?_
  · rintro H ⟨hHG, hHc⟩
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hxy
      exact (hadj u v).mp (hHG huv)
    · have : H.map e.toEmbedding = H.comap e.symm := by
        ext x y
        simp only [map_adj, comap_adj, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨u, v, huv, rfl, rfl⟩; simpa using huv
        · intro h; exact ⟨e.symm x, e.symm y, h, e.apply_symm_apply x, e.apply_symm_apply y⟩
      refine (connected_iff_exists_forall_reachable _).mpr ?_
      obtain ⟨u0⟩ := hHc.nonempty
      refine ⟨e u0, fun w => ?_⟩
      obtain ⟨p⟩ := hHc u0 (e.symm w)
      have hp : (H.map e.toEmbedding).Reachable (e u0) (e (e.symm w)) :=
        ⟨p.map ⟨e, fun h => (SimpleGraph.map_adj _ _ _ _).mpr ⟨_, _, h, rfl, rfl⟩⟩⟩
      simpa using hp
  · intro H₁ _ H₂ _ heq
    ext u v
    have h := congrArg (fun K : SimpleGraph W => K.Adj (e.toEmbedding u) (e.toEmbedding v)) heq
    rw [SimpleGraph.map_adj_apply, SimpleGraph.map_adj_apply] at h
    exact h.to_iff
  · rintro H' ⟨hH'G, hH'c⟩
    let H : SimpleGraph V := H'.comap e
    refine ⟨H, ⟨fun u v h => (hadj u v).mpr (hH'G h), ?_⟩, ?_⟩
    · refine (connected_iff_exists_forall_reachable H).mpr ?_
      obtain ⟨w0⟩ := hH'c.nonempty
      refine ⟨e.symm w0, fun u => ?_⟩
      obtain ⟨p⟩ := hH'c w0 (e u)
      have hp : H.Reachable (e.symm w0) (e.symm (e u)) :=
        ⟨p.map ⟨e.symm, fun h => by show H'.Adj (e (e.symm _)) (e (e.symm _)); simpa using h⟩⟩
      simpa using hp
    · ext x y
      simp only [map_adj, comap_adj, Equiv.toEmbedding_apply, H]
      constructor
      · rintro ⟨u, v, huv, rfl, rfl⟩; exact huv
      · intro h; exact ⟨e.symm x, e.symm y, by simpa using h, e.apply_symm_apply x, e.apply_symm_apply y⟩

private lemma induce_bipartite_connCount_odd {m : ℕ} {H : SimpleGraph (Fin m)}
    (hbip : IsBipartite H) (S : Finset (Fin m)) (hS : 1 ≤ S.card)
    (hconn : (H.induce (S : Set (Fin m))).Connected) :
    Odd (connCount (H.induce (S : Set (Fin m)))) := by
  obtain ⟨col, hcol⟩ := hbip
  let e : (S : Set (Fin m)) ≃ Fin S.card :=
    Fintype.equivFinOfCardEq (by simp)
  let G' : SimpleGraph (Fin S.card) := (H.induce (S : Set (Fin m))).comap e.symm
  have hadj : ∀ u v : (S : Set (Fin m)),
      (H.induce (S : Set (Fin m))).Adj u v ↔ G'.Adj (e u) (e v) := by
    intro u v; simp [G']
  rw [connCount_congr e (H.induce (S : Set (Fin m))) G' hadj, connCount_eq_connectingCount]
  have hG'conn : G'.Connected := by
    refine (connected_iff_exists_forall_reachable G').mpr ?_
    obtain ⟨u0⟩ := hconn.nonempty
    refine ⟨e u0, fun w => ?_⟩
    obtain ⟨p⟩ := hconn u0 (e.symm w)
    have hp : G'.Reachable (e u0) (e (e.symm w)) :=
      ⟨p.map ⟨e, fun h => (hadj _ _).mp h⟩⟩
    simpa using hp
  have hG'bip : IsBipartite G' :=
    ⟨fun i => col (e.symm i).1, fun i j hij => hcol _ _ hij⟩
  exact bipartite_connCount_odd hS hG'conn hG'bip

/-- For any bipartite graph `H` with `|E(H)| ≥ 2`, if the number of subsets `S`
of size `≥ 2` such that `H[S]` is connected and `Sᶜ` is independent is odd, then
`v_2(C(K_1 ∨ H)) = 1` and `¬ IsHalfConnected (K_1 ∨ H)`. -/
theorem apex_bipartite_v2_one_not_half {m : ℕ} (H : SimpleGraph (Fin m))
    (hbip : IsBipartite H) (hE2 : 2 ≤ H.edgeSet.ncard)
    (hodd_cnt : Odd (univ.filter (fun S : Finset (Fin m) =>
      2 ≤ S.card ∧ (H.induce (S : Set (Fin m))).Connected ∧
        ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ¬ H.Adj u v)).card) :
    (2 ∣ connectingCount (joinInd H 1) ∧ ¬ 4 ∣ connectingCount (joinInd H 1)) ∧
      ¬ IsHalfConnected (joinInd H 1) := by
  have hmod4 := apex_connCount_mod_four H
  have h4E : (4 : ℤ) ∣ (2 ^ H.edgeSet.ncard : ℤ) := by
    have hsplit : H.edgeSet.ncard = 2 + (H.edgeSet.ncard - 2) := by omega
    rw [hsplit, pow_add]
    exact ⟨(2 : ℤ) ^ (H.edgeSet.ncard - 2), by ring⟩
  let good := univ.filter (fun S : Finset (Fin m) =>
    2 ≤ S.card ∧ (H.induce (S : Set (Fin m))).Connected ∧
      ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ¬ H.Adj u v)
  have hsum_parity :
      (∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 ≤ S.card),
        connCount (H.induce (S : Set (Fin m))) *
          2 ^ (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))).edgeSet.ncard) ≡
      good.card [MOD 2] := by
    have hgood_eq : good.card =
        ∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 ≤ S.card),
          if (H.induce (S : Set (Fin m))).Connected ∧ ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ¬ H.Adj u v then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext S; simp [good]
    rw [hgood_eq]
    have hcongr_sum : ∀ (t : Finset (Finset (Fin m))) (f g : Finset (Fin m) → ℕ),
        (∀ S ∈ t, f S ≡ g S [MOD 2]) → (∑ S ∈ t, f S) ≡ (∑ S ∈ t, g S) [MOD 2] := by
      intro t f g hfg
      induction t using Finset.induction_on with
      | empty => simp [Nat.ModEq]
      | @insert S t hSt ih =>
        rw [sum_insert hSt, sum_insert hSt]
        exact (hfg S (mem_insert_self S t)).add (ih (fun x hx => hfg x (mem_insert_of_mem hx)))
    refine hcongr_sum _ _ _ (fun S hS => ?_)
    have hS2 : 2 ≤ S.card := (mem_filter.mp hS).2
    by_cases hcond : (H.induce (S : Set (Fin m))).Connected ∧ ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ¬ H.Adj u v
    · rw [if_pos hcond]
      have hEdge0 : (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))).edgeSet.ncard = 0 := by
        rw [Set.ncard_eq_zero (hs := Set.toFinite _), Set.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.inductionOn with
        | _ x y => exact hcond.2 x.1 x.2 y.1 y.2 ((mem_edgeSet _).mp he)
      rw [hEdge0, pow_zero, mul_one]
      have hoddS := induce_bipartite_connCount_odd hbip S (by omega) hcond.1
      obtain ⟨k, hk⟩ := hoddS
      rw [Nat.ModEq, hk]; omega
    · rw [if_neg hcond]
      rw [Nat.modEq_zero_iff_dvd]
      by_cases hconn : (H.induce (S : Set (Fin m))).Connected
      · have hex : ∃ u ∈ Sᶜ, ∃ v ∈ Sᶜ, H.Adj u v := by
          by_contra hnone; push Not at hnone; exact hcond ⟨hconn, hnone⟩
        obtain ⟨u, hu, v, hv, huv⟩ := hex
        have hpos : 1 ≤ (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))).edgeSet.ncard := by
          have hne : (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))).edgeSet.Nonempty :=
            ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (mem_edgeSet _).mpr huv⟩
          exact Set.ncard_pos (Set.toFinite _) |>.mpr hne
        have h2dvd : 2 ∣ 2 ^ (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))).edgeSet.ncard :=
          dvd_pow_self 2 (by omega)
        exact dvd_mul_of_dvd_right h2dvd _
      · have h0 : connCount (H.induce (S : Set (Fin m))) = 0 := by
          unfold connCount
          have he : {K : SimpleGraph (S : Set (Fin m)) |
              K ≤ H.induce (S : Set (Fin m)) ∧ K.Connected} = ∅ := by
            ext K
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hKH hKc
            exact hconn (hKc.mono hKH)
          rw [he, Set.ncard_empty]
        rw [h0, zero_mul]
        exact dvd_zero 2
  have hsum_odd : Odd (∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 ≤ S.card),
      connCount (H.induce (S : Set (Fin m))) *
        2 ^ (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))).edgeSet.ncard) := by
    obtain ⟨t, ht⟩ := hodd_cnt
    rw [Nat.ModEq, ht] at hsum_parity
    exact Nat.odd_iff.mpr (by omega)
  have hmod4_two : (connectingCount (joinInd H 1) : ℤ) ≡ 2 [ZMOD 4] := by
    refine hmod4.trans ?_
    obtain ⟨q, hq⟩ := h4E
    obtain ⟨k, hk⟩ := hsum_odd
    have hsum_cast :
        (∑ S ∈ univ.filter (fun S : Finset (Fin m) => 2 ≤ S.card),
          (connCount (H.induce (S : Set (Fin m))) *
            2 ^ (H.induce ((Sᶜ : Finset (Fin m)) : Set (Fin m))).edgeSet.ncard : ℤ)) =
        2 * (k : ℤ) + 1 := by
      have := congrArg (Nat.cast (R := ℤ)) hk
      push_cast at this
      exact this
    rw [hq, hsum_cast, Int.modEq_iff_dvd]
    refine ⟨k + 1 - q, ?_⟩
    ring
  have hv2 : 2 ∣ connectingCount (joinInd H 1) ∧ ¬ 4 ∣ connectingCount (joinInd H 1) := by
    rw [Int.modEq_iff_dvd] at hmod4_two
    obtain ⟨t, ht⟩ := hmod4_two
    constructor
    · have : (2 : ℤ) ∣ (connectingCount (joinInd H 1) : ℤ) := ⟨1 - 2 * t, by linarith⟩
      exact Int.ofNat_dvd.mp this
    · intro h4
      obtain ⟨r, hr⟩ := h4
      have hr' : (connectingCount (joinInd H 1) : ℤ) = 4 * (r : ℤ) := by exact_mod_cast hr
      omega
  refine ⟨hv2, ?_⟩
  intro hhalf
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have hm2 : m ≤ 2 := by omega
    have hle1 : H.edgeSet.ncard ≤ 1 := by
      calc
        H.edgeSet.ncard ≤ (⊤ : SimpleGraph (Fin m)).edgeSet.ncard :=
          Set.ncard_le_ncard (fun e _ => by
            induction e using Sym2.inductionOn with
            | _ x y => exact H.not_isDiag_of_mem_edgeSet (by assumption)) (Set.toFinite _)
        _ = m * (m - 1) / 2 := by rw [top_edge_card]
        _ ≤ 1 := by interval_cases m <;> decide
    omega
  have hedge : 5 ≤ (joinInd H 1).edgeSet.ncard := by
    rw [joinInd_edge_card]; omega
  have h4pow : 4 ∣ connectingCount (joinInd H 1) := by
    unfold IsHalfConnected at hhalf
    have hsplit : (joinInd H 1).edgeSet.ncard = 3 + ((joinInd H 1).edgeSet.ncard - 3) := by omega
    rw [hsplit, pow_add] at hhalf
    have : connectingCount (joinInd H 1) = 4 * 2 ^ ((joinInd H 1).edgeSet.ncard - 3) := by omega
    exact ⟨2 ^ ((joinInd H 1).edgeSet.ncard - 3), this⟩
  exact hv2.2 h4pow

/-- Complete bipartite graph `K_{b,c}` on `Fin (b + c)`. -/
def completeBipartite (b c : ℕ) : SimpleGraph (Fin (b + c)) where
  Adj u v := (u.val < b ∧ b ≤ v.val) ∨ (b ≤ u.val ∧ v.val < b)
  symm := ⟨by rintro u v (h | h) <;> [exact Or.inr ⟨h.2, h.1⟩; exact Or.inl ⟨h.2, h.1⟩]⟩
  loopless := ⟨by rintro u (h | h) <;> omega⟩

/-- Complete tripartite graph `K_{1,b,c} = K_1 ∨ K_{b,c}` on `Fin (b + c + 1)`. -/
def completeTripartiteOne (b c : ℕ) : SimpleGraph (Fin (b + c + 1)) :=
  joinInd (completeBipartite b c) 1

private lemma completeBipartite_isBipartite (b c : ℕ) :
    IsBipartite (completeBipartite b c) := by
  refine ⟨fun u => decide (u.val < b), ?_⟩
  intro u v huv
  rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp [hu, Nat.not_lt.mpr hv]
  · simp [hv, Nat.not_lt.mpr hu]

private lemma completeBipartite_edge_card (b c : ℕ) :
    (completeBipartite b c).edgeSet.ncard = b * c := by
  rw [Set.ncard_eq_toFinset_card']
  let P : Finset (Fin b × Fin c) := univ
  have hP : P.card = b * c := by simp [P]
  rw [← hP]
  symm
  refine Finset.card_bij
    (fun p _ => s((⟨p.1.val, by omega⟩ : Fin (b + c)), (⟨b + p.2.val, by omega⟩ : Fin (b + c))))
    ?_ ?_ ?_
  · intro p _
    rw [Set.mem_toFinset, mem_edgeSet]
    exact Or.inl ⟨p.1.isLt, Nat.le_add_right b p.2.val⟩
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hx, hy⟩ | ⟨hx, _⟩
    · simp only [Fin.mk.injEq] at hx hy
      exact Prod.ext (Fin.ext hx) (Fin.ext (Nat.add_left_cancel hy))
    · simp only [Fin.mk.injEq] at hx
      have := x₁.isLt
      omega
  · intro e he
    rw [Set.mem_toFinset] at he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : (completeBipartite b c).Adj u v := (mem_edgeSet _).mp he
      rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · refine ⟨(⟨u.val, hu⟩, ⟨v.val - b, by omega⟩), mem_univ _, ?_⟩
        congr 1; apply Fin.ext; simp; omega
      · refine ⟨(⟨v.val, hv⟩, ⟨u.val - b, by omega⟩), mem_univ _, ?_⟩
        rw [Sym2.eq_swap]
        congr 1; apply Fin.ext; simp; omega

/-- Exact 2-adic valuation `v_2(C(K_{1,b,c})) = 1` and non-half-connectedness
for every complete tripartite graph `K_{1,b,c}` with `b ≥ 1` and `c ≥ 2`. -/
theorem complete_tripartite_one_v2 {b c : ℕ} (hb : 1 ≤ b) (hc : 2 ≤ c) :
    (2 ∣ connectingCount (completeTripartiteOne b c) ∧
      ¬ 4 ∣ connectingCount (completeTripartiteOne b c)) ∧
    ¬ IsHalfConnected (completeTripartiteOne b c) := by
  let H := completeBipartite b c
  let L : Finset (Fin (b + c)) := univ.filter (fun u => u.val < b)
  let R : Finset (Fin (b + c)) := univ.filter (fun u => b ≤ u.val)
  have hLcard : L.card = b := by
    have : L.card = (univ : Finset (Fin b)).card := by
      refine Finset.card_bij (fun u hu => ⟨u.val, (mem_filter.mp hu).2⟩)
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x _ => ⟨⟨x.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, x.isLt⟩, rfl⟩)
    simpa using this
  have hRcard : R.card = c := by
    have : R.card = (univ : Finset (Fin c)).card := by
      refine Finset.card_bij (fun u hu => ⟨u.val - b, by have := (mem_filter.mp hu).2; omega⟩)
        (fun _ _ => mem_univ _)
        (fun u hu v hv h => by
          have hu' := (mem_filter.mp hu).2
          have hv' := (mem_filter.mp hv).2
          have hval : u.val - b = v.val - b := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun y _ => ⟨⟨b + y.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by simp)⟩)
    simpa using this
  have hgood_iff : ∀ S : Finset (Fin (b + c)),
      (2 ≤ S.card ∧ (H.induce (S : Set (Fin (b + c)))).Connected ∧
        ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ¬ H.Adj u v) ↔
      ((S = univ) ∨
       (Sᶜ ⊂ L ∧ Sᶜ.Nonempty) ∨
       (Sᶜ ⊂ R ∧ Sᶜ.Nonempty)) := by
    intro S
    have hLR : ∀ x : Fin (b + c), x ∈ L ∨ x ∈ R := fun x => by
      by_cases h : x.val < b
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have hmeet_conn : (S ∩ L).Nonempty → (S ∩ R).Nonempty →
        2 ≤ S.card ∧ (H.induce (S : Set (Fin (b + c)))).Connected := by
      rintro ⟨l, hl⟩ ⟨r, hr⟩
      have hlS : l ∈ S := (mem_inter.mp hl).1
      have hlL : l.val < b := (mem_filter.mp (mem_inter.mp hl).2).2
      have hrS : r ∈ S := (mem_inter.mp hr).1
      have hrR : b ≤ r.val := (mem_filter.mp (mem_inter.mp hr).2).2
      have hlr : l ≠ r := fun h => by subst h; omega
      have h2 : 2 ≤ S.card := by
        have hsub : ({l, r} : Finset (Fin (b + c))) ⊆ S := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx'
          · exact hlS
          · exact (mem_singleton.mp hx') ▸ hrS
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hlr] at this
      refine ⟨h2, (connected_iff_exists_forall_reachable _).mpr ⟨⟨l, hlS⟩, ?_⟩⟩
      rintro ⟨x, hxS⟩
      by_cases hx : x.val < b
      · have h1 : (H.induce (S : Set (Fin (b + c)))).Adj ⟨l, hlS⟩ ⟨r, hrS⟩ :=
          Or.inl ⟨hlL, hrR⟩
        have h2' : (H.induce (S : Set (Fin (b + c)))).Adj ⟨r, hrS⟩ ⟨x, hxS⟩ :=
          Or.inr ⟨hrR, hx⟩
        exact h1.reachable.trans h2'.reachable
      · have h1 : (H.induce (S : Set (Fin (b + c)))).Adj ⟨l, hlS⟩ ⟨x, hxS⟩ :=
          Or.inl ⟨hlL, by simpa using Nat.le_of_not_lt hx⟩
        exact h1.reachable
    constructor
    · rintro ⟨hS2, hSconn, hind⟩
      by_cases hU : S = univ
      · exact Or.inl hU
      · have hne : Sᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h; apply hU; rw [← compl_compl S, h, compl_empty]
        have hsubL_or_R : Sᶜ ⊆ L ∨ Sᶜ ⊆ R := by
          by_contra hnot
          push Not at hnot
          obtain ⟨h1, h2⟩ := hnot
          obtain ⟨x, hxSc, hxL⟩ := Finset.not_subset.mp h1
          obtain ⟨y, hySc, hyR⟩ := Finset.not_subset.mp h2
          have hxR : b ≤ x.val := by
            have := hLR x; rcases this with h | h
            · exact (hxL h).elim
            · exact (mem_filter.mp h).2
          have hyL : y.val < b := by
            have := hLR y; rcases this with h | h
            · exact (mem_filter.mp h).2
            · exact (hyR h).elim
          exact hind x hxSc y hySc (Or.inr ⟨hxR, hyL⟩)
        rcases hsubL_or_R with hsubL | hsubR
        · right; left
          refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsubL, ?_⟩, hne⟩
          intro heq
          obtain ⟨u, v, huv⟩ := exists_adj_of_connected
            (by simpa [Fintype.card_coe] using hS2) (by
              let e : (S : Set (Fin (b + c))) ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
              refine (connected_iff_exists_forall_reachable ((H.induce (S : Set (Fin (b + c)))).comap e.symm)).mpr ?_
              obtain ⟨u0⟩ := hSconn.nonempty
              refine ⟨e u0, fun w => ?_⟩
              obtain ⟨p⟩ := hSconn u0 (e.symm w)
              have hp : ((H.induce (S : Set (Fin (b + c)))).comap e.symm).Reachable (e u0) (e (e.symm w)) :=
                ⟨p.map ⟨e, fun h => by simpa using h⟩⟩
              simpa using hp)
          let e : (S : Set (Fin (b + c))) ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
          have hadj : H.Adj (e.symm u).1 (e.symm v).1 := huv
          have h1 : (e.symm u).1 ∉ L := fun h => (mem_compl.mp (heq.symm ▸ h)) (e.symm u).2
          have h2 : (e.symm v).1 ∉ L := fun h => (mem_compl.mp (heq.symm ▸ h)) (e.symm v).2
          rcases hadj with ⟨hLt, _⟩ | ⟨_, hLt⟩
          · exact h1 (mem_filter.mpr ⟨mem_univ _, hLt⟩)
          · exact h2 (mem_filter.mpr ⟨mem_univ _, hLt⟩)
        · right; right
          refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsubR, ?_⟩, hne⟩
          intro heq
          let e : (S : Set (Fin (b + c))) ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
          obtain ⟨u, v, huv⟩ := exists_adj_of_connected
            (by simpa [Fintype.card_coe] using hS2) (by
              refine (connected_iff_exists_forall_reachable ((H.induce (S : Set (Fin (b + c)))).comap e.symm)).mpr ?_
              obtain ⟨u0⟩ := hSconn.nonempty
              refine ⟨e u0, fun w => ?_⟩
              obtain ⟨p⟩ := hSconn u0 (e.symm w)
              have hp : ((H.induce (S : Set (Fin (b + c)))).comap e.symm).Reachable (e u0) (e (e.symm w)) :=
                ⟨p.map ⟨e, fun h => by simpa using h⟩⟩
              simpa using hp)
          have hadj : H.Adj (e.symm u).1 (e.symm v).1 := huv
          have h1 : (e.symm u).1 ∉ R := fun h => (mem_compl.mp (heq.symm ▸ h)) (e.symm u).2
          have h2 : (e.symm v).1 ∉ R := fun h => (mem_compl.mp (heq.symm ▸ h)) (e.symm v).2
          rcases hadj with ⟨_, hGe⟩ | ⟨hGe, _⟩
          · exact h2 (mem_filter.mpr ⟨mem_univ _, hGe⟩)
          · exact h1 (mem_filter.mpr ⟨mem_univ _, hGe⟩)
    · rintro (rfl | ⟨hssL, _⟩ | ⟨hssR, _⟩)
      · have hLne : (univ ∩ L).Nonempty := by
          rw [univ_inter]; exact Finset.card_pos.mp (by omega)
        have hRne : (univ ∩ R).Nonempty := by
          rw [univ_inter]; exact Finset.card_pos.mp (by omega)
        have ⟨h2, hc'⟩ := hmeet_conn hLne hRne
        exact ⟨h2, hc', fun u hu => by simp at hu⟩
      · have hLne : (S ∩ L).Nonempty := by
          obtain ⟨l, hlL, hlSc⟩ := Finset.exists_of_ssubset hssL
          exact ⟨l, mem_inter.mpr ⟨by simpa using hlSc, hlL⟩⟩
        have hRne : (S ∩ R).Nonempty := by
          obtain ⟨r, hrR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
          have hrS : r ∈ S := by
            by_contra hnr
            have hrL := hssL.1 (mem_compl.mpr hnr)
            have h1 := (mem_filter.mp hrL).2
            have h2 := (mem_filter.mp hrR).2
            omega
          exact ⟨r, mem_inter.mpr ⟨hrS, hrR⟩⟩
        have ⟨h2, hc'⟩ := hmeet_conn hLne hRne
        refine ⟨h2, hc', fun u hu v hv huv => ?_⟩
        have huL := (mem_filter.mp (hssL.1 hu)).2
        have hvL := (mem_filter.mp (hssL.1 hv)).2
        rcases huv with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      · have hRne : (S ∩ R).Nonempty := by
          obtain ⟨r, hrR, hrSc⟩ := Finset.exists_of_ssubset hssR
          exact ⟨r, mem_inter.mpr ⟨by simpa using hrSc, hrR⟩⟩
        have hLne : (S ∩ L).Nonempty := by
          obtain ⟨l, hlL⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
          have hlS : l ∈ S := by
            by_contra hnl
            have hlR := hssR.1 (mem_compl.mpr hnl)
            have h1 := (mem_filter.mp hlL).2
            have h2 := (mem_filter.mp hlR).2
            omega
          exact ⟨l, mem_inter.mpr ⟨hlS, hlL⟩⟩
        have ⟨h2, hc'⟩ := hmeet_conn hLne hRne
        refine ⟨h2, hc', fun u hu v hv huv => ?_⟩
        have huR := (mem_filter.mp (hssR.1 hu)).2
        have hvR := (mem_filter.mp (hssR.1 hv)).2
        rcases huv with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  have hcnt : (univ.filter (fun S : Finset (Fin (b + c)) =>
      2 ≤ S.card ∧ (H.induce (S : Set (Fin (b + c)))).Connected ∧
        ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ¬ H.Adj u v)).card = 1 + (2 ^ b - 2) + (2 ^ c - 2) := by
    let A0 : Finset (Finset (Fin (b + c))) := {univ}
    let A1 : Finset (Finset (Fin (b + c))) := (L.powerset.erase L |>.erase ∅).image compl
    let A2 : Finset (Finset (Fin (b + c))) := (R.powerset.erase R |>.erase ∅).image compl
    have hset : univ.filter (fun S : Finset (Fin (b + c)) =>
        2 ≤ S.card ∧ (H.induce (S : Set (Fin (b + c)))).Connected ∧
          ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ¬ H.Adj u v) = A0 ∪ A1 ∪ A2 := by
      ext S
      simp only [mem_filter, mem_univ, true_and, hgood_iff, mem_union, A0, A1, A2,
        mem_singleton, mem_image, mem_erase, mem_powerset]
      constructor
      · rintro (rfl | ⟨hssL, hne⟩ | ⟨hssR, hne⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨Sᶜ, ⟨Finset.Nonempty.ne_empty hne, hssL.ne, hssL.1⟩, compl_compl S⟩)
        · exact Or.inr ⟨Sᶜ, ⟨Finset.Nonempty.ne_empty hne, hssR.ne, hssR.1⟩, compl_compl S⟩
      · rintro ((rfl | ⟨I, ⟨hne, hneL, hsubL⟩, rfl⟩) | ⟨I, ⟨hne, hneR, hsubR⟩, rfl⟩)
        · exact Or.inl rfl
        · right; left; rw [compl_compl]
          exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsubL, hneL⟩, Finset.nonempty_iff_ne_empty.mpr hne⟩
        · right; right; rw [compl_compl]
          exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsubR, hneR⟩, Finset.nonempty_iff_ne_empty.mpr hne⟩
    have hdisj01 : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro S h0 h1
      have hSU : S = univ := mem_singleton.mp h0
      obtain ⟨I, hI, hIS⟩ := mem_image.mp h1
      have hIne : I ≠ ∅ := (mem_erase.mp hI).1
      have : I = ∅ := by
        have := congrArg compl hIS
        rw [compl_compl, hSU, compl_univ] at this
        exact this
      exact hIne this
    have hdisj02 : Disjoint A0 A2 := by
      rw [Finset.disjoint_left]
      intro S h0 h2
      have hSU : S = univ := mem_singleton.mp h0
      obtain ⟨I, hI, hIS⟩ := mem_image.mp h2
      have hIne : I ≠ ∅ := (mem_erase.mp hI).1
      have : I = ∅ := by
        have := congrArg compl hIS
        rw [compl_compl, hSU, compl_univ] at this
        exact this
      exact hIne this
    have hdisj12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      obtain ⟨I₁, hI₁, rfl⟩ := mem_image.mp h1
      obtain ⟨I₂, hI₂, hEq⟩ := mem_image.mp h2
      have hIeq : I₁ = I₂ := by
        have := congrArg compl hEq
        simpa [compl_compl] using this.symm
      subst hIeq
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hI₁).1
      have hxL := (mem_filter.mp ((mem_powerset.mp (mem_erase.mp (mem_erase.mp hI₁).2).2) hx)).2
      have hxR := (mem_filter.mp ((mem_powerset.mp (mem_erase.mp (mem_erase.mp hI₂).2).2) hx)).2
      omega
    have hA1 : A1.card = 2 ^ b - 2 := by
      rw [Finset.card_image_of_injective _ compl_injective]
      have hLne : L ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
      rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hLne.symm, mem_powerset.mpr (empty_subset _)⟩),
        Finset.card_erase_of_mem (mem_powerset.mpr (Subset.refl _)), Finset.card_powerset, hLcard]
      omega
    have hA2 : A2.card = 2 ^ c - 2 := by
      rw [Finset.card_image_of_injective _ compl_injective]
      have hRne : R ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
      rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hRne.symm, mem_powerset.mpr (empty_subset _)⟩),
        Finset.card_erase_of_mem (mem_powerset.mpr (Subset.refl _)), Finset.card_powerset, hRcard]
      omega
    rw [hset, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
      Finset.card_union_of_disjoint hdisj01, Finset.card_singleton, hA1, hA2]
  have hodd : Odd (univ.filter (fun S : Finset (Fin (b + c)) =>
      2 ≤ S.card ∧ (H.induce (S : Set (Fin (b + c)))).Connected ∧
        ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ¬ H.Adj u v)).card := by
    rw [hcnt]
    have h2b : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
    have h2c : 2 ∣ 2 ^ c := dvd_pow_self 2 (by omega)
    have hge2b : 2 ≤ 2 ^ b := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
    have hge2c : 2 ≤ 2 ^ c := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hc)
    obtain ⟨kb, hkb⟩ := h2b
    obtain ⟨kc, hkc⟩ := h2c
    exact ⟨(kb - 1) + (kc - 1), by omega⟩
  have hE2 : 2 ≤ H.edgeSet.ncard := by
    rw [completeBipartite_edge_card]; nlinarith
  exact apex_bipartite_v2_one_not_half H (completeBipartite_isBipartite b c) hE2 hodd

/-- No complete tripartite graph `K_{1,b,c}` with `b ≥ 1` and `c ≥ 2` is half-connected
(so `K_3 = K_{1,1,1}` is the unique half-connected graph in the family `K_{1,b,c}`). -/
theorem complete_tripartite_one_not_half {b c : ℕ} (hb : 1 ≤ b) (hc : 2 ≤ c) :
    ¬ IsHalfConnected (completeTripartiteOne b c) :=
  (complete_tripartite_one_v2 hb hc).2

#print axioms bipartite_connCount_odd
#print axioms bipartite_not_half
#print axioms half_connected_bipartite_order_eq_two
#print axioms pow2_sub_two_join_bipartite_not_half
#print axioms k2_join_bipartite_not_half
#print axioms avg_degree_order_bound
#print axioms edge_density_order_bound
#print axioms avg_deg_le_two_order_le_three
#print axioms avg_deg_le_three_order_le
#print axioms avg_deg_le_four_order_le
#print axioms apex_connCount_eq
#print axioms apex_connCount_mod_four
#print axioms apex_bipartite_v2_one_not_half
#print axioms complete_tripartite_one_v2
#print axioms complete_tripartite_one_not_half
end OMA.S_half_connected_spanning_subgraphs.BipartiteApex
