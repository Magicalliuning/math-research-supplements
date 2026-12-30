import Mathlib
import Erdos66Extension

/-! Uniform rounding of all subset sums and sharp half-layer tests. -/

namespace Erdos66AdaptiveRounding
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
private theorem topSet (p : I → ℝ) (S : Finset I) (m : ℕ) (hm : m ≤ S.card) :
    ∃ D ⊆ S, D.card = m ∧ ∀ i ∈ D, ∀ j ∈ S, j ∉ D → p j ≤ p i := by
  induction m generalizing S with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ m ih =>
    have ne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨z,hz,hmax⟩ := exists_max_image S p ne
    have hcard := card_erase_of_mem hz
    obtain ⟨D,hD,hd,order⟩ := ih (S.erase z) (by omega)
    have hout : z ∉ D := fun h ↦ (mem_erase.mp (hD h)).1 rfl
    refine ⟨insert z D, insert_subset hz (hD.trans (erase_subset _ _)), by simp [hout,hd], ?_⟩
    intro i hi j hj hj'
    rcases mem_insert.mp hi with rfl | hi
    · exact hmax _ hj
    · have hne : j ≠ z := fun h ↦ hj' (h ▸ mem_insert_self _ _)
      exact order _ hi _ (mem_erase.mpr ⟨hne,hj⟩) (fun h ↦ hj' (mem_insert_of_mem h))

def bit (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

private theorem roundRow (p : I → ℝ) (D J : Finset I) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    |∑ i ∈ J, (bit D i - p i)| ≤
      max (∑ i, bit D i * (1-p i)) (∑ i, (1-bit D i) * p i) := by
  have pos (i : I) : 0 ≤ bit D i * (1-p i) := by
    by_cases h : i ∈ D <;> simp [bit,h, (hp i).2]
  have neg (i : I) : 0 ≤ (1-bit D i)*p i := by
    by_cases h : i ∈ D <;> simp [bit,h, (hp i).1]
  have a := sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _ ↦ pos i)
  have b := sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _ ↦ neg i)
  have e : ∑ i ∈ J, (bit D i - p i) =
      (∑ i ∈ J, bit D i * (1-p i)) - ∑ i ∈ J, (1-bit D i)*p i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have ha := sum_nonneg (s := J) (fun i _ ↦ pos i)
  have hb := sum_nonneg (s := J) (fun i _ ↦ neg i)
  rw [e, abs_le]
  constructor
  · have h := le_max_right (∑ i, bit D i * (1-p i)) (∑ i, (1-bit D i)*p i)
    linarith
  · have h := le_max_left (∑ i, bit D i * (1-p i)) (∑ i, (1-bit D i)*p i)
    linarith

/-- Either rounding direction for the single remaining fractional slot costs at
most a quarter in one of the two alternatives. -/
theorem pivot_quarter {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a*t ≤ 1/4 ∨ (1-a)*(1-t) ≤ 1/4 := by
  by_cases h : t ≤ 1-a
  · left
    nlinarith [mul_le_mul_of_nonneg_left h ha, sq_nonneg (a-1/2)]
  · right
    have h' : 1-t ≤ a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr ha'), sq_nonneg (a-1/2)]

/-- One rounding controls every subset of coordinates. The variance budget is
computed before rounding, and the additive constant is universal. -/
theorem all_rows (p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ D : Finset I, ∀ J : Finset I,
      |∑ i ∈ J, (bit D i - p i)| ≤ (∑ i, p i*(1-p i)) + 1/4 := by
  classical
  let P := ∑ i, p i
  have hP : 0 ≤ P := sum_nonneg (fun i _ ↦ (hp i).1)
  have cap : P ≤ (Fintype.card I : ℝ) := by
    simpa [P] using sum_le_sum (s := univ) (fun i _ ↦ (hp i).2)
  by_cases full : ∀ i, p i = 1
  · exact ⟨univ, by intro J; simp [bit,full]⟩
  obtain ⟨z,hz⟩ := not_forall.mp full
  have strict : P < (Fintype.card I : ℝ) := by
    have h := sum_lt_sum (s := univ) (fun i _ ↦ (hp i).2)
      ⟨z,mem_univ _,lt_of_le_of_ne (hp z).2 hz⟩
    simpa [P] using h
  let m := ⌊P⌋₊
  let a := P-(m:ℝ)
  have hm : m < Fintype.card I := (Nat.floor_lt hP).mpr strict
  have ha : 0 ≤ a := sub_nonneg.mpr (Nat.floor_le hP)
  have ha' : a ≤ 1 := by
    have h := Nat.lt_floor_add_one P
    dsimp [a,m]
    linarith
  obtain ⟨K,_,hK,order⟩ := topSet p univ m (by simpa using hm.le)
  have hn : (univ \ K).Nonempty := by
    by_contra! h
    have he : (univ : Finset I) ⊆ K := sdiff_eq_empty_iff_subset.mp h
    have hc := card_le_card he
    simp only [card_univ, hK] at hc
    omega
  obtain ⟨v,hv,hmax⟩ := exists_max_image (univ \ K) p hn
  have hv' := (mem_sdiff.mp hv).2
  let w (i : I) := bit K i + if i=v then a else 0
  have sumBit : ∑ i, bit K i = (m : ℝ) := by simp [bit, hK]
  have same : ∑ i, w i = P := by simp [w,sum_add_distrib,sumBit,a]
  have support (i : I) : 0 ≤ (w i-p i)*(p i-p v) := by
    by_cases hi : i=v
    · simp [hi]
    by_cases hi' : i∈K
    · simpa [w,bit,hi,hi'] using
        mul_nonneg (sub_nonneg.mpr (hp i).2) (sub_nonneg.mpr (order i hi' v (mem_univ _) hv'))
    · have hle := hmax i (mem_sdiff.mpr ⟨mem_univ _,hi'⟩)
      simpa [w,bit,hi,hi'] using mul_nonpos_of_nonneg_of_nonpos (hp i).1 (sub_nonpos.mpr hle)
  have amount : ∑ i, (w i-p i) * p v = 0 := by rw [← sum_mul,sum_sub_distrib,same]; simp [P]
  let V := ∑ i, p i*(1-p i)
  let M := ∑ i, (1-w i)*p i
  have leV : M ≤ V := by
    have h := sum_nonneg (s := univ) (fun i _ ↦ support i)
    have e (i : I) : (w i-p i)*(p i-p v) =
        p i*(1-p i)-(1-w i)*p i-(w i-p i)*p v := by ring
    simpa only [e,sum_sub_distrib,amount,sub_zero,sub_nonneg,M,V] using h
  have equal : (∑ i, w i*(1-p i)) = M := by
    have e (i : I) : w i*(1-p i) = (1-w i)*p i+(w i-p i) := by ring
    simp only [e,sum_add_distrib,sum_sub_distrib,same,P,M,sub_self,add_zero]
  have after (D : Finset I) (t : ℝ)
      (rep : ∀ i, bit D i = w i + if i=v then t else 0) :
      (∑ i, bit D i*(1-p i)) = M+t*(1-p v) ∧
      (∑ i, (1-bit D i)*p i) = M-t*p v := by
    have e (i : I) : (1-bit D i)*p i = (1-w i)*p i - (if i=v then t*p i else 0) := by
      rw [rep]; split <;> ring
    constructor
    · simp only [rep,add_mul,ite_mul,zero_mul,sum_add_distrib,equal]
      simp
    · simp [e,sum_sub_distrib,M]
  rcases pivot_quarter (t := p v) ha ha' with low | high
  · have h := after K (-a) (fun i ↦ by by_cases hi : i=v <;> simp [w,hi])
    refine ⟨K, fun J ↦ (roundRow p K J hp).trans (max_le ?_ ?_)⟩
    · rw [h.1]; nlinarith [mul_nonneg ha (sub_nonneg.mpr (hp v).2)]
    · rw [h.2]; dsimp [V] at leV; linarith
  · have h := after (insert v K) (1-a) (fun i ↦ by
      by_cases hi : i=v
      · simp [w,bit,hi,hv']
      · simp [w,bit,hi])
    refine ⟨insert v K, fun J ↦ (roundRow p _ J hp).trans (max_le ?_ ?_)⟩
    · rw [h.1]; dsimp [V] at leV; linarith
    · rw [h.2]; nlinarith [mul_nonneg (sub_nonneg.mpr ha') (hp v).1]

omit [Fintype I] in
/-- Any selection on `4*k` free sites has a monochromatic trace of size
`2*k`, forcing the extremal discrepancy for half-marginals. -/
theorem half_layer (U D : Finset I) (k : ℕ) (hu : U.card = 4*k) :
    ∃ J ⊆ U, J.card = 2*k ∧ (J ⊆ D ∨ Disjoint J D) := by
  classical
  by_cases h : 2*k ≤ (U ∩ D).card
  · obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq h
    exact ⟨J,hJ.trans inter_subset_left,hc,Or.inl (hJ.trans inter_subset_right)⟩
  · have e := card_sdiff_add_card_inter U D
    obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (show 2*k ≤ (U \ D).card by omega)
    exact ⟨J,hJ.trans sdiff_subset,hc,Or.inr (disjoint_left.mpr (fun _ hx ↦ (mem_sdiff.mp (hJ hx)).2))⟩

open scoped Classical in
noncomputable def dyadicRow {N : ℕ} (B : Set ℕ) (j : ℕ) : Finset (Fin N) :=
  univ.filter fun i ↦ i.val ≤ j ∧ j-i.val ∈ B

/-- Simultaneous control of the actual ordered representation counts after
freezing a prefix. All new coordinates use one common rounding. -/
theorem dyadic_round {N : ℕ} (B : Set ℕ) (hB : ∀ x ∈ B, x < N)
    (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ D : Finset (Fin N), ∀ j < N,
      |(AdditiveCombinatorics.sumRep
        (Erdos66Extension.extension B (↑(D.image Fin.val)) N) (N+j) : ℝ) -
        ((AdditiveCombinatorics.sumRep B (N+j) : ℝ) +
          2 * ∑ i ∈ dyadicRow B j, p i)| ≤ 2 * (∑ i, p i*(1-p i)) + 1/2 := by
  classical
  obtain ⟨D,hD⟩ := all_rows p hp
  refine ⟨D, fun j hj ↦ ?_⟩
  let J := dyadicRow (N := N) B j
  have rows : ((range (j+1)).filter (fun i ↦ i ∈ D.image Fin.val ∧ j-i ∈ B)) =
      (J.filter (· ∈ D)).image Fin.val := by
    ext x
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hx, ⟨i,hi,rfl⟩, hb⟩
      exact ⟨i,⟨by simp [J,dyadicRow, Nat.le_of_lt_succ hx,hb],hi⟩,rfl⟩
    · rintro ⟨i,⟨hJ,hi⟩,rfl⟩
      obtain ⟨hle,hb⟩ : i.val ≤ j ∧ j-i.val ∈ B := by simpa [J,dyadicRow] using hJ
      exact ⟨by omega,⟨i,hi,rfl⟩,hb⟩
  have bits : ∑ i ∈ J, bit D i = ((J.filter (· ∈ D)).card : ℝ) := by
    exact sum_boole (fun i ↦ i ∈ D) J
  rw [Erdos66Extension.dyadic_update B _ N j hB hj]
  simp only [SetLike.mem_coe, rows, card_image_of_injective _ Fin.val_injective,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  change |(_ + 2 * ((J.filter (· ∈ D)).card : ℝ)) - (_ + 2 * ∑ i ∈ J, p i)| ≤ _
  rw [← bits, show ∀ a x y : ℝ, (a+2*x)-(a+2*y) = 2*(x-y) by intros; ring,
    ← sum_sub_distrib, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith [hD J]

omit [Fintype I] in
/-- A bound on every half-layer row bounds the total number of selected
coordinates. A row can contain any `k+w+1` selected sites. -/
theorem forced_cap (U D : Finset I) (k w : ℕ) (hU : U.card = 4*k)
    (hD : D ⊆ U) (hw : w < k)
    (rows : ∀ J ∈ U.powersetCard (2*k), (D ∩ J).card ≤ k+w) : D.card ≤ k+w := by
  by_contra! h
  obtain ⟨K,hKD,hK⟩ := exists_subset_card_eq (show k+w+1 ≤ D.card by omega)
  obtain ⟨J,hKJ,hJU,hJ⟩ := exists_subsuperset_card_eq (hKD.trans hD)
    (show K.card ≤ 2*k by omega) (show 2*k ≤ U.card by omega)
  have hle := card_le_card (inter_subset_inter hKD hKJ)
  rw [inter_self] at hle
  have hr := rows J (mem_powersetCard.mpr ⟨hJU,hJ⟩)
  omega

omit [Fintype I] in
/-- Every site occurs in half the tests, by pairing a row with its complement. -/
theorem layer_total (U D : Finset I) (k : ℕ) (hU : U.card = 4*k) (hD : D ⊆ U) :
    2 * (∑ J ∈ U.powersetCard (2*k), (D ∩ J).card) =
      (U.powersetCard (2*k)).card * D.card := by
  classical
  let F := U.powersetCard (2*k)
  have maps (J) (h : J ∈ F) : U \ J ∈ F := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hs,hU,hc]; omega⟩
  have inv (J) (h : J ∈ F) : U \ (U \ J) = J := by
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  have perm : (∑ J ∈ F, (D ∩ (U \ J)).card) = ∑ J ∈ F, (D ∩ J).card := by
    apply sum_nbij' (U \ ·) (U \ ·) maps maps inv inv
    intro J _
    rfl
  have pair (J : Finset I) : (D ∩ J).card + (D ∩ (U \ J)).card = D.card := by
    have he : D ∩ (U \ J) = D \ J := by
      ext i
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,hD h.1,h.2⟩⟩
    rw [he,add_comm,card_sdiff_add_card_inter]
  change 2*(∑ J ∈ F, (D ∩ J).card) = F.card * D.card
  have counted : (∑ J ∈ F, (D ∩ J).card) + (∑ J ∈ F, (D ∩ (U \ J)).card) =
      F.card * D.card := by rw [← sum_add_distrib]; simp [pair]
  rwa [perm,← two_mul] at counted

/-- Double-counting changes of frozen coordinates when each can repair at
most one test, allowing tolerance `w` in the one-sided pair counts. -/
theorem edit_cost {R k w d total edits : ℕ} (cap : d ≤ k+w)
    (incidence : 2*total = R*d) (demand : R*k ≤ total + edits + R*w) :
    R*k ≤ 2*edits + 3*(R*w) := by
  have h := Nat.mul_le_mul_left R cap
  rw [Nat.mul_add] at h
  omega

omit [Fintype I] in
/-- A uniform tolerance on half-layer tests forces many edits when each
exterior coordinate contributes to at most one test. -/
theorem private_lower {Y : Type*} [DecidableEq Y] (U D : Finset I) (P : Finset Y)
    (k w : ℕ) (hU : U.card = 4*k) (hD : D ⊆ U) (hw : w < k)
    (pool : Finset I → Finset Y)
    (privateRows : ∀ J ∈ U.powersetCard (2*k), ∀ K ∈ U.powersetCard (2*k),
      J ≠ K → Disjoint (pool J) (pool K))
    (low : ∀ J ∈ U.powersetCard (2*k), k ≤ (D ∩ J).card + (P ∩ pool J).card + w)
    (high : ∀ J ∈ U.powersetCard (2*k), (D ∩ J).card ≤ k+w) :
    (U.powersetCard (2*k)).card*k ≤ 2*P.card + 3*((U.powersetCard (2*k)).card*w) := by
  classical
  let F := U.powersetCard (2*k)
  let used (J : Finset I) := P ∩ pool J
  have dis : (↑F : Set (Finset I)).PairwiseDisjoint used := fun J hj K hk ne ↦
    (privateRows J hj K hk ne).mono inter_subset_right inter_subset_right
  have unionSub : F.biUnion used ⊆ P := by
    intro y hy
    obtain ⟨J,_,hJ⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp hJ).1
  have cap := card_le_card unionSub
  rw [card_biUnion dis] at cap
  have demand := sum_le_sum (s := F) low
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at demand
  apply edit_cost (forced_cap U D k w hU hD hw high) (layer_total U D k hU hD)
  change F.card*k ≤ (∑ J ∈ F, (D ∩ J).card) + P.card + F.card*w
  change F.card*k ≤ (∑ J ∈ F, (D ∩ J).card) + (∑ J ∈ F, (used J).card) + F.card*w at demand
  omega

omit [Fintype I] in
/-- Using any `k` free sites, restore private coordinates to meet every
test exactly. The union of restored sites has twice its size equal to `kR`. -/
theorem restore_private {Y : Type*} [DecidableEq Y] (U D : Finset I) (k : ℕ)
    (hU : U.card = 4*k) (hD : D ⊆ U) (hd : D.card = k)
    (pool : Finset I → Finset Y)
    (size : ∀ J ∈ U.powersetCard (2*k), k ≤ (pool J).card)
    (privateRows : ∀ J ∈ U.powersetCard (2*k), ∀ K ∈ U.powersetCard (2*k),
      J ≠ K → Disjoint (pool J) (pool K)) :
    ∃ P : Finset Y, (∀ J ∈ U.powersetCard (2*k), (D ∩ J).card + (P ∩ pool J).card = k) ∧
      2*P.card = (U.powersetCard (2*k)).card*k := by
  classical
  let F := U.powersetCard (2*k)
  have available (J : Finset I) : J ∈ F →
      ∃ S ⊆ pool J, S.card = k-(D ∩ J).card := fun hj ↦
    exists_subset_card_eq ((Nat.sub_le _ _).trans (size J hj))
  choose! patch sub count using available
  let P := F.biUnion patch
  have hits (J : Finset I) (hj : J ∈ F) : P ∩ pool J = patch J := by
    ext y
    constructor
    · intro hy
      obtain ⟨K,hK,hp⟩ := mem_biUnion.mp (mem_inter.mp hy).1
      by_cases same : K = J
      · exact same ▸ hp
      · exact False.elim <| disjoint_left.mp (privateRows K hK J hj same)
          (sub K hK hp) (mem_inter.mp hy).2
    · intro hy
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨J,hj,hy⟩,sub J hj hy⟩
  have enough (J : Finset I) : (D ∩ J).card ≤ k := hd ▸ card_le_card inter_subset_left
  have fill (J : Finset I) (hj : J ∈ F) : (D ∩ J).card + (patch J).card = k := by
    rw [count J hj]
    exact Nat.add_sub_of_le (enough J)
  refine ⟨P,fun J hj ↦ by rw [hits J hj]; exact fill J hj,?_⟩
  have dis : (↑F : Set (Finset I)).PairwiseDisjoint patch := fun J hj K hk ne ↦
    (privateRows J hj K hk ne).mono (sub J hj) (sub K hk)
  have tot := layer_total U D k hU hD
  change 2 * (∑ J ∈ F, (D ∩ J).card) = F.card * D.card at tot
  rw [hd] at tot
  have mass : (∑ J ∈ F, (D ∩ J).card) + (∑ J ∈ F, (patch J).card) = F.card * k := by
    rw [← sum_add_distrib, sum_congr rfl fill]
    simp
  change 2*(F.biUnion patch).card = F.card*k
  rw [card_biUnion dis]
  omega

/-- The prospective new sites meeting a frozen natural-number prefix at `t`. -/
def trace (A U : Finset ℕ) (t : ℕ) : Finset ℕ :=
  U.filter fun u ↦ u ≤ t ∧ t-u ∈ A

/-- Fix one free site. Every pattern on the other sites needs a different
old partner for it, and its row must lie in the allowed target set. -/
theorem shatter_partners (A U T : Finset ℕ) (u : ℕ) (hu : u ∈ U)
    (shatter : ∀ J ⊆ U, ∃ t ∈ T, trace A U t = J) :
    2^(U.card-1) ≤ (A.filter fun a ↦ a+u ∈ T).card := by
  classical
  let P := A.filter fun a ↦ a+u ∈ T
  let f (a : ℕ) := (trace A U (a+u)).erase u
  have cover : (U.erase u).powerset ⊆ P.image f := by
    intro J hJ
    have sub := mem_powerset.mp hJ
    obtain ⟨t,ht,he⟩ := shatter (insert u J) (insert_subset hu (sub.trans (erase_subset _ _)))
    have hit : u ∈ trace A U t := he ▸ mem_insert_self _ _
    obtain ⟨hle,ha⟩ := (mem_filter.mp hit).2
    have sum : t-u+u = t := Nat.sub_add_cancel hle
    have huJ : u ∉ J := fun h ↦ (mem_erase.mp (sub h)).1 rfl
    exact mem_image.mpr ⟨t-u,mem_filter.mpr ⟨ha,by simpa only [sum] using ht⟩,
      by simp [f,sum,he,huJ]⟩
  have bound := (card_le_card cover).trans card_image_le
  simpa [card_erase_of_mem hu,P] using bound

end Erdos66AdaptiveRounding

#print axioms Erdos66AdaptiveRounding.pivot_quarter
#print axioms Erdos66AdaptiveRounding.all_rows
#print axioms Erdos66AdaptiveRounding.half_layer
#print axioms Erdos66AdaptiveRounding.dyadic_round
#print axioms Erdos66AdaptiveRounding.forced_cap
#print axioms Erdos66AdaptiveRounding.layer_total
#print axioms Erdos66AdaptiveRounding.edit_cost
#print axioms Erdos66AdaptiveRounding.private_lower
#print axioms Erdos66AdaptiveRounding.restore_private
#print axioms Erdos66AdaptiveRounding.shatter_partners
