import MissingHalf

/-! Exact 2-adic valuation of the natural partition term in the tripartite
probe family, extending ValuationGap and MissingHalf to arbitrary mixtures
of exceptional and non-exceptional neighborhoods. Also gives the exact
2-adic valuation constraint on the signed correction residual in
PanelReduction when an exact half-connected graph hits the valuation bound. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tests
open SimpleGraph Finset Stars Colors Multi Bags
open scoped Classical
variable {n b r k K : ℕ} {c : Fin n → Fin 3} {f : Fin 3 → Fin n}

noncomputable def fanVal (c : Fin n → Fin 3) (S : Finset (Fin n)) : ℕ :=
  if Exceptional c S then S.card - 1 else if 2 ∣ W c S then 1 else 0

noncomputable def natVal (c : Fin n → Fin 3) (U : Fans n k) : ℕ :=
  1 + ∑ i : Fin k, fanVal c (U i)

lemma fanVal_decomp {S : Finset (Fin n)} (hd : 3 ≤ S.card) :
    ∃ u : ℕ, Odd u ∧ W c S = 2 ^ fanVal c S * u := by
  unfold fanVal
  split_ifs with he h2
  · exact ⟨1, ⟨0, rfl⟩, by rw [mul_one]; exact special_weight he⟩
  · have h4 : ¬ 4 ∣ W c S := mt (four_iff c S hd).mp he
    obtain ⟨u, hu⟩ := h2
    refine ⟨u, Nat.odd_iff.mpr ?_, by rw [pow_one]; exact hu⟩
    by_contra ho
    have h2u : 2 ∣ u := by omega
    obtain ⟨t, rfl⟩ := h2u
    exact h4 ⟨t, by omega⟩
  · exact ⟨W c S, Nat.odd_iff.mpr (by omega), by simp⟩

lemma mass_decomp (U : Fans n k) (hu : ∀ i, 3 ≤ (U i).card) :
    ∃ u : ℕ, Odd u ∧ mass c U = 2 ^ (∑ i : Fin k, fanVal c (U i)) * u := by
  choose g hg hge using fun i : Fin k => fanVal_decomp (c:=c) (hu i)
  refine ⟨∏ i : Fin k, g i,
    Nat.coprime_two_right.mp (Nat.coprime_prod_left_iff.mpr
      (fun i _ => Nat.coprime_two_right.mpr (hg i))), ?_⟩
  unfold mass
  calc
    ∏ i : Fin k, W c (U i) = ∏ i : Fin k, (2 ^ fanVal c (U i) * g i) :=
      prod_congr rfl (fun i _ => hge i)
    _ = (∏ i : Fin k, 2 ^ fanVal c (U i)) * ∏ i : Fin k, g i := prod_mul_distrib
    _ = 2 ^ (∑ i : Fin k, fanVal c (U i)) * ∏ i : Fin k, g i := by
      rw [prod_pow_eq_pow_sum]

lemma primary_decomp (hf : Function.RightInverse f c) (T : Fans n r)
    (ht : ∀ i, Odd (W c (T i))) (U : Fans n k) (hu : ∀ i, 3 ≤ (U i).card) :
    ∃ u : ℕ, Odd u ∧
      2 * (testProduct c f (Setoid.ker c) ^ K * mass c (stack T U)) =
      2 ^ natVal c U * u := by
  obtain ⟨u, hodd, he⟩ := mass_decomp (c:=c) U hu
  have hoz : Odd (testProduct c f (Setoid.ker c) ^ K) :=
    Nat.coprime_two_right.mp ((odd_tests hf (show Odd 3 from ⟨1, rfl⟩)).pow_left K)
  have hot : Odd (mass c T) :=
    Nat.coprime_two_right.mp (Nat.coprime_prod_left_iff.mpr
      (fun i _ => Nat.coprime_two_right.mpr (ht i)))
  refine ⟨testProduct c f (Setoid.ker c) ^ K * (mass c T * u),
    hoz.mul (hot.mul hodd), ?_⟩
  unfold mass natVal
  rw [stack_prod T U (W c)]
  change 2 * (testProduct c f (Setoid.ker c) ^ K * (mass c T * mass c U)) = _
  rw [he, pow_add, pow_one]
  unfold mass
  ring

lemma pow_dvd_and_not_of_odd {v u : ℕ} (hu : Odd u) :
    2 ^ v ∣ 2 ^ v * u ∧ ¬ 2 ^ (v + 1) ∣ 2 ^ v * u := by
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos v)]
  rw [Nat.odd_iff] at hu
  omega

theorem exact_valuation (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2 * K ≤ b) (T : Fans n r) (ht : ∀ i, Odd (W c (T i)))
    (U : Fans n k) (hu : ∀ i, 3 ≤ (U i).card) (hlt : natVal c U < 2 * K) :
    2 ^ natVal c U ∣ connectingCount (assembled K c f T U) ∧
    ¬ 2 ^ (natVal c U + 1) ∣ connectingCount (assembled K c f T U) := by
  obtain ⟨u, hodd, he⟩ := primary_decomp (K:=K) hf T ht U hu
  have hmod := (twice_precision o h hf hb (stack T U)).of_dvd
    (Nat.pow_dvd_pow 2 (show natVal c U + 1 ≤ 2 * K by omega))
  rw [he] at hmod
  obtain ⟨hdvd, hndvd⟩ := pow_dvd_and_not_of_odd (v:=natVal c U) hodd
  constructor
  · have hmod' := hmod.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_succ (natVal c U)))
    exact Nat.modEq_zero_iff_dvd.mp (hmod'.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
  · intro hc
    exact hndvd (Nat.modEq_zero_iff_dvd.mp
      (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hc)))

theorem not_half_of_natVal_lt (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2 * K ≤ b) (T : Fans n r) (ht : ∀ i, Odd (W c (T i)))
    (U : Fans n k) (hu : ∀ i, 3 ≤ (U i).card) (hlt : natVal c U < 2 * K) :
    ¬ IsHalfConnected (assembled K c f T U) := by
  intro hc
  have hm := big_graph o K c hf T U
  have hd : 2 ^ (natVal c U + 1) ∣ connectingCount (assembled K c f T U) := by
    have h2 : 2 ^ (natVal c U + 2) ∣ 2 * connectingCount (assembled K c f T U) := by
      rw [hc]
      exact Nat.pow_dvd_pow 2 (by omega)
    rwa [pow_succ' 2 (natVal c U + 1),
      Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h2
  exact (exact_valuation o h hf hb T ht U hu hlt).2 hd

theorem half_natVal_ge (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2 * K ≤ b) (T : Fans n r) (ht : ∀ i, Odd (W c (T i)))
    (U : Fans n k) (hu : ∀ i, 3 ≤ (U i).card)
    (hc : IsHalfConnected (assembled K c f T U)) :
    2 * K ≤ natVal c U := by
  by_contra! hlt
  exact not_half_of_natVal_lt o h hf hb T ht U hu hlt hc

theorem natVal_le_exc_sum (c : Fin n → Fin 3) (U : Fans n k) :
    natVal c U ≤ 1 + k + ∑ i ∈ univ.filter (fun i => Exceptional c (U i)),
      ((U i).card - 2) := by
  unfold natVal
  have hterm (i : Fin k) :
      fanVal c (U i) ≤ 1 + if Exceptional c (U i) then (U i).card - 2 else 0 := by
    unfold fanVal
    split_ifs with he h2 <;> omega
  have hs := sum_le_sum (s:=univ) (fun i _ => hterm i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    sum_ite, sum_const_zero, add_zero] at hs
  omega

theorem half_exc_excess_ge (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2 * K ≤ b) (T : Fans n r) (ht : ∀ i, Odd (W c (T i)))
    (U : Fans n k) (hu : ∀ i, 3 ≤ (U i).card)
    (hc : IsHalfConnected (assembled K c f T U)) :
    2 * K ≤ 1 + k + ∑ i ∈ univ.filter (fun i => Exceptional c (U i)),
      ((U i).card - 2) :=
  (half_natVal_ge o h hf hb T ht U hu hc).trans (natVal_le_exc_sum c U)

/-- Even when an exceptional neighborhood is present, a single adjustable
vertex of degree strictly below `2 * K` can never yield an exact half graph. -/
theorem single_small_impossible (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2 * K ≤ b) (T : Fans n r) (ht : ∀ i, Odd (W c (T i)))
    (U : Fans n 1) (hd3 : 3 ≤ (U 0).card) (hdK : (U 0).card < 2 * K) :
    ¬ IsHalfConnected (assembled K c f T U) := by
  intro hc
  have hge := half_exc_excess_ge o h hf hb T ht U
    (fun i => by have : i = 0 := Subsingleton.elim _ _; subst i; exact hd3) hc
  have hsub : (univ.filter (fun i : Fin 1 => Exceptional c (U i))).sum
      (fun i => (U i).card - 2) ≤ (U 0).card - 2 := by
    calc
      ∑ i ∈ univ.filter (fun i : Fin 1 => Exceptional c (U i)), ((U i).card - 2)
        ≤ ∑ i : Fin 1, ((U i).card - 2) :=
          sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = (U 0).card - 2 := by simp
  omega

lemma residual_dvd_two_pow (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2 * K ≤ b) (u : Bag n) :
    (2 : ℤ) ^ K ∣ residual K c f u := by
  unfold residual
  apply dvd_sum
  intro p hp
  have hf2 := full_cost o h hf hb p (mem_erase.mp hp).1
  have hf1 := exact_division h hf hb p (mem_erase.mp hp).1
  have hmul : (2 : ℤ) ^ K * (2 : ℤ) ^ K ∣ (2 : ℤ) ^ K * (coeff K c f p / 2 ^ K) := by
    rw [← pow_add, show K + K = 2 * K by omega, Int.mul_ediv_cancel' hf1]
    exact hf2
  have hdiv : (2 : ℤ) ^ K ∣ coeff K c f p / 2 ^ K :=
    (mul_dvd_mul_iff_left (pow_ne_zero K (by decide : (2 : ℤ) ≠ 0))).mp hmul
  exact dvd_mul_of_dvd_left hdiv _

/-- When an exact half-connected graph attains the boundary valuation `natVal = 2 * K`,
the signed correction `residual` from `PanelReduction` has exact 2-adic valuation `K`. -/
theorem panel_residual_boundary (o : Fin n) (h : Wide c b) (hf : Function.RightInverse f c)
    (hb : 2 * K ≤ b) (T : Fans n r) (ht : ∀ i, Odd (W c (T i)))
    (U : Fans n k) (hu : ∀ i, 3 ≤ (U i).card) (heq : natVal c U = 2 * K)
    (hc : IsHalfConnected (assembled K c f T U)) :
    (2 : ℤ) ^ K ∣ residual K c f (freq T + freq U) ∧
    ¬ (2 : ℤ) ^ (K + 1) ∣ residual K c f (freq T + freq U) := by
  refine ⟨residual_dvd_two_pow o h hf hb (freq T + freq U), ?_⟩
  intro hres
  obtain ⟨u, hodd, hprim⟩ := primary_decomp (K:=K) hf T ht U hu
  have hgraph_ge : 2 ≤ (graph c).edgeSet.ncard := by
    have he01 : (graph c).Adj (f 0) (f 1) := by
      change c (f 0) ≠ c (f 1); rw [hf 0, hf 1]; decide
    have he12 : (graph c).Adj (f 1) (f 2) := by
      change c (f 1) ≠ c (f 2); rw [hf 1, hf 2]; decide
    have hne : s(f 0, f 1) ≠ s(f 1, f 2) := by
      intro eq
      rcases Sym2.eq_iff.mp eq with ⟨e1, _⟩ | ⟨e1, _⟩
      · have := congrArg c e1; rw [hf 0, hf 1] at this; exact absurd this (by decide)
      · have := congrArg c e1; rw [hf 0, hf 2] at this; exact absurd this (by decide)
    have hsub : ({s(f 0, f 1), s(f 1, f 2)} : Set (Sym2 (Fin n))) ⊆ (graph c).edgeSet := by
      rintro x (rfl | rfl)
      · exact (mem_edgeSet _).mpr he01
      · exact (mem_edgeSet _).mpr he12
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair hne] at hcard
  have hm : 2 * K + 2 ≤ (assembled K c f T U).edgeSet.ncard := by
    rw [assembled_size]
    have := tests_large o K c f
    omega
  have hc_dvd : (2 : ℤ) ^ (2 * K + 1) ∣ (connectingCount (assembled K c f T U) : ℤ) := by
    have h2 : 2 ^ (2 * K + 2) ∣ 2 * connectingCount (assembled K c f T U) := by
      rw [hc]; exact Nat.pow_dvd_pow 2 hm
    rw [pow_succ' 2 (2 * K + 1), Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h2
    exact_mod_cast h2
  rw [evaluate o h hf hb T U] at hc_dvd
  have hterm_eq : 2 * (testProduct c f (Setoid.ker c) : ℤ) ^ K *
      monomial (Setoid.ker c) (freq T + freq U) =
      (2 : ℤ) ^ (2 * K) * (u : ℤ) := by
    have hnat : 2 * (testProduct c f (Setoid.ker c) ^ K * mass c (stack T U)) =
        2 ^ (2 * K) * u := heq ▸ hprim
    have hm_eq : monomial (Setoid.ker c) (freq T + freq U) = (mass c (stack T U) : ℤ) := by
      unfold monomial mass W
      rw [← freq_stack, Nat.cast_prod, aggregate_prod (stack T U) (fun S => (weight (Setoid.ker c) S : ℤ))]
    rw [hm_eq, mul_assoc]
    exact_mod_cast hnat
  unfold value at hc_dvd
  rw [hterm_eq] at hc_dvd
  have hres2 : (2 : ℤ) ^ (2 * K + 1) ∣ (2 : ℤ) ^ K * residual K c f (freq T + freq U) := by
    rw [show 2 * K + 1 = K + (K + 1) by omega, pow_add]
    exact mul_dvd_mul (dvd_refl _) hres
  have hprim_dvd : (2 : ℤ) ^ (2 * K + 1) ∣ (2 : ℤ) ^ (2 * K) * (u : ℤ) :=
    (dvd_add_left hres2).mp hc_dvd
  have hprim_nat : 2 ^ (2 * K + 1) ∣ 2 ^ (2 * K) * u := by exact_mod_cast hprim_dvd
  exact (pow_dvd_and_not_of_odd (v:=2 * K) hodd).2 hprim_nat

#print axioms exact_valuation
#print axioms not_half_of_natVal_lt
#print axioms half_natVal_ge
#print axioms half_exc_excess_ge
#print axioms single_small_impossible
#print axioms residual_dvd_two_pow
#print axioms panel_residual_boundary
end OMA.S_half_connected_spanning_subgraphs.Tests
