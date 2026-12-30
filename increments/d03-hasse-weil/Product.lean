import Tate
import Incomplete
import FieldTransportPureCheck
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.EulerProduct
import Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places

/-!
# Euler product from the bounded reciprocal roots of the local polynomials

This file uses the Euler estimates of constantterm/gln (Apache-2.0).
The norm estimates and passage from finite products adapt the argument in
Functoriality/SmallRank/EllipticCurves/TotallyRealModularity/GoodModelTransport.
We instead factor each actual local polynomial using the reciprocal roots
in FontaineMazurTheory.Elliptic, padding by zeros to handle degrees 0 and 1.
-/

namespace TwoPrime

open NumberField IsDedekindDomain Polynomial ArithmeticFunction Filter
open FontaineMazurTheory.Elliptic TotallyRealModularity.HasseBoundPowerSeries

variable {K : Type} [Field K] [NumberField K]
local notation "Place" => HeightOneSpectrum (𝓞 K)

theorem padded_roots (W : WeierstrassCurve K) [W.IsElliptic] (v : Place) :
    ∃ a b : ℂ, ‖a‖ ≤ Real.sqrt (Ideal.absNorm v.asIdeal) ∧
      ‖b‖ ≤ Real.sqrt (Ideal.absNorm v.asIdeal) ∧
      (factor W v).map (Int.castRingHom ℂ) = (1 - C a * X) * (1 - C b * X) := by
  let M := eigenvalues W v
  let T := M + Multiset.replicate (2 - M.card) 0
  have hcard : T.card = 2 := by
    have hle : M.card ≤ 2 := card_eigenvalues_le W v
    unfold T
    rw [Multiset.card_add, Multiset.card_replicate]
    omega
  have hnorm (a : ℂ) (ha : a ∈ T) : ‖a‖ ≤ Real.sqrt (Ideal.absNorm v.asIdeal) := by
    rcases Multiset.mem_add.mp ha with h | h
    · exact norm_eigenvalue_le W v a h
    · have heq := (Multiset.mem_replicate.mp h).2
      simp [heq]
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hcard
  refine ⟨a, b, hnorm a (by rw [hab]; simp), hnorm b (by rw [hab]; simp), ?_⟩
  rw [map_factor]
  calc
    _ = (T.map fun x => 1 - C x * X).prod := by simp [T, M]
    _ = _ := by rw [hab]; simp

theorem factor_series (p : ℤ[X]) (a b : ℂ)
    (h0 : p.coeff 0 = 1) (h : p.map (Int.castRingHom ℂ) = (1 - C a * X) * (1 - C b * X)) :
    (PowerSeries.invOfUnit (p : PowerSeries ℤ) 1).map (Int.castRingHom ℂ) = geo a * geo b := by
  have hp := congrArg (PowerSeries.map (Int.castRingHom ℂ))
    (PowerSeries.invOfUnit_mul (p : PowerSeries ℤ) 1 (by simpa using h0))
  rw [_root_.map_mul, _root_.map_one, ← Polynomial.polynomial_map_coe, h,
    Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C,
    Polynomial.coe_X] at hp
  have hg : (geo a * geo b) * ((1 - PowerSeries.C a * PowerSeries.X) *
      (1 - PowerSeries.C b * PowerSeries.X)) = 1 := by
    rw [mul_mul_mul_comm, geo_mul, geo_mul, one_mul]
  exact left_inv_eq_right_inv hp ((mul_comm _ _).trans hg)

theorem cast_local {q : ℕ} (hq : 1 < q) (P : PowerSeries ℤ) :
    ((ofPowerSeries q P : ArithmeticFunction ℤ) : ComplexArithmeticFunction) =
      ofPowerSeries q (P.map (Int.castRingHom ℂ)) := by
  ext n
  by_cases h : ∃ i, q ^ i = n
  · obtain ⟨i, rfl⟩ := h
    simp [ofPowerSeries_apply_pow hq]
  · simp [intCoe_apply, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ h]

theorem cast_product {ι : Type} (f : ι → ArithmeticFunction ℤ) (T : Finset ι) :
    ((∏ i ∈ T, f i : ArithmeticFunction ℤ) : ComplexArithmeticFunction) =
      ∏ i ∈ T, (f i : ComplexArithmeticFunction) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i S h ih => rw [Finset.prod_insert h, Finset.prod_insert h, intCoe_mul, ih]

theorem euler_description (W : WeierstrassCurve K) [W.IsElliptic] :
    EulerDescription W (denominator W) := by
  classical
  choose a b ha hb hab using padded_roots W
  let q (v : Place) := Ideal.absNorm v.asIdeal
  have hq (v : Place) : 1 < q v := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq' (v : Place) : (2 : ℝ) ≤ q v := by exact_mod_cast (show 2 ≤ q v from hq v)
  have hw (v : Place) (s : ℂ) : denominator W v s =
      (1 - a v * (q v : ℂ) ^ (-s)) * (1 - b v * (q v : ℂ) ^ (-s)) := by
    change aeval ((q v : ℂ) ^ (-s)) (factor W v) = _
    rw [← Polynomial.eval_map_algebraMap, Subsingleton.elim (algebraMap ℤ ℂ) (Int.castRingHom ℂ),
      hab v]
    simp
  refine ⟨fun v => ⟨a v, b v, ha v, hb v, hw v⟩, fun s hs => ?_⟩
  let P (v : Place) := (W.baseChange (v.adicCompletion K)).localPowerSeries
      (v.adicCompletionIntegers K)
  have ps (v : Place) : (P v).map (Int.castRingHom ℂ) = geo (a v) * geo (b v) := by
    apply factor_series (factor W v) _ _ _ (hab v)
    unfold FontaineMazurTheory.Elliptic.factor WeierstrassCurve.localPolynomial
    split_ifs <;> simp
  have eq : W.LFunction = eulerProduct (fun v => ofPowerSeries (q v) (P v)) := by
    simp only [WeierstrassCurve.LFunction, WeierstrassCurve.localEulerFactor,
      HasseWeilBridge.card_residueField_adicCompletionIntegers_eq_absNorm, q, P]
  let u (v : Place) := (q v : ℝ) ^ (-(s.re - 1/2))
  have hu (v : Place) : u v ≤ 1/2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (z := -1) (by linarith [hq' v]) (by linarith)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ two_pos (hq' v)
  have bound (v : Place) (x : ℂ) (hx : ‖x‖ ≤ Real.sqrt (q v)) :
      ‖x * (q v : ℂ) ^ (-s)‖ ≤ u v := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt (hq v)), Complex.neg_re]
    refine (mul_le_mul_of_nonneg_right hx (by positivity)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith [hq' v])]
    unfold u
    congr 1
    ring
  have su : Summable u :=
    (DirichletSeriesPositivity.ideal_summable K (s := s.re - 1/2) (by linarith)).comp_injective
      (i := fun v : Place => v.asIdeal) (fun _ _ h => HeightOneSpectrum.ext h)
  have : Northcott q := ⟨fun n => (Ideal.finite_setOfPred_absNorm_le n).preimage
    (f := fun v : Place => v.asIdeal) fun _ _ _ _ h => HeightOneSpectrum.ext h⟩
  have ba (v : Place) := bd_geo (hq v) (bound v _ (ha v)) (hu v)
  have bb (v : Place) := bd_geo (hq v) (bound v _ (hb v)) (hu v)
  have prod := hasProd_euler (s := s)
    (F := fun v => ofPowerSeries (q v) (geo (a v)) * ofPowerSeries (q v) (geo (b v)))
    (fun v => ((ba v).mul_sub (bb v)).mono (d := 6 * u v) (by nlinarith [hu v, (ba v).nn]))
    (su.mul_left 6) (W.LFunction : ComplexArithmeticFunction) (fun n => by
      filter_upwards [tendsTo_eulerProduct_ofPowerSeries q P
        (fun v => by simp [P, WeierstrassCurve.localPowerSeries]) n] with T hT
      rw [intCoe_apply, eq, ← hT, ← intCoe_apply, cast_product]
      simp only [cast_local (hq _), ps, map_mul])
  refine HasProd.congr_fun (prod : HasProd _ (W.LSeries s)) fun v => ?_
  rw [hw, LSeries_mul' (ba v).of_sub.sm (bb v).of_sub.sm,
    LSeries_geometric_factor (hq v) (by linarith [hu v, bound v _ (ha v)]),
    LSeries_geometric_factor (hq v) (by linarith [hu v, bound v _ (hb v)]), mul_inv]

theorem euler_product (W : WeierstrassCurve K) [W.IsElliptic] (s : ℂ) (hs : 3/2 < s.re) :
    HasProd (fun v => (denominator W v s)⁻¹) (W.LSeries s) :=
  (euler_description W).2 s hs

theorem meromorphic_of_global (hw : FontaineMazurTheory.HasseWeilWithTrueFactors)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = W.LSeries s := by
  obtain ⟨d⟩ := tate_data W 2
  exact meromorphic_of_good hw d (denominator_diff W) (euler_product W)

end TwoPrime

#print axioms TwoPrime.euler_description
#print axioms TwoPrime.euler_product
#print axioms TwoPrime.meromorphic_of_global
