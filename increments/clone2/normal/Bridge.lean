import normal.Minimax
import duality.Phase
import Mathlib.LinearAlgebra.Lagrange

/-! Bridge connecting `normal/Minimax` with `duality/Phase` via Lagrange
    coordinates on `[-2, 2]`: when a convex physical family contains the cycle
    law and every phase flag, occupied-point majorants, matching quadrature,
    adaptive interval majorants, common polynomial majorants, canonical root
    parameters, Vieta parameters, and `(n/2 + 1)`-instance tests are all
    equivalent in every degree `k = n + 2`. -/
noncomputable section
namespace Clone2.Normal
open Polynomial Set Clone2.Duality

abbrev Pt := Clone2.Duality.Phase.Point

def liftLaw (μ : Clone2.Duality.Law Pt) : Clone2.Normal.Law :=
  μ.mapDomain Subtype.val

def lowerLaw (μ : Clone2.Normal.Law) : Clone2.Duality.Law Pt :=
  μ.comapDomain Subtype.val (Subtype.val_injective.injOn)

theorem evalLaw_liftLaw (μ : Clone2.Duality.Law Pt) (g : ℝ → ℝ) :
    evalLaw (liftLaw μ) g = Clone2.Duality.lin (fun x : Pt => g x.val) μ := by
  unfold evalLaw liftLaw Clone2.Duality.lin
  rw [Finsupp.linearCombination_apply]
  change (μ.mapDomain Subtype.val).sum (fun x w => w * g x) = μ.sum (fun x w => w • g x.val)
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp [smul_eq_mul]

theorem validLaw_liftLaw {μ : Clone2.Duality.Law Pt} (hμ : positive μ) :
    validLaw (liftLaw μ) := by
  constructor
  · intro x
    by_cases hx : x ∈ Icc (-2 : ℝ) 2
    · have : liftLaw μ x = μ ⟨x, hx⟩ := by
        unfold liftLaw
        exact Finsupp.mapDomain_apply Subtype.val_injective μ ⟨x, hx⟩
      rw [this]; exact hμ ⟨x, hx⟩
    · have : liftLaw μ x = 0 := by
        unfold liftLaw
        exact Finsupp.mapDomain_of_notMem_range μ x (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hx hy)
      rw [this]
  · intro x hx
    rw [Finsupp.mem_support_iff] at hx
    by_contra hnot
    have : liftLaw μ x = 0 := by
      unfold liftLaw
      exact Finsupp.mapDomain_of_notMem_range μ x (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hnot hy)
    exact hx this

def liftSet (S : Set (Datum Pt)) : Set (Clone2.Normal.Law × ℝ) :=
  (fun z : Datum Pt => (liftLaw z.1, z.2)) '' S

theorem liftSet_convex {S : Set (Datum Pt)} (hc : Convex ℝ S) : Convex ℝ (liftSet S) := by
  let L : Datum Pt →ₗ[ℝ] (Clone2.Normal.Law × ℝ) :=
    { toFun := fun z => (liftLaw z.1, z.2)
      map_add' := fun z₁ z₂ => by
        ext <;> simp [liftLaw, Finsupp.mapDomain_add]
      map_smul' := fun c z => by
        ext <;> simp [liftLaw, Finsupp.mapDomain_smul] }
  exact hc.linear_image L

/-! Equispaced nodes and Lagrange basis on `[-2, 2]` for degree `k = n + 2`. -/

def node (k : ℕ) (i : Fin (k + 1)) : Pt :=
  ⟨-2 + (4 * (i.val : ℝ)) / (k : ℝ), by
    have hk : (0 : ℝ) < k ∨ k = 0 := by
      by_cases h : k = 0
      · right; exact h
      · left; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    rcases hk with hk | rfl
    · constructor
      · have : 0 ≤ 4 * (i.val : ℝ) / k := by positivity
        linarith
      · have hi : (i.val : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        have : 4 * (i.val : ℝ) / k ≤ 4 := (div_le_iff₀ hk).mpr (by linarith)
        linarith
    · simp⟩

theorem node_injective {k : ℕ} (hk : 0 < k) : Function.Injective (fun i : Fin (k + 1) => (node k i).val) := by
  intro i j h
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp only [node] at h
  have h1 : (i.val : ℝ) = (j.val : ℝ) := by
    have h2 : 4 * (i.val : ℝ) / k = 4 * (j.val : ℝ) / k := by linarith
    have h3 : 4 * (i.val : ℝ) = 4 * (j.val : ℝ) := (div_left_inj' hk'.ne').mp h2
    linarith
  exact Fin.ext (Nat.cast_injective h1)

def lagPoly (k : ℕ) (i : Fin (k + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ (fun j : Fin (k + 1) => (node k j).val) i

def lagVec (k : ℕ) (x : Pt) : Vec (k + 1) :=
  fun i => (lagPoly k i).eval x.val

theorem lagVec_coordinates {k : ℕ} (hk : 0 < k) : coordinates (lagVec k) := by
  intro i
  refine ⟨node k i, ?_⟩
  ext j
  simp only [lagVec, lagPoly, Pi.single_apply]
  have hinj : Set.InjOn (fun t : Fin (k + 1) => (node k t).val) ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))) :=
    (node_injective hk).injOn
  by_cases h : j = i
  · subst h
    simp [Lagrange.eval_basis_self hinj (Finset.mem_univ j)]
  · simp only [h, ↓reduceIte]
    exact Lagrange.eval_basis_of_ne (F := ℝ) (s := Finset.univ)
      (v := fun t : Fin (k + 1) => (node k t).val) h (Finset.mem_univ i)

theorem lagPoly_natDegree_le {k : ℕ} (hk : 0 < k) (i : Fin (k + 1)) :
    (lagPoly k i).natDegree ≤ k := by
  have hinj : Set.InjOn (fun t : Fin (k + 1) => (node k t).val) ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))) :=
    (node_injective hk).injOn
  have h := Lagrange.degree_basis hinj (Finset.mem_univ i)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hle : (lagPoly k i).degree ≤ (k : WithBot ℕ) := by
    rw [lagPoly, h]; exact le_of_eq (by simp)
  exact natDegree_le_of_degree_le hle

theorem poly_of_linear {k : ℕ} (hk : 0 < k) (φ : Vec (k + 1) →ₗ[ℝ] ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ ∀ x : Pt, p.eval x.val = φ (lagVec k x) := by
  let p : ℝ[X] := ∑ i : Fin (k + 1), C (φ (Pi.single i 1)) * lagPoly k i
  refine ⟨p, ?_, fun x => ?_⟩
  · refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (natDegree_C_mul_le _ _).trans (lagPoly_natDegree_le hk i)
  · simp only [p, eval_finsetSum, eval_mul, eval_C]
    have hvec : lagVec k x = ∑ i : Fin (k + 1), (lagVec k x i) • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_rhs => rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl

theorem linear_of_poly {k : ℕ} (hk : 0 < k) {p : ℝ[X]} (hd : p.natDegree ≤ k) :
    ∃ φ : Vec (k + 1) →ₗ[ℝ] ℝ, ∀ x : Pt, φ (lagVec k x) = p.eval x.val := by
  let φ : Vec (k + 1) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i : Fin (k + 1), v i * p.eval (node k i).val
      map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.mul_sum, mul_assoc] }
  refine ⟨φ, fun x => ?_⟩
  have hinj : Set.InjOn (fun t : Fin (k + 1) => (node k t).val) ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))) :=
    (node_injective hk).injOn
  have hdeg : p.degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le hd)
  have heq := Lagrange.eq_interpolate hinj hdeg
  have := congrArg (eval x.val) heq.symm
  simpa [φ, lagVec, lagPoly, Lagrange.interpolate_apply, eval_finsetSum, mul_comm] using this

theorem matching_moments_iff_lag {k : ℕ} (hk : 0 < k) (μ ν : Clone2.Duality.Law Pt) :
    lin (lagVec k) μ = lin (lagVec k) ν ↔
      ∀ j : Fin (k + 1),
        lin (fun x : Pt => x.val ^ j.val) μ = lin (fun x : Pt => x.val ^ j.val) ν := by
  constructor
  · intro he j
    obtain ⟨φ, hφ⟩ := linear_of_poly hk (p := X ^ j.val) (by rw [natDegree_X_pow]; omega)
    have hmap (η : Clone2.Duality.Law Pt) :
        lin (fun x : Pt => x.val ^ j.val) η = φ (lin (lagVec k) η) := by
      simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := hφ x
      simp only [eval_pow, eval_X] at this
      rw [this]
    rw [hmap μ, hmap ν, he]
  · intro hm
    ext i
    have hcoeff (η : Clone2.Duality.Law Pt) :
        lin (lagVec k) η i =
          ∑ j : Fin (k + 1), (lagPoly k i).coeff j.val *
            lin (fun x : Pt => x.val ^ j.val) η := by
      simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hp : (lagPoly k i).eval x.val =
          ∑ j : Fin (k + 1), (lagPoly k i).coeff j.val * x.val ^ j.val := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le (lagPoly_natDegree_le hk i)),
            Fin.sum_univ_eq_sum_range (fun j => (lagPoly k i).coeff j * x.val ^ j)]
      calc η x * lagVec k x i
          = η x * ∑ j : Fin (k + 1), (lagPoly k i).coeff j.val * x.val ^ j.val := by
            rw [← hp]; rfl
        _ = ∑ j : Fin (k + 1), (lagPoly k i).coeff j.val * (η x * x.val ^ j.val) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
    rw [hcoeff μ, hcoeff ν]
    exact Finset.sum_congr rfl fun j _ => by rw [hm j]

def zCycPt (s : ℝ) : Datum Pt :=
  (Finsupp.single ⟨2, by norm_num⟩ (32 / 3) +
   Finsupp.single ⟨-1, by norm_num⟩ (16 / 3), s - 1)

theorem lift_zCycPt (s : ℝ) : (liftLaw (zCycPt s).1, (zCycPt s).2) = zCyc s := by
  simp [zCycPt, zCyc, liftLaw, Finsupp.mapDomain_add, Finsupp.mapDomain_single]

theorem all_degree_with_duality {s : ℝ} (hs : 2 < s)
    (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) (n : ℕ)
    {S : Set (Datum Pt)} (hconv : Convex ℝ S) (hpos : ∀ z ∈ S, positive z.1)
    (hcyc_mem : zCycPt s ∈ S)
    (hphase : ∀ x : Pt, (Phase.law x, s) ∈ S) :
    let k := n + 2
    let global := ∃ p : ℝ[X], p.natDegree ≤ k ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      ∀ z ∈ S, lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2
    (global ↔ ∃ c : Fin (n / 2) → ℝ, (∀ i, c i ∈ Icc (s - 2) (s + 2)) ∧
        ∀ z ∈ S, lin (fun x : Pt => canonEval s n c x.val) z.1 ≤ z.2) ∧
    (global ↔ ∃ a ∈ vietaBox (s - 2) (s + 2) (n / 2),
        ∀ z ∈ S, lin (fun x : Pt => polyEval s n a x.val) z.1 ≤ z.2) ∧
    (global ↔ ∀ z ∈ S, ∃ p : ℝ[X], p.natDegree ≤ k ∧
        (∀ x ∈ z.1.support, 1 / (s - x.val) ≤ p.eval x.val) ∧
        lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2) ∧
    (global ↔ ∀ z ∈ S, ∀ ν : Clone2.Duality.Law Pt, positive ν →
        (∀ j : Fin (k + 1),
          lin (fun x : Pt => x.val ^ j.val) ν = lin (fun x : Pt => x.val ^ j.val) z.1) →
        lin (Phase.inverse s) ν ≤ z.2) ∧
    (global ↔ ∀ (V : Finset S), V.card ≤ n / 2 + 1 →
        ∃ p : ℝ[X], p.natDegree ≤ k ∧
          (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
          pass s (p.comp (C s - X)) ∧
          ∀ z ∈ V, lin (fun x : Pt => p.eval x.val) z.val.1 ≤ z.val.2) := by
  have hk : 0 < n + 2 := by omega
  have hsd := Phase.schur_duality (lagVec_coordinates hk) hs S hconv hpos hphase
  have hglob_iff :
      (∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        ∀ z ∈ S, lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2) ↔
      globalTest (lagVec (n + 2)) (Phase.inverse s) S := by
    constructor
    · rintro ⟨p, hd, hdom, hb⟩
      obtain ⟨φ, hφ⟩ := linear_of_poly hk hd
      refine ⟨φ, fun x => by rw [hφ x]; exact hdom x.val x.property, fun z hz => ?_⟩
      have heq : φ (lin (lagVec (n + 2)) z.1) = lin (fun x : Pt => p.eval x.val) z.1 := by
        simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
          smul_eq_mul, hφ]
      rw [heq]; exact hb z hz
    · rintro ⟨φ, hdom, hb⟩
      obtain ⟨p, hd, hφ⟩ := poly_of_linear hk φ
      refine ⟨p, hd, fun x hx => by rw [hφ ⟨x, hx⟩]; exact hdom ⟨x, hx⟩, fun z hz => ?_⟩
      have heq : lin (fun x : Pt => p.eval x.val) z.1 = φ (lin (lagVec (n + 2)) z.1) := by
        simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
          smul_eq_mul, hφ]
      rw [heq]; exact hb z hz
  have hloc_iff :
      localTest (lagVec (n + 2)) (Phase.inverse s) S ↔
      ∀ z ∈ S, ∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ z.1.support, 1 / (s - x.val) ≤ p.eval x.val) ∧
        lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2 := by
    constructor
    · intro h z hz
      obtain ⟨φ, hdom, hb⟩ := h z hz
      obtain ⟨p, hd, hφ⟩ := poly_of_linear hk φ
      refine ⟨p, hd, fun x hx => by rw [hφ x]; exact hdom x hx, ?_⟩
      have heq : lin (fun x : Pt => p.eval x.val) z.1 = φ (lin (lagVec (n + 2)) z.1) := by
        simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
          smul_eq_mul, hφ]
      rw [heq]; exact hb
    · intro h z hz
      obtain ⟨p, hd, hdom, hb⟩ := h z hz
      obtain ⟨φ, hφ⟩ := linear_of_poly hk hd
      refine ⟨φ, fun x hx => by rw [hφ x]; exact hdom x hx, ?_⟩
      have heq : φ (lin (lagVec (n + 2)) z.1) = lin (fun x : Pt => p.eval x.val) z.1 := by
        simp only [lin, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
          smul_eq_mul, hφ]
      rw [heq]; exact hb
  have hquad_iff :
      quadrature (lagVec (n + 2)) (Phase.inverse s) S ↔
      ∀ z ∈ S, ∀ ν : Clone2.Duality.Law Pt, positive ν →
        (∀ j : Fin (n + 2 + 1),
          lin (fun x : Pt => x.val ^ j.val) ν = lin (fun x : Pt => x.val ^ j.val) z.1) →
        lin (Phase.inverse s) ν ≤ z.2 := by
    unfold quadrature
    refine forall₂_congr fun z _ => forall_congr' fun ν => imp_congr_right fun _ => ?_
    rw [matching_moments_iff_lag hk ν z.1]
  have hvalidL : ∀ z ∈ liftSet S, validLaw z.1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact validLaw_liftLaw (hpos z hz)
  have hcycL : zCyc s ∈ liftSet S := ⟨zCycPt s, hcyc_mem, lift_zCycPt s⟩
  have hnorm := all_degree_equivalence hs hc n (liftSet_convex hconv) hvalidL hcycL
  have hglobL :
      (∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        ∀ z ∈ liftSet S, evalLaw z.1 (fun x => p.eval x) ≤ z.2) ↔
      (∃ p : ℝ[X], p.natDegree ≤ n + 2 ∧
        (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
        ∀ z ∈ S, lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2) := by
    constructor
    · rintro ⟨p, hd, hdom, hb⟩
      refine ⟨p, hd, hdom, fun z hz => ?_⟩
      have := hb (liftLaw z.1, z.2) ⟨z, hz, rfl⟩
      rwa [evalLaw_liftLaw] at this
    · rintro ⟨p, hd, hdom, hb⟩
      refine ⟨p, hd, hdom, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [evalLaw_liftLaw]; exact hb z hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hglobL, hnorm.1]
    constructor
    · rintro ⟨c, hcm, hb⟩
      exact ⟨c, hcm, fun z hz => by
        have := hb (liftLaw z.1, z.2) ⟨z, hz, rfl⟩
        rwa [evalLaw_liftLaw] at this⟩
    · rintro ⟨c, hcm, hb⟩
      exact ⟨c, hcm, by rintro _ ⟨z, hz, rfl⟩; rw [evalLaw_liftLaw]; exact hb z hz⟩
  · rw [← hglobL, hnorm.2.1]
    constructor
    · rintro ⟨a, ha, hb⟩
      refine ⟨a, ha, fun z hz => ?_⟩
      have := hb (liftLaw z.1, z.2) ⟨z, hz, rfl⟩
      unfold price at this; rw [evalLaw_liftLaw] at this; linarith
    · rintro ⟨a, ha, hb⟩
      refine ⟨a, ha, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      unfold price; rw [evalLaw_liftLaw]; linarith [hb z hz]
  · rw [hglob_iff, ← hsd.1, hloc_iff]
  · rw [hglob_iff, hsd.2, hquad_iff]
  · rw [← hglobL, hnorm.2.2.2]
    constructor
    · intro h V hVcard
      classical
      let W : Finset (liftSet S) := V.image fun z => ⟨(liftLaw z.val.1, z.val.2), ⟨z.val, z.property, rfl⟩⟩
      have hWcard : W.card ≤ n / 2 + 1 := Finset.card_image_le.trans hVcard
      obtain ⟨p, hd, hdom, hpass, hpW⟩ := h W hWcard
      refine ⟨p, hd, hdom, hpass, fun z hz => ?_⟩
      have hm : (⟨(liftLaw z.val.1, z.val.2), ⟨z.val, z.property, rfl⟩⟩ : liftSet S) ∈ W :=
        Finset.mem_image.mpr ⟨z, hz, rfl⟩
      have := hpW _ hm
      rwa [evalLaw_liftLaw] at this
    · intro h W hWcard
      classical
      let f : liftSet S → S := fun w => ⟨w.property.choose, w.property.choose_spec.1⟩
      let V : Finset S := W.image f
      have hVcard : V.card ≤ n / 2 + 1 := Finset.card_image_le.trans hWcard
      obtain ⟨p, hd, hdom, hpass, hpV⟩ := h V hVcard
      refine ⟨p, hd, hdom, hpass, fun w hw => ?_⟩
      have hfw : f w ∈ V := Finset.mem_image.mpr ⟨w, hw, rfl⟩
      have heq : (liftLaw (f w).val.1, (f w).val.2) = w.val := w.property.choose_spec.2
      have := hpV (f w) hfw
      rw [← heq, evalLaw_liftLaw]
      exact this

end Clone2.Normal
