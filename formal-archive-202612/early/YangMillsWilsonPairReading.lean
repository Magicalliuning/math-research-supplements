import YangMillsReplicaTags

/-! Exact finite-lattice pair reading with the time and volume parameters fixed
throughout. The two configuration sums are evaluated on the same Wilson field. -/
namespace YangMillsWilsonPairReading

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory
open scoped BigOperators Topology

noncomputable section
variable {g : GaugeGroup} {m n : ℕ}

abbrev Lattice (C : WilsonFamily g) (N p : ℕ) := Site (C.period p * C.denominator N)
abbrev Config (C : WilsonFamily g) (N p : ℕ) := Configuration g (C.period p * C.denominator N)

def grid (C : WilsonFamily g) (N p : ℕ) (x : Fin n → Lattice C N p) : Points n :=
  WithLp.toLp 2 fun i => C.place N p (x i)

def word (C : WilsonFamily g) (N p : ℕ) (v : Fin n → C.Token)
    (x : Fin n → Lattice C N p) (U : Config C N p) : ℂ :=
  ∏ i, C.insertion N p (v i) (x i) U

/-- A finite per-configuration sum, with one four-dimensional volume per insertion. -/
def reading (C : WilsonFamily g) (N p : ℕ) (v : Fin n → C.Token)
    (f : (Fin n → Lattice C N p) → ℂ) (U : Config C N p) : ℂ :=
  (C.mesh N : ℂ)^(4*n) * ∑ x, f x * word C N p v x U

theorem word_append (C : WilsonFamily g) (N p : ℕ) (v : Fin m → C.Token) (w : Fin n → C.Token)
    (x : Fin m → Lattice C N p) (y : Fin n → Lattice C N p) (U : Config C N p) :
    word C N p (Fin.append v w) (Fin.append x y) U = word C N p v x U * word C N p w y U := by
  unfold word
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem reading_continuous (C : WilsonFamily g) (N p : ℕ) (v : Fin n → C.Token)
    (h : ∀ i x, Continuous (C.insertion N p (v i) x))
    (f : (Fin n → Lattice C N p) → ℂ) : Continuous (reading C N p v f) := by
  apply Continuous.const_mul
  exact continuous_finsetSum _ fun x _ => (continuous_finsetProd _ fun i _ => h i (x i)).const_mul _

/-- Only equality on the finite site tuples is needed for the factorization. -/
theorem reading_append (C : WilsonFamily g) (N p : ℕ) (v : Fin m → C.Token) (w : Fin n → C.Token)
    (f : (Fin m → Lattice C N p) → ℂ) (h : (Fin n → Lattice C N p) → ℂ)
    (b : (Fin (m+n) → Lattice C N p) → ℂ)
    (hb : ∀ x y, b (Fin.append x y) = f x * h y) (U : Config C N p) :
    reading C N p (Fin.append v w) b U = reading C N p v f U * reading C N p w h U := by
  classical
  let a := fun x : Fin (m+n) → Lattice C N p => b x * word C N p (Fin.append v w) x U
  have split : (∑ x, a x) =
      (∑ x, f x * word C N p v x U) * ∑ y, h y * word C N p w y U := by
    rw [← Equiv.sum_comp (Fin.appendEquiv (α := Lattice C N p) m n) a, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    change b (Fin.append x y) * word C N p (Fin.append v w) (Fin.append x y) U = _
    rw [hb,word_append]
    ring
  unfold reading
  rw [show 4*(m+n)=4*m+4*n from Nat.mul_add .., pow_add]
  change _ * (∑ x, a x) = _
  rw [split]
  ring

/-- Interchanging the finite site sum with the original Wilson expectation. -/
theorem smear_eq_reading (C : WilsonFamily g) (N p : ℕ) (v : Fin n → C.Token)
    (t : WilsonFamily.SeparatedTest n) (hβ : 0 ≤ C.beta N p)
    (h : ∀ i x, Continuous (C.insertion N p (v i) x)) :
    C.smear N p v t = ∫ U, reading C N p v (fun x => t (grid C N p x)) U
      ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar := by
  let μ := wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar
  have hi (x : Fin n → Lattice C N p) :
      Integrable (fun U => t (grid C N p x) * word C N p v x U) μ :=
    YangMillsReplica.finite_continuous_integrable C hβ
      ((continuous_finsetProd _ fun i _ => h i (x i)).const_mul _)
  change _ = ∫ U, (C.mesh N : ℂ)^(4*n) * ∑ x, t (grid C N p x) * word C N p v x U ∂μ
  rw [integral_const_mul,integral_finsetSum _ (fun x _ => hi x)]
  simp_rw [integral_const_mul]
  rfl

/-- The site smear of a factorized joint test is exactly the expectation of the
product of both configuration readings. Either arity may be zero. -/
theorem pair_smear (C : WilsonFamily g) (N p : ℕ) (v : Fin m → C.Token) (w : Fin n → C.Token)
    (t : WilsonFamily.SeparatedTest (m+n)) (hβ : 0 ≤ C.beta N p)
    (hc : ∀ i x, Continuous (C.insertion N p (Fin.append v w i) x))
    (f : (Fin m → Lattice C N p) → ℂ) (h : (Fin n → Lattice C N p) → ℂ)
    (ht : ∀ x y, t (grid C N p (Fin.append x y)) = f x * h y) :
    C.smear N p (Fin.append v w) t =
      ∫ U, reading C N p v f U * reading C N p w h U
      ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar := by
  rw [smear_eq_reading C N p (Fin.append v w) t hβ hc]
  exact integral_congr_ae (ae_of_all _ fun U => reading_append C N p v w f h _ ht U)

/-- Put continuum-coordinate profiles on both halves and retain the public grid map. -/
theorem pair_smear_profiles {C : WilsonFamily g} (R : WilsonRegularity C) (N p : ℕ)
    (v : Fin m → C.Token) (w : Fin n → C.Token) (F : Points m → ℂ) (G : Points n → ℂ)
    (t : WilsonFamily.SeparatedTest (m+n)) (hβ : 0 ≤ C.beta N p)
    (ht : ∀ x y, t (grid C N p (Fin.append x y)) = F (grid C N p x) * G (grid C N p y)) :
    C.smear N p (Fin.append v w) t =
      ∫ U, reading C N p v (fun x => F (grid C N p x)) U *
        reading C N p w (fun y => G (grid C N p y)) U
      ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar :=
  pair_smear C N p v w t hβ (fun i x => R.continuous N p (Fin.append v w i) x) _ _ ht

end
end YangMillsWilsonPairReading

