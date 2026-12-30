import AreaShear

/-! From a single phase rotation on the parameter domain one obtains
every admissible divisor window. Multiplicity of image phases is allowed. -/
noncomputable section
open MeasureTheory Set Finset
open scoped ComplexConjugate
open OMA.S_finance_convex_body_complete_mixability
namespace AreaChart

def chart (f : ℂ → ℂ) (z : ℂ) : ℂ := z + conj (f z)

variable {q m : ℕ} {r : ℂ} {D : Set ℂ} {f : ℂ → ℂ}

structure Phase (D : Set ℂ) (f : ℂ → ℂ) (r : ℂ) (q m : ℕ) : Prop where
  primitive : IsPrimitiveRoot r q
  sq : Complex.normSq r = 1
  keeps : ∀ z ∈ D, r*z ∈ D
  eigen : ∀ z ∈ D, f (r*z) = r^m * f z

lemma Phase.iterate (h : Phase D f r q m) (j : ℕ) (z : ℂ) (hz : z ∈ D) :
    r^j * z ∈ D ∧ f (r^j * z) = (r^m)^j * f z := by
  induction j with
  | zero => simp [hz]
  | succ j ih =>
    rw [pow_succ',pow_succ' (r^m),mul_assoc,mul_assoc]
    exact ⟨h.keeps _ ih.1,by rw [h.eigen _ ih.1,ih.2]⟩

lemma Phase.bijective (h : Phase D f r q m) (j : ℕ) (hj : j ≤ q) :
    Set.BijOn (fun z => r^j * z) D D := by
  have he (k l : ℕ) (heq : k+l=q) (z : ℂ) : r^k * (r^l * z) = z := by
    rw [← mul_assoc,← pow_add,heq,h.primitive.pow_eq_one,one_mul]
  exact ⟨fun z hz => (h.iterate j z hz).1,
    fun x _ y _ hxy => by
      simpa only [Function.comp_def,he (q-j) j (by omega)] using
        congrArg (fun z => r^(q-j) * z) hxy,
    fun z hz => ⟨_,(h.iterate (q-j) z hz).1,he j (q-j) (by omega) z⟩⟩

lemma Phase.param (h : Phase D f r q m) (j : ℕ) (hj : j ≤ q)
    (hf : InjOn (chart f) D) :
    InjOn (shear (r^j) ((r^m)^j) f) D ∧
      shear (r^j) ((r^m)^j) f '' D = chart f '' D := by
  have H := h.bijective j hj
  have he (z : ℂ) (hz : z ∈ D) :
      shear (r^j) ((r^m)^j) f z = chart f (r^j*z) := by
    rw [shear,chart,(h.iterate _ _ hz).2]
  constructor
  · intro x hx y hy e
    rw [he _ hx,he _ hy] at e
    exact H.2.1 hx hy (hf (H.1 hx) (H.1 hy) e)
  · ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,H.1 hz,(he _ hz).symm⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,hx,rfl⟩ := H.2.2 hz
      exact ⟨x,hx,he _ hx⟩

lemma Phase.sum_eq {n k : ℕ} (h : Phase D f r q m) (hk : k*n=q)
    {a : ℕ} (ha : ¬q ∣ a*k) :
    ∑ i : Fin n, (r^a)^(k*i.val) = 0 := by
  have hz : (r^a)^k ≠ 1 := by
    rw [← pow_mul]
    exact mt (h.primitive.pow_eq_one_iff_dvd _).mp ha
  simp only [pow_mul (r^a) k, Fin.sum_univ_eq_sum_range (fun i => ((r^a)^k)^i)]
  rw [geom_sum_eq hz, ← pow_mul, hk,← pow_mul,Nat.mul_comm a,pow_mul,
      h.primitive.pow_eq_one,one_pow, sub_self,zero_div]

theorem Phase.mix {n k : ℕ} (h : Phase D f r q m) (e : Coordinates)
    (hK : IsConvexBody (e '' (chart f '' D))) (hD : MeasurableSet D)
    (hf : Measurable f) (g : ℂ → ℂ) (hg : ∀ z ∈ D, HasDerivAt f (g z) z)
    (hi : InjOn (chart f) D) (hn : 0 < n) (hk : k*n=q)
    (h1 : ¬q ∣ k) (h2 : ¬q ∣ m*k) :
    CompletelyMixable n (uniformOn (e '' (chart f '' D))) := by
  let j := fun i : Fin n => k*i.val
  have hj (i) : j i ≤ q := hk ▸ Nat.mul_le_mul_left k (Fin.isLt i).le
  have hp (i) := h.param (j i) (hj i) hi
  refine shear_mix hn e hK hD hf g hg (fun i => r^j i) (fun i => (r^m)^j i)
    ?_ (h.sum_eq hk h2) ?_ ?_ (fun i => (hp i).1) (fun i => (hp i).2)
  · simpa only [pow_one] using h.sum_eq hk (a := 1) (by simpa using h1)
  · intro i
    rw [map_pow,h.sq,one_pow]
  · intro i
    rw [map_pow,map_pow,h.sq,one_pow,one_pow]

theorem Phase.all60 (h : Phase D f r 60 22) (e : Coordinates)
    (hK : IsConvexBody (e '' (chart f '' D))) (hD : MeasurableSet D)
    (hf : Measurable f) (g : ℂ → ℂ) (hg : ∀ z ∈ D, HasDerivAt f (g z) z)
    (hi : InjOn (chart f) D) :
    ∀ n : ℕ, 3 ≤ n → CompletelyMixable n (uniformOn (e '' (chart f '' D))) := by
  apply mix_all_of_window (by decide : 0 < 3)
  intro n hn hn'
  have hu : n < 6 := hn'
  interval_cases n
  · exact h.mix e hK hD hf g hg hi (k := 20) (by decide) rfl (by decide) (by decide)
  · exact h.mix e hK hD hf g hg hi (k := 15) (by decide) rfl (by decide) (by decide)
  · exact h.mix e hK hD hf g hg hi (k := 12) (by decide) rfl (by decide) (by decide)

theorem Phase.three (h : Phase D f r 3 1) (e : Coordinates)
    (hK : IsConvexBody (e '' (chart f '' D))) (hD : MeasurableSet D)
    (hf : Measurable f) (g : ℂ → ℂ) (hg : ∀ z ∈ D, HasDerivAt f (g z) z)
    (hi : InjOn (chart f) D) :
    CompletelyMixable 3 (uniformOn (e '' (chart f '' D))) :=
  h.mix e hK hD hf g hg hi (k := 1) (by decide) rfl (by decide) (by decide)

#print axioms Phase.mix
#print axioms Phase.three
#print axioms Phase.all60
end AreaChart
