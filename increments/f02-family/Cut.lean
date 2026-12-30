import Return

/-! First failure of the inequalities x(i+1) ≤ d X for all prime d | x(i).
We start x at the *second* OEIS entry. All entries in the tail are odd. -/
namespace F02

structure Walk (c : ℕ) (x : ℕ → ℕ) : Prop where
  gt : ∀ i, 1 < x i
  prime : ∀ i, (x i - c).Prime
  inj : Function.Injective x
  edge : ∀ i, 1 < Nat.gcd (x (i+1)) (x i)
  least : ∀ i m, x 0 < m → (m - c).Prime → (∀ j ≤ i, x j ≠ m) →
    1 < Nat.gcd m (x i) → x (i+1) ≤ m

structure Cut (x : ℕ → ℕ) (X n p : ℕ) : Prop where
  pp : p.Prime
  atN : p ∣ x n
  exceeds : p * X < x (n+1)
  before : ∀ i < n, ∀ q : ℕ, q.Prime → q ∣ x i → x (i+1) ≤ q * X
  cap : ∀ i ≤ n, ∀ q : ℕ, q.Prime → q ∣ x i → q ≤ X
  least : ∀ q : ℕ, q.Prime → q ∣ x n → p ≤ q

variable {c : ℕ} {x : ℕ → ℕ} {X n p : ℕ}

lemma Walk.cap_before (w : Walk c x) (base : x 0 ≤ X)
    (h : ∀ i < n, ∀ q : ℕ, q.Prime → q ∣ x i → x (i+1) ≤ q * X) :
    ∀ i ≤ n, ∀ q : ℕ, q.Prime → q ∣ x i → q ≤ X := by
  intro i
  induction i with
  | zero => exact fun _ _ _ hd => (Nat.le_of_dvd (by have := w.gt 0; omega) hd).trans base
  | succ i ih =>
    intro hi q hq hd
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (x (i+1)) (x i) ≠ 1 from
      (w.edge i).ne')
    have d1 := dr.trans (Nat.gcd_dvd_right _ _)
    have d2 := dr.trans (Nat.gcd_dvd_left _ _)
    by_cases eq : r = q
    · exact eq ▸ ih (by omega) r hr d1
    have both := ((Nat.coprime_primes hr hq).mpr eq).mul_dvd_of_dvd_of_dvd d2 hd
    exact Nat.le_of_mul_le_mul_left ((Nat.le_of_dvd (by have := w.gt (i+1); omega) both).trans
      (h i (by omega) r hr d1)) hr.pos

theorem Walk.exists_cut (w : Walk c x) (base : x 0 ≤ X) : ∃ n p, Cut x X n p := by
  classical
  let Bad := fun i => (x i).minFac * X < x (i+1)
  have pre (n : ℕ) (h : ∀ i < n, ¬ Bad i) :
      ∀ i < n, ∀ q : ℕ, q.Prime → q ∣ x i → x (i+1) ≤ q * X := by
    intro i hi q hq hd
    exact (le_of_not_gt (h i hi)).trans (Nat.mul_le_mul_right X (Nat.minFac_le_of_dvd hq.two_le hd))
  have ex : ∃ n, Bad n := by
    by_contra! no
    have bound (i : ℕ) : x (i+1) ≤ X * X := by
      have h := pre i (fun j _ => no j)
      have lim := w.cap_before base h i le_rfl _ (Nat.minFac_prime (w.gt i).ne') (Nat.minFac_dvd _)
      exact (le_of_not_gt (no i)).trans (Nat.mul_le_mul_right _ lim)
    obtain ⟨i,j,hij,he⟩ := (Set.finite_Iic (X*X)).exists_lt_map_eq_of_forall_mem
      (f := fun i => x (i+1)) bound
    have := w.inj he
    omega
  let i := Nat.find ex
  have h := pre i (fun j hj => Nat.find_min ex hj)
  exact ⟨i, (x i).minFac, Nat.minFac_prime (w.gt i).ne', Nat.minFac_dvd _, Nat.find_spec ex,
    h, w.cap_before base h, fun _ hq hd => Nat.minFac_le_of_dvd hq.two_le hd⟩

lemma Walk.earlier (w : Walk c x) {i j : ℕ} (hp : p.Prime)
    (seen : p ∣ x i) (later : p ∣ x j) (h : i+1 < j) (big : x 0 < p) :
    x (i+1) < x j := by
  have pos : 0 < x j := by have := w.gt j; omega
  have step := w.least i (x j) (big.trans_le (Nat.le_of_dvd pos later)) (w.prime j)
    (fun k hk e => by have := w.inj e; omega)
    (hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) (Nat.dvd_gcd later seen)))
  exact step.lt_of_ne (fun e => h.ne (w.inj e))

lemma Cut.used (h : Cut x X n p) (w : Walk c x) (big : x 0 < p)
    {k : ℕ} (hk : 0 < k) (lo : k ≤ X) (elig : (p*k - c).Prime) :
    ∃ i, i+1 ≤ n ∧ x (i+1) = p*k := by
  have b := big.trans_le (Nat.le_mul_of_pos_right p hk)
  by_contra! no
  have gone (j : ℕ) (hj : j ≤ n) : x j ≠ p*k := by
    cases j with
    | zero => exact b.ne
    | succ j => exact no j hj
  have g : 1 < Nat.gcd (p*k) (x n) :=
    h.pp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.dvd_gcd (dvd_mul_right _ _) h.atN))
  exact h.exceeds.not_ge ((w.least n (p*k) b elig gone g).trans (Nat.mul_le_mul_left _ lo))

end F02
#print axioms F02.Walk.exists_cut
#print axioms F02.Cut.used
