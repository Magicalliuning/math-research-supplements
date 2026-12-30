import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Standalone packed coordinate-price certificate for oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3. -/

/-! The integer squared-distance identity used to separate the divisor groups
in the Delacorte score. Each ordered-pair sum is twice the unordered one. -/
namespace TileVariance
variable {ι : Type*}

theorem coordinate (s : Finset ι) (x : ι → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i - x j)^2) =
    2 * ((s.card : ℤ) * (∑ i ∈ s, (x i)^2) - (∑ i ∈ s, x i)^2) := by
  have row (i : ι) :
      (∑ j ∈ s, (x i - x j)^2) =
      (s.card : ℤ)*(x i)^2 - (2*x i)*(∑ j ∈ s, x j) + ∑ j ∈ s, (x j)^2 := by
    calc
      _ = ∑ j ∈ s, ((x i)^2 - (2*x i)*x j + (x j)^2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
  calc
    _ = ∑ i ∈ s, ((s.card : ℤ)*(x i)^2 - (2*x i)*(∑ j ∈ s, x j) + ∑ j ∈ s, (x j)^2) :=
      Finset.sum_congr rfl (fun i _ => row i)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring

theorem plane (s : Finset ι) (x y : ι → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, ((x i - x j)^2 + (y i - y j)^2)) =
    2 * ((s.card : ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
      ((∑ i ∈ s, x i)^2 + (∑ i ∈ s, y i)^2)) := by
  simp only [Finset.sum_add_distrib]
  rw [coordinate, coordinate]
  ring

/-- Bounded-label formulation of the classical divisor expansion of the gcd. -/
theorem gcd_filtered (a b bound : ℕ) (ha : 0 < a) (hbound : a ≤ bound) :
    Nat.gcd a b = ∑ d ∈ (Finset.range (bound+1)).filter (fun d => d ∣ a ∧ d ∣ b),
      Nat.totient d := by
  have h : (Nat.gcd a b).divisors =
      (Finset.range (bound+1)).filter (fun d => d ∣ a ∧ d ∣ b) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hd, _⟩
      have hda := hd.trans (Nat.gcd_dvd_left a b)
      exact ⟨by have := Nat.le_of_dvd ha hda; omega,
        hda, hd.trans (Nat.gcd_dvd_right a b)⟩
    · rintro ⟨_, hda, hdb⟩
      exact ⟨Nat.dvd_gcd hda hdb, (Nat.gcd_pos_of_pos_left b ha).ne'⟩
  rw [← h, Nat.sum_totient]

private theorem expand_term (a b bound : ℕ) (ha : 0 < a) (hbound : a ≤ bound) (z : ℤ) :
    (Nat.gcd a b : ℤ) * z = ∑ d ∈ Finset.range (bound+1),
      if d ∣ a ∧ d ∣ b then (Nat.totient d : ℤ)*z else 0 := by
  rw [gcd_filtered a b bound ha hbound, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]

/-- The Delacorte ordered score splits exactly into squared-distance variances
for the subsets whose labels are divisible by each d. -/
theorem divisor_variance (s : Finset ι) (label : ι → ℕ) (x y : ι → ℤ)
    (bound : ℕ) (hl : ∀ i ∈ s, 0 < label i ∧ label i ≤ bound) :
    (∑ i ∈ s, ∑ j ∈ s, (Nat.gcd (label i) (label j) : ℤ) *
      ((x i - x j)^2 + (y i - y j)^2)) =
    ∑ d ∈ Finset.range (bound+1),
      let t := s.filter (fun i => d ∣ label i)
      (Nat.totient d : ℤ) * (2 * ((t.card : ℤ) * (∑ i ∈ t, ((x i)^2 + (y i)^2)) -
        ((∑ i ∈ t, x i)^2 + (∑ i ∈ t, y i)^2))) := by
  let z (i j : ι) : ℤ := (x i - x j)^2 + (y i - y j)^2
  let w (i j : ι) (d : ℕ) : ℤ :=
    if d ∣ label i ∧ d ∣ label j then (Nat.totient d : ℤ)*z i j else 0
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ d ∈ Finset.range (bound+1), w i j d := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j _
      exact expand_term _ _ bound (hl i hi).1 (hl i hi).2 (z i j)
    _ = ∑ i ∈ s, ∑ d ∈ Finset.range (bound+1), ∑ j ∈ s, w i j d :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ d ∈ Finset.range (bound+1), ∑ i ∈ s, ∑ j ∈ s, w i j d := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      let t := s.filter (fun i => d ∣ label i)
      calc
        _ = (Nat.totient d : ℤ) * ∑ i ∈ t, ∑ j ∈ t, z i j := by
          simp only [Finset.mul_sum, t, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : d ∣ label i
          · simp [w, hi]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : d ∣ label j <;> simp [hj]
          · simp [w, hi]
        _ = _ := congrArg (fun v : ℤ => (Nat.totient d : ℤ)*v) (plane t x y)


/-- A divisor-moment formula for the exact upstream grid score, using the
original (undoubled) row and column coordinates. -/
def moments (n : ℕ) (b : Fin n × Fin n → ℕ) (bound : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (bound+1),
    let t := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => d ∣ b p)
    (Nat.totient d : ℤ) * ((t.card : ℤ) *
      (∑ p ∈ t, (((p.1 : ℕ) : ℤ)^2 + ((p.2 : ℕ) : ℤ)^2)) -
      ((∑ p ∈ t, ((p.1 : ℕ) : ℤ))^2 + (∑ p ∈ t, ((p.2 : ℕ) : ℤ))^2))

theorem via_moments (n : ℕ) (b : Fin n × Fin n → ℕ) (bound : ℕ)
    (hb : ∀ p, 0 < b p ∧ b p ≤ bound) :
    OMA.S_oeis_a261177.val n b = (moments n b bound).toNat := by
  let x (p : Fin n × Fin n) : ℤ := (p.1 : ℕ)
  let y (p : Fin n × Fin n) : ℤ := (p.2 : ℕ)
  let z (p q : Fin n × Fin n) : ℤ := (x p - x q)^2 + (y p - y q)^2
  let N : ℕ := ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, Nat.gcd (b p) (b q) * (z p q).toNat
  have hz (p q) : 0 ≤ z p q := by dsimp [z]; positivity
  have hcast : (N : ℤ) = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      (Nat.gcd (b p) (b q) : ℤ) * z p q := by
    simp only [N, Nat.cast_sum, Nat.cast_mul, Int.toNat_of_nonneg (hz _ _)]
  have h := divisor_variance Finset.univ b x y bound (fun p _ => hb p)
  have he : (N : ℤ) = 2 * moments n b bound := by
    rw [hcast, show (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        (Nat.gcd (b p) (b q) : ℤ) * z p q) = _ from h]
    unfold moments
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [x, y]
    ring
  change N / 2 = (moments n b bound).toNat
  omega


end TileVariance

/-! A radial upper certificate for arbitrary Delacorte squares. Coordinates are doubled so
that the center is integral for both parities of the side length. The divisor decomposition
is the one used in @thehalvo's project notes. -/
namespace TileEight

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Label (n : ℕ) := Fin (n * n)
def coord (n : ℕ) (i : Fin n) : ℤ := 2 * (i.val : ℤ) + 1 - n
def radius (n : ℕ) (c : Cell n) : ℤ := (coord n c.1)^2 + (coord n c.2)^2
def group (n d : ℕ) : Finset (Label n) :=
  Finset.univ.filter (fun i => d ∣ i.val + 1)
def mass (n d : ℕ) : ℤ :=
  if 1 < n*n/d then (d.totient : ℤ) * (n*n/d : ℕ) else 0
def weight (n : ℕ) (i : Label n) : ℤ :=
  ∑ d ∈ Finset.range (n*n+1), if d ∣ i.val+1 then mass n d else 0

/-- Divisor groups of size at most one have zero variance and are left out. -/
def penalty (n : ℕ) (p : Label n ≃ Cell n) (d : ℕ) : ℤ :=
  if 1 < n*n/d then (d.totient : ℤ) *
    ((∑ i ∈ group n d, coord n (p i).1)^2 + (∑ i ∈ group n d, coord n (p i).2)^2)
  else 0

private theorem reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : α → α → ℤ) :
    (∑ i : β, ∑ j : β, f (e.symm i) (e.symm j)) = ∑ a : α, ∑ b : α, f a b := by
  simp_rw [e.symm.sum_comp]
  exact e.symm.sum_comp (fun a => ∑ b, f a b)

private theorem short_moment {ι : Type*} (s : Finset ι) (x y : ι → ℤ)
    (hs : s.card ≤ 1) :
    (s.card : ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
      ((∑ i ∈ s, x i)^2 + (∑ i ∈ s, y i)^2) = 0 := by
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [Finset.card_eq_zero.mp h]
  · have h1 : s.card = 1 := by omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    simp

theorem ordered_eq (n : ℕ) (p : Label n ≃ Cell n)
    (sizes : ∀ d ∈ Finset.range (n*n+1), (group n d).card = n*n/d) :
    (∑ i : Label n, ∑ j : Label n, (Nat.gcd (i.val+1) (j.val+1) : ℤ) *
      ((coord n (p i).1 - coord n (p j).1)^2 + (coord n (p i).2 - coord n (p j).2)^2))
      = 2 * ((∑ i, weight n i * radius n (p i)) - ∑ d ∈ Finset.range (n*n+1), penalty n p d) := by
  let x (i : Label n) := coord n (p i).1
  let y (i : Label n) := coord n (p i).2
  have h := TileVariance.divisor_variance Finset.univ (fun i : Label n => i.val+1) x y
      (n*n) (fun i _ => ⟨by omega,by have := i.isLt; omega⟩)
  change (∑ i : Label n, ∑ j : Label n, _ * ((x i-x j)^2+(y i-y j)^2)) = _
  rw [h]
  have single (d : ℕ) (hd : d ∈ Finset.range (n*n+1)) :
      (d.totient : ℤ) * (2 * (((group n d).card : ℤ) * (∑ i ∈ group n d, radius n (p i))
        - ((∑ i ∈ group n d, x i)^2 + (∑ i ∈ group n d, y i)^2))) =
      2 * (mass n d * (∑ i ∈ group n d, radius n (p i)) - penalty n p d) := by
    by_cases many : 1 < n*n/d
    · rw [mass,penalty,if_pos many,if_pos many,sizes d hd]
      change _ = 2 * (_ - (d.totient : ℤ)*((∑ i ∈ group n d, x i)^2 + (∑ i ∈ group n d, y i)^2))
      ring
    · have small : (group n d).card ≤ 1 := by rw [sizes d hd]; omega
      have z := short_moment (group n d) x y small
      change ((group n d).card : ℤ) * (∑ i ∈ group n d, radius n (p i)) -
        ((∑ i ∈ group n d, x i)^2 + (∑ i ∈ group n d, y i)^2) = 0 at z
      rw [z,mass,penalty,if_neg many,if_neg many]
      simp
  calc
    _ = ∑ d ∈ Finset.range (n*n+1), 2 * (mass n d * (∑ i ∈ group n d, radius n (p i)) - penalty n p d) :=
      Finset.sum_congr rfl single
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 2
      unfold group weight
      simp_rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro d _
      by_cases hdiv : d ∣ i.val+1 <;> simp [hdiv]

private def distance (n : ℕ) (a b : Cell n) : ℕ :=
  ((((a.1.val : ℤ) - b.1.val)^2 + ((a.2.val : ℤ) - b.2.val)^2)).toNat

private theorem scaled_dist (n : ℕ) (a b : Cell n) :
    (coord n a.1-coord n b.1)^2 + (coord n a.2-coord n b.2)^2 =
      4 * (distance n a b : ℤ) := by
  unfold distance coord
  rw [Int.toNat_of_nonneg (by positivity)]
  ring

/-- A row price per label and a column price per cell majorize all radial assignments.
The hypotheses are finite, independent of the permutation maximizing the score. -/
theorem with_deduction (n cap : ℕ) (row : Label n → ℤ) (col : Cell n → ℤ) (credit : ℤ)
    (sizes : ∀ d ∈ Finset.range (n*n+1), (group n d).card = n*n/d)
    (credit_ok : ∀ p : Label n ≃ Cell n, credit ≤
      (∑ i, (row i + col (p i) - weight n i * radius n (p i))) +
        ∑ d ∈ Finset.range (n*n+1), penalty n p d)
    (total : (∑ i, row i) + (∑ c, col c) - credit < 4*((cap : ℤ)+1)) :
    OMA.S_oeis_a261177.a n ≤ cap := by
  apply Finset.sup_le
  intro σ _
  let e : Cell n ≃ Label n := σ.trans finProdFinEquiv
  let f (a b : Cell n) := (Nat.gcd ((e a).val+1) ((e b).val+1)) * distance n a b
  let raw := ∑ a : Cell n, ∑ b : Cell n, f a b
  change raw / 2 ≤ cap
  have h := ordered_eq n e.symm sizes
  have rad := credit_ok e.symm
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,e.symm.sum_comp] at rad
  have hraw : (∑ i : Label n, ∑ j : Label n, (Nat.gcd (i.val+1) (j.val+1) : ℤ) *
      ((coord n (e.symm i).1 - coord n (e.symm j).1)^2 +
       (coord n (e.symm i).2 - coord n (e.symm j).2)^2)) = 4 * (raw : ℤ) := by
    rw [show (raw : ℤ) = ∑ a : Cell n, ∑ b : Cell n, (f a b : ℤ) by simp only [raw,Nat.cast_sum]]
    rw [← reindex e (fun a b => (f a b : ℤ)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [scaled_dist]
    simp only [f, Equiv.apply_symm_apply,Nat.cast_mul]
    ring
  rw [hraw] at h
  omega

/-- The parity of each doubled centered coordinate is odd when the square has even side. -/
private theorem coord_sum_parity {ι : Type*} (n : ℕ) (hn : n % 2 = 0) (s : Finset ι)
    (axis : ι → Fin n) : (∑ i ∈ s, coord n (axis i)) % 2 = (s.card : ℤ) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add_one]
    have haxis : coord n (axis a) % 2 = 1 := by unfold coord; omega
    omega

/-- A divisor that occurs an odd number of times has two nonzero coordinate sums
on an even square. This charges it at least twice its totient. -/
def parityCharge (n d : ℕ) : ℤ :=
  if n%2=0 ∧ 1<n*n/d ∧ (n*n/d)%2=1 then 2*(d.totient:ℤ) else 0

theorem parity_le (n d : ℕ) (p : Label n ≃ Cell n) (size_eq : (group n d).card = n*n/d) :
    parityCharge n d ≤ penalty n p d := by
  unfold parityCharge penalty
  split_ifs with h many many
  · have ht : ((group n d).card : ℤ) % 2 = 1 := by rw [size_eq]; omega
    have hx := coord_sum_parity n h.1 (group n d) (fun i => (p i).1)
    have hy := coord_sum_parity n h.1 (group n d) (fun i => (p i).2)
    have px := sq_pos_of_ne_zero (show (∑ i ∈ group n d, coord n (p i).1) ≠ 0 by omega)
    have py := sq_pos_of_ne_zero (show (∑ i ∈ group n d, coord n (p i).2) ≠ 0 by omega)
    rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    omega
  · exact (many h.2.1).elim
  · positivity
  · rfl

theorem upper (n cap : ℕ) (row : Label n → ℤ) (col : Cell n → ℤ)
    (sizes : ∀ d ∈ Finset.range (n*n+1), (group n d).card = n*n/d)
    (prices : ∀ i c, weight n i * radius n c ≤ row i + col c)
    (total : (∑ i, row i) + (∑ c, col c) - (∑ d ∈ Finset.range (n*n+1), parityCharge n d)
       < 4*((cap : ℤ)+1)) :
    OMA.S_oeis_a261177.a n ≤ cap := by
  apply with_deduction n cap row col _ sizes _ total
  intro p
  have hpos : 0 ≤ ∑ i, (row i + col (p i) - weight n i * radius n (p i)) :=
    Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (prices i (p i)))
  have charge := Finset.sum_le_sum (s:=Finset.range (n*n+1)) (fun d hd => parity_le n d p (sizes d hd))
  linarith

end TileEight

/-! Extra charges for disjoint pairs of labels. The matching condition prevents charging
a label's unused price more than once. -/
namespace TileEight

private theorem image_sum {ι α : Type*} [Fintype ι] [DecidableEq α] (e : ι ↪ α) (f : α → ℤ) :
    (∑ i, f (e i)) = ∑ a ∈ Finset.univ.map e, f a := (Finset.sum_map _ _ _).symm

theorem paired {J : Type*} [Fintype J] (n cap : ℕ)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (div : J ↪ ℕ) (left right : J ↪ Label n) (extra : J → ℤ)
    (sizes : ∀ d ∈ Finset.range (n*n+1), (group n d).card = n*n/d)
    (prices : ∀ i c, weight n i * radius n c ≤ row i + col c)
    (cover : Finset.univ.map div ⊆ Finset.range (n*n+1))
    (disjoint : Disjoint (Finset.univ.map left) (Finset.univ.map right))
    (members : ∀ j, group n (div j) = {left j, right j})
    (active : ∀ j, 1 < n*n/(div j))
    (cost : ∀ j a b, extra j + parityCharge n (div j) ≤
      (row (left j) + col a - weight n (left j)*radius n a) +
      (row (right j) + col b - weight n (right j)*radius n b) +
      ((div j).totient : ℤ) * ((coord n a.1 + coord n b.1)^2 + (coord n a.2 + coord n b.2)^2))
    (total : (∑ i, row i) + (∑ c, col c) -
      ((∑ d ∈ Finset.range (n*n+1), parityCharge n d) + ∑ j, extra j) < 4*((cap : ℤ)+1)) :
    OMA.S_oeis_a261177.a n ≤ cap := by
  apply with_deduction n cap row col _ sizes _ total
  intro p
  let slack (i : Label n) := row i + col (p i) - weight n i * radius n (p i)
  let surplus (d : ℕ) := penalty n p d - parityCharge n d
  have sn (i : Label n) : 0 ≤ slack i := sub_nonneg.mpr (prices i (p i))
  have pn (d : ℕ) (hd : d ∈ Finset.range (n*n+1)) : 0 ≤ surplus d :=
    sub_nonneg.mpr (parity_le n d p (sizes d hd))
  have neq (j : J) : left j ≠ right j := by
    intro h
    apply Finset.disjoint_left.mp disjoint (Finset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩)
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ j,h.symm⟩
  have item (j : J) : extra j ≤ (slack (left j) + slack (right j)) + surplus (div j) := by
    have h := cost j (p (left j)) (p (right j))
    unfold surplus penalty
    rw [if_pos (active j), members j, Finset.sum_pair (neq j), Finset.sum_pair (neq j)]
    dsimp only [slack]
    linarith only [h]
  have grouped := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => item j)
  simp only [Finset.sum_add_distrib] at grouped
  rw [image_sum left slack, image_sum right slack, image_sum div surplus,
      ← Finset.sum_union disjoint] at grouped
  have labels := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map left ∪ Finset.univ.map right)) (fun i _ _ => sn i)
  have divisors := Finset.sum_le_sum_of_subset_of_nonneg cover (fun d hd _ => pn d hd)
  have all := le_trans grouped (add_le_add labels divisors)
  simp only [surplus,Finset.sum_sub_distrib] at all
  change _ ≤ (∑ i, slack i) + _
  linarith only [all]

end TileEight

namespace TileEight

/-- Label k-1 represents the positive number k. The positive multiples of d up
to n² are exactly d, 2d, ..., floor(n²/d)d. -/
theorem group_card (n d : ℕ) : (group n d).card = n*n/d := by
  by_cases h0 : d = 0
  · subst d
    have h : group n 0 = ∅ := by ext i; simp [group]
    simp [h]
  have hd : 0 < d := Nat.pos_of_ne_zero h0
  let toLabel (j : Fin (n*n/d)) : Label n :=
    ⟨(j.val+1)*d-1,by
      have hj : j.val+1 ≤ n*n/d := by have := j.isLt; omega
      have bound := (Nat.le_div_iff_mul_le hd).mp hj
      have pos : 0 < (j.val+1)*d := Nat.mul_pos (by omega) hd
      omega⟩
  have label_eq (j : Fin (n*n/d)) : (toLabel j).val+1 = (j.val+1)*d := by
    change (j.val+1)*d-1+1 = _
    have pos : 0 < (j.val+1)*d := Nat.mul_pos (by omega) hd
    omega
  let emb : Fin (n*n/d) ↪ Label n := ⟨toLabel,by
    intro a b h
    have ha := label_eq a
    have hb := label_eq b
    rw [h] at ha
    have m : (a.val+1)*d = (b.val+1)*d := ha.symm.trans hb
    have same := Nat.eq_of_mul_eq_mul_right hd m
    apply Fin.ext
    omega⟩
  have image : group n d = Finset.univ.map emb := by
    ext i
    constructor
    · intro h
      have divides : d ∣ i.val+1 := (Finset.mem_filter.mp h).2
      obtain ⟨k,hk⟩ := divides
      have pos : 0 < k := by
        by_contra! hk0
        have : k=0 := by omega
        simp [this] at hk
      have bound : k ≤ n*n/d := (Nat.le_div_iff_mul_le hd).mpr (by
        rw [Nat.mul_comm k d,← hk]
        have := i.isLt
        omega)
      let j : Fin (n*n/d) := ⟨k-1,by omega⟩
      have hj : j.val+1 = k := by change k-1+1=k; omega
      apply Finset.mem_map.mpr ⟨j,Finset.mem_univ _,?_⟩
      apply Fin.ext
      change (toLabel j).val = i.val
      have ht := label_eq j
      rw [hj,Nat.mul_comm k d,← hk] at ht
      omega
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change d ∣ (toLabel j).val+1
      rw [label_eq]
      exact dvd_mul_left d (j.val+1)
  rw [image]
  simp

end TileEight

namespace TileEight
open Finset

/-- On a signed coordinate, the cheapest sum uses opposite signs. -/
private theorem opposite (u v : ℤ) : (|u| - |v|)^2 ≤ (u+v)^2 := by
  rcases le_total 0 u with h|h <;> rcases le_total 0 v with k|k
  · rw [abs_of_nonneg h,abs_of_nonneg k]
    nlinarith
  · rw [abs_of_nonneg h,abs_of_nonpos k]
    exact le_of_eq (by ring)
  · rw [abs_of_nonpos h,abs_of_nonneg k]
    exact le_of_eq (by ring)
  · rw [abs_of_nonpos h,abs_of_nonpos k]
    nlinarith

/-- The two sorted absolute coordinates describe the dihedral orbit.
The squared distance of representatives bounds the penalty from below. -/
theorem cheapest (a b p q : ℤ) :
    (min |a| |b| - min |p| |q|)^2 + (max |a| |b| - max |p| |q|)^2 ≤
      (a+p)^2 + (b+q)^2 := by
  apply le_trans _ (add_le_add (opposite a p) (opposite b q))
  rcases le_total |a| |b| with u|u <;> rcases le_total |p| |q| with v|v
  · rw [min_eq_left u,max_eq_right u,min_eq_left v,max_eq_right v]
  · rw [min_eq_left u,max_eq_right u,min_eq_right v,max_eq_left v]
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
  · rw [min_eq_right u,max_eq_left u,min_eq_left v,max_eq_right v]
    nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
  · rw [min_eq_right u,max_eq_left u,min_eq_right v,max_eq_left v,add_comm]

/-- Natural-number recurrence for fast reduction of the divisor sum. -/
def partialWeight (coeff : Array ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => partialWeight coeff i k + (if i % k = 0 then coeff[k]?.getD 0 else 0)

theorem sum_weight {n : ℕ} {coeff : Array ℕ}
    (check : ∀ d : Fin (n*n+1), mass n d.val = (↑(coeff[d.val]?.getD 0) : ℤ))
    (i : Label n) : weight n i = ↑(partialWeight coeff (i.val+1) (n*n+1)) := by
  have aux (k) (hk : k ≤ n*n+1) :
      (∑ d ∈ range k, if d ∣ i.val+1 then mass n d else 0) =
        (partialWeight coeff (i.val+1) k : ℤ) := by
    induction k with
    | zero => simp [partialWeight]
    | succ k ih =>
      rw [sum_range_succ,ih (by omega),partialWeight,Nat.cast_add]
      have h := check ⟨k,hk⟩
      change mass n k = (↑(coeff[k]?.getD 0) : ℤ) at h
      rw [h]
      by_cases hd : (i.val+1) % k = 0 <;> simp [Nat.dvd_iff_mod_eq_zero,hd]
  exact aux _ le_rfl

theorem all_fin {k : ℕ} (p : Fin k → Prop) [DecidablePred p]
    (q : (List.finRange k).all (fun i => decide (p i)) = true) : ∀ i, p i :=
  fun i => of_decide_eq_true (List.all_eq_true.mp q i (List.mem_finRange i))
end TileEight

namespace TileEight
open Finset
abbrev Vec := ℤ × ℤ

def canon (a : Vec) : Vec := (min |a.1| |a.2|,max |a.1| |a.2|)
def sq (a : Vec) := a.1^2 + a.2^2
def pos (n : ℕ) (c : Cell n) : Vec := (coord n c.1,coord n c.2)

def two (a b : Vec) : ℤ := sq (a-b)
def line (a b c : ℤ) := min (min ((a+b+c)^2) ((a+b-c)^2)) (min ((a-b+c)^2) ((a-b-c)^2))
def turn (a : Vec) (f : Vec → ℤ) := min (f a) (f a.swap)
def tri (a b c : Vec) :=
  turn a (fun x => turn b (fun y => turn c (fun z =>
    line x.1 y.1 z.1 + line x.2 y.2 z.2)))

theorem two_le (a b : Vec) : two (canon a) (canon b) ≤ sq (a+b) :=
  cheapest _ _ _ _

theorem line_le (a b c : ℤ) : line |a| |b| |c| ≤ (a+b+c)^2 := by
  unfold line
  simp only [min_le_iff]
  rcases le_total 0 a with u|u <;> rcases le_total 0 b with v|v <;>
    rcases le_total 0 c with w|w <;> simp only [abs_of_nonneg,abs_of_nonpos, *] <;>
    ring_nf <;> simp

theorem turn_le (a : Vec) (f : Vec → ℤ) : turn (canon a) f ≤ f (|a.1|,|a.2|) := by
  rcases le_total |a.1| |a.2| with h|h
  · exact min_le_of_left_le (by simp [canon,min_eq_left h,max_eq_right h])
  · exact min_le_of_right_le (by simp [canon,min_eq_right h,max_eq_left h])

theorem tri_le (a b c : Vec) : tri (canon a) (canon b) (canon c) ≤ sq (a+b+c) := by
  unfold tri
  refine (turn_le _ _).trans ((turn_le _ _).trans ((turn_le _ _).trans ?_))
  exact add_le_add (line_le _ _ _) (line_le _ _ _)

structure Block (n : ℕ) where
  d : ℕ
  i : Label n
  j : Label n
  k : Option (Label n)
  a : Array ℕ
  b : Array ℕ
  c : Array ℕ
  due : ℕ
  phi : ℕ

namespace Block
variable {n : ℕ} (p : Block n)
def members : Finset (Label n) :=
  match p.k with
  | none => {p.i,p.j}
  | some k => {p.i,p.j,k}
def valid := 1 < n*n/p.d ∧ p.d.totient = p.phi ∧ group n p.d = p.members ∧ p.i ≠ p.j ∧
    ∀ k, p.k = some k → p.i ≠ k ∧ p.j ≠ k

instance instValid : Decidable p.valid := by unfold valid;infer_instance

def read (w : Array ℕ) (s : ℕ) : ℤ := (w[s]?.getD 0 : ℕ)
def grant (i : Label n) (s : ℕ) : ℤ :=
  (if p.i = i then read p.a s else 0) + (if p.j = i then read p.b s else 0) +
    if p.k = some i then read p.c s else 0
def touches (i : Label n) : Bool := p.i == i || p.j == i || p.k == some i

theorem no_touch (i : Label n) (s : ℕ) (h : p.touches i = false) : p.grant i s = 0 := by
  simp [touches] at h
  simp [grant,h]

theorem grant_total (t : Label n → ℕ) :
    (∑ i, p.grant i (t i)) = read p.a (t p.i) + read p.b (t p.j) +
      match p.k with
      | none => 0
      | some k => read p.c (t k) := by
  cases e : p.k <;> simp [grant,e,sum_add_distrib]

def short (s : Finset ℕ) (p : Block n) (w : Array ℕ) : Finset ℕ :=
  s.filter (fun i => w[i]?.getD 0 < p.due)

def eligible (m : ℕ) (p : Block n) (w : Array ℕ) (xs : List ℕ) : Prop :=
    (range m).filter (fun i => w[i]?.getD 0 < p.due) ⊆ xs.toFinset
instance eligibleDec (m : ℕ) (w : Array ℕ) (xs : List ℕ) :
    Decidable (eligible m p w xs) := by unfold eligible; infer_instance

def val (reps : Array Vec) (i : ℕ) : Vec := reps[i]?.getD (0,0)

def ok (reps : Array Vec) (p : Block n) (s t : ℕ) (u : Option ℕ) :=
  (p.due : ℤ) ≤ read p.a s + read p.b t +
    (match u with | none => 0 | some k => read p.c k) +
    (p.phi : ℤ) * (match u with
     | none => two (val reps s) (val reps t)
     | some k => tri (val reps s) (val reps t) (val reps k))
instance okDec (reps : Array Vec) (s t : ℕ) (u : Option ℕ) : Decidable (ok reps p s t u) := by
  unfold ok; infer_instance

structure Menu where
  A : List ℕ
  B : List ℕ
  C : List ℕ

def verify (m : ℕ) (reps : Array Vec) (p : Block n) (l : Menu) :=
  decide (eligible m p p.a l.A) && decide (eligible m p p.b l.B) &&
    (p.k.isSome == false || decide (eligible m p p.c l.C)) &&
    l.A.all (fun s => l.B.all (fun t =>
      if p.k.isSome then l.C.all (fun u => decide (ok reps p s t (some u)))
      else decide (ok reps p s t none)))

theorem cheap {m : ℕ} {w : Array ℕ} {s : ℕ} {l : List ℕ} (hs : s < m)
    (q : eligible m p w l) (a : read w s < p.due) : s ∈ l := by
  apply List.mem_toFinset.mp
  apply q
  exact mem_filter.mpr ⟨mem_range.mpr hs,by unfold read at a;exact_mod_cast a⟩

theorem readNN (w : Array ℕ) (s : ℕ) : 0 ≤ read w s := Int.natCast_nonneg _

theorem pay {m : ℕ} {reps : Array Vec} {l : Menu}
    (checked : verify m reps p l = true) (hv : p.valid)
    (tag : Cell n → ℕ) (geom : ∀ s, val reps (tag s) = canon (pos n s))
    (lt : ∀ s, tag s < m) (q : Label n ≃ Cell n) :
    (p.due : ℤ) ≤ (∑ i, p.grant i (tag (q i))) + penalty n q p.d := by
  obtain ⟨active,phi,grp,ij,kvalid⟩ := hv
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨ca,cb⟩,cc⟩,small⟩ := checked
  have nn : 0 ≤ penalty n q p.d := by unfold penalty;rw [if_pos active]; positivity
  rw [grant_total p (fun i => tag (q i))]
  have tail0 : 0 ≤ (match p.k with | none => (0:ℤ) | some k => read p.c (tag (q k))) := by
    cases p.k <;> first | exact le_rfl | exact readNN _ _
  have na := readNN p.a (tag (q p.i))
  have nb := readNN p.b (tag (q p.j))
  by_cases a : read p.a (tag (q p.i)) < p.due
  · by_cases b : read p.b (tag (q p.j)) < p.due
    · have p1 := List.all_eq_true.mp small _ (cheap p (lt _) ca a)
      have p2 := List.all_eq_true.mp p1 _ (cheap p (lt _) cb b)
      cases e : p.k with
      | none =>
        simp only [e,Option.isSome_none,Bool.false_eq_true,if_false,decide_eq_true_eq] at p2
        unfold ok at p2
        simp only [geom] at p2
        have q2 := two_le (pos n (q p.i)) (pos n (q p.j))
        have h := mul_le_mul_of_nonneg_left q2 (Int.natCast_nonneg p.phi)
        rw [penalty,if_pos active,phi,grp,members,e]
        simp only [sum_pair ij]
        exact p2.trans (add_le_add_right h _)
      | some k =>
        by_cases c : read p.c (tag (q k)) < p.due
        · simp only [e,Option.isSome_some,if_true] at p2
          have ec : eligible m p p.c l.C := by simpa [e] using cc
          have p3 := of_decide_eq_true (List.all_eq_true.mp p2 _ (cheap p (lt _) ec c))
          unfold ok at p3
          simp only [geom] at p3
          have q3 := tri_le (pos n (q p.i)) (pos n (q p.j)) (pos n (q k))
          have h := mul_le_mul_of_nonneg_left q3 (Int.natCast_nonneg p.phi)
          obtain ⟨ik,jk⟩ := kvalid k e
          rw [penalty,if_pos active,phi,grp,members,e]
          simp only [sum_insert (show p.i ∉ ({p.j,k} : Finset _) by simp [ij,ik]),sum_pair jk,
            add_assoc]
          simpa only [sq,Prod.fst_add,Prod.snd_add,pos,add_assoc] using
            p3.trans (add_le_add_right h _)
        · simp only; linarith
    · linarith
  · linarith
end Block
end TileEight

namespace TileEight
open Finset
variable {n k m : ℕ}
def used (P : Fin k → Block n) (i : Label n) :=
  univ.filter (fun j => (P j).touches i)

theorem local_to_global
    (cap : ℕ) (P : Fin k → Block n) (L : Fin k → Block.Menu)
    (tag : Cell n → Fin m) (V : Array Vec)
    (weights : Label n → ℤ) (row : Label n → ℤ) (col : Fin m → ℤ)
    (cost : Fin m → ℤ)
    (menu : Label n → Finset (Fin k))
    (valid : ∀ j, (P j).valid)
    (geom : ∀ c, Block.val V (tag c).val = canon (pos n c))
    (rad : ∀ c, radius n c = cost (tag c))
    (w : ∀ i, weight n i = weights i)
    (sameMenu : ∀ i, menu i = used P i)
    (checks : ∀ j, Block.verify m V (P j) (L j) = true)
    (feas : ∀ i (s : Fin m), (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + col s - weights i * cost s)
    (inj : Function.Injective (fun j => (P j).d))
    (bounded : ∀ j, (P j).d ≤ n*n)
    (target : (∑ i, row i) + (∑ c, col (tag c)) -
      ((∑ d ∈ range (n*n+1), parityCharge n d) +
        ∑ j, (((P j).due : ℤ) - parityCharge n (P j).d)) < 4*((cap:ℤ)+1)) :
    OMA.S_oeis_a261177.a n ≤ cap := by
  apply with_deduction n cap row (fun c => col (tag c)) _ (fun d _ => group_card _ _) _ target
  intro q
  let excess (d : ℕ) := penalty n q d - parityCharge n d
  let divs : Fin k ↪ ℕ := ⟨fun j => (P j).d,inj⟩
  have nonneg (d) : 0 ≤ excess d := sub_nonneg.mpr (parity_le n d q (group_card _ _))
  have col_ok (i : Label n) :
      (∑ j, (P j).grant i (tag (q i)).val) ≤
        row i + col (tag (q i)) - weight n i * radius n (q i) := by
    rw [w,rad]
    have h := feas i (tag (q i))
    rw [sameMenu,used,sum_filter] at h
    refine le_trans (sum_le_sum (fun j _ => ?_)) h
    by_cases e : (P j).touches i = true
    · rw [if_pos e]
    rw [if_neg e,Block.no_touch _ _ _ (Bool.eq_false_iff.mpr e)]
  have grant := sum_le_sum (s:=univ) (fun i _ => col_ok i)
  rw [sum_comm] at grant
  have sub : univ.map divs ⊆ range (n*n+1) := by
    intro d hd
    obtain ⟨j,_,rfl⟩ := mem_map.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (bounded j))
  have minor : (∑ j, excess (divs j)) ≤ ∑ d ∈ range (n*n+1), excess d := by
    rw [← sum_map]
    exact sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => nonneg d)
  have claim (j) : ((P j).due : ℤ) - parityCharge n (P j).d ≤
      (∑ i, (P j).grant i (tag (q i)).val) + excess (divs j) := by
    have h := Block.pay (P j) (checks j) (valid j) (fun c => (tag c).val)
      geom (fun c => (tag c).isLt) q
    rw [show divs j = (P j).d from rfl]
    unfold excess
    rw [← add_sub_assoc]
    linarith only [h]
  have local_all := sum_le_sum (s:=univ) (fun j _ => claim j)
  rw [sum_add_distrib] at local_all
  have bound := local_all.trans (add_le_add grant minor)
  unfold excess at bound
  simp only [sum_sub_distrib] at bound ⊢
  linarith only [bound]
end TileEight

namespace TileEight
open Finset
variable {n k m : ℕ}

def siteScore (q : Label n ≃ Cell n) : ℕ :=
  OMA.S_oeis_a261177.val n (fun s => (q.symm s).val+1)

def dst (a b : Cell n) : ℤ :=
  ((a.1.val:ℤ) - b.1.val)^2 + ((a.2.val:ℤ) - b.2.val)^2

theorem original_sum (q : Label n ≃ Cell n) :
    (∑ s : Cell n, ∑ t : Cell n, (Nat.gcd ((q.symm s).val+1) ((q.symm t).val+1) : ℤ) * dst s t) =
    ∑ i, ∑ j, (Nat.gcd (i.val+1) (j.val+1) : ℤ) * dst (q i) (q j) := by
  rw [← Equiv.sum_comp q (fun s => ∑ t,
    (Nat.gcd ((q.symm s).val+1) ((q.symm t).val+1) : ℤ) * dst s t)]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← Equiv.sum_comp q (fun t =>
    (Nat.gcd ((q.symm (q i)).val+1) ((q.symm t).val+1) : ℤ) * dst (q i) t)]
  simp only [Equiv.symm_apply_apply]

theorem as_nat (q : Label n ≃ Cell n) :
    siteScore q =
      (∑ i, ∑ j, (Nat.gcd (i.val+1) (j.val+1) : ℤ) * dst (q i) (q j)).toNat / 2 := by
  rw [← original_sum q]
  let N : ℕ := ∑ s : Cell n, ∑ t : Cell n, Nat.gcd ((q.symm s).val+1) ((q.symm t).val+1) * (dst s t).toNat
  have z (s t : Cell n) : 0 ≤ dst s t := by unfold dst; positivity
  have eq : (N : ℤ) = ∑ s : Cell n, ∑ t : Cell n,
      (Nat.gcd ((q.symm s).val+1) ((q.symm t).val+1) : ℤ) * dst s t := by
    simp only [N,Nat.cast_sum,Nat.cast_mul,Int.toNat_of_nonneg (z _ _)]
  rw [← eq,Int.toNat_natCast]
  rfl

theorem place_deduction (q : Label n ≃ Cell n) (cap : ℕ)
    (row : Label n → ℤ) (col : Cell n → ℤ) (credit : ℤ)
    (pay : credit ≤ (∑ i, (row i + col (q i) - weight n i * radius n (q i))) +
        ∑ d ∈ range (n*n+1), penalty n q d)
    (total : (∑ i, row i) + (∑ c, col c) - credit < 4*((cap : ℤ)+1)) :
    siteScore q ≤ cap := by
  have h := ordered_eq n q (fun d _ => group_card _ _)
  have e (a b : Cell n) :
      (coord n a.1 - coord n b.1)^2 + (coord n a.2 - coord n b.2)^2 = 4 * dst a b := by
    unfold coord dst; ring
  simp only [e, mul_left_comm _ (4:ℤ), ← mul_sum] at h
  rw [sum_sub_distrib,sum_add_distrib,q.sum_comp] at pay
  rw [as_nat]
  omega

theorem at_placement
    (q : Label n ≃ Cell n) (cap : ℕ) (ok : Label n → Fin m → Bool) (P : Fin k → Block n) (L : Fin k → Block.Menu)
    (tag : Cell n → Fin m) (V : Array Vec)
    (good : ∀ i, ok i (tag (q i)) = true)
    (weights : Label n → ℤ) (row : Label n → ℤ) (col : Fin m → ℤ)
    (cost : Fin m → ℤ)
    (menu : Label n → Finset (Fin k))
    (valid : ∀ j, (P j).valid)
    (geom : ∀ c, Block.val V (tag c).val = canon (pos n c))
    (rad : ∀ c, radius n c = cost (tag c))
    (w : ∀ i, weight n i = weights i)
    (sameMenu : ∀ i, menu i = used P i)
    (checks : ∀ j, Block.verify m V (P j) (L j) = true)
    (feas : ∀ i (s : Fin m), ok i s = true → (∑ j ∈ menu i, (P j).grant i s.val) ≤ row i + col s - weights i * cost s)
    (inj : Function.Injective (fun j => (P j).d))
    (bounded : ∀ j, (P j).d ≤ n*n)
    (target : (∑ i, row i) + (∑ c, col (tag c)) -
      ((∑ d ∈ range (n*n+1), parityCharge n d) +
        ∑ j, (((P j).due : ℤ) - parityCharge n (P j).d)) < 4*((cap:ℤ)+1)) :
    siteScore q ≤ cap := by
  apply place_deduction q cap row (fun c => col (tag c)) _ _ target
  let excess (d : ℕ) := penalty n q d - parityCharge n d
  let divs : Fin k ↪ ℕ := ⟨fun j => (P j).d,inj⟩
  have nonneg (d) : 0 ≤ excess d := sub_nonneg.mpr (parity_le n d q (group_card _ _))
  have col_ok (i : Label n) :
      (∑ j, (P j).grant i (tag (q i)).val) ≤
        row i + col (tag (q i)) - weight n i * radius n (q i) := by
    rw [w,rad]
    have h := feas i (tag (q i)) (good i)
    rw [sameMenu,used,sum_filter] at h
    refine le_trans (sum_le_sum (fun j _ => ?_)) h
    by_cases e : (P j).touches i = true
    · rw [if_pos e]
    rw [if_neg e,Block.no_touch _ _ _ (Bool.eq_false_iff.mpr e)]
  have grant := sum_le_sum (s:=univ) (fun i _ => col_ok i)
  rw [sum_comm] at grant
  have sub : univ.map divs ⊆ range (n*n+1) := by
    intro d hd
    obtain ⟨j,_,rfl⟩ := mem_map.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (bounded j))
  have minor : (∑ j, excess (divs j)) ≤ ∑ d ∈ range (n*n+1), excess d := by
    rw [← sum_map]
    exact sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => nonneg d)
  have claim (j) : ((P j).due : ℤ) - parityCharge n (P j).d ≤
      (∑ i, (P j).grant i (tag (q i)).val) + excess (divs j) := by
    have h := Block.pay (P j) (checks j) (valid j) (fun c => (tag c).val)
      geom (fun c => (tag c).isLt) q
    rw [show divs j = (P j).d from rfl]
    unfold excess
    rw [← add_sub_assoc]
    linarith only [h]
  have local_all := sum_le_sum (s:=univ) (fun j _ => claim j)
  rw [sum_add_distrib] at local_all
  have bound := local_all.trans (add_le_add grant minor)
  unfold excess at bound
  simp only [sum_sub_distrib] at bound ⊢
  linarith only [bound]
end TileEight

/- A maximization ledger indexed by the partial sum of one coordinate.
Only values of the potential on feasible prefix sums are used. -/
namespace TileEight.Pack
open Finset

abbrev Matrix := Array (ℕ × ℕ)
def get (t : Matrix) (i s : ℕ) := let f := t[i]?.getD (0,0); (f.2 >>> (s*f.1)) % (2^f.1)

structure Axis where
  rows : Matrix
  pot : Matrix
  margin : ℤ

def step (n : ℕ) (p : Axis) (j : ℕ) : Bool :=
  (List.range (j*(n-1)+1)).all fun z =>
    (List.range n).all fun y =>
      decide (get p.pot j z + get p.rows j y ≤ get p.pot (j+1) (z+y))

def last (n k : ℕ) (p : Axis) (rate bias : ℤ) : Bool :=
  (List.range (k*(n-1)+1)).all fun z =>
    decide ((get p.pot k z : ℤ) ≤ p.margin + rate * (bias + 2*(z:ℤ))^2)

def verified (n k : ℕ) (p : Axis) (rate bias : ℤ) :=
  (List.range k).all (step n p) && last n k p rate bias

theorem axis_bound (n k : ℕ) (p : Axis) (rate bias : ℤ) (c : ℕ → Fin n)
    (v : verified n k p rate bias = true) :
    (∑ j ∈ range k, (get p.rows j (c j).val : ℤ)) ≤
      p.margin + rate * (bias + 2 * ∑ j ∈ range k, ((c j).val : ℤ))^2 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp v
  let Z (t : ℕ) := ∑ j ∈ range t, (c j).val
  have small (t) : Z t < t*(n-1)+1 := by
    have h : Z t ≤ ∑ _j ∈ range t, (n-1) :=
      sum_le_sum (fun j _ => Nat.le_sub_one_of_lt (c j).isLt)
    simp only [sum_const,card_range,smul_eq_mul] at h
    omega
  have partSum (t) (ht : t ≤ k) :
      (∑ j ∈ range t, get p.rows j (c j).val) ≤ get p.pot t (Z t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have q := List.all_eq_true.mp a t (List.mem_range.mpr ht)
      have r := List.all_eq_true.mp q (Z t) (List.mem_range.mpr (small t))
      have u := of_decide_eq_true (List.all_eq_true.mp r _ (List.mem_range.mpr (c t).isLt))
      rw [sum_range_succ,show Z (t+1) = Z t + (c t).val by unfold Z; rw [sum_range_succ]]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans u
  have z := of_decide_eq_true (List.all_eq_true.mp b (Z k) (List.mem_range.mpr (small k)))
  have r := (Int.ofNat_le.mpr (partSum k le_rfl)).trans z
  simpa only [Z,Nat.cast_sum] using r

variable {n : ℕ}
def x (s : Cell n) := s.1
def y (s : Cell n) := s.2
def seat (pins : Array (Option (Cell n))) (i : Label n) := pins[i.val]?.getD none
def obey (pins : Array (Option (Cell n))) (q : Label n ≃ Cell n) :=
  ∀ i s, seat pins i = some s → q i = s

structure Band (n : ℕ) where
  d : ℕ
  rate : ℤ
  bX : ℤ
  bY : ℤ
  free : Array (Label n)
  frozen : Finset (Label n)
  slot : ℕ × ℕ
  X : Axis
  Y : Axis
namespace Band
variable [NeZero n] (b : Band n)
def count := b.free.size
def tile (j : ℕ) := b.free[j]?.getD 0
def index (i : Label n) := (b.slot.2 >>> (b.slot.1*i.val)) % (2^b.slot.1)
def members := (range b.count).image b.tile

def grant (i : Label n) (s : Cell n) : ℤ :=
  if b.index i < b.count then
    (get b.X.rows (b.index i) s.1.val : ℤ) + (get b.Y.rows (b.index i) s.2.val : ℤ)
  else 0

def bias (pins : Array (Option (Cell n))) (axis : Cell n → Fin n) :=
  (∑ i ∈ b.frozen, coord n (axis ((seat pins i).getD (0,0)))) +
    (b.count:ℤ)*(1-n)

def accurate (pins : Array (Option (Cell n))) (scale : ℤ) : Prop :=
  b.rate = scale * (b.d.totient : ℤ) ∧ 1 < n*n/b.d ∧
  group n b.d = b.members ∪ b.frozen ∧ Disjoint b.members b.frozen ∧
  (∀ j ∈ range b.count, b.index (b.tile j) = j) ∧
  (∀ i : Label n, b.index i < b.count → b.tile (b.index i) = i) ∧
  (∀ i ∈ b.frozen, (seat pins i).isSome = true) ∧
  b.bX = b.bias pins x ∧ b.bY = b.bias pins y

instance accurateDec (pins : Array (Option (Cell n))) (scale : ℤ) :
    Decidable (b.accurate pins scale) := by unfold accurate;infer_instance

def verify : Bool := verified n b.count b.X b.rate b.bX && verified n b.count b.Y b.rate b.bY

theorem sum_tiles {pins : Array (Option (Cell n))} {scale : ℤ}
    (a : b.accurate pins scale) (f : Label n → ℤ) :
    (∑ i ∈ b.members, f i) = ∑ j ∈ range b.count, f (b.tile j) := by
  apply sum_image
  intro i hi j hj e
  simpa only [a.2.2.2.2.1 _ hi,a.2.2.2.2.1 _ hj] using congrArg b.index e

theorem total {pins : Array (Option (Cell n))} {scale : ℤ} (a : b.accurate pins scale)
    (q : Label n ≃ Cell n) :
    (∑ i, b.grant i (q i)) =
      (∑ j ∈ range b.count, (get b.X.rows j (q (b.tile j)).1.val : ℤ)) +
      (∑ j ∈ range b.count, (get b.Y.rows j (q (b.tile j)).2.val : ℤ)) := by
  have h (i : Label n) (e : i ∉ b.members) : b.grant i (q i) = 0 := by
    have t : ¬b.index i < b.count := fun lt =>
      e (mem_image.mpr ⟨_,mem_range.mpr lt,a.2.2.2.2.2.1 i lt⟩)
    exact if_neg t
  rw [← sum_subset (subset_univ b.members) (fun i _ hi => h i hi),b.sum_tiles a,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [grant,a.2.2.2.2.1 j hj,if_pos (mem_range.mp hj)]

theorem axis_eq {pins : Array (Option (Cell n))} {scale : ℤ} (a : b.accurate pins scale)
    (q : Label n ≃ Cell n) (ok : obey pins q) (axis : Cell n → Fin n) :
    (∑ i ∈ group n b.d, coord n (axis (q i))) =
      b.bias pins axis + 2 * ∑ j ∈ range b.count, ((axis (q (b.tile j))).val : ℤ) := by
  have t (i) (hi : i ∈ b.frozen) : q i = (seat pins i).getD (0,0) := by
    have ht := a.2.2.2.2.2.2.1 i hi
    cases hs : seat pins i with
    | none => simp [hs] at ht
    | some s => exact ok i s hs
  rw [a.2.2.1,sum_union a.2.2.2.1,b.sum_tiles a]
  rw [sum_congr rfl (fun i hi => congrArg (fun s => coord n (axis s)) (t i hi))]
  simp only [coord,bias,sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum]
  ring

theorem paid {pins : Array (Option (Cell n))} {scale : ℤ} (a : b.accurate pins scale)
    (q : Label n ≃ Cell n) (ok : obey pins q) (v : b.verify = true) :
    (∑ i, b.grant i (q i)) ≤
      b.X.margin + b.Y.margin + scale*penalty n q b.d := by
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp v
  have h := axis_bound _ _ _ _ _ (fun j => (q (b.tile j)).1) c
  have f := axis_bound _ _ _ _ _ (fun j => (q (b.tile j)).2) d
  have hX := b.axis_eq a q ok x
  have hY := b.axis_eq a q ok y
  unfold x at hX; unfold y at hY
  rw [b.total a,penalty,if_pos a.2.1,
      hX,hY,←mul_assoc,←a.1,mul_add]
  rw [a.2.2.2.2.2.2.2.1] at h
  rw [a.2.2.2.2.2.2.2.2] at f
  unfold x at h; unfold y at f
  linarith only [h,f]

end Band
end TileEight.Pack

namespace TileEight.Pack
open Finset
variable {n m : ℕ} [NeZero n]

/-- Joining the coordinate accounts with one integral assignment cover.
The menu is only a subset. Omitting a nonnegative grant is safe. -/
theorem account (q : Label n ≃ Cell n) (scale : ℤ) (positive : 0 < scale)
    (pins : Array (Option (Cell n))) (ob : obey pins q)
    (b : Fin m → Band n) (menu : Label n → Finset (Fin m))
    (diverse : Function.Injective fun j => (b j).d)
    (bounded : ∀ j, (b j).d ≤ n*n)
    (valid : ∀ j, (b j).accurate pins scale)
    (verify : ∀ j, (b j).verify = true)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (feas : ∀ i, scale * (weight n i * radius n (q i)) ≤
      row i + col (q i) + ∑ j ∈ menu i, (b j).grant i (q i))
    (cap : ℕ)
    (total :
      (∑ i, row i) + (∑ s, col s) +
        (∑ j, ((b j).X.margin + (b j).Y.margin + scale * parityCharge n (b j).d)) -
        scale * (∑ d ∈ range (n*n+1), parityCharge n d) < scale * (4*((cap:ℤ)+1))) :
    siteScore q ≤ cap := by
  let mapD : Fin m ↪ ℕ := ⟨fun j => (b j).d,diverse⟩
  let diff (d) := penalty n q d - parityCharge n d
  have nn (d) : 0 ≤ diff d := sub_nonneg.mpr (parity_le n d q (group_card _ _))
  have sub : univ.map mapD ⊆ range (n*n+1) := by
    intro d hd
    obtain ⟨j,_,rfl⟩ := mem_map.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (bounded j))
  have small : (∑ j, diff (mapD j)) ≤ ∑ d ∈ range (n*n+1), diff d := by
    rw [← sum_map]
    exact sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => nn d)
  have allowed (i) : scale * (weight n i * radius n (q i)) ≤
      row i + col (q i) + ∑ j, (b j).grant i (q i) := by
    apply le_trans (feas i)
    apply add_le_add_right
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    unfold Band.grant
    split <;> positivity
  have all := sum_le_sum (s:=univ) (fun i _ => allowed i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,Equiv.sum_comp q col,sum_comm] at all
  have paid (j) : (∑ i, (b j).grant i (q i)) ≤
      ((b j).X.margin + (b j).Y.margin + scale * parityCharge n (b j).d) +
      scale * diff (mapD j) := by
    have u := Band.paid _ (valid j) q ob (verify j)
    rw [show mapD j = (b j).d from rfl]
    unfold diff; linarith only [u]
  have bill := sum_le_sum (s:=univ) (fun j _ => paid j)
  rw [sum_add_distrib,← mul_sum] at bill
  have full := mul_le_mul_of_nonneg_left small positive.le
  unfold diff at full bill
  simp only [sum_sub_distrib] at full bill
  have lt : (∑ i, weight n i * radius n (q i)) - ∑ d ∈ range (n*n+1), penalty n q d <
      4*((cap:ℤ)+1) := by
    apply lt_of_mul_lt_mul_left _ positive.le
    linarith only [all,bill,full,total]
  apply place_deduction q cap (fun _ => 0) (fun _ => 0) (-4*((cap:ℤ)+1)+1)
  · simp only [zero_add,zero_sub,sum_neg_distrib];omega
  · simp only [sum_const_zero];omega

/-- Cells are tested only against genuinely available seats. Optional additional masks
are explicit hypotheses and are never inferred from a numerical optimization run. -/
def occupied (pins : Array (Option (Cell n))) (s : Cell n) :=
  ∃ i : Label n, seat pins i = some s
instance occDec (pins : Array (Option (Cell n))) (s : Cell n) : Decidable (occupied pins s) := by
  unfold occupied;infer_instance

def legal (pins : Array (Option (Cell n))) (i : Label n) (s : Cell n) :=
  match seat pins i with
  | some t => decide (s = t)
  | none => decide (¬ occupied pins s)

omit [NeZero n] in
theorem is_legal (pins : Array (Option (Cell n))) (q : Label n ≃ Cell n) (h : obey pins q)
    (i : Label n) : legal pins i (q i) = true := by
  rw [legal];split
  · rename_i s eq; exact decide_eq_true (h _ _ eq)
  · rename_i e
    apply decide_eq_true
    rintro ⟨j,m⟩
    have t := q.injective (h j (q i) m)
    subst j;rw [e] at m; contradiction

def permitted (pins : Array (Option (Cell n))) (free : Cell n → Bool) (i : Label n) (s : Cell n) :=
  match seat pins i with
  | some t => decide (s = t)
  | none => free s

omit [NeZero n] in
theorem permit (pins : Array (Option (Cell n))) (q : Label n ≃ Cell n) (h : obey pins q)
    (free : Cell n → Bool) (spec : ∀ s, free s = decide (¬ occupied pins s))
    (i : Label n) : permitted pins free i (q i) = true := by
  rw [permitted,spec]
  exact is_legal _ _ h i

def oneRow {m : ℕ} (pins : Array (Option (Cell n))) (free : Cell n → Bool)
    (extra : Label n → Cell n → Bool)
    (scale : ℤ) (W : Label n → ℤ) (R : Cell n → ℤ)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (b : Fin m → Band n) (menu : Label n → Finset (Fin m)) (i : Label n) : Bool :=
  (List.finRange (n*n)).all fun z =>
    let s := finProdFinEquiv.symm z
    !permitted pins free i s || !extra i s ||
      decide (scale * (W i * R s) ≤ row i + col s + ∑ j ∈ menu i, (b j).grant i s)

omit [NeZero n] in
theorem oneRow_sound {m : ℕ} (pins : Array (Option (Cell n))) (free : Cell n → Bool)
    (extra : Label n → Cell n → Bool)
    (scale : ℤ) (W : Label n → ℤ) (R : Cell n → ℤ)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (b : Fin m → Band n) (menu : Label n → Finset (Fin m)) (i : Label n)
    (q : Label n ≃ Cell n) (h : obey pins q)
    (spec : ∀ s, free s = decide (¬ occupied pins s))
    (rest : extra i (q i) = true) (hw : W i = weight n i) (hr : R (q i) = radius n (q i))
    (v : oneRow pins free extra scale W R row col b menu i = true) :
    scale * (weight n i * radius n (q i)) ≤ row i + col (q i) + ∑ j ∈ menu i, (b j).grant i (q i) := by
  have t := List.all_eq_true.mp v (finProdFinEquiv (q i)) (List.mem_finRange _)
  simpa only [Equiv.symm_apply_apply,permit pins q h free spec i,rest,Bool.not_true,
    Bool.false_or, decide_eq_true_eq,hw,hr] using t
end TileEight.Pack

namespace TileEight.Eight
open Finset

abbrev Layout := Equiv.Perm (Fin 64)
def physical (q : Layout) : Label 8 ≃ Cell 8 := q.trans (finProdFinEquiv (m:=8) (n:=8)).symm
def X (s : Fin 64) : ℤ := 2*((s.val/8:ℕ):ℤ)-7
def Y (s : Fin 64) : ℤ := 2*((s.val%8:ℕ):ℤ)-7
def mults (d : ℕ) := univ.filter (fun i : Fin 64 => d ∣ i.val+1)
def weight8 (i : Fin 64) : ℤ :=
  ∑ d ∈ Icc 1 32, if i ∈ mults d then (d.totient : ℤ)*((mults d).card:ℤ) else 0
def objective (q : Layout) :=
  (∑ i, weight8 i * ((X (q i))^2+(Y (q i))^2)) -
    ∑ d ∈ Icc 1 32, (d.totient:ℤ) * ((∑ i ∈ mults d, X (q i))^2 + (∑ i ∈ mults d, Y (q i))^2)

theorem placed {q : Layout} {i k : Fin 64} (h : q i = k) :
    physical q i = (finProdFinEquiv (m:=8) (n:=8)).symm k := by change (finProdFinEquiv (m:=8) (n:=8)).symm (q i) = _;rw [h]

theorem indexed (q : Layout) (i : Fin 64) :
    8*(physical q i).1.val+(physical q i).2.val = (q i).val := by
  have h : ∀ k : Fin 64, 8*(((finProdFinEquiv (m:=8) (n:=8)).symm k : Cell 8).1.val) +
      ((finProdFinEquiv (m:=8) (n:=8)).symm k : Cell 8).2.val = k.val := by decide +kernel
  exact h _

theorem axisX (q : Layout) (i : Fin 64) : X (q i) = coord 8 (physical q i).1 := by
  have p : ∀ k : Fin 64, X k = coord 8 ((finProdFinEquiv (m:=8) (n:=8)).symm k : Cell 8).1 := by decide +kernel
  exact p _
theorem axisY (q : Layout) (i : Fin 64) : Y (q i) = coord 8 (physical q i).2 := by
  have p : ∀ k : Fin 64, Y k = coord 8 ((finProdFinEquiv (m:=8) (n:=8)).symm k : Cell 8).2 := by decide +kernel
  exact p _

theorem reduce_range (f : ℕ → ℤ) (u : ℕ → ℤ)
    (h : ∀ d ∈ range (8*8+1), f d = if 1 < 8*8/d then u d else 0) :
    (∑ d ∈ range (8*8+1), f d) = ∑ d ∈ Icc 1 32, u d := by
  rw [sum_congr rfl h, ← sum_filter]
  have a : (range (8*8+1)).filter (fun d => 1 < 8*8/d) = Icc 1 32 := by decide +kernel
  rw [a]

theorem mass8 (i : Fin 64) : weight8 i = weight 8 i := by
  symm
  apply reduce_range
  intro d _
  have e : (mults d).card = 8*8/d := group_card 8 d
  rw [e]
  simp only [mults,mem_filter,mem_univ,true_and,mass]
  split <;> split <;> rfl

theorem form (q : Layout) :
    objective q = (∑ i, weight 8 i * radius 8 (physical q i)) -
      ∑ d ∈ range (8*8+1), penalty 8 (physical q) d := by
  unfold objective
  simp only [mass8,axisX,axisY,radius]
  congr 1
  symm
  apply reduce_range
  intro d _
  rfl

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Layout) (h : siteScore (physical q) ≤ 137617) : objective q ≤ 550468 := by
  let p := physical q
  let A (i j : Label 8) : ℤ := (Nat.gcd (i.val+1) (j.val+1) : ℤ) * dst (p i) (p j)
  let f (i j : Label 8) : ℤ := if i < j then A i j else 0
  have spl (i j : Label 8) : A i j = f i j + f j i := by
    rcases lt_trichotomy i j with u|u|u
    · simp [f,u,not_lt.mpr u.le]
    · subst j; simp [f,A,dst]
    · simp only [f,if_neg (not_lt.mpr u.le),if_pos u,zero_add]
      unfold A dst;rw [Nat.gcd_comm];ring
  have ordered : (∑ i, ∑ j, A i j) = 2 * (∑ i, ∑ j, f i j) := by
    have t : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
    simp only [spl,sum_add_distrib,t,two_mul]
  have ar := ordered_eq 8 p (fun d _ => group_card _ _)
  have geom (i j : Label 8) :
      (coord 8 (p i).1 - coord 8 (p j).1)^2 + (coord 8 (p i).2 - coord 8 (p j).2)^2 =
      4 * dst (p i) (p j) := by unfold coord dst; ring
  simp only [geom,mul_left_comm _ (4:ℤ),←mul_sum] at ar
  have t : 4 * (∑ i, ∑ j, A i j) = 2 * objective q := by rw [form]; exact ar
  rw [as_nat] at h
  change (∑ i, ∑ j, A i j).toNat / 2 ≤ 137617 at h
  omega

end TileEight.Eight

namespace TileEight.Pack.Common
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private def ix (s : S) := 8*s.1.val+s.2.val
private def weights : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
private def rs : Array ℤ := #[98,74,58,50,50,58,74,98,74,50,34,26,26,34,50,74,58,34,18,10,10,18,34,58,50,26,10,2,2,10,26,50,50,26,10,2,2,10,26,50,58,34,18,10,10,18,34,58,74,50,34,26,26,34,50,74,98,74,58,50,50,58,74,98]
private def coeff : Array ℕ := #[0,64,32,42,32,48,20,54,32,42,24,50,20,48,24,32,32,48,18,54,24,36,20,44,16,40,24,36,24,56,16,60,32]
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private theorem table : ∀ d : Fin (64+1), mass 8 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 65 : ℤ) := by
  apply all_fin; decide +kernel
private theorem wcheck (i : I) : W i = weight 8 i := (checkRec i).trans (sum_weight table i).symm
private theorem rcheck : ∀ s : S, R s = radius 8 s := by decide +kernel
end TileEight.Pack.Common

namespace TileEight.Pack.D8c242080ce75
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 27
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,10240,13440,25816,15360,55168,(-35968),54015,34158,63561,(-45440),389760,(-51712),35355,97847,82174,(-51712),137655,(-35968),146504,96759,60050,(-64256),610944,42240,61221,79287,36441,(-15360),871808,(-10496),118455,51712,26368,62409,846720,0,37504,49024,175872,0,644096,0,113113,156745,19968,0,909440,(-35968),124562,45952,115637,0,171319,60106,620416,58624,40704,0,1110144,0,42752,161874,123355]
private noncomputable def cols : Array ℤ := #[0,361216,246382,197376,197376,247113,0,0,0,197376,115456,79360,79360,115456,197376,363776,244809,115456,49152,20480,20480,49152,115456,247113,197376,79360,20480,4096,4096,20480,79360,197376,197376,79360,20480,4096,4096,20480,79360,197376,244809,115456,49152,20480,20480,49152,115456,0,0,197705,115456,79360,79360,115456,197870,363118,0,361545,245687,197376,197376,245541,361545,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (0,6),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 19 || !([23,61] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[],#[1],#[2],#[0,3],#[4],#[5],#[6],#[],#[8],#[2,9],#[10],#[0,3,11],#[12],#[1,4,13],#[14],#[0,5,15],#[2,16],#[6,17],#[18],#[],#[20],#[8,21],#[4,22],#[0,2,9,23],#[24],#[],#[25],#[0,3,11,26],#[6],#[12],#[2],#[],#[],#[14],#[8],#[0,3,5,15],#[],#[],#[],#[0,6,17],#[4,10],#[18],#[],#[],#[2],#[5,20],#[12],#[0,8,21],#[],#[1,4,13,22],#[6],#[],#[14],#[24],#[],#[],#[],#[25],#[2,4,16],#[0,3,11,26]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def D8c242080ce75Band0 : Band 8 := ⟨4,64,(-76),(-72),#[3,7,15,19,27,31,39,43,51,63],{11,23,35,47,55,59},(4, 69957720580878483313056702529095965386989536015083632021504738284532295928490),⟨#[(12, 44691250481284873808575242240),(12, 44691250481284873808575242240),(12, 44691250481284873808575242240),(12, 44691250481284873808575242240),(12, 44691250481284873808575242240),(12, 44691250481284873808575242240),(12, 44691250481284873808575242240),(12, 44691250481284873808575242240),(12, 44691250481284873808575242240),(12, 44691250481284873808575242240)],#[(1, 0),(12, 44691250481284873808575242240),(13, 28323728116080126268258607228917064635975859523382120366080),(13, 105189537055946858280060507697697285158057512527205126344143872319982773020316299509760),(14, 93208567357676359437308410432334150163877217020476563983670580209647426227152262558013650488778616355140840795319938744320),(14, 36923733710159732704311569589290472672521898151556094577942442429017096240486418244165032449528945315023577535881287397134823184124160032572893398466560),(14, 14041922041555220829447701314393579190946953466403420036228607505807270613664333260567236719087764604573275823282816338149392553725855626821980494974494554519039006837876562922209280),(14, 5191740924983750555053346577409473313989900999503543854372558090328403401615058433601672590240952497724173207863590337687716757530018065476072517687102800107156903998977603371115766351082953753304208921366528000),(15, 135491278798593327669362463759001956916536167953952807723054452795297981244451848604311290286934031341788562200763904211034408748840200919810342872361013734258464006611678697829536060889800033110696262288860919875481458342218867194413734314830868184029265920),(15, 6183202006619307221669660183032791070782083897543604559842436547519552515363942326482540123063583802442445366084349757702880484368156608200683211085350665793935816691877665479168970085670770634510421711238550623966749251419936944255123653943116942001294343627614554999805296929971036815360),(15, 278689426301131441644878482651143013099504930771167480679446847666844088884726961913478982198599672721302517678883112145537105706729545309823693645500657269078998015840072947712439801122435735536287308117669802335713780375233445999628408168034246158183495514092439750933401091641347521297325554998113784007520522695147520)],12614⟩,⟨#[(12, 1559142146290987782883590),(12, 1559142146290987782883590),(12, 1559142146290987782883590),(12, 1559142146290987782883590),(12, 1559142146290987782883590),(12, 1559142146290987782883590),(12, 1559142146290987782883590),(12, 1559142146290987782883590),(12, 1559142146290987782883590),(12, 1559142146290987782883590)],#[(1, 0),(12, 1559142146290987782883590),(13, 246995614626635095168510523217471110339625365372686860),(13, 611531521748426593105403800347057061554895137068804873810498647287848224058579730),(14, 203191397330581547987147822176638516411597449921797171678050981114196206048426310775813836430217399945371914631095320),(14, 64393924196831087164218543277149222315369090818264425392816308273079881271296360409353671145525572397513058046126792622888614631436404406967676190),(14, 20407249164791008130460192148344433014739390433454326189683843574278280464861657005409559457171373601478415927222387260511989875852337468222647630706227507530376344256707474980),(14, 6467315413188588648564272250455890401424451209323194871696805906488819159773904766272702867636337983576999035663680745930590928776278598590464117422888861893947805461339423158324799943050594760246708158250),(15, 73839180881992667743913850429249585910760651349247368307412270297843365432892675937565248492703091985447329220651616425198497806666336550572926945929898800708282677091474757543681581082982615399918723872659771228485915069241013626202407756300232640560),(15, 2995273022893401808668065117342655727204156282719541815146119084017764937298452917417134999933917126435070805923669662505270735335682746958166956230308608061703523044817501879150989229223555763888554929099437405037372719064843117469735144717445426097356196533296463242038684375470390),(15, 121502708650183805060266881277776984194241211764614767163049065355784541358801023989511647916783693308596988379367521989919778011199227667667104670903796141969987219644892113844745212242128612700452113655194667775672194606694040037524009649099876294555842363150557791807608220487323050900678145554220203352555870780)],11294⟩⟩
private noncomputable def D8c242080ce75Band1 : Band 8 := ⟨6,64,(-18),(-28),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(10, 295724647682048000000),(13, 9780997651027840143306441741166),(11, 38723423610778765165069568)],#[(1, 0),(10, 295724647682048000000),(13, 24216577256163873207360139159927292505001679026265386767214),(13, 63843153326457991248025921928506066205804189741662768739595254251950291191694114019438)],5742⟩,⟨#[(11, 56705295788386109882368),(13, 10594423703125284609761407857591),(11, 38704515698103212874138624)],#[(1, 0),(11, 56705295788386109882368),(13, 26233970775683108458134868328115595293561520055401347216311),(13, 68837977752073417714751011619629436085106028699642199124806651562142673393686400137143)],5815⟩⟩
private noncomputable def D8c242080ce75Band2 : Band 8 := ⟨7,192,(-61),(-51),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(15, 33910688428188516266534202508668),(15, 1090415616958573185154542482004312064),(13, 13377340247204647065910845337234),(17, 66136840998952817070495010265340606021632),(12, 59434075337825666866679385088),(15, 33910688428188516266534202508667),(14, 3465621640757370969495847291447991)],#[(1, 0),(15, 33910688428188516266534202508668),(16, 724705692959518995491329706856594389977214944065889514267961829984568700),(16, 4519232436454238541819439966328426398344784759278696453789940741916011838103962211519136611338918776935438),(18, 6902643672628892083368767894809096879867673566387400446629608649300286308054945196932141518159135235059954546872662091272488013957255867967021338066411852814),(18, 600899355799554732970862172911657293452404911798751618391246181633172683798562947857562143123638218289214158953532484732311699859993946707773183685983421454358316448578452198578756752123005247502),(18, 51118863768335994250134849733869029129395608606922025705915582553774888222264877435142213215081745644453254103488899298136549470218423155840921461264931348725836188361759838179783010246074803399056870894698530214722442848084673701257),(18, 4701307371135474158060988773428918523634091812666482830995787582195379058264804845239826922951727254329954286821201568968936948935836509731297903754393158368045563939910057508036582357295506494494033605451706018709186254124946742012920035310739992774587079312420145221696)],200393⟩,⟨#[(15, 33910688428188516266534202507264),(15, 711001284083639505808712460943163392),(13, 16142232713876826086392914100224),(15, 3758799077962005358419486951625),(12, 53070289823281631014979074743),(15, 33910688428188516266534202507264),(14, 3071387952964650148552662678917961)],#[(1, 0),(15, 33910688428188516266534202507264),(16, 472545464121917276797615179894688280592219009149125815636586614507962368),(16, 3366166251978143689228407283664000358437185491344368922340401764166978051276820752144652751600343750541312),(17, 4691674422017660602162525912743476492385132544660101605282941306216665312111559361038323329763490205073371246715093374975278063626375354906014009545),(17, 3473846495826830984458593939957715926630198306058758990810212321375912619270464698509670051014129976989670208641824879004914665033587427212298361533230166128318444168696131950190023552),(17, 2308767007778357396455420903670354537116321179513288507580679399504927672166329219188225511477808164903358796838757412824720952633225298652812152786244444701126174911757317039711017701615846251935052533754326208967889792),(17, 2089522341940459072686134756984078120225162910790936964324453360371747241554494142660034568949991141974531071593230606917209450799605347349351177629177744507506748686974143699670329343828101153191404083897434866286202002296825387363913541922735651506251465)],114103⟩⟩
private noncomputable def D8c242080ce75Band3 : Band 8 := ⟨8,128,(-44),(-30),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(12, 1554417473120409048807680),(14, 4195869033801220065438797853999104),(13, 13854251437852405367066401291995),(15, 943526330980744143174509545466190299),(13, 7968365999228708915205605840274)],#[(1, 0),(12, 1554417473120409048807680),(14, 1329723974794352017358486355997258141529694986917363364760766720),(15, 1257200906761380807969750426270800721323168112506546401123788310920652920187693626244373597569755099),(16, 30595292917784913814528246126415993839534630815111242574979710087499626717343426017176460124436297482164926772395368207437347403971878027702),(16, 171004639700929631860362939280443709516323706627760532087219941778383821785278705014644598149518973375997536099698664254199453319909607195877188851721467554205492429405001544)],49590⟩,⟨#[(12, 44575165262637238560799100928),(13, 1629228525865359037243379498240),(14, 2793426563557040187631065127458999),(15, 1130453907842351246740424965710960530),(13, 14852042258396497700465856744887)],#[(1, 0),(12, 44575165262637238560799100928),(14, 297500546548650210436720496654347697012824372634378615588543744),(15, 786066547860899289093927083150286804481371859298590995043536240750129688430590393176900516528010679),(16, 28814503572793717456074163539756071225281137941722212003591260553163612097079561740721480921617212293455528489344854453638850746638377913673),(16, 172250028412014706486394036452014647823123798029996748019839973851083596876667007732122355484931521807546892207942107228042203494446333729888314995862805918214358965930597120)],47946⟩⟩
private noncomputable def D8c242080ce75Band4 : Band 8 := ⟨9,192,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(13, 1635873631990703486331551744),(12, 1412027739806826998445488219),(13, 17523964532053425473840282982144),(14, 2735434373121708229630353868710327),(15, 698750425232757244729921327358854034),(12, 59428375440615940995988588032)],#[(1, 0),(13, 1635873631990703486331551744),(13, 451593556647310061781202532969254487769554192410413623387),(14, 227599518285993688790635912256126109724033086566348507405090479944464400665849025081167044443),(15, 42731732174811810151081357876736603712749562292151340654326899670454349151949271926112067986351708349180432106609390082217243001106),(16, 124565616170140182460151330455178328441513714687699853482518152312624264023618056790888951963059046187546926351209769865437705893666128859887145831182887956801874454349644964),(16, 706980054197668199462031393494143902710839056116878774884671059068780244019525973774330716612387396472479462072335868776954725546526056106246477599375396457297737024586044230375393116775789227464783278148260)],43437⟩,⟨#[(13, 1835068473909625476907196416),(12, 54827810659237932601389875273),(13, 9417479736747635586577014609499),(14, 3013707743454060824140487042246071),(15, 775905527028694152398684353038665326),(12, 46704607266802917003690696750)],#[(1, 0),(13, 1835068473909625476907196416),(14, 284683491885169477962717910056705841521741817998120196469948489),(14, 211271685645501820935413030487849860111825172850516475744881823058397756717190021529055188644),(15, 43720121912611857809918709910888681128848586680167137716535734718417342481153768740493972620870900162889601651741554733975788403803),(16, 133121357488259081498472844515974927339997576493023474335344536773148171465564922777025253369787899409454928987988983150021758697517234812947990241078881025774362078476272329),(16, 738509945344818054970054004206455670811774496439170920102582988927916183878443718363522151362694346772720819917163781434759777331123589906721266548587265265314718286329057574004411876579590643878458448315127)],45486⟩⟩
private noncomputable def D8c242080ce75Band5 : Band 8 := ⟨10,128,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(13, 9780864948489836764951983689582),(12, 55195926146320267031427197038),(11, 204518914494248050579771392),(13, 12134288459394290440235398025326)],#[(1, 0),(13, 9780864948489836764951983689582),(13, 41707222918210073336667784820601936941907039891404882827228),(14, 259610262056932735806822416049207556427593283963304564059456962239547350341599295803116722140),(14, 131712757160249719723260893790863689492170008189796294999882634029713066326969985227962938975871460883277997097890291853386)],12362⟩,⟨#[(12, 72882166155455580054607330999),(13, 15575186970202623898883241318546),(10, 648355990892027764389888),(13, 12133448280187689072983364753554)],#[(1, 0),(12, 72882166155455580054607330999),(14, 1010122647520102255880139476229335558871770505985277877699110729),(14, 337595660933062058304083073223411646618513856391629827602413147037990088336234041170423834441),(15, 41986691099043245009637494518487166891330572385415432822760013714516878982518584843300093140947883716833740217331646067955573506011)],16896⟩⟩
private noncomputable def D8c242080ce75Band6 : Band 8 := ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 37713775632697180072242267029504),(12, 49529690830332109149962242048),(10, 590872834611255705600),(11, 190708065862712405909196233),(11, 154793786877220641520485376)],#[(1, 0),(15, 37713775632697180072242267029504),(16, 69031048964042977709026637846117622978782960595200183703630435590342656),(16, 358429698677364474981337169944180093329186835041007301882399426629022290765794599401362346114043590215680),(16, 2778357865159308175449665044025792716995854809363573024230938982144490698682778727115595556357174760077311940056203685537634676183331835337),(16, 18290655307232148727065654226199602444242458339844133407779676886612239690876865027074428819075988953045307042399895101553946206837848943966924893758413930697904767759880649)],36233⟩,⟨#[(15, 37713775632106884261883561377792),(12, 59433211144759301721605278720),(12, 9673767884308875036327936),(11, 196395226066400312400282899),(10, 820130713065886843591350)],#[(1, 0),(15, 37713775632106884261883561377792),(16, 82834752285421318486787537375966731628815275932543935155333092148775936),(16, 430102624119167214631195645489444890668916158287813567008531043653669732403299930154240260687038896933888),(16, 3177398413933095265645308788631538842165261241714211052198674740791810009605328641270601055127261999064896847670382896660876785574298718483),(16, 19117165691165346824128367700624934857117072521935399568378195245863658881777676629263679589779969896007889462731445558180943373999560601173115662566897661743473453116756937)],37769⟩⟩
private noncomputable def D8c242080ce75Band7 : Band 8 := ⟨12,128,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-128)⟩,⟨#[],#[(1, 0)],(-6272)⟩⟩
private noncomputable def D8c242080ce75Band8 : Band 8 := ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2535341743611384848142189969014784),(12, 67213338934058159989018892983),(11, 113392135821099059380224),(11, 176956544536815770574036115)],#[(1, 0),(16, 2535341743611384848142189969014784),(16, 93673448111167005896958083196020320718215579368769620208933719877552823),(16, 486380350355738391441760194225493957303165953725251299942845744701465772644130073772224759002909642263223),(16, 3376572298738343950188490758420019379763459250867499742222427731339645495460683630844216465835335914231838150536034566361440791972429827914)],39717⟩,⟨#[(16, 2535341743611384848142189969014784),(12, 72880961572650167899780775607),(11, 113392135821099059380224),(11, 232227149524356066690729472)],#[(1, 0),(16, 2535341743611384848142189969014784),(16, 101572833019690186007859222552359301799125823179451415060147715521842871),(16, 527396301800620726249235315752831195338011061946892033551153582036652674510509838131741637009471668948663),(16, 3854839477102843465131782727269128382243315176110723703011073402115941576361822980313099641364775199246628877610329789964967964906131756215)],40375⟩⟩
private noncomputable def D8c242080ce75Band9 : Band 8 := ⟨14,192,(-26),(-16),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(15, 31153781180226727460003805048892416),(15, 31153781180226727460003805048892416)],#[(1, 0),(15, 31153781180226727460003805048892416),(16, 41410794027260384471877002134348534560132503567940349491121623146747904)],768⟩,⟨#[(15, 950819822271523555103825415543),(15, 2852445977553002453471892065655)],#[(1, 0),(15, 950819822271523555103825415543),(16, 947849192633492982071359764265064715341985133085358361909715180270)],19063⟩⟩
private noncomputable def D8c242080ce75Band10 : Band 8 := ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(12, 4837263850483638305329481),(12, 39618918141002248048067516745)],#[(1, 0),(12, 4837263850483638305329481),(13, 12556502524794448568423968460007585982018125908075625990802)],2377⟩,⟨#[(12, 4837812641119836682847415),(12, 22637481506317626491431852361)],#[(1, 0),(12, 4837812641119836682847415),(13, 7173721150943388102083803113768991233080777846705042828800)],2377⟩⟩
private noncomputable def D8c242080ce75Band11 : Band 8 := ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(14, 19811876700813204596935638199),(15, 1267805348636386422288394765312),(15, 1267805348636386422288392373248)],#[(1, 0),(14, 19811876700813204596935638199),(16, 421274878173347436631450630020776959058267929260631863474041946295),(16, 2187384226519114118616760369056083686251142831927580971223770703009204505547392131672173181650650295)],17408⟩,⟨#[(14, 2874592997053084468864468958314496),(14, 4960577128951950886827993467977728),(14, 4960577128951950886827993467977728)],#[(1, 0),(14, 2874592997053084468864468958314496),(15, 40681456591227970612684324823628674696962210512716311270845052878848),(16, 5651804315809784487281686849584723816672473806942439412382040288732828984551442889332869734687492125229056)],15652⟩⟩
private noncomputable def D8c242080ce75Band12 : Band 8 := ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2535341743611384848142189969014784),(13, 2244040248440799192894406656),(12, 14510652475139988570243072)],#[(1, 0),(16, 2535341743611384848142189969014784),(16, 13164283930951712670379379935312165721415622874711194824900605902848),(16, 68352870100305001207730526395400688977523776819050663223869047258439639558081958400058262461693820928)],43520⟩,⟨#[(16, 2535341743611384848142189969014784),(13, 2244040248440376980429340672),(12, 14510652475139988570243072)],#[(1, 0),(16, 2535341743611384848142189969014784),(16, 13164283930951712670379379935312165721415622874711194824900605902848),(16, 68352870100305001207730526395400688977523776819050663223869047258439639558081958400058262461693820928)],43520⟩⟩
private noncomputable def D8c242080ce75Band13 : Band 8 := ⟨18,192,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(14, 2920735593697344039905683238441417),(14, 2920756116422057817850553050485193)],#[(1, 0),(14, 2920735593697344039905683238441417),(15, 30330634214257412735714314704719636438800263152299607296120887780242)],4361⟩,⟨#[(14, 1477823110151332852470333074056192),(14, 1477824174006054113344006815491072)],#[(1, 0),(14, 1477823110151332852470333074056192),(15, 15346366700057874790993931851841913193168113425508504812523542824960)],4471⟩⟩
private noncomputable def D8c242080ce75Band14 : Band 8 := ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 33910688428188516266534202507264),(13, 1547613966827285314975825920),(1, 0)],#[(1, 0),(15, 33910688428188516266534202507264),(15, 1375588791901289631188482392728834486480407250706931512137220096),(15, 55800510647068631949794008451279069372115227352381064506005153762472023062852354475648845086720)],31936⟩,⟨#[(15, 33910688428188516266534202507264),(13, 1547613966827285314975825920),(1, 0)],#[(1, 0),(15, 33910688428188516266534202507264),(15, 1375588791901289631188482392728834486480407250706931512137220096),(15, 55800510647068631949794008451279069372115227352381064506005153762472023062852354475648845086720)],31936⟩⟩
private noncomputable def D8c242080ce75Band15 : Band 8 := ⟨20,256,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(14, 2549955588716368348279526083538944),(14, 2549998027020706476846817019441152)],#[(1, 0),(14, 2549955588716368348279526083538944),(15, 26480171928471235023091998333115338416669975896126911082041314402304)],7790⟩,⟨#[(14, 1993430087064925058872426199265280),(14, 1993492334050914106321317232914432)],#[(1, 0),(14, 1993430087064925058872426199265280),(15, 20701053360388955181784270518925728759182632612624667011417911615488)],6034⟩⟩
private noncomputable def D8c242080ce75Band16 : Band 8 := ⟨21,384,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(14, 2390604583422551817936970109166592),(14, 2390604409326607820325565908395008)],#[(1, 0),(14, 2390604583422551817936970109166592),(15, 24824804442892068871206491244456737996200580787689710461043993495552)],7159⟩,⟨#[(15, 354948653713636993873368562278615040),(15, 354950317539239726760434258048731136)],#[(1, 0),(15, 354948653713636993873368562278615040),(16, 471805374379689282731762508553667483741070486795385441458619143359074304)],8366⟩⟩
private noncomputable def D8c242080ce75Band17 : Band 8 := ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 6046084800696056602878464),(12, 39269538874281525400224852462)],#[(1, 0),(12, 6046084800696056602878464),(13, 12446340928640782565739474884903127456026039175280093531118)],2542⟩,⟨#[(12, 6046084800696056599433216),(12, 49177030698776660971042564590)],#[(1, 0),(12, 6046084800696056599433216),(13, 15585274966993101502184628360714523870436341277443348392430)],2542⟩⟩
private noncomputable def D8c242080ce75Band18 : Band 8 := ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2839584077479694856395892113577728),(14, 2434092183672066544969848203509760)],#[(1, 0),(16, 2839584077479694856395892113577728),(16, 207070293784161062255293526950317268892239645730046201507995850891106048)],46336⟩,⟨#[(16, 2839584077479694856395892113539072),(14, 203031233866094096178049187840)],#[(1, 0),(16, 2839584077479694856395892113539072),(16, 14744011694091916649913541175995205736809712072588379782493975347200)],46336⟩⟩
private noncomputable def D8c242080ce75Band19 : Band 8 := ⟨24,256,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-1024)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def D8c242080ce75Band20 : Band 8 := ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773901435355549190571687936),(13, 12677279714813765751091436196864)],#[(1, 0),(13, 773901435355549190571687936),(14, 514267256257329916799032337401028565660807998947070905732305920)],5120⟩,⟨#[(13, 773901435355549190571688850),(13, 10414325323000090608575834125312)],#[(1, 0),(13, 773901435355549190571688850),(14, 422465317333348819165531650402133520789918559906114170278385554)],5120⟩⟩
private noncomputable def D8c242080ce75Band21 : Band 8 := ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 6391006751360862087131867),(12, 54475408128542276554039307739)],#[(1, 0),(12, 6391006751360862087131867),(13, 17265149776025357869995728465761522966819053785609498185910)],3547⟩,⟨#[(12, 7255199817685796449681408),(12, 57300148308668509063642426258)],#[(1, 0),(12, 7255199817685796449681408),(13, 18160373372256671876665237886865179790745270652855062252434)],2962⟩⟩
private noncomputable def D8c242080ce75Band22 : Band 8 := ⟨27,576,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(14, 44571282280194033336322851310),(14, 3651011994743040875337342619725550)],#[(1, 0),(14, 44571282280194033336322851310),(15, 18956906722292494491851443656584100191809344513910471825314735337692)],12014⟩,⟨#[(14, 608513667632987417247571551191040),(14, 3598718221164997211314986550306011)],#[(1, 0),(14, 608513667632987417247571551191040),(15, 21844750648336975358763431686516696904138832851670983310846834091227)],11355⟩⟩
private noncomputable def D8c242080ce75Band23 : Band 8 := ⟨28,384,(-14),(-2),#[27],{55},(1, 18446744073575333887),⟨#[(17, 7788682976369964217899833943467520)],#[(1, 0),(17, 7788682976369964217899833943467520)],0⟩,⟨#[(16, 287116289480693192250154507520647890432)],#[(1, 0),(16, 287116289480693192250154507520647890432)],0⟩⟩
private noncomputable def D8c242080ce75Band24 : Band 8 := ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 1541532462982927137748684915081216),(14, 3164179695498135128104247362589696)],#[(1, 0),(14, 1541532462982927137748684915081216),(15, 24433133035122330535695782085076251421937693790661350613404371391488)],9984⟩,⟨#[(15, 32009289904706608836574456053760),(14, 3164179696404829492815219243619328)],#[(1, 0),(15, 32009289904706608836574456053760),(16, 269182851493138090381940266763387555943513906878714645838042820555838464)],32256⟩⟩
private noncomputable def D8c242080ce75Band25 : Band 8 := ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 649111392786984377643399183859712),(14, 3650982285995486745499383449527552)],#[(1, 0),(14, 649111392786984377643399183859712),(15, 22326977193420359848727742557633921442634148919936663478154446251264)],11520⟩,⟨#[(15, 851564891031428214775157815343316992),(14, 3650982285995486745499383449527552)],#[(1, 0),(15, 851564891031428214775157815343316992),(16, 876535898128922977591480834066007213726311916807256011644048441901851904)],30464⟩⟩
private noncomputable def D8c242080ce75Band26 : Band 8 := ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(15, 750671492360161260335369718704635904),(15, 750671855087658794029084745729572864)],#[(1, 0),(15, 750671492360161260335369718704635904),(16, 997801843514704455489922288266434969316806726059981831667133494882992128)],18505⟩,⟨#[(15, 2535455950045330977304333764315),(15, 2535466981829974781960540505819)],#[(1, 0),(15, 2535455950045330977304333764315),(16, 842525877887335805918676250145565660910610879651609784386200178102)],18139⟩⟩
private noncomputable def data : Array (Band 8) := #[D8c242080ce75Band0,D8c242080ce75Band1,D8c242080ce75Band2,D8c242080ce75Band3,D8c242080ce75Band4,D8c242080ce75Band5,D8c242080ce75Band6,D8c242080ce75Band7,D8c242080ce75Band8,D8c242080ce75Band9,D8c242080ce75Band10,D8c242080ce75Band11,D8c242080ce75Band12,D8c242080ce75Band13,D8c242080ce75Band14,D8c242080ce75Band15,D8c242080ce75Band16,D8c242080ce75Band17,D8c242080ce75Band18,D8c242080ce75Band19,D8c242080ce75Band20,D8c242080ce75Band21,D8c242080ce75Band22,D8c242080ce75Band23,D8c242080ce75Band24,D8c242080ce75Band25,D8c242080ce75Band26]
private noncomputable def bank (j : J) := data[j.val]?.getD D8c242080ce75Band0

private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h55 : q 55 = (0,6)) (h59 : q 59 = (0,0)) (m19 : ([23,61] : List ℕ).contains (ix (q 19)) = false) :
    siteScore q ≤ 137615 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,55,59} : Finset I) := by
    decide +kernel
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 32 := by decide +kernel
  have unique : Function.Injective (fun j => (bank j).d) := by
    unfold Function.Injective;decide +kernel
  have bounded : ∀ j, (bank j).d ≤ 64 := by decide +kernel
  have item0 : (bank 0).verify = true := by decide +kernel
  have item1 : (bank 1).verify = true := by decide +kernel
  have item2 : (bank 2).verify = true := by decide +kernel
  have item3 : (bank 3).verify = true := by decide +kernel
  have item4 : (bank 4).verify = true := by decide +kernel
  have item5 : (bank 5).verify = true := by decide +kernel
  have item6 : (bank 6).verify = true := by decide +kernel
  have item7 : (bank 7).verify = true := by decide +kernel
  have item8 : (bank 8).verify = true := by decide +kernel
  have item9 : (bank 9).verify = true := by decide +kernel
  have item10 : (bank 10).verify = true := by decide +kernel
  have item11 : (bank 11).verify = true := by decide +kernel
  have item12 : (bank 12).verify = true := by decide +kernel
  have item13 : (bank 13).verify = true := by decide +kernel
  have item14 : (bank 14).verify = true := by decide +kernel
  have item15 : (bank 15).verify = true := by decide +kernel
  have item16 : (bank 16).verify = true := by decide +kernel
  have item17 : (bank 17).verify = true := by decide +kernel
  have item18 : (bank 18).verify = true := by decide +kernel
  have item19 : (bank 19).verify = true := by decide +kernel
  have item20 : (bank 20).verify = true := by decide +kernel
  have item21 : (bank 21).verify = true := by decide +kernel
  have item22 : (bank 22).verify = true := by decide +kernel
  have item23 : (bank 23).verify = true := by decide +kernel
  have item24 : (bank 24).verify = true := by decide +kernel
  have item25 : (bank 25).verify = true := by decide +kernel
  have item26 : (bank 26).verify = true := by decide +kernel
  have checked (j : J) : (bank j).verify = true := by
    fin_cases j
    · exact item0
    · exact item1
    · exact item2
    · exact item3
    · exact item4
    · exact item5
    · exact item6
    · exact item7
    · exact item8
    · exact item9
    · exact item10
    · exact item11
    · exact item12
    · exact item13
    · exact item14
    · exact item15
    · exact item16
    · exact item17
    · exact item18
    · exact item19
    · exact item20
    · exact item21
    · exact item22
    · exact item23
    · exact item24
    · exact item25
    · exact item26
  have lines0 : page 0 = true := by decide +kernel
  have lines1 : page 1 = true := by decide +kernel
  have lines2 : page 2 = true := by decide +kernel
  have lines3 : page 3 = true := by decide +kernel
  have lines4 : page 4 = true := by decide +kernel
  have lines5 : page 5 = true := by decide +kernel
  have lines6 : page 6 = true := by decide +kernel
  have lines7 : page 7 = true := by decide +kernel
  have allRows (i : I) : test i = true := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=8) (n:=8)).surjective i
    have t : page a = true := by
      fin_cases a
      · exact lines0
      · exact lines1
      · exact lines2
      · exact lines3
      · exact lines4
      · exact lines5
      · exact lines6
      · exact lines7
    exact List.all_eq_true.mp t b (List.mem_finRange b)
  have total :
      (∑ i, row i) + (∑ s, col s) +
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 32 * parityCharge 8 (bank j).d)) -
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137615:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e19 : i = 19
    · subst i; unfold more; rw [m19]; simp
    simp [more,e19]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D8c242080ce75

namespace TileEight.Pack.Dda781472e56e
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,2560,3360,6784,3840,13865,(-8791),14528,8878,15680,(-11415),97440,(-12727),8471,24617,19712,(-12727),35140,(-8791),103936,24000,14807,(-15863),152736,10405,16064,21775,8964,(-3712),217952,(-2496),31452,12873,6793,15392,211680,0,10729,11744,34916,0,161024,0,29344,39488,5248,0,227360,(-8791),30995,11689,29952,0,43406,14816,155104,14528,10176,0,277536,0,10688,38592,31397]
private noncomputable def cols : Array ℤ := #[0,90213,61513,49216,49216,61513,0,0,0,49216,28864,19840,19840,28864,49216,90807,61568,28864,12288,5120,5120,12288,28864,0,49216,19840,5120,1024,1024,5120,19840,49216,49216,19840,5120,1024,1024,5120,19840,49216,61568,28864,12288,5120,5120,12288,28864,0,0,49216,28864,19840,19840,28864,49271,90807,0,91200,61568,49271,49271,61568,90944,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,some (2,7),none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (0,6),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 15 || !([49,58] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def Dda781472e56eBand0 : Band 8 := ⟨6,16,(-18),(-28),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(8, 69726042985068343),(10, 593838224159631314837239),(9, 592606161365610135872)],#[(1, 0),(8, 69726042985068343),(10, 702101437187558387651240150449102148502272814),(11, 1958017399331224559710703591673599237403059402034644180228879876866274414)],1006⟩,⟨#[(7, 281492290805760),(11, 192132256266275440968131749),(9, 3458773225774044311415)],#[(1, 0),(7, 281492290805760),(11, 29039401749821405560745263244330076120099307596965),(11, 5683019942646238007449606780686866351943171163255594509011606794306512412)],1646⟩⟩
private noncomputable def Dda781472e56eBand1 : Band 8 := ⟨7,48,(-61),(-51),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(13, 2047868090870089454875238853),(13, 16503755306826980121553990656000),(11, 308195139718990739170246007),(15, 995853206359289916198366746632159232),(10, 993910571677595133150080),(13, 2047868090870089454875238853),(12, 50243865897386493164357048485)],#[(1, 0),(13, 2047868090870089454875238853),(14, 669472521050720514384280620235501234531977713969798744633098693),(14, 277066965188746945527526075770804777690792515571938433453488499874525106440768842471883638588),(16, 24170012043465935936817223191060494433649555792502520072916006603868498306424800688956702752286053500067308430961510151131362229995510302524),(16, 128671828434006582520985622925606715673898147701634684644621234951379035458367613106377918738691374281598778753139162204468749977760439462075389482319519332604074935435791036),(16, 668102330590484760250028365791294964270825796899206900411387757157433528298960040753526179384637431965334831259728694336890457053979501070360993366515907489390371299165104245317633647638836321512901840145537),(16, 3733223573590938305546927949310484699508143500257273222494407597935687441065827605614353176930245454511561697550793495032944831689395788262928324780962878389794796948034256694475093880038261001853571054278236614787170130928942721654928708902)],50248⟩,⟨#[(13, 2031243331460811975905771520),(13, 11885735964167719606624057294848),(11, 223911717010977818877380608),(13, 403620345086750366493505079),(10, 1058843110817052754838400),(13, 2031243331460811975905771520),(12, 41577856051192563257472152567)],#[(1, 0),(13, 2031243331460811975905771520),(14, 482152035057834596417979267684439749606475912571841162679156736),(14, 199941242068690703045020400200837252685521063752309640655148980394465820625145819155179503616),(15, 17008045378457548666198295380516967623254887757475806453130021826623797293625920441257745222558374882441362202899249659480463087159),(15, 788345028543008051283754139743299901507118417472499693467062807141856286771161540341105160329798042653911499661254725433972001105672102653627900787428081291467191),(15, 31979073578169189735771683635331111676176912000434505572501112464623759888148237911933973960527031656210447480878077114584312533417056294403257968272521053139054786029602557495772703169980373431),(15, 1685640775438831195922815012156656796230809829448883612198440240236335275241458776256639093145950873322314480029953305032643021786763618103483700856699016446253460765172639092099639561258094329764749356592231841137824470867374)],29566⟩⟩
private noncomputable def Dda781472e56eBand2 : Band 8 := ⟨8,32,(-44),(-30),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(8, 5368432045217316992),(12, 44573829592921936590389903360),(10, 1069479829931818045286281),(14, 4629068716920892231567858387124224),(11, 214235592997460758173076873)],#[(1, 0),(8, 5368432045217316992),(12, 889937631252190028712598407399893213265017866212081792),(12, 23764986718833967705374588952541181709683530368367894335222876803919757426332681),(15, 48439264115575903367360153613842447333756865270869986376377694058639419915917997106699189889631298052502396347877142785311876875273),(15, 2120573433794547497362559858634319376817970451171652618144182359834337528680205887480646645180483506027583665902961561925402928787361725414149840128013059523938706)],19360⟩,⟨#[(8, 9259401385777070208),(12, 7992195640566021717982775),(11, 250195098794482311072300663),(13, 14116754167493268970710642505157),(11, 172786048951534010639826039)],#[(1, 0),(8, 9259401385777070208),(12, 48056772066994795875322340148948929818273078974316215),(13, 27067209410859255795790809337227358343790138965738879327344423955021101023995835569454),(14, 75496110891972570136530491159286421020385380330600280969327138239376435253194516343876438080946833911670122849025648290547),(14, 27579689994544285253832744150658405636613920294616972581892411145034863430539484331928246719703898563240524480729835020346513301990731918514726830255978)],12522⟩⟩
private noncomputable def Dda781472e56eBand3 : Band 8 := ⟨9,48,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(11, 107929256042168666927158),(10, 422693971428261),(11, 77413761643993591898514290),(12, 37321398165516952812727380333),(13, 11274096795967658693962606433326),(11, 229505682921851836677660499)],#[(1, 0),(11, 107929256042168666927158),(12, 133577323762931007798506352929374279048545621619675),(12, 3708835491024618798854935854600941490919968500245336988656451648648853295257421),(13, 91742584384549283613667731156733933255012645555682083148255049494006939658571996680669704711758349836449573458106),(14, 22359163531909803209293932305033594137545907959492665019989194394164389065552506295897681916440296857216401794852707738876385428178159100241439283094760),(14, 8623828798063796920275631366431607228095833793203550509258053928305342277442569802391747813869170600344613247062834776146621522222593288975733144645523474075629619754231916739357755)],12021⟩,⟨#[(11, 77661819872654487773184),(1, 0),(10, 410317906759144224381275),(11, 308265384565908523395825655),(13, 13537237741991916469697324479666),(11, 302073319865840117913384864)],#[(1, 0),(11, 77661819872654487773184),(11, 11735922405289065323875461376538300994428133376),(11, 1199811633368382653951240743585489799187949085291223752186072657665177947),(12, 334119461572496806146414589643418386767899419730940052467424352349724458781775141082121940636344744601938),(14, 25105191115244198118041059272226233936966803313007686705827120012881900302019271455895953478939803959224507381050582652440461690587789574279491396050436),(14, 9980380713816107575750950566659224837447646880937963211849400270574475709418309340186782533131669569433322471687820432134149198078626303935590477030201534635514427518561938836563364)],11074⟩⟩
private noncomputable def Dda781472e56eBand4 : Band 8 := ⟨10,32,(-24),(-14),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(11, 178250482174384191211570203),(12, 45021112988042721909477679104),(11, 222541564316249210858374363)],#[(1, 0),(11, 178250482174384191211570203),(12, 1312068193573889652626731174065582592154418559785423899),(13, 75560781063743612472548938062126851539984301986429190825785360021640343181581067028726)],4594⟩,⟨#[(11, 189442503604621254555075813),(11, 195646656002596418353598464),(11, 219758766255433355285722387)],#[(1, 0),(11, 189442503604621254555075813),(12, 953187682438874685304671370512681899700947460256789733),(13, 60731178730418582377470097192297324764807373118728119087973021448892166812112409938424)],3846⟩⟩
private noncomputable def Dda781472e56eBand5 : Band 8 := ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2280019631780210250687111223),(10, 1058843110817052754838400),(9, 5613441689749188151),(1, 0),(9, 3041406955592681193856)],#[(1, 0),(13, 2280019631780210250687111223),(14, 90040264651365219761066251131309375273812763273341750229189559),(14, 28534898889026598152269276773993326542022235678565118060384590817690100137076134821579424750),(14, 9043070426031600864723630444184600307643837566971352308743152659456051900428262644939683588413243240582977792360001012718),(14, 3917632207846243731653382024899994560137661444744688889653614821098105298328918334122410374318886259405497559011465469109602500802534145017479248446830)],9310⟩,⟨#[(13, 2263394872370932771717644288),(10, 993847160934309561182025),(9, 6931057453169836032),(6, 245731185360375),(9, 3548692417619693863296)],#[(1, 0),(13, 2263394872370932771717644288),(14, 84515740785028561481288708524012378355025200392145508952589129),(14, 26784107398898605879110399885682467595623838046655730901615374989775429642590555127958094665),(14, 9043036565608947387551875818207744426068053765084649595679950888941334839111973425314987082326173025565330496106135552896),(14, 4093449087069415847246968073918639721801753312876791176171879855230867426920054321580603153490532596139407031619608444893438717780269022089019890074880)],9328⟩⟩
private noncomputable def Dda781472e56eBand6 : Band 8 := ⟨12,32,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-32)⟩,⟨#[],#[(1, 0)],(-1568)⟩⟩
private noncomputable def Dda781472e56eBand7 : Band 8 := ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 153340292049229648336546283575),(11, 174170320641474348701713536),(10, 756317227598032667280000),(7, 36312471019987008)],#[(1, 0),(14, 153340292049229648336546283575),(14, 115755196835454133847718281486212115619231747371909879544267959),(14, 57055889334326089232746955102694271664657326063589790018351090477408676566567164785819764535),(14, 18727334964236452711069694598321656944299546462904434361678468443032338659174898104091517281327944986664267399396372367223)],10167⟩,⟨#[(14, 152276372391466225625774161920),(1, 0),(10, 756317227598032667280000),(7, 67237025826069495)],#[(1, 0),(14, 152276372391466225625774161920),(14, 48258308715654885281812353528223506275763285803847014940672),(14, 20386896815828370675548625016281526194269253029441013957094248468423877579981396684041093760),(14, 7661281480688084066936746901509591529233785623883311701463366397254586109194984213272769208571991519712908524026491421431)],9015⟩⟩
private noncomputable def Dda781472e56eBand8 : Band 8 := ⟨14,48,(-26),(-16),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(13, 475368982172595464563796220672),(13, 475368982172595464563796220672)],#[(1, 0),(13, 475368982172595464563796220672),(14, 38567690162484533772754473598852504714067003825718213083149824)],192⟩,⟨#[(13, 58042610765462176064869056),(13, 174141997665185959300305600)],#[(1, 0),(13, 58042610765462176064869056),(14, 3531444468986213830543273061156680783290728032605815448960)],4608⟩⟩
private noncomputable def Dda781472e56eBand9 : Band 8 := ⟨15,64,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(10, 295220586805362744375),(10, 604758345942870360645175)],#[(1, 0),(10, 295220586805362744375),(11, 11700579723715627807159159779861720584725108322926)],567⟩,⟨#[(10, 295436699055338871863),(10, 539762396120659362316800)],#[(1, 0),(10, 295436699055338871863),(11, 10443989229247798828274875109168443212803744578103)],512⟩⟩
private noncomputable def Dda781472e56eBand10 : Band 8 := ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 77409037152932870651646208),(13, 77409037152932870651646208),(13, 77409037152932870651646208)],#[(1, 0),(13, 77409037152932870651646208),(14, 1569658586964774188310547075849298909816714543647686664704),(14, 497444662479822604633377314904588205961442125105907133809450323589201171984613279544064)],4352⟩,⟨#[(13, 11093205615665471101688669610825),(12, 72512625640261581481866350592),(12, 72531973176895101466626678784)],#[(1, 0),(13, 11093205615665471101688669610825),(14, 826416478327885090445660698514492438357540201019360714613949257),(14, 381234867759156474260419517326425251306385861448376331468884173347944710170774501398791701321)],4700⟩⟩
private noncomputable def Dda781472e56eBand11 : Band 8 := ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 153340292049229648336546283575),(11, 131626446083272667019319),(10, 802063711044575616055)],#[(1, 0),(14, 153340292049229648336546283575),(14, 48596001782605896790229856334393421027133797261933059735662),(14, 15400687709354133500878599776362531515309649041928493799968085969597601544760417989509285)],10661⟩,⟨#[(14, 152276372391466225625774161920),(11, 127566179833528345559040),(10, 738591043264069632000)],#[(1, 0),(14, 152276372391466225625774161920),(14, 48258811605217184737020777806116016430039829800922546962432),(14, 15293827876266607903531868761887941847581957291121011814407872418047292797855365726208000)],10496⟩⟩
private noncomputable def Dda781472e56eBand12 : Band 8 := ⟨18,48,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(12, 44571282023183813496685462656),(12, 44571282023183813503131059328)],#[(1, 0),(12, 44571282023183813496685462656),(13, 28249544141023243291258913905638455244408873823274520283392)],1104⟩,⟨#[(12, 13272797016270871484575516928),(12, 14857093860153990885371881810)],#[(1, 0),(12, 13272797016270871484575516928),(13, 8914143542568341436376039902477502213179383013851281379922)],720⟩⟩
private noncomputable def Dda781472e56eBand13 : Band 8 := ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2047868090870089454875238455),(10, 728204606099693362231),(8, 5296233713699422336)],#[(1, 0),(13, 2047868090870089454875238455),(13, 5070333454733556810032815814508564789531871138148630638),(13, 1120617151862954069319925199258788226996776566140358815199104446073154344089253429486)],7390⟩,⟨#[(13, 2031243331460811975905771520),(10, 664731305618965069824),(8, 9259542123265425536)],#[(1, 0),(13, 2031243331460811975905771520),(13, 5029167519575871205458891634098607847653473370117767168),(13, 1955357679049556554303694385842595466473090216127645337749237651047917299023526494336)],7280⟩⟩
private noncomputable def Dda781472e56eBand14 : Band 8 := ⟨20,64,(-17),(-7),#[39],{19,59},(1, 18446743523953737727),⟨#[(15, 1267747319606713077633732593152)],#[(1, 0),(15, 1267747319606713077633732593152)],(-576)⟩,⟨#[(12, 59428376030911751337508080640)],#[(1, 0),(12, 59428376030911751337508080640)],(-64)⟩⟩
private noncomputable def Dda781472e56eBand15 : Band 8 := ⟨21,96,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(12, 31129840740520416786745657600),(12, 31130185557457483780445964544)],#[(1, 0),(12, 31129840740520416786745657600),(13, 19728690882810336191579883225672757045274046976034634469888)],1513⟩,⟨#[(13, 4912513605861834468164152332800),(13, 4912610331733319845672241861120)],#[(1, 0),(13, 4912513605861834468164152332800),(14, 398542213543135730885085160279626336523639706564311521549100032)],1888⟩⟩
private noncomputable def Dda781472e56eBand16 : Band 8 := ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 369295873819353088055),(10, 691015393289130329047680)],#[(1, 0),(10, 369295873819353088055),(11, 13369134421476991948221513219719808806222804419255)],640⟩,⟨#[(10, 369233888792223744000),(10, 690951982606376952407625)],#[(1, 0),(10, 369233888792223744000),(11, 13369134121882222549300098274809083608658672896585)],585⟩⟩
private noncomputable def Dda781472e56eBand17 : Band 8 := ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 171910903906472090931809871223),(12, 34674110193199677734517473280)],#[(1, 0),(14, 171910903906472090931809871223),(14, 180042527295692496920485380640844622766305912755159388509824375)],11383⟩,⟨#[(14, 170846984248708668221040885760),(12, 11789093209030037341995008)],#[(1, 0),(14, 170846984248708668221040885760),(14, 54144241050469764647889709706672631282253284424833390608384)],11328⟩⟩
private noncomputable def Dda781472e56eBand18 : Band 8 := ⟨24,64,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-256)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def Dda781472e56eBand19 : Band 8 := ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47275386903739565136027),(11, 193475354807675163057063323)],#[(1, 0),(11, 47275386903739565136027),(12, 479080297276984529494821054835091865241161950481311286)],1435⟩,⟨#[(11, 47275385935696886290587),(11, 193475354808643205735908763)],#[(1, 0),(11, 47275385935696886290587),(12, 479080297276685007904390860816871085861748775745971766)],1435⟩⟩
private noncomputable def Dda781472e56eBand20 : Band 8 := ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 443155048583223705655),(10, 842204979774847919194880)],#[(1, 0),(10, 443155048583223705655),(11, 16294279613706185068168151330271174399641289753399)],768⟩,⟨#[(10, 443093063556094361600),(10, 842141569092094542554825)],#[(1, 0),(10, 443093063556094361600),(11, 16294279314111415669246736385360449202077158230729)],713⟩⟩
private noncomputable def Dda781472e56eBand21 : Band 8 := ⟨27,144,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(12, 6097195451366908971196182528),(12, 43781552117126402122620192668)],#[(1, 0),(12, 6097195451366908971196182528),(13, 15805454461168127837538964359802060677010183234279463872412)],2263⟩,⟨#[(11, 42542833934138378158080),(11, 261213000386038640691906240)],#[(1, 0),(11, 42542833934138378158080),(12, 646732076783539532416353285920710527309066822013159104)],1728⟩⟩
private noncomputable def Dda781472e56eBand22 : Band 8 := ⟨28,96,(-14),(-2),#[27],{55},(1, 18446744073575333887),⟨#[(15, 475427007509640430773401045376)],#[(1, 0),(15, 475427007509640430773401045376)],0⟩,⟨#[(14, 4381186172648457574102113793868160)],#[(1, 0),(14, 4381186172648457574102113793868160)],0⟩⟩
private noncomputable def Dda781472e56eBand23 : Band 8 := ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(12, 21049213974958185226618535936),(12, 48287218130159161408445744512)],#[(1, 0),(12, 21049213974958185226618535936),(13, 21972394661331050062015271194593509404064499861538759247232)],2496⟩,⟨#[(13, 1915193541804577563910602752),(11, 212889028778519580990637440)],#[(1, 0),(13, 1915193541804577563910602752),(14, 141458021589759965935911644997857407753487172198775550624400768)],7936⟩⟩
private noncomputable def Dda781472e56eBand24 : Band 8 := ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(12, 4535686243689581787217920),(12, 55716369818293866527957977920)],#[(1, 0),(12, 4535686243689581787217920),(13, 17657222498428888376243571856678262423010267858686579837760)],2880⟩,⟨#[(13, 1683065615321261182513840128),(12, 48288729582581584878563232192)],#[(1, 0),(13, 1683065615321261182513840128),(14, 250731770457075899737611697049906149220317154969670792593279424)],7488⟩⟩
private noncomputable def Dda781472e56eBand25 : Band 8 := ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(13, 10640000764436731620153106178048),(13, 10640017389199599662145896185856)],#[(1, 0),(13, 10640000764436731620153106178048),(14, 863176479540487892177341423316475975052291970118265062568230912)],4297⟩,⟨#[(12, 1597140238039383969968091),(12, 1856933820712095488450523)],#[(1, 0),(12, 1597140238039383969968091),(13, 294160195447211101260211223021649633592229407321006006)],4059⟩⟩
private noncomputable def data : Array (Band 8) := #[Dda781472e56eBand0,Dda781472e56eBand1,Dda781472e56eBand2,Dda781472e56eBand3,Dda781472e56eBand4,Dda781472e56eBand5,Dda781472e56eBand6,Dda781472e56eBand7,Dda781472e56eBand8,Dda781472e56eBand9,Dda781472e56eBand10,Dda781472e56eBand11,Dda781472e56eBand12,Dda781472e56eBand13,Dda781472e56eBand14,Dda781472e56eBand15,Dda781472e56eBand16,Dda781472e56eBand17,Dda781472e56eBand18,Dda781472e56eBand19,Dda781472e56eBand20,Dda781472e56eBand21,Dda781472e56eBand22,Dda781472e56eBand23,Dda781472e56eBand24,Dda781472e56eBand25]
private noncomputable def bank (j : J) := data[j.val]?.getD Dda781472e56eBand0

private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h19 : q 19 = (2,7)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h55 : q 55 = (0,6)) (h59 : q 59 = (0,0)) (m15 : ([49,58] : List ℕ).contains (ix (q 15)) = false) :
    siteScore q ≤ 137611 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,19,23,29,35,41,47,55,59} : Finset I) := by
    decide +kernel
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 8 := by decide +kernel
  have unique : Function.Injective (fun j => (bank j).d) := by
    unfold Function.Injective;decide +kernel
  have bounded : ∀ j, (bank j).d ≤ 64 := by decide +kernel
  have item0 : (bank 0).verify = true := by decide +kernel
  have item1 : (bank 1).verify = true := by decide +kernel
  have item2 : (bank 2).verify = true := by decide +kernel
  have item3 : (bank 3).verify = true := by decide +kernel
  have item4 : (bank 4).verify = true := by decide +kernel
  have item5 : (bank 5).verify = true := by decide +kernel
  have item6 : (bank 6).verify = true := by decide +kernel
  have item7 : (bank 7).verify = true := by decide +kernel
  have item8 : (bank 8).verify = true := by decide +kernel
  have item9 : (bank 9).verify = true := by decide +kernel
  have item10 : (bank 10).verify = true := by decide +kernel
  have item11 : (bank 11).verify = true := by decide +kernel
  have item12 : (bank 12).verify = true := by decide +kernel
  have item13 : (bank 13).verify = true := by decide +kernel
  have item14 : (bank 14).verify = true := by decide +kernel
  have item15 : (bank 15).verify = true := by decide +kernel
  have item16 : (bank 16).verify = true := by decide +kernel
  have item17 : (bank 17).verify = true := by decide +kernel
  have item18 : (bank 18).verify = true := by decide +kernel
  have item19 : (bank 19).verify = true := by decide +kernel
  have item20 : (bank 20).verify = true := by decide +kernel
  have item21 : (bank 21).verify = true := by decide +kernel
  have item22 : (bank 22).verify = true := by decide +kernel
  have item23 : (bank 23).verify = true := by decide +kernel
  have item24 : (bank 24).verify = true := by decide +kernel
  have item25 : (bank 25).verify = true := by decide +kernel
  have checked (j : J) : (bank j).verify = true := by
    fin_cases j
    · exact item0
    · exact item1
    · exact item2
    · exact item3
    · exact item4
    · exact item5
    · exact item6
    · exact item7
    · exact item8
    · exact item9
    · exact item10
    · exact item11
    · exact item12
    · exact item13
    · exact item14
    · exact item15
    · exact item16
    · exact item17
    · exact item18
    · exact item19
    · exact item20
    · exact item21
    · exact item22
    · exact item23
    · exact item24
    · exact item25
  have lines0 : page 0 = true := by decide +kernel
  have lines1 : page 1 = true := by decide +kernel
  have lines2 : page 2 = true := by decide +kernel
  have lines3 : page 3 = true := by decide +kernel
  have lines4 : page 4 = true := by decide +kernel
  have lines5 : page 5 = true := by decide +kernel
  have lines6 : page 6 = true := by decide +kernel
  have lines7 : page 7 = true := by decide +kernel
  have allRows (i : I) : test i = true := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=8) (n:=8)).surjective i
    have t : page a = true := by
      fin_cases a
      · exact lines0
      · exact lines1
      · exact lines2
      · exact lines3
      · exact lines4
      · exact lines5
      · exact lines6
      · exact lines7
    exact List.all_eq_true.mp t b (List.mem_finRange b)
  have total :
      (∑ i, row i) + (∑ s, col s) +
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 8 * parityCharge 8 (bank j).d)) -
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137611:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e15 : i = 15
    · subst i; unfold more; rw [m15]; simp
    simp [more,e15]
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dda781472e56e

namespace TileEight.Pack.Da5bed6fb2458
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[182796,187916,189516,196340,190476,210717,165661,211503,200762,214493,160646,194880,157744,197581,232152,178176,157767,252200,165661,207872,232425,212125,151494,305472,203823,212679,224857,203363,165470,435904,168925,248612,208943,196760,213348,423360,182796,204411,207356,258129,182796,322048,182796,241497,262005,193629,182796,454720,165661,245737,206692,243050,182796,270261,212161,310208,211573,203764,182796,555072,182796,204148,260580,250253]
private noncomputable def cols : Array ℤ := #[0,(-1652),(-59764),(-84666),(-84666),(-59904),0,0,0,(-83828),(-125044),(-143092),(-143092),(-125044),(-84643),(-593),(-59753),(-125044),(-158220),(-172556),(-172556),(-158220),(-125044),0,(-84468),(-143092),(-172556),(-180748),(-180748),(-172556),(-143092),(-84468),(-84596),(-143092),(-172556),(-180748),(-180748),(-172556),(-143092),(-84596),(-59881),(-124975),(-158196),(-172556),(-172556),(-158196),(-124975),0,0,(-84457),(-124975),(-143092),(-143092),(-124975),(-84422),(-1466),0,2153,0,(-84445),(-84445),(-59392),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,some (7,2),none,none,none,some (2,7),none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (0,6),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[],#[11],#[0,3,12],#[13],#[],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def Da5bed6fb2458Band0 : Band 8 := ⟨6,32,(-18),(-28),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(9, 3785919185270264541),(10, 426851238547732478774179),(10, 241051958406395831866)],#[(1, 0),(9, 3785919185270264541),(11, 8250153784281994832013905433636324579791218435200),(11, 1246727990836642471281265472241239332228818571752545917066125287123203770)],1165⟩,⟨#[(8, 9259401385777070208),(12, 38501598047836408322065434566),(10, 604610483901054472159744)],#[(1, 0),(8, 9259401385777070208),(12, 792631396152860806818572910469743748346872411787126854),(12, 19037972666143262239250974924669707130687146596790002641591541128249998246701638)],2630⟩⟩
private noncomputable def Da5bed6fb2458Band1 : Band 8 := ⟨7,96,(-61),(-51),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(14, 257971501016963732203574264029),(14, 4484591079283479795699746447048704),(12, 65739572830231894815681095564),(16, 213281813434361188045394997252271907456),(11, 272758722997445723164678121),(14, 257952157023186215427283206365),(13, 13859199430262071219317062792715)],#[(1, 0),(14, 257971501016963732203574264029),(15, 23285269787831576507111208388193466367215216473000409637924299866333),(15, 1171384804573014238351014978051314178014723850531867481285658914349730096172980837051615092329810025),(17, 11438193806365318608072311387072598766741288557268128035719088598213988843531242614111091040541425085762316359046438824596028094173806822187099237097),(17, 7835914439262664861748530348496665148086043922482368112666964270097577432067337893869538392725545199035248763056560611448583255759270745287617556515176911068232156712275030783293010642),(17, 5207858422687619545154381261566408151846456027006774931731369857628545782541388630148138115807446343406187387079839416836652912523913779708006110376333339232702270087238989191380842021871064790317903954860896732883202991),(17, 3781801943103378894426928329927010567889011351684667815859974097362720908278477009898861757805568093185765929272427567634483607909315435193617102531894408689325724517810424826730793765845154775935431486941007796582910448682957566176187250952334733665257914)],93066⟩,⟨#[(14, 255031213962781182160357294080),(14, 3042551879514781625198474357506048),(12, 49084699889296643616239779840),(15, 138335354439846944065756273634720536),(12, 39623969893136850333673764864),(14, 255031213962781182160357294080),(13, 11610586882612340765969386972753)],#[(1, 0),(14, 255031213962781182160357294080),(15, 15797987925464007270712129736674028512106558941384631441499256520704),(15, 810191414345203679166995921830051013532606932171750237626643035878072311997347203812881503784796160),(16, 11300480298475042784168460347301675308802240772467089701312623223153639675968158976267546141102861512634756337361018704612709044199370537752),(16, 66404641337866561258927352067469435330859795472691531858556002086125623939941570307732378996961245888086406864664236832909746786382571979569500837730030311364741066963567384),(16, 344792610652095558171642408032997843002453012595492071103977291558092318813380489443000045322547668929013271356309774939139433740803965857315121793355667716133396701120060568610857293328616139609724499280664),(16, 2267359045696637800467717847897944494456258940121043068787776236473598076079153353745623917190837411101503449092457628777493169926360771180356133066930297893889428241129277212982303510708096109202834862709148869373602780922820893940021545321)],61949⟩⟩
private noncomputable def Da5bed6fb2458Band2 : Band 8 := ⟨8,64,(-30),(-26),#[7,31,39,63],{15,23,47,55},(3, 2802277560440482483854930828331908574420333602201643665700),⟨#[(11, 5355170312166972906799360),(13, 13715359399615976048515832499154),(15, 951638256188095198343147085069549824),(12, 69783210642346189962945516613)],#[(1, 0),(11, 5355170312166972906799360),(13, 34173336340837917590711427031126472803674957896129932053714),(15, 1938001884901886998744936362162922783403630862569171185585788264823026532631176632845022090616180178),(16, 23724387515387618576969375616061196746532655414015455684621683951082737336488138053094300291520090176010674517359712563864024068340229542423)],30092⟩,⟨#[(11, 84211924693782461296640),(13, 11033699871251355313846306924881),(14, 2876521818242312132874983694722525),(13, 10402160640453139477753731680338)],#[(1, 0),(11, 84211924693782461296640),(13, 27319389153363133043418708576775901411890459967895238797649),(15, 903288038120751692589905725791625193784222765346542847289367043386622946184672647312199392993881902),(15, 48017048833638305439664755939292671742164462323905905028279513500701240150248897447818750064195816006274004129366197119896093144960)],18164⟩⟩
private noncomputable def Da5bed6fb2458Band3 : Band 8 := ⟨9,96,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(12, 11874780837612938485395677),(12, 1049279036679221076396335),(12, 42201185153603766150239213422),(13, 9565559201882763424321305432122),(13, 18526873470684323134387234283136),(13, 12417984012956734606285040497396)],#[(1, 0),(12, 11874780837612938485395677),(13, 1881448093169206656102807504009096692575657318458903052),(14, 69427488123852855074506097204608441248560446523228084180799665964201947095602303112131187066),(14, 60970574857558425345698699020878331979004967140581161763370308041153714576273821892588011763661249121930843464069289845172),(15, 1485705817456609269049659934819991488102651913598100860586653589845120016868790887567843965707408475917947979569882519071038853591362740732294213466521495020191796),(15, 82612444501845403585840031580943455525920454660909892309288007238336585860542143526645407238193139966320357397233875385434764950394167799879372029245985236687267324315167469645110657609016365864)],24818⟩,⟨#[(12, 11048164935363139174805504),(11, 249794357055599506836901225),(11, 57227776861736809395948701),(12, 74520831496332591691125493504),(14, 3035247800137974391858767234294493),(10, 1072863500862776054382592)],#[(1, 0),(12, 11048164935363139174805504),(12, 618825455716376686222042480924331255559243658024240489),(13, 30832788974191999047552652054192204341740995945415980472857484338381525442765766601222),(14, 59346374903321228745631164431180664823025472703760925637372591059781957894439355255648781791015791000901134465641675905286),(15, 1698136012532352355932131606902391284168739039187069570542375008564032442248426314904644393615977258850209435257453579695073624709505066403855814337389087225494499),(15, 72930305444925083886064590594774958223907027415589333969948543265372453596577222925257109935680055303906934948695787984307056502780269460753537609395817578343901652143021721942154919980979928035)],19518⟩⟩
private noncomputable def Da5bed6fb2458Band4 : Band 8 := ⟨10,64,(-24),(-14),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(12, 33783987042733033389408487343),(13, 13254926717661149738272193160588),(12, 52005573564513264486842038330)],#[(1, 0),(12, 33783987042733033389408487343),(13, 43522561262665299059861041084428585022958192028379697679675),(14, 311527686370864317369768837245136818549311200801594097319014499243148764737155082698668610933)],9624⟩,⟨#[(12, 45467920604959464321447458967),(11, 200647417498104956177924096),(12, 44801310883489826685509961996)],#[(1, 0),(12, 45467920604959464321447458967),(13, 22542887817745546550985531598135935023685762280046912202903),(13, 90967943445621972704988572192977997343342699801103401425241912068639152027758032810403)],5842⟩⟩
private noncomputable def Da5bed6fb2458Band5 : Band 8 := ⟨11,160,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(14, 287684204864396977023161336030),(12, 38733766032164632742401816623),(10, 523938021178082864349),(7, 384179939549),(11, 140758323395341443028722816)],#[(1, 0),(14, 287684204864396977023161336030),(15, 3295147508562216064561563811202978861842182063242530209686515583245),(15, 133667062957102139132611133748682508227212299970353563089136650023952342382590624045103673601296874),(15, 5422180242826081750760306445901840609035644555969729615693918060452188242380777702340172404640684047022560810214333001551954610759),(15, 322210907967491504606154218451180336974378209342265271597208867339030939255175968052306369923466640930145541431952554315364531894241469082328816255154645071072967)],18692⟩,⟨#[(14, 284744192888062054199323525120),(11, 297389774914739621437734831),(9, 7977936427586122752),(8, 14323290450251794118),(10, 1127370459271708476894138)],#[(1, 0),(14, 284744192888062054199323525120),(15, 3237545458582274660555063913331911477304442613592069191923041535919),(15, 131330446202816796498632224726298486189068674122043528259619658062534509299087438830978843524171695),(15, 5863533847402927847887391836948162250614855152334980849527188389224682308571405346068972586226643334206000229157478387542296004725),(15, 342640659779819397696748320440056042388233139515960599127387713583666039404903041891871183746175307103817401633824121327961329839931772260544144581730319663074351)],18633⟩⟩
private noncomputable def Da5bed6fb2458Band6 : Band 8 := ⟨12,64,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-64)⟩,⟨#[],#[(1, 0)],(-3136)⟩⟩
private noncomputable def Da5bed6fb2458Band7 : Band 8 := ⟨13,192,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(15, 19360765001204166926751509479645),(12, 46820870580228180126205716945),(11, 43903436590100373133591040),(7, 13050584595803892)],#[(1, 0),(15, 19360765001204166926751509479645),(15, 3983027923047657032270454170399095405237281318728689929670788123310),(15, 180928780867627657504787093418845560269742075965808128701319651346296811705539363505680525391301806),(15, 7401621946594823150633401939020063479103119083758326807812591016536149887259649815387656136515765485994745379831695198258916625698)],20095⟩,⟨#[(14, 299600709532810284594836275200),(12, 47285263377773865609832384861),(9, 2902220719763013411642),(7, 52767362218204532)],#[(1, 0),(14, 299600709532810284594836275200),(15, 4022513654693369951000628341603008258106777789892283266495723506013),(15, 184132551600336603748520086361337935699561872603899678539911958558355171880712249665792702629513879),(15, 7721126078936604678776450992616752021972914458671388807320282866046315558263241266072404197878582662937766659831375805711898741515)],19153⟩⟩
private noncomputable def Da5bed6fb2458Band8 : Band 8 := ⟨14,96,(-26),(-16),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(14, 28803660192600501523450198993),(14, 7429453842437675947035753425)],#[(1, 0),(14, 28803660192600501523450198993),(15, 74775706377554599634594241935958217206988040124192748809058210)],1489⟩,⟨#[(14, 7429453873493016332872983936),(14, 22286547844334221829464925568)],#[(1, 0),(14, 7429453873493016332872983936),(15, 57854477653100076811493122983094020218772180904358022047877888)],9216⟩⟩
private noncomputable def Da5bed6fb2458Band9 : Band 8 := ⟨15,128,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(11, 37789437345121252602078),(11, 147674399725095581826514095)],#[(1, 0),(11, 37789437345121252602078),(12, 365675136801425803309995458583042689208200841978762637)],1199⟩,⟨#[(11, 6992501622797071256029230),(11, 152966028116142085561695255)],#[(1, 0),(11, 6992501622797071256029230),(12, 395988230995584720611035397722607059622658560265454661)],1093⟩⟩
private noncomputable def Da5bed6fb2458Band10 : Band 8 := ⟨16,128,(-14),(-10),#[31,63],{15,47},(2, 141784319550391026433849381059715312298),⟨#[(11, 37778940870158566032093),(11, 43974695153245010791498752)],#[(1, 0),(11, 37778940870158566032093),(12, 108949386511585258458650995831174057108306462773348061)],1024⟩,⟨#[(13, 19016616121284942490713322422272),(13, 19016616121284943053663275843584)],#[(1, 0),(13, 19016616121284942490713322422272),(14, 1542745268342937824526555301942858988408248273212203804376694784)],5632⟩⟩
private noncomputable def Da5bed6fb2458Band11 : Band 8 := ⟨17,256,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(15, 19360765001177648922880297894109),(12, 15828514379106381385289949),(11, 81574440075364560845021)],#[(1, 0),(15, 19360765001177648922880297894109),(15, 785369855333166524620026186190733370669488441112520889319686586),(15, 31858386193051644760225306581145807946923379183704269570530127720267595745618327315335489290903)],20700⟩,⟨#[(14, 299600709531152858776894177280),(12, 15115262906532767491162112),(10, 1100962273865503795200)],#[(1, 0),(14, 299600709531152858776894177280),(15, 777786653609041689893753928727650722858630935742504898654109696),(15, 31550774985813533335745334106339768975520013401731032490051516457639502472569512862360696520704)],20177⟩⟩
private noncomputable def Da5bed6fb2458Band12 : Band 8 := ⟨18,96,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(13, 11409551771660361537092837181580),(13, 11409551771660361537144388421772)],#[(1, 0),(13, 11409551771660361537092837181580),(14, 925638685941397890734765000339521931164898448281769679314620696)],2092⟩,⟨#[(13, 1585027506134217666743395947008),(13, 3803183914442054635615813637504)],#[(1, 0),(13, 1585027506134217666743395947008),(14, 218562406186492657433424338065928294569183921330909918812710784)],1440⟩⟩
private noncomputable def Da5bed6fb2458Band13 : Band 8 := ⟨19,288,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(14, 257971501016963732203574264029),(11, 5368926954575196745629952),(10, 371215360721938621685271)],#[(1, 0),(14, 257971501016963732203574264029),(14, 3597146358067716841630390743647219527895746215615912953119197),(14, 11134798979136088060237026740359688583881186910406325222758882163336909507068757476268295156)],14665⟩,⟨#[(14, 255031213962781182160357294080),(11, 8844588683715455515480122),(10, 660568682522729410653743)],#[(1, 0),(14, 255031213962781182160357294080),(14, 5906328972117505573992281828004936243737007359822993197793338),(14, 19665112490655105662649783422387805883102087444744048630745380635466406957248842997400486505)],14537⟩⟩
private noncomputable def Da5bed6fb2458Band14 : Band 8 := ⟨20,128,(-17),(-7),#[39],{19,59},(1, 18446743523953737727),⟨#[(16, 162265466699419018989488599763968)],#[(1, 0),(16, 162265466699419018989488599763968)],(-1152)⟩,⟨#[(13, 15212735695547148716192519165952)],#[(1, 0),(13, 15212735695547148716192519165952)],(-128)⟩⟩
private noncomputable def Da5bed6fb2458Band15 : Band 8 := ⟨21,192,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(13, 7145854134269946964320844780032),(13, 7146262253214753554615790211584)],#[(1, 0),(13, 7145854134269946964320844780032),(14, 579738283883140825567758127108295520843771948407454384072434688)],2694⟩,⟨#[(14, 1202094248414527168370529456366592),(14, 1202108195433988801269942416581632)],#[(1, 0),(14, 1202094248414527168370529456366592),(15, 12483139958242570100814015900329534687397730698555468912454394726400)],3601⟩⟩
private noncomputable def Da5bed6fb2458Band16 : Band 8 := ⟨22,160,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(11, 47247610477812934486144),(11, 174133381018442453793113344)],#[(1, 0),(11, 47247610477812934486144),(12, 431178099563309713739431525784966363151194591224878464)],1280⟩,⟨#[(11, 47242131848866238062592),(11, 174131679304049854373692544)],#[(1, 0),(11, 47242131848866238062592),(12, 431178096172899545192235832880520409824220509219898496)],1152⟩⟩
private noncomputable def Da5bed6fb2458Band17 : Band 8 := ⟨23,352,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(15, 21767417192935965118557519858223),(13, 1477133485923249518677254365)],#[(1, 0),(15, 21767417192935965118557519858223),(15, 882996674797997686198429557188465641854565548115504026261605132)],22470⟩,⟨#[(15, 21579244564391694730396261122048),(13, 1431490964635960440051990528)],#[(1, 0),(15, 21579244564391694730396261122048),(15, 875363254727447447680471915982913088626671431985810094611464192)],22167⟩⟩
private noncomputable def Da5bed6fb2458Band18 : Band 8 := ⟨24,128,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-512)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def Da5bed6fb2458Band19 : Band 8 := ⟨25,320,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(12, 6047581245500922187244323),(12, 35345364188181017165307341382)],#[(1, 0),(12, 6047581245500922187244323),(13, 11201802746840884025528036597684432902231945328335992753513)],2630⟩,⟨#[(12, 6047581202996618981277696),(12, 49523646200608164367458896384)],#[(1, 0),(12, 6047581202996618981277696),(13, 15695628235339688140363143008606522930634812167188369115648)],2560⟩⟩
private noncomputable def Da5bed6fb2458Band20 : Band 8 := ⟨26,192,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(11, 56692310072274810402944),(11, 196958723493216970199055767)],#[(1, 0),(11, 56692310072274810402944),(12, 487699395137530449694342324094327641606320661383636503)],1431⟩,⟨#[(11, 56689390315144534485038),(11, 197109908429753664647869766)],#[(1, 0),(11, 56689390315144534485038),(12, 488073629116044379116935726267493711463076824979486068)],1350⟩⟩
private noncomputable def Da5bed6fb2458Band21 : Band 8 := ⟨27,288,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(13, 348255664587916550789776151),(13, 12304297845542255415002753144448)],#[(1, 0),(13, 348255664587916550789776151),(14, 499092220712402611081948854535358643615825448056558876090931607)],5760⟩,⟨#[(13, 1988722680235479532721929191424),(13, 11409899998969996491578950790877)],#[(1, 0),(13, 1988722680235479532721929191424),(14, 543486593802510746394122695917574495255157843032764993915801309)],4608⟩⟩
private noncomputable def Da5bed6fb2458Band22 : Band 8 := ⟨28,192,(-14),(-2),#[27],{55},(1, 18446744073575333887),⟨#[(16, 60850942758580221297125876601600)],#[(1, 0),(16, 60850942758580221297125876601600)],0⟩,⟨#[(15, 1121559890356512530897409931600724736)],#[(1, 0),(15, 1121559890356512530897409931600724736)],0⟩⟩
private noncomputable def Da5bed6fb2458Band23 : Band 8 := ⟨29,448,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 243097330028079097532547197463),(13, 10775803865561984359663757429190)],#[(1, 0),(14, 243097330028079097532547197463),(15, 7162085479430614695155390274267525859103175108253768262505341039581)],15127⟩,⟨#[(14, 240176386967674064265889710080),(12, 47053812374354075247987132800)],#[(1, 0),(14, 240176386967674064265889710080),(15, 4002612727178452083148022621173319183864987177388365967579137706368)],14976⟩⟩
private noncomputable def Da5bed6fb2458Band24 : Band 8 := ⟨31,480,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 213385862372417389777113179031),(13, 14262229892189908054019187676358)],#[(1, 0),(14, 213385862372417389777113179031),(15, 9478949469367546791143228367181748926760329206286958474355274594397)],14871⟩,⟨#[(14, 210464919312012356516629708800),(13, 14262229892189908054019187676800)],#[(1, 0),(14, 210464919312012356516629708800),(15, 9478941886397236555170683874236207187817909931516078540667958072960)],14720⟩⟩
private noncomputable def Da5bed6fb2458Band25 : Band 8 := ⟨32,256,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(12, 2801504097587004313651444),(12, 12155089165509185719902501736)],#[(1, 0),(12, 2801504097587004313651444),(13, 3850865176912408037900114986638441798145395376867082597468)],2920⟩,⟨#[(14, 19811299356271232679781198778),(14, 19810860149375635147966704570)],#[(1, 0),(14, 19811299356271232679781198778),(15, 51427545344296341027221827167114482430830396230664817545369460)],11194⟩⟩
private noncomputable def data : Array (Band 8) := #[Da5bed6fb2458Band0,Da5bed6fb2458Band1,Da5bed6fb2458Band2,Da5bed6fb2458Band3,Da5bed6fb2458Band4,Da5bed6fb2458Band5,Da5bed6fb2458Band6,Da5bed6fb2458Band7,Da5bed6fb2458Band8,Da5bed6fb2458Band9,Da5bed6fb2458Band10,Da5bed6fb2458Band11,Da5bed6fb2458Band12,Da5bed6fb2458Band13,Da5bed6fb2458Band14,Da5bed6fb2458Band15,Da5bed6fb2458Band16,Da5bed6fb2458Band17,Da5bed6fb2458Band18,Da5bed6fb2458Band19,Da5bed6fb2458Band20,Da5bed6fb2458Band21,Da5bed6fb2458Band22,Da5bed6fb2458Band23,Da5bed6fb2458Band24,Da5bed6fb2458Band25]
private noncomputable def bank (j : J) := data[j.val]?.getD Da5bed6fb2458Band0

private noncomputable def test := oneRow pins free more 16 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h15 : q 15 = (7,2)) (h19 : q 19 = (2,7)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h55 : q 55 = (0,6)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137610 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,15,19,23,29,35,41,47,55,59} : Finset I) := by
    decide +kernel
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 16 := by decide +kernel
  have unique : Function.Injective (fun j => (bank j).d) := by
    unfold Function.Injective;decide +kernel
  have bounded : ∀ j, (bank j).d ≤ 64 := by decide +kernel
  have item0 : (bank 0).verify = true := by decide +kernel
  have item1 : (bank 1).verify = true := by decide +kernel
  have item2 : (bank 2).verify = true := by decide +kernel
  have item3 : (bank 3).verify = true := by decide +kernel
  have item4 : (bank 4).verify = true := by decide +kernel
  have item5 : (bank 5).verify = true := by decide +kernel
  have item6 : (bank 6).verify = true := by decide +kernel
  have item7 : (bank 7).verify = true := by decide +kernel
  have item8 : (bank 8).verify = true := by decide +kernel
  have item9 : (bank 9).verify = true := by decide +kernel
  have item10 : (bank 10).verify = true := by decide +kernel
  have item11 : (bank 11).verify = true := by decide +kernel
  have item12 : (bank 12).verify = true := by decide +kernel
  have item13 : (bank 13).verify = true := by decide +kernel
  have item14 : (bank 14).verify = true := by decide +kernel
  have item15 : (bank 15).verify = true := by decide +kernel
  have item16 : (bank 16).verify = true := by decide +kernel
  have item17 : (bank 17).verify = true := by decide +kernel
  have item18 : (bank 18).verify = true := by decide +kernel
  have item19 : (bank 19).verify = true := by decide +kernel
  have item20 : (bank 20).verify = true := by decide +kernel
  have item21 : (bank 21).verify = true := by decide +kernel
  have item22 : (bank 22).verify = true := by decide +kernel
  have item23 : (bank 23).verify = true := by decide +kernel
  have item24 : (bank 24).verify = true := by decide +kernel
  have item25 : (bank 25).verify = true := by decide +kernel
  have checked (j : J) : (bank j).verify = true := by
    fin_cases j
    · exact item0
    · exact item1
    · exact item2
    · exact item3
    · exact item4
    · exact item5
    · exact item6
    · exact item7
    · exact item8
    · exact item9
    · exact item10
    · exact item11
    · exact item12
    · exact item13
    · exact item14
    · exact item15
    · exact item16
    · exact item17
    · exact item18
    · exact item19
    · exact item20
    · exact item21
    · exact item22
    · exact item23
    · exact item24
    · exact item25
  have lines0 : page 0 = true := by decide +kernel
  have lines1 : page 1 = true := by decide +kernel
  have lines2 : page 2 = true := by decide +kernel
  have lines3 : page 3 = true := by decide +kernel
  have lines4 : page 4 = true := by decide +kernel
  have lines5 : page 5 = true := by decide +kernel
  have lines6 : page 6 = true := by decide +kernel
  have lines7 : page 7 = true := by decide +kernel
  have allRows (i : I) : test i = true := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=8) (n:=8)).surjective i
    have t : page a = true := by
      fin_cases a
      · exact lines0
      · exact lines1
      · exact lines2
      · exact lines3
      · exact lines4
      · exact lines5
      · exact lines6
      · exact lines7
    exact List.all_eq_true.mp t b (List.mem_finRange b)
  have total :
      (∑ i, row i) + (∑ s, col s) +
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 16 * parityCharge 8 (bank j).d)) -
        16 * (∑ d ∈ range (64+1), parityCharge 8 d) < 16 * (4*((137610:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h15]; exact Option.some.inj ((show seat pins 15 = some (7,2) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 16 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Da5bed6fb2458

namespace TileEight.Pack.Dd126776a56b7
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[(-7364),(-7044),(-6944),(-6516),(-6884),(-5628),(-8456),(-5564),(-6216),(-5412),(-8752),12180,(-8948),(-6288),(-4322),9600,(-8948),(-3020),(-8456),12992,(-4400),(-5424),(-9340),19092,(-6056),(-5352),(-4776),(-6060),(-7816),27244,(-7676),(-3108),(-5720),(-6520),(-5380),26460,(-7364),(-6032),(-5840),(-3284),(-7364),20128,(-7364),(-3736),(-2462),(-6708),(-7364),28420,(-8456),(-3524),(-5820),(-3616),(-7364),(-2028),(-5476),19388,(-5572),(-6080),(-7364),34692,(-7364),(-6028),(-2408),(-3208)]
private noncomputable def cols : Array ℤ := #[0,18572,15036,13516,13516,15036,0,0,0,13528,10984,9844,9844,10984,13516,18712,15040,10984,8900,8004,8004,8900,10984,0,13520,9844,8004,7492,7492,8004,9844,13520,13516,9844,8004,7492,7492,8004,9844,13516,15032,10984,8900,8004,8004,8900,10984,0,0,0,10984,9844,9844,10984,13588,18652,0,18740,15036,13516,13516,15036,18696,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,some (6,1),none,none,none,some (2,7),none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (0,6),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[],#[11],#[0,3,12],#[13],#[],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def Dd126776a56b7Band0 : Band 8 := ⟨6,2,(-18),(-28),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(5, 154891461124),(7, 33831576685969488),(5, 292334609052)],#[(1, 0),(5, 154891461124),(7, 20471902167141932229853177065556),(7, 12963317140172550545615057863905070907781889648)],96⟩,⟨#[(4, 2282258568),(8, 10706353737990676628),(5, 558354407952)],#[(1, 0),(4, 2282258568),(8, 813175410193166653205278230847986844),(8, 64605250024092920786990194810879703282267543798328492)],172⟩⟩
private noncomputable def Dd126776a56b7Band1 : Band 8 := ⟨7,6,(-61),(-51),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(10, 969400744284091392000),(10, 992666285585582319333376),(8, 12105746891432044688),(12, 58504891657181072413572055040),(7, 63226346934909040),(10, 969400744284091392000),(9, 3105114286535501586768)],#[(1, 0),(10, 969400744284091392000),(11, 19200950767193277255552746295477813536846434156544),(11, 3481595553811479068720360586447290574746675397152323986186675121108730000),(13, 151531529678761882005295152945152567885442524257492235118963929704117613193318331188351454496009274588914331091088),(13, 385595127681558299230371405887636319331171191633308189716900155179123118815812196438262357740516390249107071459353673193792486200179075645696),(13, 954687297904286023316605300598603206695037455219440650410342836672392493053271790916627099871187953183901083738170168076255020996146067623005443391250611703672841240832),(13, 2555337162360831558452119948911223481031527101024965842750102770664094443659684620883622682905403768198306139379733522909607060079055761833766189541324839016658404413879985746900299235035677131344)],6154⟩,⟨#[(10, 969400744284091392000),(10, 633415561556718421925888),(8, 17941466790761363456),(10, 329022640529011300),(6, 232272717417012),(10, 969400744284091392000),(8, 17361640446319707284)],#[(1, 0),(10, 969400744284091392000),(11, 12255426620659313607147545484575245882884835917824),(11, 2708222342623669741647095021230436046936914668882446663251017430868836352),(12, 109803007441300247836178143427887709033495103003698251596805090766923365448335946242544356646677363999332),(12, 2264733068483313285109226913734739065370403858455237461157207119084419645611948250509050454909053615142893691823473379382182937240),(12, 43806311106595345934735987058005833623882752954805444628170173277740455706506052150610040156347066397847394677316895816404849004734105856009617134613037720),(12, 1090532340597376278991109944325676483529574037630655538150549467445705881538656596712728550908655596493973775960404490945494981296692485643846632665103866215325380223313100212224812)],3454⟩⟩
private noncomputable def Dd126776a56b7Band2 : Band 8 := ⟨8,4,(-32),(-28),#[7,31,39,63],{15,23,47,55},(3, 2802277560440482483854930828331908574420333602201643665700),⟨#[(6, 212206083900464),(8, 13884786767661930680),(11, 259426783427825287324860752),(9, 2920000297776918440244)],#[(1, 0),(6, 212206083900464),(8, 1250712001858518944426145360415082728),(11, 6753178414317896617028536521739046945296714000550926172441026665659810360),(12, 318120872771879978691288352594088613077990290063901536201665034867052732555067230641179070762725431100268)],2216⟩,⟨#[(6, 125348620551452),(9, 2587238609983670200600),(10, 860328977885020728017616),(9, 2587238609985280813336)],#[(1, 0),(6, 125348620551452),(9, 26253690098255010839183205271380340924724),(11, 3576878096680770863596761594298747213423290474346038101320570368566502404),(11, 686608605458887960768257949752042507799921994869528011480239565237444578351614447703484342527260)],1328⟩⟩
private noncomputable def Dd126776a56b7Band3 : Band 8 := ⟨9,6,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(8, 40691157571768320),(8, 11303152075174040),(8, 7226105076200027272),(9, 2551136770206106498432),(10, 642915499180102074876568),(9, 1773841800424122884340)],#[(1, 0),(8, 40691157571768320),(9, 23985932190093402961472871803534856344),(9, 78838552323940113651555991261877613450917062275876552663328),(10, 731431053585706816559859241590690735460254390112211702184867976202438791286768475620000),(11, 72540653301257676140801394624889824694741339331202961873183128403369301380505682640733896182165978244682803084876727608),(11, 13249587489627287435722121780091324557918184662365241118016695680892318652120745248318080285105461962993726321396052336347847205914779724408364)],1602⟩,⟨#[(7, 531921173888000),(7, 42786822951214136),(7, 47837277175955068),(9, 2513198306207111192848),(10, 831893321895298514748048),(7, 54467057261752368)],#[(1, 0),(7, 531921173888000),(8, 398605503147756022180813288749707320),(9, 125972093143272105418180733598582593169270058380711464949940),(10, 840281279246023467937979172060611895656004504513705046875730223323040600955846448968132),(11, 89569711463018325152535687548357538571852586560443134524051603503435862843072491865345065469057515385024394561772217428),(11, 14679169053472828582529286530090403842182027417450905163289263927074680896549286897574193875949308142202566143363959602921824752141287689806980)],1386⟩⟩
private noncomputable def Dd126776a56b7Band4 : Band 8 := ⟨10,4,(-24),(-14),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(8, 13586234779447103616),(10, 817712554660082613428224),(8, 16429377955477082340)],#[(1, 0),(8, 13586234779447103616),(10, 1227674488832094179242009696747475549404078208),(11, 3825354481333232540542617961611209980944489375048749668443775680262529380)],1044⟩,⟨#[(8, 11283963104796380316),(8, 12447017671589668864),(8, 13884777971100982444)],#[(1, 0),(8, 11283963104796380316),(9, 27960424054946356797264959050923648387228),(10, 856524536860372684867030825636555455165709128617672106058445209928)],500⟩⟩
private noncomputable def Dd126776a56b7Band5 : Band 8 := ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(10, 1080207415172228096000),(7, 54395065220540512),(3, 9584932),(7, 42804412972925004),(6, 211107049376816)],#[(1, 0),(10, 1080207415172228096000),(11, 2203765349118391569605694219452380944113034346592),(11, 346833839844454510423291773672558935643561969412001830335628247658684516),(11, 92063981264102298064377812682894902032844567035143570135732580454591467516845656871950618902704),(11, 17696755967011586487021002668768752638203691292571747238306904925996042569971383577295319128333651409261866782032150752)],1166⟩,⟨#[(10, 1080207415172228096000),(6, 141837545243680),(6, 2512556017920),(5, 851208856344),(4, 3423387660)],#[(1, 0),(10, 1080207415172228096000),(10, 45920372939891117240995384124000237691805728),(10, 54213238978330307710780961938096244610663875052680820346728685600),(11, 29455668093278960906660694885905465364486196076508319804129024514571826943659264295015609729080),(11, 5397324828039279806405228775737726598928830906583870219469382429925854236491253854349800046978935926122737850239639620)],1046⟩⟩
private noncomputable def Dd126776a56b7Band6 : Band 8 := ⟨12,4,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-4)⟩,⟨#[],#[(1, 0)],(-196)⟩⟩
private noncomputable def Dd126776a56b7Band7 : Band 8 := ⟨13,12,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 72643584556649506848768),(8, 9244769085034615936),(7, 13829933207004184),(6, 211158044950576)],#[(1, 0),(11, 72643584556649506848768),(11, 2935408807718234367398451453818342278211326623872),(11, 526447853203327181532824186296384599700041322885052801719589590582657176),(11, 104597876566124722748613333891639963307563643243731869470039122389889791154863385987347755892936)],1280⟩,⟨#[(11, 72643584556649506848768),(6, 178671321089572),(5, 709340713620),(6, 142970871481376)],#[(1, 0),(11, 72643584556649506848768),(11, 924862344247876469175893325372297760641080352804),(11, 208812425808145187071484457285581827738199365791836662313580253224665144),(11, 48250392469545815427534383310779972508194862448194632837548443625021480009346774453637385125976)],1124⟩⟩
private noncomputable def Dd126776a56b7Band8 : Band 8 := ⟨14,6,(-26),(-16),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(10, 28334226024601083274080),(10, 103965948854541165945760)],#[(1, 0),(10, 28334226024601083274080),(11, 2558609708393367792985111514653547387916173428480)],88⟩,⟨#[(10, 27724291505564000808),(10, 83226811797722382888)],#[(1, 0),(10, 27724291505564000808),(11, 803872876909445440352774341085050405237408848)],528⟩⟩
private noncomputable def Dd126776a56b7Band9 : Band 8 := ⟨15,8,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(7, 21394808032568360),(7, 39574999044464712)],#[(1, 0),(7, 21394808032568360),(8, 562321305535639013147891831707439216)],110⟩,⟨#[(7, 1276688835611392),(7, 38484006484316482)],#[(1, 0),(7, 1276688835611392),(8, 365537867860827334423637136303872066)],68⟩⟩
private noncomputable def Dd126776a56b7Band10 : Band 8 := ⟨16,8,(-16),(-12),#[31,63],{15,47},(2, 141784319550391026433849381059715312298),⟨#[(8, 9077982473797856),(8, 9077982473797856)],#[(1, 0),(8, 9077982473797856),(9, 5337742176646703812967866973703848384)],192⟩,⟨#[(9, 2660950727138991947776),(9, 2660950727138991947776)],#[(1, 0),(9, 2660950727138991947776),(10, 803567962765900283009414813143154031364964352)],256⟩⟩
private noncomputable def Dd126776a56b7Band11 : Band 8 := ⟨17,16,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 72643584556649506848768),(8, 61036969091192832),(3, 9584932)],#[(1, 0),(11, 72643584556649506848768),(11, 10978503378495814103547474401787003398845808640),(11, 15469260497238506383046816273839730299089493984051342739628760305164292)],1236⟩,⟨#[(11, 72643584556649506848768),(8, 61036969292519424),(7, 301403626086912)],#[(1, 0),(11, 72643584556649506848768),(11, 10978503378495814103547474401787003398845808640),(11, 1659024532421789019300068981689998553824157711969135491125901648642048)],1300⟩⟩
private noncomputable def Dd126776a56b7Band12 : Band 8 := ⟨18,6,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(9, 2658926908849401127028),(9, 2658926908849413744756)],#[(1, 0),(9, 2658926908849401127028),(10, 803415282071959272115993674109200987538563304)],110⟩,⟨#[(9, 739600834055165255968),(9, 886308406668677955888)],#[(1, 0),(9, 739600834055165255968),(10, 245569725575200525941137906503011111943995984)],90⟩⟩
private noncomputable def Dd126776a56b7Band13 : Band 8 := ⟨19,18,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(10, 969400744284091392000),(7, 319137571283968),(5, 992167592860)],#[(1, 0),(10, 969400744284091392000),(10, 1144562193787420278795799277811318991429632),(10, 47470426388272355193917194073219136526645046398038867339421519900)],922⟩,⟨#[(10, 969400744284091392000),(7, 336867204736512),(5, 992167723932)],#[(1, 0),(10, 969400744284091392000),(10, 1144567515896775835995618841832549595815936),(10, 47470432671510064906489141451370035221317979036173740390419894300)],926⟩⟩
private noncomputable def Dd126776a56b7Band14 : Band 8 := ⟨20,8,(-17),(-7),#[39],{19,59},(1, 18446743523953737727),⟨#[(12, 604832006879969496795328)],#[(1, 0),(12, 604832006879969496795328)],(-72)⟩,⟨#[(9, 3545235878465885012352)],#[(1, 0),(9, 3545235878465885012352)],(-8)⟩⟩
private noncomputable def Dd126776a56b7Band15 : Band 8 := ⟨21,12,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(9, 2438432359943201931552),(9, 2439731934858477355296)],#[(1, 0),(9, 2438432359943201931552),(10, 736643874506055367905782123336823232801407552)],252⟩,⟨#[(10, 316592326229833573237312),(10, 316624635053560329175616)],#[(1, 0),(10, 316592326229833573237312),(11, 12245251968049690312585155218319545982920725038208)],256⟩⟩
private noncomputable def Dd126776a56b7Band16 : Band 8 := ⟨22,10,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(7, 20267594347521572),(7, 24788903039477804)],#[(1, 0),(7, 20267594347521572),(8, 416282868392798191037721061214681168)],80⟩,⟨#[(6, 2753823786752),(6, 194656507953452)],#[(1, 0),(6, 2753823786752),(7, 14153227129501761625579311604780)],44⟩⟩
private noncomputable def Dd126776a56b7Band17 : Band 8 := ⟨23,22,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(11, 79732902267826668159968),(9, 3916338130480699437056)],#[(1, 0),(11, 79732902267826668159968),(11, 9699227310430681694626921782055869760286421992416)],1416⟩,⟨#[(11, 81503789698902785163264),(9, 5628386854274494464)],#[(1, 0),(11, 81503789698902785163264),(11, 12317724787206492092000783158149953980410789888)],1416⟩⟩
private noncomputable def Dd126776a56b7Band18 : Band 8 := ⟨24,8,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-32)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def Dd126776a56b7Band19 : Band 8 := ⟨25,20,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(8, 22694523584925696),(8, 11551733147620102304)],#[(1, 0),(8, 22694523584925696),(9, 13651275553163051844510135417461771722912)],160⟩,⟨#[(8, 22694523652034560),(8, 10110581249681674400)],#[(1, 0),(8, 22694523652034560),(9, 11946534145501462669032822514999948861600)],160⟩⟩
private noncomputable def Dd126776a56b7Band20 : Band 8 := ⟨26,12,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(7, 9007904837607440),(7, 29292777544884788)],#[(1, 0),(7, 9007904837607440),(8, 354136613386464595004105475940971588)],68⟩,⟨#[(6, 3303715917060),(6, 211157772337460)],#[(1, 0),(6, 3303715917060),(7, 15450512747124945136575849575480)],52⟩⟩
private noncomputable def Dd126776a56b7Band21 : Band 8 := ⟨27,18,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(9, 333994709042098900992),(9, 3325604613322404112708)],#[(1, 0),(9, 333994709042098900992),(10, 552581224054004373888986899999456487683797316)],360⟩,⟨#[(9, 112199184978080206848),(9, 2992268721516397584696)],#[(1, 0),(9, 112199184978080206848),(10, 468871628863278916533512234146323089169187128)],324⟩⟩
private noncomputable def Dd126776a56b7Band22 : Band 8 := ⟨28,12,(-14),(-2),#[27],{55},(1, 18446744073575333887),⟨#[(12, 226895073756614121752880)],#[(1, 0),(12, 226895073756614121752880)],0⟩,⟨#[(11, 261216549086031291988574256)],#[(1, 0),(11, 261216549086031291988574256)],0⟩⟩
private noncomputable def Dd126776a56b7Band23 : Band 8 := ⟨29,28,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(9, 1256404111600826507264),(9, 2770400991988514125988)],#[(1, 0),(9, 1256404111600826507264),(10, 608256789295720746809927124058430066626154660)],300⟩,⟨#[(10, 914132723739019468800),(8, 11870446280730524836)],#[(1, 0),(10, 914132723739019468800),(11, 3755763519653212856439696144227796795155116056740)],980⟩⟩
private noncomputable def Dd126776a56b7Band24 : Band 8 := ⟨31,30,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(9, 444892054626861379584),(9, 3324741611034674061624)],#[(1, 0),(9, 444892054626861379584),(10, 569323143179343449221701067492852307885211960)],360⟩,⟨#[(10, 803353131679111372800),(9, 2882019753265647968568)],#[(1, 0),(10, 803353131679111372800),(11, 7136066202303743169208209660326775543553719238968)],936⟩⟩
private noncomputable def Dd126776a56b7Band25 : Band 8 := ⟨32,16,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(9, 1996866810183215511552),(9, 2364718721091132981288)],#[(1, 0),(9, 1996866810183215511552),(10, 658569482985344222226039841566663351650586664)],256⟩,⟨#[(9, 1157438334431336808),(9, 332043653948518865292)],#[(1, 0),(9, 1157438334431336808),(10, 50313007933200328983656885068382646339134196)],396⟩⟩
private noncomputable def data : Array (Band 8) := #[Dd126776a56b7Band0,Dd126776a56b7Band1,Dd126776a56b7Band2,Dd126776a56b7Band3,Dd126776a56b7Band4,Dd126776a56b7Band5,Dd126776a56b7Band6,Dd126776a56b7Band7,Dd126776a56b7Band8,Dd126776a56b7Band9,Dd126776a56b7Band10,Dd126776a56b7Band11,Dd126776a56b7Band12,Dd126776a56b7Band13,Dd126776a56b7Band14,Dd126776a56b7Band15,Dd126776a56b7Band16,Dd126776a56b7Band17,Dd126776a56b7Band18,Dd126776a56b7Band19,Dd126776a56b7Band20,Dd126776a56b7Band21,Dd126776a56b7Band22,Dd126776a56b7Band23,Dd126776a56b7Band24,Dd126776a56b7Band25]
private noncomputable def bank (j : J) := data[j.val]?.getD Dd126776a56b7Band0

private noncomputable def test := oneRow pins free more 1 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h15 : q 15 = (6,1)) (h19 : q 19 = (2,7)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h55 : q 55 = (0,6)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137613 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,15,19,23,29,35,41,47,55,59} : Finset I) := by
    decide +kernel
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 1 := by decide +kernel
  have unique : Function.Injective (fun j => (bank j).d) := by
    unfold Function.Injective;decide +kernel
  have bounded : ∀ j, (bank j).d ≤ 64 := by decide +kernel
  have item0 : (bank 0).verify = true := by decide +kernel
  have item1 : (bank 1).verify = true := by decide +kernel
  have item2 : (bank 2).verify = true := by decide +kernel
  have item3 : (bank 3).verify = true := by decide +kernel
  have item4 : (bank 4).verify = true := by decide +kernel
  have item5 : (bank 5).verify = true := by decide +kernel
  have item6 : (bank 6).verify = true := by decide +kernel
  have item7 : (bank 7).verify = true := by decide +kernel
  have item8 : (bank 8).verify = true := by decide +kernel
  have item9 : (bank 9).verify = true := by decide +kernel
  have item10 : (bank 10).verify = true := by decide +kernel
  have item11 : (bank 11).verify = true := by decide +kernel
  have item12 : (bank 12).verify = true := by decide +kernel
  have item13 : (bank 13).verify = true := by decide +kernel
  have item14 : (bank 14).verify = true := by decide +kernel
  have item15 : (bank 15).verify = true := by decide +kernel
  have item16 : (bank 16).verify = true := by decide +kernel
  have item17 : (bank 17).verify = true := by decide +kernel
  have item18 : (bank 18).verify = true := by decide +kernel
  have item19 : (bank 19).verify = true := by decide +kernel
  have item20 : (bank 20).verify = true := by decide +kernel
  have item21 : (bank 21).verify = true := by decide +kernel
  have item22 : (bank 22).verify = true := by decide +kernel
  have item23 : (bank 23).verify = true := by decide +kernel
  have item24 : (bank 24).verify = true := by decide +kernel
  have item25 : (bank 25).verify = true := by decide +kernel
  have checked (j : J) : (bank j).verify = true := by
    fin_cases j
    · exact item0
    · exact item1
    · exact item2
    · exact item3
    · exact item4
    · exact item5
    · exact item6
    · exact item7
    · exact item8
    · exact item9
    · exact item10
    · exact item11
    · exact item12
    · exact item13
    · exact item14
    · exact item15
    · exact item16
    · exact item17
    · exact item18
    · exact item19
    · exact item20
    · exact item21
    · exact item22
    · exact item23
    · exact item24
    · exact item25
  have lines0 : page 0 = true := by decide +kernel
  have lines1 : page 1 = true := by decide +kernel
  have lines2 : page 2 = true := by decide +kernel
  have lines3 : page 3 = true := by decide +kernel
  have lines4 : page 4 = true := by decide +kernel
  have lines5 : page 5 = true := by decide +kernel
  have lines6 : page 6 = true := by decide +kernel
  have lines7 : page 7 = true := by decide +kernel
  have allRows (i : I) : test i = true := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=8) (n:=8)).surjective i
    have t : page a = true := by
      fin_cases a
      · exact lines0
      · exact lines1
      · exact lines2
      · exact lines3
      · exact lines4
      · exact lines5
      · exact lines6
      · exact lines7
    exact List.all_eq_true.mp t b (List.mem_finRange b)
  have total :
      (∑ i, row i) + (∑ s, col s) +
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 1 * parityCharge 8 (bank j).d)) -
        1 * (∑ d ∈ range (64+1), parityCharge 8 d) < 1 * (4*((137613:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h15]; exact Option.some.inj ((show seat pins 15 = some (6,1) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dd126776a56b7

namespace TileEight.Pack.D354b8bf988e1
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[362459,372699,375899,388387,377603,416632,325248,415777,397184,424469,315269,389760,309538,393032,458760,441657,309536,499682,325280,415744,459135,422901,297094,610944,403438,422739,447815,390603,347437,871808,352098,478371,412961,386748,424087,846720,362459,400889,410342,522549,362459,644096,362459,476092,518209,382023,362459,909440,325247,484920,410999,477875,362459,537984,421929,620416,419807,403883,362459,1110144,362459,405729,525125,484864]
private noncomputable def cols : Array ℤ := #[0,(-1798),(-116358),(-165114),(-165162),(-115452),0,0,0,(-164905),(-246485),(-283099),(-283099),(-246485),(-164256),3180,(-116860),(-246384),(-313407),(-341979),(-341979),(-313407),(-246384),(-115197),(-164700),(-283099),(-341979),(-358363),(-358363),(-341979),(-283099),(-164961),(-164490),(-283099),(-341979),(-358363),(-358363),(-341979),(-283099),(-164961),(-117030),(-246283),(-313273),(-341979),(-341979),(-313307),(-246283),0,0,(-164387),(-246283),(-283099),(-283099),(-246283),(-162623),3271,0,(-729),(-116774),(-164255),(-164255),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,some (7,5),none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (0,6),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[0,4,12],#[13],#[2,5,14],#[15],#[],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[0,1,4,6,16],#[],#[],#[],#[0,7,18],#[1,5,11],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[2,5,14,23],#[1,7],#[],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def D354b8bf988e1Band0 : Band 8 := ⟨4,64,(-62),(-62),#[3,7,15,27,31,39,43,51,63],{11,19,23,35,47,55,59},(4, 62238247965057403618151970195183438196771537037374261614447098353576559839641),⟨#[(12, 40899265591963733000574918656),(12, 40899265591963733000574918656),(12, 40899265591963733000574918656),(12, 40899265591963733000574918656),(12, 40899265591963733000574918656),(12, 40899265591963733000574918656),(12, 40899265591963733000574918656),(12, 40899265591963733000574918656),(12, 40899265591963733000574918656)],#[(1, 0),(12, 40899265591963733000574918656),(13, 25920502700170297372769998130705919757771847200186061668352),(13, 96264364214836215759328100983953273084040511464290751987671058911014537733744007430144),(14, 85299961642479577424445878638075494998457331939951279766874288555495523395757525128848855901851945876522830061171580305408),(14, 33790810849903755383945739442320371960913979520514971401632174586555039589778479726478302423508307530718546714654996345256716974562110090415193352536064),(14, 12850486231968717243918805445293517926260545293496463184669816565920593107050389832397895421710620941154937268580031921579141064318813331212842756006961683226514485045571884856082432),(14, 4751229573773008083715486867811093760075606369242637103092462252361144931174992869538500370462932285796061541741831157520274123557774108405375455580318320098064803053609806721445337690991066768175366952280883200),(15, 123995049082349045321658981985510881784224008248768933128371044679333304047952903874248514141375992318848926620093027490098155885302244478129465295312200447715321606050687778013696637541574575755849306700715144855743637634394236038524084130542188459323752448),(15, 5658566684845547821043143561442130010230876778964147203249744961669408665575486613932506415652128207083692425931738263109908806906616047504867665902351215362935201942263802953663724139007796156430749566042552389205934163420669567166810131790367625710275429622847259424064241432882585206784)],9408⟩,⟨#[(12, 1426851297514782758881346),(12, 1426851297514782758881346),(12, 1426851297514782758881346),(12, 1426851297514782758881346),(12, 1426851297514782758881346),(12, 1426851297514782758881346),(12, 1426851297514782758881346),(12, 1426851297514782758881346),(12, 1426851297514782758881346)],#[(1, 0),(12, 1426851297514782758881346),(13, 226038410961344844669364175792958410068384425280458884),(13, 559643998690984336720702871832761310877510095135694157244759368124030798986942662),(14, 185950915132835234824601946355590399867583120837523472262943625140870467353408320770593268490683802374249449147244808),(14, 58930197295281782798769697180906257997701410385199565056456136662030679224034851041287299048329463224390737969485731430643520056647861002740115786),(14, 18675724993232983198178721299393996274094836093646080331165214422521335455721880047374808957775014629231762454609578644468548310628502773949210862040244567497495927168259568012),(14, 5918573499342284157170940059508117882515709894592741973492228435635222382580967392164715957655072942546223359910398743245571092395261020528242919580946776642340112876740926647921483584246301871498502617550),(15, 67574038261702380783824190392828408924393080931735470390419714030147564729495721615590015287261617513954828559505418667908928295797677691736436174760089205496670813580682959933914659051699241972046832150131063366674988942153897318524627704250515931664),(15, 2741128645193355594599259592234794029138349082973641297497357464767772760800402366848408393878918097525428434511964357807853824458715726004140669035009695862528678665257228992435147718865193456649526026024333625216019882295704913563212162741419753580004761675925854239683886913309266)],9710⟩⟩
private noncomputable def D354b8bf988e1Band1 : Band 8 := ⟨5,128,(-56),(-60),#[4,9,14,24,34,39,44,49,54],{19,29,59},(4, 69475253542284404761606490942861754042477961245525003913642039860212473567641),⟨#[(9, 795738853812080948),(9, 795738853812080948),(9, 795738853812080948),(9, 795738853812080948),(9, 795738853812080948),(9, 795738853812080948),(9, 795738853812080948),(9, 795738853812080948),(9, 795738853812080948)],#[(1, 0),(9, 795738853812080948),(10, 60006840210889745784937237912927196476008),(10, 70843572738705052067677332868275971666816827017680899739075484),(11, 11214646999770183733720794723062774797452704505156272858665263563724108741872802072761803984),(11, 1694709539485738926519841306963037560753339733240123502260701848162414084964810415239794654997013045518429682845188),(11, 256097264878940962022997909589092314393167646659410982389621903077202482076501299079915876016703549891232276856114701347906570206821508920),(12, 10887853350493763959117834579077262431450107219630671646074170830229469137422596629296402751720661573864950825161107143917155985355029175133737500701502586001910784875666081900),(12, 210601712569432959484881056767989575085114298724283175914480677128044289205611882972471387890654820386526855730877790107389502119141621719811316261424009450899345591349601752550972004276292144070085024),(12, 4073629567683940667185784354925233424799771289811700494818171579632461751246753046081012461276695874078633680292907144039176369642304894483939802111441301454616235526210819999625003395712650650369450338616796422274955476634324)],1540⟩,⟨#[(9, 3104249608616728879104),(9, 3104249608616728879104),(9, 3104249608616728879104),(9, 3104249608616728879104),(9, 3104249608616728879104),(9, 3104249608616728879104),(9, 3104249608616728879104),(9, 3104249608616728879104),(9, 3104249608616728879104)],#[(1, 0),(9, 3104249608616728879104),(10, 937481409447438599330275837255669506254094336),(10, 1660212686806758467474012143283241189105337175993259368939803164672),(11, 701200901227448815307135290420737750017456464050580122430254088532560682771388709964010322231296),(11, 132453567542090486892640920650247123275577023834460445304689879865179630585329684424843470831933821054315319488466223104),(11, 24019036531022390539639853761203309322171420457726771333435960589006904354432414020870117391400786503416995496164453693436623520426617003409408),(12, 2383299628570882596493996341414729835549297978961206678332400007747851527600429495332553161175008320846143101314774683115148745911376026298856324871737418063593534503754802179276800),(12, 52685426317865232912123751698522110584301810039076974855490321161810169116009139699669999490578624824965038577471815217785221712501204601271357709549264461749949489086581081047166926234874587112008539373568),(12, 1146470454970225908090826244750216094396593668833580080496550374690801104473064368552906093247280481867238797865474934524875865322691330071139700990456079324873870806538878749218098410224944507692631573990235208950016851291668676608)],1440⟩⟩
private noncomputable def D354b8bf988e1Band2 : Band 8 := ⟨6,64,(-18),(-28),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(11, 56705306313779417336558),(13, 13453932557446198366816385162142),(11, 18899231515350691163749)],#[(1, 0),(11, 56705306313779417336558),(14, 545794353847209858784230954002529202549967727091996105004146316),(14, 172969135063900295251499171319471658384412899470152728296993159656712107260489190841299182833)],8196⟩,⟨#[(10, 326457529406971267640320),(13, 10749061330363685563630989373891),(10, 295147905454339104359)],#[(1, 0),(10, 326457529406971267640320),(13, 28305774528778446736224389119649256321413214759648812847555),(13, 70081703264329504639683983039682574813457026240955444589993812962936486992368217928746)],5232⟩⟩
private noncomputable def D354b8bf988e1Band3 : Band 8 := ⟨7,192,(-61),(-51),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(15, 34935734062665089372887896163211),(15, 1053622430954654514014790788579753984),(13, 10777612971970857097840427338501),(17, 56081155592330288998913398213544767407190),(12, 45274101978176838366024186694),(15, 34935734062665089372887896163211),(14, 3095445071706080010014020492058831)],#[(1, 0),(15, 34935734062665089372887896163211),(16, 700252988834357463843168131852086957194485873092643484025507409280369547),(16, 4245281246116451855668600671667856348811122954294911297502998676005101429010630138253510322774444884430480),(18, 6007721619126079033694447527687002559015612410710754920870955765242908258186515171335050468645662263278678382269151167524181107930269583018371472011172795110),(18, 521506362553956574629921983881057508603167641058874662521891303432214439707211803071757501888798198615238101961071421294229648124973306092508510854662836860888856117050642874377300491808791617068),(18, 44364854853701990940028211773306114489136435979636411813622531518795701209569321423207886455904077009636962056515519103690246117630216439374756814309835921482590869122672225695703485166876048058075285569643834636722815751541802164663),(18, 4089078070699507271273483633160059090230826432359144992068792517923913079677033383494483778238566409284765926119617451491900048071642799094673322837489300899488843358697414923576591156466694577406630853301678544267316744282597863416355035654733274520119364497298360664710)],183994⟩,⟨#[(15, 10581236591138579436957357534281728),(15, 854605126476359042950009821982785536),(13, 19950601169163900452391091404800),(16, 107809707642532007545809314260026891219),(12, 64287492213022804132919880922),(15, 10621802648285922063185526936010752),(14, 3052372032889507847060810007221562)],#[(1, 0),(15, 10581236591138579436957357534281728),(16, 574994874899140754840368147065776221433306703256876413024877945171083264),(16, 4113412754255496089943943473483012801136287362072446238564594740505509537346031367069423335440959164776448),(17, 9784260888984655843893624102608547132581620153853361007504516094972897392989942149548624178035311334902940588525958186556577739275024418355126901715),(17, 6933661290747670613446275097432847654664557317455530861444225915038622911037261694055643476258044977300216726909570462306991545091409166323178280793476459031317152358518496426393512109),(18, 20365925484413925540983987968127665099929714944443549768267071876619607031355135400471227567963053174589389559743577209013678808229207653761305118531430946929535528998325082161798979734325958244996101902845899012317373221327686641837),(18, 2043089674295043865590357822281769615798978223742345339791733465088863413598849833184732249911442443514936444335508720847742779679675555539640410018075193630766675913310582583323265098352443070129820696151833695490059947787919534482450890534095171189043991006494800264679)],141200⟩⟩
private noncomputable def D354b8bf988e1Band4 : Band 8 := ⟨8,128,(-44),(-30),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(12, 2834433699386833951280028),(14, 3487841992108042608906481816306007),(14, 1930385638261485819427605317640975),(15, 842192546779002859494074770310519900),(13, 6036195750651747298102251295945)],#[(1, 0),(12, 2834433699386833951280028),(14, 1105343216456509113305994682970550232927708766323557997012782323),(15, 1141187122446841646876190845237214078659575819503251563375864132715666427583042270825385364378988546),(16, 27516360106487335274177356356906702489337315176337809638191740047268848749237782500506645210901398537311813349917819744298766789905872358494),(16, 152074170927987890737761465815635224790577366228291070598279712471861916160941349763828252042957784034530291341661884995941063448397107665537671834414846715992609807909626151)],45873⟩,⟨#[(12, 50010405936246097364469161984),(14, 199338070136449765742196214804402),(14, 2870445622225901005397618593273945),(16, 199906448862236239377963763497003076221),(13, 15399261627937821325447814221123)],#[(1, 0),(12, 50010405936246097364469161984),(14, 322809530810909886734822439970089534529506406090926639675158450),(15, 819108492311865823856040068433496121250822070246552481087369898625472697343984375559041067635886091),(16, 36902887696538065871927229129486954865774616926255044605136124695212248696162956615253753228547005770379816063364643953771646450399804297864),(17, 7390083884513617760175029644176832460162580829246571718762089589020656897645351348997910219791247737716247461802469101879626121930890311299978980201091294050947963166882071481895526347)],63550⟩⟩
private noncomputable def D354b8bf988e1Band5 : Band 8 := ⟨9,192,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(13, 1565447794820315854382605146),(12, 1100155829487030991772),(12, 60461292521271588731762808707),(13, 19174814118164801762554086645254),(15, 760694829162280978639456530124654904),(12, 74538800651336962502961012024)],#[(1, 0),(13, 1565447794820315854382605146),(14, 31749115458586076613040629477951896999130352329294539673334),(14, 99480780195166910506751819459799743167896919332707167687152366817225725150282566382415058553),(15, 29431157081175851600906191093533673320989549514918349627002970379002340753545898608603287487472637192900799989844613068476927784063),(16, 111790545012467299907680111869333677835596074017896744929437546719156239158119860001555512489945481264702111830706057044155877356263234821045499752990895447461104008520957367),(16, 655952437346389861226082486943374833544738608849130564105379183195606027977321906367526653615225722148407113487881346612225762707393225164756902764001477022100841097060915089378827172295035566521541044374255)],41419⟩,⟨#[(13, 4346664254894025486970187816960),(11, 162030461348733119348342784),(12, 15062605437345111155890711),(14, 2850187004937364505994892805908142),(15, 897929675456622384574001216405360759),(11, 232227094161597679474311168)],#[(1, 0),(13, 4346664254894025486970187816960),(13, 17333962579727904593218630522856661135395191628000247029760),(14, 89991388647506568359189187116306558146592134595866134197135984467099603831322706388610320919),(15, 32006079985464472981808430935690800739862445328257474076539820724242084288196541819467491947224573914965870053763805563584831500485),(16, 128147033205814335781436358359430280468337210573048275389471008214638368143947931664320550447512372968341252068376005889088001113315183987379069216506704683193333608650473788),(16, 695476636283105118662955830881919660880925347966255960868096425867388859274313182160440530911893428742815389524712210162220767934739223908232403562086639666869334967692810715765783952310481470141125771493692)],42587⟩⟩
private noncomputable def D354b8bf988e1Band6 : Band 8 := ⟨10,128,(-14),(-18),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(13, 9964542669690557556296187064732),(10, 1128481137567688877578332),(13, 17039536766107151344345620428674)],#[(1, 0),(13, 9964542669690557556296187064732),(13, 30525860806467876999990597610510560738724078936971706651128),(14, 377545576556266206323005536182143091650531965139432148341659530022974928149123802294251497850)],11482⟩,⟨#[(13, 11647807028232775140262930329486),(14, 2964255035638734346498281241640960),(13, 17703867416606405646056341714441)],#[(1, 0),(13, 11647807028232775140262930329486),(14, 1411878541486981696058623253612615629844069134281975767340191630),(15, 1415600816257836887046981348349462942551596370139167488632395409288281549596715954982869530627122583)],18967⟩⟩
private noncomputable def D354b8bf988e1Band7 : Band 8 := ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 38738824176173429938296404706187),(12, 38965818554445395513416287767),(11, 95748461611396893692763),(11, 106083255205503745350589454),(10, 346463826183299363770183)],#[(1, 0),(15, 38738824176173429938296404706187),(16, 54311034094103531040464268503941127882891756737381450408419862867282338),(16, 281999011733667883127153928615208460881534713242169642634771827734341017908316964703310352378911716674813),(16, 1974471152965468376514152973238864343621845409874168267899779675141770038978444196744487283432469558088110491140558607796022589945842241803),(16, 11357828228266708529256534474242323469235774764492775733751387294712989474952088466042866823431593320423326369425542392451761857124024215492439646509413232394872319832691794)],36749⟩,⟨#[(15, 10625605751697585596474547211567104),(12, 56860352548058884826103454587),(11, 39570690432455521093472256),(11, 245379679963875679682954805),(11, 170624716205426130842434631)],#[(1, 0),(15, 10625605751697585596474547211567104),(16, 86285728307320804963817366315901512953049137137033627476269744973810555),(16, 484557509651306569642370977246350529069653197291143216320471390328967377732773393088110763852650923035515),(16, 3695643685120027750030138942517050805952160910237685985117350362549913010856322020935706632498857250114009704445532679014036761110624801200),(16, 23449747689831402453787960701630116945402092104655377582195705050276149612877531576433992763270839369251780038948462664992943588770328339280277084431737818031996854984906231)],38913⟩⟩
private noncomputable def D354b8bf988e1Band8 : Band 8 := ⟨12,128,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-128)⟩,⟨#[],#[(1, 0)],(-6272)⟩⟩
private noncomputable def D354b8bf988e1Band9 : Band 8 := ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2600864433807589966763127620699019),(12, 65549450868920095493329980244),(10, 759364026414513614683),(10, 510015919632296787437278)],#[(1, 0),(16, 2600864433807589966763127620699019),(16, 91355197532162697988740287394833952263117123191137106316629426861706975),(16, 474343305157077341605483639892825473172120373814084218156991732355733178302884084538496329795763652137530),(16, 2776930373376162017022428272703241112611675717045252889754504210892335244191960647086474055093085735652800240579338134282584043093404161304)],39244⟩,⟨#[(16, 1352562790582563727099581552947757056),(12, 77157971496626738802808410004),(12, 5061870123843412310774333440),(12, 46527954427785940332644927865)],#[(1, 0),(16, 1352562790582563727099581552947757056),(16, 114540815430186810024150075489464427648030407571437258789549337211965332),(16, 631266309773940050008140442682905368335371101810637891309365675050954317535930254003643813347239140659092),(16, 5025795882558499438645797769853412059545202995536514584510952794776961290130949089156546082390114939726841258357149141102811638603818146061)],43167⟩⟩
private noncomputable def D354b8bf988e1Band10 : Band 8 := ⟨14,192,(-26),(-16),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(15, 31153781180226727460003805048892416),(15, 31153781180226727460003805048892416)],#[(1, 0),(15, 31153781180226727460003805048892416),(16, 41410794027260384471877002134348534560132503567940349491121623146747904)],768⟩,⟨#[(15, 950854013952741876753724922057),(15, 2852445975604581543272092326089)],#[(1, 0),(15, 950854013952741876753724922057),(16, 947849192471623823119485503150343275684072500873030366969837302162)],21961⟩⟩
private noncomputable def D354b8bf988e1Band11 : Band 8 := ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(12, 4838368619000831209185874),(12, 53026760280756019082605628679)],#[(1, 0),(12, 4838368619000831209185874),(13, 16805098879066755338927850732635008683236021384232892575577)],3335⟩,⟨#[(12, 4373795319742308785869893),(12, 39618916960462434741921676357)],#[(1, 0),(12, 4373795319742308785869893),(13, 12556429138875374171064042952051714501481449867865626857610)],3141⟩⟩
private noncomputable def D354b8bf988e1Band12 : Band 8 := ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(14, 19811876700815456759942493506),(15, 1267805348636386422288394765312),(15, 1267805348636386422288394765312)],#[(1, 0),(14, 19811876700815456759942493506),(15, 51428294757487196351338835766696728935876275173307053670168898),(16, 2187384226519114118616760369056083686251142831927580971223770703009311701251298889765674786729540930)],17408⟩,⟨#[(14, 4422803470877956129359268507746304),(15, 702479370510218652300702753104986112),(15, 702438804453033529589654936488869888)],#[(1, 0),(14, 4422803470877956129359268507746304),(15, 51459834388516163439898881816907079039396277270917629043530232889344),(16, 6801650563747862851120487373189345767317977396789121025640383732903885749849983258696022597648770966224896)],17697⟩⟩
private noncomputable def D354b8bf988e1Band13 : Band 8 := ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2600943663179048497740903320650635),(14, 159626636652068884398750122843),(9, 1823014825314639150)],#[(1, 0),(16, 2600943663179048497740903320650635),(16, 13504913769356291830212065016918151975175427397255521481896637171430),(16, 70121521339412412523770127875489242225767537123999610174695678252051236783176062927229961341612918804)],42407⟩,⟨#[(16, 1357755166670470013259089824976928768),(13, 898673435458255503960161026048),(12, 5061397771874542337829568512)],#[(1, 0),(16, 1357755166670470013259089824976928768),(16, 16809517538533237108178131712738624014567864817150997685235070743281664),(16, 123816398716711280955306715088562584802808036515786379158125103843275608109507042825041207071411873447936)],44099⟩⟩
private noncomputable def D354b8bf988e1Band14 : Band 8 := ⟨18,192,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(14, 2920756116422057817850553044553823),(14, 2920756116422057817850553044553823)],#[(1, 0),(14, 2920756116422057817850553044553823),(15, 30330634214257412735714314704238441219413422591887029830684357107902)],3999⟩,⟨#[(14, 1365313316182965856652238683907072),(14, 1365319119381077493087500664579072)],#[(1, 0),(14, 1365313316182965856652238683907072),(15, 14178037874922073912578319333249263240684445003398768690713170298880)],4116⟩⟩
private noncomputable def D354b8bf988e1Band15 : Band 8 := ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 34935734062627041802188100699019),(12, 17212505723393118399648603),(10, 642805127399402522459)],#[(1, 0),(15, 34935734062627041802188100699019),(15, 1417167320709073900643000825142026601538785385097167327122491110),(16, 60278592699641643958020612994683923435943912554218856245754763747293974933236067587531935178181380673)],32147⟩,⟨#[(15, 10621802647039179264137133427752960),(13, 1167636047615097687625784025088),(9, 4584019490152274948844)],#[(1, 0),(15, 10621802647039179264137133427752960),(15, 1205927810238044328705557435388052466681772477868430419577060425728),(16, 172101788766745723332113413170313254834626869532456983270897131876807875524391700149137245309357901152492)],32647⟩⟩
private noncomputable def D354b8bf988e1Band16 : Band 8 := ⟨20,256,(-7),(-11),#[39],{19,59},(1, 18446743523953737727),⟨#[(14, 3894341488562743757134070768742400)],#[(1, 0),(14, 3894341488562743757134070768742400)],(-256)⟩,⟨#[(15, 83076749736559603455915353014564864)],#[(1, 0),(15, 83076749736559603455915353014564864)],(-256)⟩⟩
private noncomputable def D354b8bf988e1Band17 : Band 8 := ⟨21,384,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(14, 2000157810827598638128868209206272),(14, 2000154580380637793561701372666880)],#[(1, 0),(14, 2000157810827598638128868209206272),(15, 20770192378220765864684729347309842912403156536455201172695306749952)],5927⟩,⟨#[(15, 298642001955967880010407116881807360),(15, 298647312834793292974790834896521216)],#[(1, 0),(15, 298642001955967880010407116881807360),(16, 396964311894897504353413478335458458385318325487589057552339363981987840)],6978⟩⟩
private noncomputable def D354b8bf988e1Band18 : Band 8 := ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 6045577391370948907767121),(12, 18878587074841591263474620705)],#[(1, 0),(12, 6045577391370948907767121),(13, 5984550895430237035631207161553161329149817575946439904882)],2337⟩,⟨#[(11, 71214640775275761143119872),(11, 302587006672306013800891899)],#[(1, 0),(11, 71214640775275761143119872),(12, 925490491977689375712605677245375848318791376136287739)],2002⟩⟩
private noncomputable def D354b8bf988e1Band19 : Band 8 := ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2905185997045495356413754310695484),(14, 2409054556142057868726140643590144)],#[(1, 0),(16, 2905185997045495356413754310695484),(16, 204940766122886141048045424465085529231760376073050280773255249871608380)],47085⟩,⟨#[(16, 1358059329774965020033810882795274240),(14, 82924641648382057668468663107584)],#[(1, 0),(16, 1358059329774965020033810882795274240),(16, 14088100691606371374323143681622685125022240094878257980735590785482752)],47101⟩⟩
private noncomputable def D354b8bf988e1Band20 : Band 8 := ⟨24,256,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-1024)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def D354b8bf988e1Band21 : Band 8 := ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773907636488321612462997638),(13, 12761469914606949501838917899432)],#[(1, 0),(13, 773907636488321612462997638),(14, 517682208096367124676350030557480777860161774007731726186157358)],5288⟩,⟨#[(13, 773911067735885158802448463),(13, 12677279714812419010435663156631)],#[(1, 0),(13, 773911067735885158802448463),(14, 514267256354997733372925761035934170196372753723993528378037734)],5527⟩⟩
private noncomputable def D354b8bf988e1Band22 : Band 8 := ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 7255330129657957304448371),(12, 40293664621469949633144384918)],#[(1, 0),(12, 7255330129657957304448371),(13, 12771461234705396585781532613027357435038846608145012306697)],3478⟩,⟨#[(12, 9113295294821818384754147328),(12, 56893850063581853398395414950)],#[(1, 0),(12, 9113295294821818384754147328),(13, 20918148481271257392338778705580184637089176548053188135334)],2941⟩⟩
private noncomputable def D354b8bf988e1Band23 : Band 8 := ⟨27,576,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(14, 44572063677917365813775419135),(14, 2190589371597292052265327662883327)],#[(1, 0),(14, 44572063677917365813775419135),(15, 11374190317030460935696801674203671556426194579531747744313528756478)],8703⟩,⟨#[(13, 7044042435737438010238576885760),(13, 13494497279432305095310018193965)],#[(1, 0),(13, 7044042435737438010238576885760),(14, 833133670147438465165750667121240508328381508260363725020285485)],5450⟩⟩
private noncomputable def D354b8bf988e1Band24 : Band 8 := ⟨28,384,(-14),(-2),#[27],{55},(1, 18446744073575333887),⟨#[(17, 7788682976369964217899833943467520)],#[(1, 0),(17, 7788682976369964217899833943467520)],0⟩,⟨#[(16, 287116289480693192250154507520647890432)],#[(1, 0),(16, 287116289480693192250154507520647890432)],0⟩⟩
private noncomputable def D354b8bf988e1Band25 : Band 8 := ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 1516496361505663988384918707109888),(14, 2935988659781585908390045858664831)],#[(1, 0),(14, 1516496361505663988384918707109888),(15, 23118338733857799960781737621836471023480273660175550108349046428031)],9264⟩,⟨#[(15, 10579335183736180365346750274142208),(13, 10596007919098312941460273901490)],#[(1, 0),(15, 10579335183736180365346750274142208),(16, 122383752100637912803351736721620318216618214501698794553499426648756146)],31919⟩⟩
private noncomputable def D354b8bf988e1Band26 : Band 8 := ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 624075292820893059320320500957184),(14, 3486811513077191612427341355983689)],#[(1, 0),(14, 624075292820893059320320500957184),(15, 21344584958802294565638147796369029732188039129887777135047353869129)],11002⟩,⟨#[(15, 10616098190326877212462160921198592),(14, 2799111062453377162115240817500539)],#[(1, 0),(15, 10616098190326877212462160921198592),(16, 245159958894451998001318091571578400686736848460704777888025571579535739)],30329⟩⟩
private noncomputable def D354b8bf988e1Band27 : Band 8 := ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(15, 729172342446631212634150238613929984),(15, 729172342446625963366460505595052032)],#[(1, 0),(15, 729172342446631212634150238613929984),(16, 969224029357894773839868234643249857947947281483318349911221911305584640)],17975⟩,⟨#[(15, 2535455950045351562140972305642),(15, 2535455950045251708892984200426)],#[(1, 0),(15, 2535455950045351562140972305642),(16, 842524044945661884400137560597146866363280010358978226871906638292)],19690⟩⟩
private noncomputable def data : Array (Band 8) := #[D354b8bf988e1Band0,D354b8bf988e1Band1,D354b8bf988e1Band2,D354b8bf988e1Band3,D354b8bf988e1Band4,D354b8bf988e1Band5,D354b8bf988e1Band6,D354b8bf988e1Band7,D354b8bf988e1Band8,D354b8bf988e1Band9,D354b8bf988e1Band10,D354b8bf988e1Band11,D354b8bf988e1Band12,D354b8bf988e1Band13,D354b8bf988e1Band14,D354b8bf988e1Band15,D354b8bf988e1Band16,D354b8bf988e1Band17,D354b8bf988e1Band18,D354b8bf988e1Band19,D354b8bf988e1Band20,D354b8bf988e1Band21,D354b8bf988e1Band22,D354b8bf988e1Band23,D354b8bf988e1Band24,D354b8bf988e1Band25,D354b8bf988e1Band26,D354b8bf988e1Band27]
private noncomputable def bank (j : J) := data[j.val]?.getD D354b8bf988e1Band0

private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h19 : q 19 = (7,5)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h55 : q 55 = (0,6)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137612 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,19,23,29,35,41,47,55,59} : Finset I) := by
    decide +kernel
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 32 := by decide +kernel
  have unique : Function.Injective (fun j => (bank j).d) := by
    unfold Function.Injective;decide +kernel
  have bounded : ∀ j, (bank j).d ≤ 64 := by decide +kernel
  have item0 : (bank 0).verify = true := by decide +kernel
  have item1 : (bank 1).verify = true := by decide +kernel
  have item2 : (bank 2).verify = true := by decide +kernel
  have item3 : (bank 3).verify = true := by decide +kernel
  have item4 : (bank 4).verify = true := by decide +kernel
  have item5 : (bank 5).verify = true := by decide +kernel
  have item6 : (bank 6).verify = true := by decide +kernel
  have item7 : (bank 7).verify = true := by decide +kernel
  have item8 : (bank 8).verify = true := by decide +kernel
  have item9 : (bank 9).verify = true := by decide +kernel
  have item10 : (bank 10).verify = true := by decide +kernel
  have item11 : (bank 11).verify = true := by decide +kernel
  have item12 : (bank 12).verify = true := by decide +kernel
  have item13 : (bank 13).verify = true := by decide +kernel
  have item14 : (bank 14).verify = true := by decide +kernel
  have item15 : (bank 15).verify = true := by decide +kernel
  have item16 : (bank 16).verify = true := by decide +kernel
  have item17 : (bank 17).verify = true := by decide +kernel
  have item18 : (bank 18).verify = true := by decide +kernel
  have item19 : (bank 19).verify = true := by decide +kernel
  have item20 : (bank 20).verify = true := by decide +kernel
  have item21 : (bank 21).verify = true := by decide +kernel
  have item22 : (bank 22).verify = true := by decide +kernel
  have item23 : (bank 23).verify = true := by decide +kernel
  have item24 : (bank 24).verify = true := by decide +kernel
  have item25 : (bank 25).verify = true := by decide +kernel
  have item26 : (bank 26).verify = true := by decide +kernel
  have item27 : (bank 27).verify = true := by decide +kernel
  have checked (j : J) : (bank j).verify = true := by
    fin_cases j
    · exact item0
    · exact item1
    · exact item2
    · exact item3
    · exact item4
    · exact item5
    · exact item6
    · exact item7
    · exact item8
    · exact item9
    · exact item10
    · exact item11
    · exact item12
    · exact item13
    · exact item14
    · exact item15
    · exact item16
    · exact item17
    · exact item18
    · exact item19
    · exact item20
    · exact item21
    · exact item22
    · exact item23
    · exact item24
    · exact item25
    · exact item26
    · exact item27
  have lines0 : page 0 = true := by decide +kernel
  have lines1 : page 1 = true := by decide +kernel
  have lines2 : page 2 = true := by decide +kernel
  have lines3 : page 3 = true := by decide +kernel
  have lines4 : page 4 = true := by decide +kernel
  have lines5 : page 5 = true := by decide +kernel
  have lines6 : page 6 = true := by decide +kernel
  have lines7 : page 7 = true := by decide +kernel
  have allRows (i : I) : test i = true := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=8) (n:=8)).surjective i
    have t : page a = true := by
      fin_cases a
      · exact lines0
      · exact lines1
      · exact lines2
      · exact lines3
      · exact lines4
      · exact lines5
      · exact lines6
      · exact lines7
    exact List.all_eq_true.mp t b (List.mem_finRange b)
  have total :
      (∑ i, row i) + (∑ s, col s) +
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 32 * parityCharge 8 (bank j).d)) -
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137612:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D354b8bf988e1

namespace TileEight.Eight

theorem step (q : Layout) (h59 : q 59 = 0) (h29 : q 29 = 63) (h47 : q 47 = 7) (h35 : q 35 = 56) (h23 : q 23 = 48) (h11 : q 11 = 47) (h41 : q 41 = 8) (h55 : q 55 = 6) : objective q ≤ 550468 := by
  apply cap
  by_cases s_19_23 : q 19 = 23
  · by_cases s_15_58 : q 15 = 58
    · exact (Pack.Da5bed6fb2458.cap (physical q) (placed h11) (placed s_15_58) (placed s_19_23) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h55) (placed h59)).trans (by decide)
    by_cases s_15_49 : q 15 = 49
    · exact (Pack.Dd126776a56b7.cap (physical q) (placed h11) (placed s_15_49) (placed s_19_23) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h55) (placed h59)).trans (by decide)
    have f_Dda781472e56e_15 : ([49, 58] : List ℕ).contains (q 15).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 49 → i ≠ 58 → ([49, 58] : List ℕ).contains i.val = false) _ s_15_49 s_15_58
    rw [← indexed] at f_Dda781472e56e_15
    exact (Pack.Dda781472e56e.cap (physical q) (placed h11) (placed s_19_23) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h55) (placed h59) f_Dda781472e56e_15).trans (by decide)
  by_cases s_19_61 : q 19 = 61
  · exact (Pack.D354b8bf988e1.cap (physical q) (placed h11) (placed s_19_61) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h55) (placed h59)).trans (by decide)
  have f_D8c242080ce75_19 : ([23, 61] : List ℕ).contains (q 19).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 23 → i ≠ 61 → ([23, 61] : List ℕ).contains i.val = false) _ s_19_23 s_19_61
  rw [← indexed] at f_D8c242080ce75_19
  exact (Pack.D8c242080ce75.cap (physical q) (placed h11) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h55) (placed h59) f_D8c242080ce75_19).trans (by decide)

end TileEight.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  exact TileEight.Eight.step
