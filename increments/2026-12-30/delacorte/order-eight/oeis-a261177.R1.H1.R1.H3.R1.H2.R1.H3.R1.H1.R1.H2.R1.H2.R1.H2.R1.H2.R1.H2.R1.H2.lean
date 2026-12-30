import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Standalone packed coordinate-price certificate for oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2. -/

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

namespace TileEight.Pack.D264068c09ad6
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,20480,26880,52980,29843,108936,(-74933),108851,68125,126666,(-93894),779520,(-106342),44407,193748,145477,(-106247),276109,(-75068),289251,195500,122647,(-131130),1221888,83034,120938,167536,31124,(-78152),1743616,(-61625),250882,102703,48921,124362,1693440,0,80196,93448,344844,0,1288192,0,231369,312208,39013,0,1818880,(-74815),247996,96303,234962,0,343956,119795,1240832,115038,81551,0,2220288,0,85790,317649,247236]
private noncomputable def cols : Array ℤ := #[0,0,492433,393684,393930,493300,724066,0,0,393684,230563,158371,158577,231015,395475,729467,490511,230643,97686,40960,40960,97971,231340,496757,393732,158371,40960,8192,8192,40960,158680,396459,393898,158371,40960,8192,8192,40960,158680,396164,490103,231102,98019,40960,40960,98470,231799,0,0,397148,231356,158474,158680,231768,397605,731783,0,724691,492635,396132,396188,493502,737130,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (0,1),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 19 || !([58,61] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[0,4,12],#[13],#[2,5,14],#[15],#[0,1,6,16],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[0,1,4,6,16],#[],#[],#[],#[0,7,18],#[1,5,11],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[2,5,14,23],#[1,7],#[],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def D264068c09ad6Band0 : Band 8 := ⟨4,128,(-76),(-82),#[3,7,15,19,27,31,39,43,51,63],{11,23,35,47,55,59},(4, 69957720580878483313056702529095965386989536015083632021504738284532295928490),⟨#[(12, 43336970163670180662860840960),(12, 43336970163670180662860840960),(12, 43336970163670180662860840960),(12, 43336970163670180662860840960),(12, 43336970163670180662860840960),(12, 43336970163670180662860840960),(12, 43336970163670180662860840960),(12, 43336970163670180662860840960),(12, 43336970163670180662860840960),(12, 43336970163670180662860840960)],#[(1, 0),(12, 43336970163670180662860840960),(13, 27465433324683758805584103979555941465188712265097813688320),(13, 102001975326978771665513219585645852274480012147592849788260724673922688989397623767040),(14, 90384065316534651575571791934384630461941543777431819620529047476021746644511284904740509564876234041348694104552667873280),(14, 35804832688639740804180915965372579561233355783327122014974489628137790293805011630705486011664431820628923671157612021464070966423427910373714810634240),(14, 13616409252417183834615952789714985882130379118936649732100467884419171504159353464792471970024499010495297768031821903660017021794769092675859873914661386200280249054910606470021120),(14, 5034415442408485386718396681124337759020510060124648586058238148197239662172177875007682511748802422035561898534390630485058673968502366522252138363251200103909725089917675996233470401050136972901051075264512000),(15, 131385482471363226830896934554183715797853253773529995367810378468167739388559368343574584520663303119310120921952876810700032726148073619210029451986437560493056006411324797895307695408290941198250921007380285939860808089424356067310287820442053996634439680),(15, 5995832248842964578588761389607554977728081355193798361059332409715929711868065286286099513273778232671462173172702795348247742417606407952177659234279433497149882852729857434345667961862565463767681659382836968695029577134484309580725967459992186183073302911626235151326348538153732669440),(15, 270244292170794125231397316510199285429822963172041193386130276525424571039735235794888710010763319002475168658310896625975375230768043936798733232000637351834179894147949525054487079876301319307914965447437384083116393091135462787518456405366541729147632013665396122117237422197670323682255083634534578431535052310446080)],12160⟩,⟨#[(12, 1757578419455295318886956),(12, 1757578419455295318886956),(12, 1757578419455295318886956),(12, 1757578419455295318886956),(12, 1757578419455295318886956),(12, 1757578419455295318886956),(12, 1757578419455295318886956),(12, 1757578419455295318886956),(12, 1757578419455295318886956),(12, 1757578419455295318886956)],#[(1, 0),(12, 1757578419455295318886956),(13, 278431420124570470917230044354240160746486775511028824),(13, 689362806334589977682455193118500687570972699968470948659107566033574361666035332),(14, 229052120627201017730966635908210691227618943548207720800712015074184814090953295783644688339517796302055612856871088),(14, 72589514549155043712391812421513668791870611467861715897356565689653684342188624461453229291319736157196538161088384411256256493619219513309016796),(14, 23004535422128045528882398421770088125706221943166694977461787301913697978571322442461685206265912059848396136141600184577152223688089509632802783705201917579696969889379335432),(15, 2051947880922442849383065879060991856021589859220983259847962061229678840494007700125854627605203407115563686401078852694074207422512860346612399331188998877453652290874423809596770164444141101964049378525319680413943604),(15, 83236894812428098184048340483881351390312006975515215182901104699387066487988107420528098300865303692686080212370913061132852072969324838827663102684613193525700472357662453958331964129907675541726561456452833021202304259871688087719077834374807703904),(15, 3376489589443471129771273405004448274302867082338392591619261512892753202045528743270224909016415669799534363041227619551396101651133278389206387023256976360465789614157911209224751494761099224747098283712093074769401974218550423329519617681483934873383348819352376745570880568712076),(15, 136966689751116289340664484349494054909871911443747555711073491855611664804466608860904039469828890638782059627650661152273204303533674825370190719927915650947985593054242019243167330163854072498691473574946716401666837556636917860481610877167133277499313209369719692583121994003891439197128091352030047415608436152)],10788⟩⟩
private noncomputable def D264068c09ad6Band1 : Band 8 := ⟨5,256,(-70),(-70),#[4,9,14,19,24,34,39,44,49,54],{29,59},(4, 77194726158105484456511223276774281232695960223234374320700760655010327472810),⟨#[(11, 12260608392169288311946),(11, 12260608392169288311946),(11, 12260608392169288311946),(11, 12260608392169288311946),(11, 12260608392169288311946),(11, 12260608392169288311946),(11, 12260608392169288311946),(11, 12260608392169288311946),(11, 12260608392169288311946),(11, 12260608392169288311946)],#[(1, 0),(11, 12260608392169288311946),(12, 15170486046966806387818349993929362290336539797780),(12, 293439876452506275154343951358483950744456595917237967587309905614683999646),(13, 761627473366934965908093041452346189932412647944631472899257414681552325101980429247770350738764228612608552),(13, 1885698288601376781453819368460608756948353691204157838710751536195871362704322419989917525841339317747981211606481197045171729759049394),(13, 4668762826943125448529009237592902816428929812486209230438581082139246057669984729334253091486446561812818863078761376057638389080942733187979723731917348109736764),(13, 11559296874800191575051471329899967785818660582489701211668912064268280524948836172384519262582822954780472857317019946427381464449917755354657109516812485389768595123594479644818728445812678),(14, 1030997863678310437397718654431708016835507450434336701658174144403626095450302030946267592483656164360676696833046555202374985403540251606179248361299872993869107770190154854134929135770842750484709369545993236983703117980145396917328),(14, 326736265181458114581290220591425433454314819185720500263846006767942134232553559374933328172994172910525309859621724433224548264035632665303101603519508590939609362646269329932120881003121355519661066669727207073877611921379667133838491033878308332064673928915162),(14, 103546855668401327518368397233135756555093370557149216724398300265747264508788250914905449961911936434379339727103236084860131862716339609793682052434185666439822013727851843982218495049729271338432617789307857100077956596635719820812173866149818573295549363382121215437484830399180518282210660)],5810⟩,⟨#[(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890)],#[(1, 0),(11, 14033226472964848067890),(12, 17363809330865621769189677703895053223879172057700),(12, 335864918831181881200755125048867172538835862796838637599933024498734698390),(13, 871742288793479780256251071541842024621436163310120360547342824033102058851664346729375702652802430339732680),(13, 2158329366471455352266419759081419661567392779089096321415920432995274451288079878301712830782255845615159218103803779750497762977225210),(13, 5343764681440926718195853946642479127237931713086625022791147021725643078056006617912699321580872570749611951716654587053923457381801923528410527163037928559337260),(14, 3723605843957066191597611295717027806880744635670930380673918552220835273809217895732768317730012778423120656897270732505491746871190708279358128213178435635909342538346940606308218149029130316505680454750),(14, 1180057795776379416298593640614605561438231419171831164548512574919813000816610758311993027541534164027280556616137623424405103775136432561289501136427565474910424556241743507744798408412410377060811928998425994137973448290527863941520),(14, 373975243279982179340030975375727905760962744851125873795968320999451840386657688441188749113668029234938607670651371339232916687751627749443309064269317061918829993390308269199415466208391912944190377513543188819498471476277932261622369255643846886098120762011330),(14, 118517485403591880894518045025878275575106869914809344443588415966819158172709443818265274052790770617663099687648282265803765385036774252173491505798164317009434834989709941907358518430413021411459020361255981018161516586510763650327186955231720053772014331581945969476639263709905412491686900)],6650⟩⟩
private noncomputable def D264068c09ad6Band2 : Band 8 := ⟨6,128,(-18),(-28),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(12, 7255916241729617680480656),(14, 2829713063981492486305477869088884),(12, 2418906675903291503230355)],#[(1, 0),(12, 7255916241729617680480656),(14, 896836016694866585671350296910534067894141513245384795943467524),(15, 596028450880710224486251122830056612927115998623415253345295170756125074802539763919895134741546903)],14855⟩,⟨#[(12, 5106687236122970514471130),(14, 2477453490583032465427495228155178),(11, 35944532918442538634913)],#[(1, 0),(12, 5106687236122970514471130),(14, 785144216341502692380804603325189645159890921545086404984794628),(14, 248822134277762158167442889580505475370617305054141683005483602301500836622223004361812849829)],10083⟩⟩
private noncomputable def D264068c09ad6Band3 : Band 8 := ⟨7,384,(-61),(-61),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(16, 4466793484746098775001317098199344),(16, 283368758363088993691714873130525917184),(14, 2760988312359212799575942584172544),(18, 16337784389647617381647470366445280684146688),(13, 12167799690296387615320583862135),(16, 4457444418913992119623780208941241),(15, 779517344849416775970001058070875332)],#[(1, 0),(16, 4466793484746098775001317098199344),(17, 24106351838665279053969933886256193643917551411547523679444739806568575539504),(17, 18579001255543304400950313086527621783012778428784198926422278279767748905596596966837567563703948340516377205040),(19, 3589790089197298311887361812263873744956203704347866616345722901458161161306386421843002735193202016060271207450381917563381368869791284051440097241640830324905089328),(19, 39841638788909150765851987008508096670333001741621593205004488084738254714179461740930309016774234152311611766697608381663524786319173889740275749834505863088955694207409325824101581478234700120097835462823),(19, 433837028771509715462418048248867286031474531183175704499814114781701753481030629016129111749073828957441880510468952031874905365804605762315468484854520391910642926694193565748008680919211631542848168676153479591278501262415095264854815133419872),(19, 5072877598484134333922022482445138932389420885507485696665639998775328487895959183153713435271239379464050966833732463214740484960623217057399161268734067137733434357864947445303635299393977385187444333743196783181823892405346390024264249119533658963945743640477465294811781582870844964)],393780⟩,⟨#[(16, 4455463666495836771769775430830464),(16, 278612523089220254286151922534973440000),(15, 784182520715318988605291238137364480),(17, 82906576907227906078885300473604597612544),(13, 11209667954200426446516727256367),(16, 4455542894656174320306671247755648),(15, 675830512692769018175467717700065647)],#[(1, 0),(16, 4455463666495836771769775430830464),(17, 23701740291974767264569497489668561197942344007065889774310012051279570798976),(17, 21427511252744164278960528326807618938518419489686626170474146749852813750459559906833939835350311307908806084992),(18, 10356115887633247436370048385899132630830771479792495056410206169191300848204466324095907765268890528592527246288724195502065858890310100092903915262209689984),(18, 901171070128544461454806476919739525023630667771026061377236149550997118528603480281021665902670571760970409068214847085438603137598351454789808457834697717963889314349856454353491331038880472751),(19, 337167304696470726090353524622511035539740941272674430730449461497763943822458165990279974815813805530552939557588493360237438742412159702648999281397402736201494426249958562596249299651239886750566392662913083353763339852954346820525594060531759),(19, 3973840759275748254324439975928082861567635939408655437550602362139547017810333170877711448376272384456164064820054714539982863195529696802928851315243025492552422399122514512877943942342981911417990682924748587108840689139778247230664056877109184732113209697959086515760750429231137182)],332586⟩⟩
private noncomputable def D264068c09ad6Band4 : Band 8 := ⟨8,256,(-44),(-40),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(13, 1036813996878819677711856025),(15, 1221890240661482353890443874338504704),(14, 2967033980183070335633953297048904),(16, 253387955123946314565604837455556296534),(14, 4122568030492005838822527205127046)],#[(1, 0),(13, 1036813996878819677711856025),(16, 812074355858407449887176495366217895209605053047385392948749364801442201),(16, 5527081766502857026108055893901306962523741215856558391483459020931756004524177804982431454175961903675105),(17, 17224969476100293028797494332119435291877364555282292084728620729313337830934040722962356271559410855260625921080719742112073397253544849396484077111),(17, 13134746775030329678568058676995783258884047439352577636345493569326806617371113109793306425302286489543991387998808664497680243346206289859356064060080373605025852382534358414999759293)],107260⟩,⟨#[(12, 5673233744142936713855096),(16, 640259637751454209207364049602300),(15, 236543790530111261328480376219780864),(16, 204932794658734701649025657655098980269),(15, 236584355349318564634003162218907393)],#[(1, 0),(12, 5673233744142936713855096),(16, 3324418105743522419100675921048106404987409561928660839496060536692),(16, 816276690973567093589723835865235090505964548337187555041602828477324087136624934698761887534678013693556),(17, 8838334934108025704007870315746865039027328356971612877734098335476662719894429624110797468245320019873987838619818012500353586220557056796731344417),(17, 6630336097466295114723481831695254924262919669607505110351473808109370795377475411515359833639403733658126701346532186079658105830012790562824358231702605413779098474812809126390123810)],100723⟩⟩
private noncomputable def D264068c09ad6Band5 : Band 8 := ⟨9,384,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(14, 199842829156883869343846025617),(12, 119792132323541839112899),(14, 2445773074211998856299902555804800),(15, 663332432226009238877767910252102852),(16, 185253618374686497330061871042769031541),(14, 2403295301934702010438130216264323)],#[(1, 0),(14, 199842829156883869343846025617),(14, 63332720640604095164925879001249556657153640669728576738388),(15, 515143389207135090987508197163366274206383779993159019390265343820296614910944705359176717177661652),(16, 17494662780320165988817657935798984593115528942740500033405446259975618791204831449443763965733215878323417477611641392881435729253319208344),(17, 7747603914397306272731981104178544273978005354166915639082163943984018012621068054162520883742037185433507129328505380500514956158212960584904521296376534139250414233718494488348786445),(17, 5802689608735182456294599736219777924777162480985404139189094683861354312115691864737880295492043300217212213307204723422120049757117899140758021123794259159162865690276433167699434766827735007481902520507121093077967248)],83328⟩,⟨#[(14, 227640187069417929811296029351),(11, 125340425692383041939104384),(13, 1808426173341796858805664325),(15, 701711939455789080911623634416027609),(16, 214304956320018811433326119993212706013),(15, 746291299124667779878573490384709441)],#[(1, 0),(14, 227640187069417929811296029351),(14, 83336701538572917394424979496698855758380256157982774275116327),(15, 55361075846588538845160558349955607375157935424237745531670786122881193486163680229037170017150828),(16, 13175737117220228016527927675298659668358638360640924667953163175133921999382600152019825023223865547826028761049241862111847171759977557829),(17, 7702608683357725736916053811376066093542163515994979743923926900316881466929010733920122626582435097476334846875091593703726126614949024779057109524616230012646290722417364277881670690),(17, 6704765127121839229117387801099130675313632164783113826753957097180544640611573701579444910914861540693490478768648573190061126543645812611424900388629712587409957582466453441790437462658462902125346256589129530860188515)],97531⟩⟩
private noncomputable def D264068c09ad6Band6 : Band 8 := ⟨10,256,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(13, 14094653663686450217376406731393),(14, 3854191681442710627613057948330982),(14, 2601676438628340632897489599299584),(14, 3212883766178921452411763547694079)],#[(1, 0),(13, 14094653663686450217376406731393),(15, 29378126620772959503938572634476956146182678793327704545044214892135),(15, 1739682541868167613119730310107269343601901589978064586143970382496515930309573306316432220875572839),(16, 26311971526405089078688662789446376491758819025517240350032890137804076490904271683068176162792464918858226595193624343278208073020796070502)],36371⟩,⟨#[(14, 1952625425305876313808479689514373),(14, 2553473834521427149752239620711661),(14, 4834797897402661740113663031967744),(14, 2407752168262125236104599201017612)],#[(1, 0),(14, 1952625425305876313808479689514373),(15, 23396517035638431181915339790440868236556974346540008719582335517298),(16, 4125813572173320473609386185743130725705756823725910682551601161797734503862301466630801502160478988550770),(16, 26944334004575512760104760050775845642387087659622539549893156949284861927330507400146559625424472656154718892144021806117798851975160951166)],42913⟩⟩
private noncomputable def D264068c09ad6Band7 : Band 8 := ⟨11,640,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(16, 4949222260321896616403784876820793),(13, 10184355293357568250776082535486),(12, 5985162556328276315711736327),(12, 30445589867441821582744615508),(11, 105648192680457497390112512)],#[(1, 0),(16, 4949222260321896616403784876820793),(17, 1816984870250042969479861378287792793748955902464918483771283856942240374135),(17, 1298306728081801213333825240922925676574079918329970808809172350837494958739964510654454580599292842970806364030),(17, 1169977181698757133350474278459797123917308597944873438505828627657400884108560042302911871101813436098391997274536606086033233287060978875152871890),(17, 868224884420584398063679061357245377887462210679738495984360025986841466038809705961275525710879638080265858080653574169416387271849996721962035647696726028935367346970985478708672722)],73223⟩,⟨#[(16, 4942329381168493259919494624643456),(13, 9741041893071586710285215011589),(12, 6455464552754891300566264359),(10, 37196852720420266919),(11, 109437233391492076128353915)],#[(1, 0),(16, 4942329381168493259919494624643456),(17, 1737917567677764163558880978163173032273816513106826579519155407358891138181),(17, 1252803173539760382920107860124277657899077498384317506550652534086060260072758402642642094145724123826093696684),(17, 832630525738618921552473963166911467626705033445033218732958555121506749691523868939443959722246559526506922980858610062372598786195289352104847955),(17, 647261408498682490621238023493088357595245534581923398486931056448749018103068104847278496527922502699502945006526712385427790272712881558766697603162016092272812993421140824990560462)],72495⟩⟩
private noncomputable def D264068c09ad6Band8 : Band 8 := ⟨12,256,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-256)⟩,⟨#[],#[(1, 0)],(-12544)⟩⟩
private noncomputable def D264068c09ad6Band9 : Band 8 := ⟨13,768,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(17, 332766001329724395993897423329167760),(14, 2256238857243294820427648086941748),(13, 7837711392257528576458197603821),(12, 48357035455478348254103039529)],#[(1, 0),(17, 332766001329724395993897423329167760),(17, 3144791215647414443818965938859807137470013960864245274849459970999010863556),(17, 3019221510524601542902907668427853105850840418442774198739829203087436129687508214207509868314013211946763173809),(17, 2494393811062195731179977307093077650209801557919441753950629659254534164715365775303745498169402242436033275920985752278685730899173936379282738650)],84915⟩,⟨#[(17, 331878647108828198125427951681931648),(13, 16781087515075734791158566903375),(13, 7896971708562473949753647707471),(11, 6812910984758905412985859)],#[(1, 0),(17, 331878647108828198125427951681931648),(17, 2993724049314313034315216606033522320769272959725169334913404047758756554703),(17, 2925865838660279442299378940695237740720088489655189770566210843196237809444513671667213377239034922882064727326),(17, 1953351377112709255600400834795325138276222098044733843117580079447508133684907725192906059784855929687883962060570856997709313515035106388706738465)],81458⟩⟩
private noncomputable def D264068c09ad6Band10 : Band 8 := ⟨14,384,(-26),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(16, 121698171583703196738392619605504),(16, 121698171583703196738392640511488)],#[(1, 0),(16, 121698171583703196738392619605504),(17, 5176388745818201662690156519851523483720042429121728046943107127819264)],1536⟩,⟨#[(16, 365090800704310360465342891878912),(16, 121701885460488564322145759455744)],#[(1, 0),(16, 365090800704310360465342891878912),(17, 15529087250825405125851134009689561052649873088276736711084230695834624)],4608⟩⟩
private noncomputable def D264068c09ad6Band11 : Band 8 := ⟨15,512,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(13, 437127941105816935243121336),(13, 10141823862974294145416476906168)],#[(1, 0),(13, 437127941105816935243121336),(14, 411410114250802230435242579836871544167579248621072083209426288)],4792⟩,⟨#[(13, 619073528825615200123684992),(13, 7363951076778297704190335767582)],#[(1, 0),(13, 619073528825615200123684992),(14, 298720395909429604458335690649660799271237655162111577214786718)],5150⟩⟩
private noncomputable def D264068c09ad6Band12 : Band 8 := ⟨16,512,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(16, 162269180538426917548932368861184),(16, 162269180538426917548932527589376),(16, 162269180538426917548932527589376)],#[(1, 0),(16, 162269180538426917548932368861184),(17, 6901956973382597977364538235253008572585767247564576523205310274408448),(17, 4587137217361537329925220332934534013906962647397946291008393421149410257705332988011781384370651874301952)],34816⟩,⟨#[(16, 181197861551898678641483257041150214144),(16, 181197861551898678641483257041150214144),(16, 181197861551898678641483257041150214144)],#[(1, 0),(16, 181197861551898678641483257041150214144),(17, 30829045511444475726609163565777475065563416629526649067947404818180316987392),(17, 30734129663420544510505099808936033635842975479272134025073669297120983928856100590007967751250985702233635946496)],34924⟩⟩
private noncomputable def D264068c09ad6Band13 : Band 8 := ⟨17,1024,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(17, 332766002528950769786694911731566992),(15, 20208749922696992905486196934906),(11, 24583066559510611176549)],#[(1, 0),(17, 332766002528950769786694911731566992),(17, 221161289531103134080587975792548766437858883966702869569169032314491530),(17, 146986888814317858169716575451964076686570285539112790727341722555056070930018353842372154591220269836146415)],84909⟩,⟨#[(17, 331878647108791009277703988896205184),(15, 20179039663957934969949187639681),(13, 2015828803619570983160563931)],#[(1, 0),(17, 331878647108791009277703988896205184),(17, 220571535581263773100125770251935012540264851278126941920016260747498241),(17, 146594930084416285057614140929360533579242955608322152224322657837595672271278032448593827620482867688774620)],91158⟩⟩
private noncomputable def D264068c09ad6Band14 : Band 8 := ⟨18,384,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(15, 747702156600474111256012641248325747),(15, 747702156600474111256012641345220723)],#[(1, 0),(15, 747702156600474111256012641248325747),(16, 993862847800325950746325357708287384909750014764592811754202246721790182)],12019⟩,⟨#[(15, 498468104439001700398344327433046016),(15, 498471907390802385086548817542662144)],#[(1, 0),(15, 498468104439001700398344327433046016),(16, 662576495620811742027493264094366792519684070460702684852763724934582272)],11904⟩⟩
private noncomputable def D264068c09ad6Band15 : Band 8 := ⟨19,1152,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(16, 4457365257247065031555562380855546),(13, 2148531331975019872539543802),(11, 4838064475764399389758904)],#[(1, 0),(16, 4457365257247065031555562380855546),(16, 23144007989779041849305274846973890715676926405405025914836815712756),(17, 9520248885741093720537360948160736823203542897093107989165408749134350554017243359628282938745283213153277868)],63933⟩,⟨#[(16, 4455542933346467645439472875538816),(13, 2141278035203762793925618048),(12, 6249216613746061508233434)],#[(1, 0),(16, 4455542933346467645439472875538816),(16, 23134546043549130774003551174007757024826681938926903599949549605632),(17, 125955367335131505685796579424848004254114755420216961423497112913423349047354836114211718594410254213192666)],64679⟩⟩
private noncomputable def D264068c09ad6Band16 : Band 8 := ⟨20,512,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(15, 337869449780030438983845248448558886),(15, 97487571512479640900477057297833984)],#[(1, 0),(15, 337869449780030438983845248448558886),(16, 289341000413583417272991585004087903789156104247404565535372953235412774)],7817⟩,⟨#[(15, 590834481232266153030033217742200832),(15, 590841803716318403113078323211689984)],#[(1, 0),(15, 590834481232266153030033217742200832),(16, 785354293214705964360297728056206241832719124040193458236754879450234880)],14053⟩⟩
private noncomputable def D264068c09ad6Band17 : Band 8 := ⟨21,768,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(15, 294996870237086177855003851346692096),(15, 311464288009390177772552208664709526)],#[(1, 0),(15, 294996870237086177855003851346692096),(16, 403057519852661045122589356316362937336723786828028123068987520528585110)],6910⟩,⟨#[(16, 50594112096086042966053154949188063232),(16, 50594141094035990036779668464216346624)],#[(1, 0),(16, 50594112096086042966053154949188063232),(17, 8608128772512128478283497596204650863732679067148114541779919996628974510080)],8976⟩⟩
private noncomputable def D264068c09ad6Band18 : Band 8 := ⟨22,640,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 8515908202086405158352227),(12, 49517604522894269362395778915)],#[(1, 0),(12, 8515908202086405158352227),(13, 15696019473865447572978430834815908292751299606846048359622)],3939⟩,⟨#[(12, 12090976036226241865254195),(12, 52584654231829130692525891537)],#[(1, 0),(12, 12090976036226241865254195),(13, 16665241433245867080076359391077262673771744087907228726532)],4049⟩⟩
private noncomputable def D264068c09ad6Band19 : Band 8 := ⟨23,1408,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(17, 370745211584622127638053987235083267),(15, 589756311435613251154144708873715712)],#[(1, 0),(17, 370745211584622127638053987235083267),(17, 6421901052731179710840152708433351723290880957026313065700324082070753719299)],93389⟩,⟨#[(17, 370623516198538105011581073615882624),(15, 27814672866166963163087988885889)],#[(1, 0),(17, 370623516198538105011581073615882624),(17, 246322009688263889836118403780376168139731938274272309986770598536418049)],95845⟩⟩
private noncomputable def D264068c09ad6Band20 : Band 8 := ⟨24,512,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-2048)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def D264068c09ad6Band21 : Band 8 := ⟨25,1280,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(14, 12776327054948583570573686210560),(14, 3257961851549664362945309698959360)],#[(1, 0),(14, 12776327054948583570573686210560),(15, 16982382410670125999317955706389736295285253246295583306518510970880)],10280⟩,⟨#[(14, 99047302400997427634465194451),(14, 3099812787247894882767413524310024)],#[(1, 0),(14, 99047302400997427634465194451),(15, 16095428386597559272961525895571992221992417771047897310012000545243)],10248⟩⟩
private noncomputable def D264068c09ad6Band22 : Band 8 := ⟨26,768,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(13, 631777105217494606474994987),(13, 11936746590512011213515284731904)],#[(1, 0),(13, 631777105217494606474994987),(14, 484232886720891015465584575915032793382942226432463468818521387)],6144⟩,⟨#[(13, 928589866618715850317760208),(13, 11266228269067993776251624151190)],#[(1, 0),(13, 928589866618715850317760208),(14, 457019732129928741566665836744843448997501287662676088830926694)],6294⟩⟩
private noncomputable def D264068c09ad6Band23 : Band 8 := ⟨27,1152,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(15, 5704911862369538993462177139311),(15, 747707861260294208316623055792132719)],#[(1, 0),(15, 5704911862369538993462177139311),(16, 496935215271315147519479900673364454835510957533652540082077294711954654)],21103⟩,⟨#[(14, 1267111430530498986716259116122112),(14, 4471504361499072030483699933915007)],#[(1, 0),(14, 1267111430530498986716259116122112),(15, 29796105275496023807577454477434934392664104586958906444338186659711)],14109⟩⟩
private noncomputable def D264068c09ad6Band24 : Band 8 := ⟨28,768,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(18, 996936208776454517398046429379972096)],#[(1, 0),(18, 996936208776454517398046429379972096)],0⟩,⟨#[(17, 2041694201644476651391361600552215621632)],#[(1, 0),(17, 2041694201644476651391361600552215621632)],0⟩⟩
private noncomputable def D264068c09ad6Band25 : Band 8 := ⟨29,1792,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(17, 269697535428889227324877518891562027),(15, 805835851886639386687070797773679311)],#[(1, 0),(17, 269697535428889227324877518891562027),(17, 8774850425641215266834137886741945660820748863994041749939779612384473439994)],65988⟩,⟨#[(17, 269575840042805204698405017592400256),(14, 2752948880621197568350322936753006)],#[(1, 0),(17, 269575840042805204698405017592400256),(17, 3836916837028469022511830174492023850430417227573033381978066345177466680558)],66170⟩⟩
private noncomputable def D264068c09ad6Band26 : Band 8 := ⟨31,1920,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(16, 3727275662849742141747904874519083),(15, 924653199517874689993613903975205952)],#[(1, 0),(16, 3727275662849742141747904874519083),(17, 10068613354223446643688343792612796916498105331195811209983488895642043344491)],62261⟩,⟨#[(16, 3725374159143681722906195915770241),(15, 699640148612940876534834532116876511)],#[(1, 0),(16, 3725374159143681722906195915770241),(17, 7618419412765950426491509299749178016258963060564474240094825849478514234976)],62444⟩⟩
private noncomputable def D264068c09ad6Band27 : Band 8 := ⟨32,1024,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(15, 1320379524440465673588522358377807872),(15, 1320379524440472207194688965379620864)],#[(1, 0),(15, 1320379524440465673588522358377807872),(16, 1755063703268251677803941368620079017088657820825156707035229674939613184)],32549⟩,⟨#[(15, 5070828557223302741731875283633),(15, 5070828557223338102025824559793)],#[(1, 0),(15, 5070828557223302741731875283633),(16, 1685048089680017217952927618611726708208381225743810443574532818274)],25265⟩⟩
private noncomputable def data : Array (Band 8) := #[D264068c09ad6Band0,D264068c09ad6Band1,D264068c09ad6Band2,D264068c09ad6Band3,D264068c09ad6Band4,D264068c09ad6Band5,D264068c09ad6Band6,D264068c09ad6Band7,D264068c09ad6Band8,D264068c09ad6Band9,D264068c09ad6Band10,D264068c09ad6Band11,D264068c09ad6Band12,D264068c09ad6Band13,D264068c09ad6Band14,D264068c09ad6Band15,D264068c09ad6Band16,D264068c09ad6Band17,D264068c09ad6Band18,D264068c09ad6Band19,D264068c09ad6Band20,D264068c09ad6Band21,D264068c09ad6Band22,D264068c09ad6Band23,D264068c09ad6Band24,D264068c09ad6Band25,D264068c09ad6Band26,D264068c09ad6Band27]
private noncomputable def bank (j : J) := data[j.val]?.getD D264068c09ad6Band0

private noncomputable def test := oneRow pins free more 64 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0)) (m19 : ([58,61] : List ℕ).contains (ix (q 19)) = false) :
    siteScore q ≤ 137617 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,55,59} : Finset I) := by
    decide +kernel
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 64 := by decide +kernel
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 64 * parityCharge 8 (bank j).d)) -
        64 * (∑ d ∈ range (64+1), parityCharge 8 d) < 64 * (4*((137617:ℤ)+1)) := by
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
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e19 : i = 19
    · subst i; unfold more; rw [m19]; simp
    simp [more,e19]
  apply account q 64 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D264068c09ad6

namespace TileEight.Pack.D026abd0441df
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[367186,377426,380626,393443,382024,420958,330163,422122,400192,430454,320153,389760,314284,388989,463554,427296,314383,499387,329961,415744,464547,426239,302243,610944,408325,428374,450454,404679,328432,871808,337091,487342,418440,391664,429622,846720,367186,406968,415241,530231,367186,644096,367186,480312,524634,387615,367186,909440,330164,488429,414807,484117,367186,541197,426168,620416,423967,407888,367186,1110144,367186,410404,525860,490372]
private noncomputable def cols : Array ℤ := #[0,0,(-121975),(-170990),(-170923),(-121252),(-7102),0,0,(-170779),(-251893),(-287989),(-287793),(-251692),(-170312),(-2295),(-122470),(-251794),(-318500),(-346706),(-346706),(-318365),(-251459),(-119049),(-170596),(-287958),(-346706),(-363090),(-363090),(-346706),(-287826),(-169657),(-170291),(-287958),(-346706),(-363090),(-363090),(-346706),(-287826),(-169352),(-122607),(-251365),(-318137),(-346706),(-346675),(-317936),(-251029),0,0,(-167998),(-251132),(-287929),(-287795),(-250931),(-167531),(-856),0,(-4652),(-120455),(-168840),(-168840),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,some (7,5),none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (0,1),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 15 || !([40] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[0,4,12],#[13],#[2,5,14],#[15],#[],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[0,1,4,6,16],#[],#[],#[],#[0,7,18],#[1,5,11],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[2,5,14,23],#[1,7],#[],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def D026abd0441dfBand0 : Band 8 := ⟨4,64,(-62),(-72),#[3,7,15,27,31,39,43,51,63],{11,19,23,35,47,55,59},(4, 62238247965057403618151970195183438196771537037374261614447098353576559839641),⟨#[(11, 273029272512616886969044992),(11, 273029272512616886969044992),(11, 273029272512616886969044992),(11, 273029272512616886969044992),(11, 273029272512616886969044992),(11, 273029272512616886969044992),(11, 273029272512616886969044992),(11, 273029272512616886969044992),(11, 273029272512616886969044992)],#[(1, 0),(11, 273029272512616886969044992),(12, 1351716078333328260235346097559698276937454821911306240),(13, 82239092607376634655320033290926968396299509793996735141785209268350167997701834162176),(13, 271485902666541565515300247064557712883052368919184384090823527069411175452604142293527733438360884103740427091968),(14, 28867646355215791023370863497081642271244393100307492124573182262686093424380290627256298096904448155382069709870824692305407216678888752738807566073856),(14, 10978229959761354466659111936707707367467618164642673846506002231812957025228478730988930525832252327211833825475656409825888723822032580969912023343695742623975950800521676466454528),(14, 4058997450441841343041707324156497318210286235975497922509454506984024477626318411724944025097471952766171780693352445828578555887105033008565786555371280083777215853746126271963235510846672934401472429432012800),(14, 1470111815878453722720963824571813638733704442172811886825037462164179373501741312201654059588608719471362146973988676121291309603907365358772637836162692899279564335186222446500447646704774163718179822266027814343823906121896729657397510144),(14, 524134223858889543546577960855634827971846034877722811759345154388751237429299255142632807375050129289343518613350879569399506807656282672687238495024366913499541085062271789811797925616514016354744326833015592276799790204788893340450175608700034099497409189211229159424)],8000⟩,⟨#[(11, 14476380993163738006876),(11, 14476380993163738006876),(11, 14476380993163738006876),(11, 14476380993163738006876),(11, 14476380993163738006876),(11, 14476380993163738006876),(11, 14476380993163738006876),(11, 14476380993163738006876),(11, 14476380993163738006876)],#[(1, 0),(11, 14476380993163738006876),(12, 17912140151840325614532509631386475957264830122680),(13, 363212661402095794692906499600070254741695293531775015960174954146721975501459476),(13, 899270992650115983843290579064215983293692042151492582459364176370989492289085326099777040631311980771513712),(13, 2226487135938974994969569856736622387722152551060330942092212657195125223434019242879661657017484977581953719728134425426829271281769164),(14, 12120669200906174525970295942653057184511880378657721009630404062298615063978438706243253495774512805726574308289660312304090956566842859914057380661880580230162919619135348776),(14, 3841193396924131439753325336634407632361189203113170287432042295975177440350561618755908369868855287215429730272974018795138854667123046435548384893594596761253848092189475572823214511630050221237438784900),(14, 1217322778800896661023812387160329947588912411356204780271097182548859727158187940153424386306003663943931521561910390479912633368035477800067064330209488595170753752754640671147265726572802283704837568861534183426541030868123480697568),(14, 385784987804613195529716164071803523837624726267477217178998899557329266925183720707752604348836493316041932123408783065735008793680626520478360929456769179663635151076318004016239112509709552300322705224497184255903686365002498543568338811085231524606482470285372)],5292⟩⟩
private noncomputable def D026abd0441dfBand1 : Band 8 := ⟨5,128,(-56),(-60),#[4,9,14,24,34,39,44,49,54],{19,29,59},(4, 69475253542284404761606490942861754042477961245525003913642039860212473567641),⟨#[(10, 166345431444810990576),(10, 166345431444810990576),(10, 166345431444810990576),(10, 166345431444810990576),(10, 166345431444810990576),(10, 166345431444810990576),(10, 166345431444810990576),(10, 166345431444810990576),(10, 166345431444810990576)],#[(1, 0),(10, 166345431444810990576),(11, 1607222824642112278190080664032899589155227616),(12, 254550254272053636278467042142299330766275601277604020075738713304304192464),(12, 4923717996463275260069655345547825819847983982972064294409078537239298262074596053767029860827598784),(13, 1635786467220471424875602343724865427714234527309630896231013380796418531502544749870771829645499167203068038983935496231956199309054896),(13, 4050011126986807618001068254297457864854011403602494754115395637518382122316131331470677380566556053620758531827359265977710409805155142042584820586723482697602976),(13, 10027341867296551727755493201840935910589681469147692617351345405148387925256821739899823938626063286074627056949704049912909222173422631151027854038680710217630588540949428125625884916849552),(13, 24826495970258063298039480366577924355984822944674603133529416813027938641872008638471458218650321453060632272931744169629007987506377295278332068967068373880516326022623929395316773865106230987882792123863240324030336),(14, 283433868591144388552444528705814833839887553992432241192733885389058236924624774397532525644043137946479786866177881436050210542295970504841244764498850825875323784464233635603767511231623344547175865062895890473725157329389590766703269330593231324200680998577008)],5040⟩,⟨#[(9, 1229778228618670556),(9, 1229778228618670556),(9, 1229778228618670556),(9, 1229778228618670556),(9, 1229778228618670556),(9, 1229778228618670556),(9, 1229778228618670556),(9, 1229778228618670556),(9, 1229778228618670556)],#[(1, 0),(9, 1229778228618670556),(10, 92737843962284152576721185865432940008376),(11, 114691749652516267719976955851623113860209746089077742090925986448788),(11, 17331727181463011224841228208369742868790543326150603508846316416664531691985239566995515248),(12, 44973763042327245728677049386408498248091996076231152881361346048871475576136964997480356696965146467519155668352916853393740),(12, 869919093553593345131069886176922068319270202817666739417660528907869077941026333418933971200209369914276749048134690199870548496373394881438832020264),(12, 16826682450763089755000289804028496484968347521247401634841900373990997757834922063458076979931931523245833093430801949690150159185045088843048864720503996548407576626029399300),(12, 325475373970941846476634360459620252404267552573892180958742864652432083317763819139273963103739267870086958856811130165965594184127960839708397858564378242298988641176657253942411279336087859017404128),(13, 29026284874698512966012947225634553853643872011643217844366473491376065707929290658300135451483374560693268246063101779841156664507323698696285531173402149403222627181465929437817964814575429946981133706469413119904796450220079887727574085734588)],2244⟩⟩
private noncomputable def D026abd0441dfBand2 : Band 8 := ⟨6,64,(-18),(-28),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(12, 5380652716663736765065318),(13, 11832231097124909868341431688886),(12, 1209716844848190739545099)],#[(1, 0),(12, 5380652716663736765065318),(14, 480008586726344647371026033296907927289980858142073898281346844),(14, 152120793269589152110468259012097802218316700326400591910344784855627286760622246774051238695)],9921⟩,⟨#[(10, 402048349435225354155),(13, 11942550087960337330879496508966),(10, 295148126456279148367)],#[(1, 0),(10, 402048349435225354155),(13, 29568773883992210908684085106181234655195197615725098973649),(13, 73208738207148274184719406854357933629182388714665231043259010319288820323575249771808)],5762⟩⟩
private noncomputable def D026abd0441dfBand3 : Band 8 := ⟨7,192,(-61),(-61),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(15, 35073147107124971641052830337059),(15, 1065508471500071148393416674355871744),(13, 10515062785241087196370779966859),(17, 46963975048481239802338331095207765877509),(12, 57165743266319217923155521476),(15, 35071909167085686260777931212835),(13, 11009106550387210499318370661890)],#[(1, 0),(15, 35073147107124971641052830337059),(16, 708152419407270451848039958539592666441885174291258766904583086445889571),(16, 4271458899329393310669398163983912068930380061005767526841152678978820685761776095230839435817270597785006),(17, 19740569739076836273651320935696941695304744210342499986924122540399206732506946017918059468473204557246388623373319695450756528641310106220567083187),(18, 463958798217539678436933159145588553634623763748298304577920271935311258719612229531835308240585511844995457629773388276349251823436112154018368359294492956146414382283593707259489289463191586935),(18, 39469249502969038602770738579844626601846541029294388127194536555698839050652395896011413523787448254211286038725646619342755448599471832947385997241986066764086656992587064224418077239398820139984598258408872315566878438902954741914),(18, 3501032178762737470192379358451543817534857801854817834719760143401569654153783583097824618669638764418853067970688306151201982455196411721808601797857780723322075808496240965040077910080749989101732244172351140407364698615465584675694091589810922848974443016718555047580)],167850⟩,⟨#[(15, 34100098958915896788700281865131),(15, 1150494499797821302870872746887348224),(14, 3016241785352368090966949093179392),(17, 43332500909308647519650820236605158588416),(11, 199746362373732362024910591),(15, 34100098921136964925743120155563),(14, 2761413603898186509612481563202136)],#[(1, 0),(15, 34100098958915896788700281865131),(16, 764634046175237329385303031603937147772474031427570391271025892227089323),(17, 11119908525734245602214150256309871251777267225214028359665649402611661721895087928652340304904752785509353915307),(18, 5398606636360168055986850328391361865873587443646179560892626827150043239914342837202367408981101296541620814387032018290470282748793337756876221127939326891),(18, 465148410143351167666324648474297601811018442725054598679686192664028173880531442530408997244541695816070590011913731610305829627956925963261955086310072463513405952616823172289847471957804583594),(18, 39570450493422218386409937058562300380173951793252915461610885988787934125216918649712051678277884318955019172531588079394153578916752672048087372988389031336657169817070965523018155670973219603955955181015061455774438322959860633173),(18, 3647229380757073724269130368854957333905966317933294361332998731296516053715882713919476774757144756661731573994075817616716428233315043788554120134599732502966306286670452585144047494974595789723231482422569949772439969638659416714694634483544494780504005293503606956205)],169638⟩⟩
private noncomputable def D026abd0441dfBand4 : Band 8 := ⟨8,128,(-44),(-40),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(12, 2659951795423127679266609),(14, 2750663667640232919354728157020723),(14, 1519020753946791305579445339922922),(15, 706867983080883903602939410145763087),(13, 2870050122246784169579624551352)],#[(1, 0),(12, 2659951795423127679266609),(14, 871720112346613553264620516133799725655193008943175460216131940),(15, 899279132830150336355476749620239838971260909964597977181174963372040092150557429088511927245452110),(16, 22457518488186857578960793279621593110340741800285028595698743601893610542143400272433414793885719374892436014161063336448720178142255944285),(16, 120980191890372945316685514928566266492984105291178259753488643622035111794185460370930876918462524630987756381565773671755895605792484262260081786722733231161572016187942421)],42343⟩,⟨#[(9, 4720560667332322562125),(15, 6516711472128640317092123723532),(13, 14349457957451909686547494327536),(16, 177989454984864867304728323511192077453),(13, 13433270489127054975238567072638)],#[(1, 0),(9, 4720560667332322562125),(15, 841142839588852726777433495865287805834091245186065647211115169625),(15, 420946514487846533632168142573510989670588908904967371105157864465138050612377480593672541770603593),(16, 29499258129817115895132179500891656386200367475818058843524220357502106615563968159975486096945851017308075505523809100267952496486712123606),(16, 173642963880555128395025597666812569671280316133879617543538282296951901510765409266676257219505080299370254081452869704942473093677745138964945134421380427839998612372370516)],63702⟩⟩
private noncomputable def D026abd0441dfBand5 : Band 8 := ⟨9,192,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(13, 1899457943701030133220550759),(11, 7261791734745545575914),(12, 24514301959329546217493726416),(13, 17308267391883401890582548799254),(15, 715017612135074476833839063079897276),(14, 2907215864222711587415655277569674)],#[(1, 0),(13, 1899457943701030133220550759),(14, 38523195867832718983714283656193492002037947369417038614097),(14, 40341616606618802725654914703467156417806056527630165595764465937568319946075149398734525217),(15, 22358558683141620262873595334063709823290425673183804414870180840069615659071726277021913111200617856161203718993261313541767082551),(16, 97683321842094458490741863656631330523410120199846513408397623320855943798199217889777022534511654228706645759630621665910730776243888788560391122597041923478898979357424371),(16, 686953374373130270565958272199203956023966422532743401060729633053710865316591463808393723949680488662649382760974291875946232979087657334485368554487168825652215198844433171102908291670767257605456086671741)],45162⟩,⟨#[(13, 1656430573725696046914790315),(13, 11608333472038188780101550445539),(13, 11326306782846979812794585110183),(14, 2493319914907569587414438265824397),(15, 656886452233714160831917141122760001),(13, 18573796586908559359679845397091)],#[(1, 0),(13, 1656430573725696046914790315),(14, 470895180431054204438454383960614887899867120978343797679626126),(15, 618264778661355586652857953402736065575271349558950860238133924627222049957462916328843658391498293),(15, 46381808901706660937712823903180190751760971209317446184909002644178733480014832369308077580722583562274464474335142966175117824706),(16, 125758210410441312072270998171319088805862571243409569361159682631137873038489760965222949416960427779184869066881626421809529555403069402685596628731862353099772959352918019),(16, 799962298566099054244633148569877934405280298993735806636582593799714375009742853414007921758897561991126873550648935791164004166090895561140270091284714099739636542021048088490237972947468289160690038645350)],49060⟩⟩
private noncomputable def D026abd0441dfBand6 : Band 8 := ⟨10,128,(-14),(-18),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(13, 9998504717595162559219794654273),(11, 95710365164314351965154),(13, 14580458045127481892371081337049)],#[(1, 0),(13, 9998504717595162559219794654273),(13, 24756860487840312096726364942873747109303105477018344192035),(14, 315985182979679690067747175623174032972235710921846073217340284503651032989754245350928756988)],12516⟩,⟨#[(12, 65566974910199413539805576097),(14, 3284675699707212007438916970332160),(13, 12539379510883397468369849774635)],#[(1, 0),(12, 65566974910199413539805576097),(14, 1381345626996648977536099273547831134443672575654057348826139553),(15, 1256065405803588346068634945680255954086136137540845345826133909417047319838949897009318720594877900)],17507⟩⟩
private noncomputable def D026abd0441dfBand7 : Band 8 := ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 38959185928038668018373765695523),(12, 50786808400044920747728996834),(12, 7482246256942093874403363),(11, 96411870735773071230150326),(11, 111729051183927988229224219)],#[(1, 0),(15, 38959185928038668018373765695523),(16, 70783886088741679108967033781833344805352181755592454380220324944548357),(16, 367530949404424291893560387211866632577275616147226798330773410620553353313529994404087743306700654844456),(16, 2372059976068542117440463772514836443978706517747005481844440236160361099591534881755529935724905004226977639853074346285481944258934284510),(16, 15105440350714738891857691318419254093287645917895577938735518688002945608478224260793883640673829193955143779749725257238491337299839237522866685487401718854528294579087353)],39697⟩,⟨#[(15, 37903194323703835524418176451499),(12, 45117243814992635941272349425),(10, 210800882848829564395466),(11, 198438835497910581648688887),(11, 110068401490242747659707566)],#[(1, 0),(15, 37903194323703835524418176451499),(16, 62884150271594687998001306545491190281203147480625792193929272267509404),(16, 351430716375055480129071463732427706195317141126921903486717142763331022987982924123014735582670406292070),(16, 2779086411910412756715762673936187987418434296126082378914143490783039577876053676299703332499694699528789577991670204842145345931916024157),(16, 17177328214747346371289495670131650396496504811846725410303612964767173477626225711212488318508592411359150395126248863577703693536387406746277617858120547636581247280291339)],36971⟩⟩
private noncomputable def D026abd0441dfBand8 : Band 8 := ⟨12,128,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-128)⟩,⟨#[],#[(1, 0)],(-6272)⟩⟩
private noncomputable def D026abd0441dfBand9 : Band 8 := ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2617898624151722471551325350791239),(12, 59087373754473826446119820549),(12, 6244684092474538344986659),(11, 42312441137103131441694406)],#[(1, 0),(16, 2617898624151722471551325350791239),(16, 82350526390180275529164241588446480747241935462230607514867891153605964),(16, 427588379474423072155341534616050926989227471951752371679676106128987047366388861833014235402009629302127),(16, 2423683747731257247446728087814239230340512699218477949049937057063173469434736389810008143283654309205071252893090000511226025504109503541)],41181⟩,⟨#[(16, 2547543066817234578157997316178860),(12, 59838947428297284752027176171),(12, 6140424515787450111635277032),(11, 161090515520644040674510336)],#[(1, 0),(16, 2547543066817234578157997316178860),(16, 83401615047174066737670338692365399505051386065527409254667725193089175),(16, 477421563628793784047642205844702319813395515934291701985589030123606144374062926083579221797014892189055),(16, 3253736387969666244784909710128420692313526218445346622949797527799359456615429949266574767848148458616314898722532450260261636341763152767)],40441⟩⟩
private noncomputable def D026abd0441dfBand10 : Band 8 := ⟨14,192,(-26),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(15, 950795983038002361010275512064),(15, 950795983038002361010275512064)],#[(1, 0),(15, 950795983038002361010275512064),(16, 315946517001747268466960686381845547546049478333742009952929635840)],768⟩,⟨#[(15, 950829380632982925560451330676),(15, 2045168375361259092158648578676)],#[(1, 0),(15, 950829380632982925560451330676),(16, 679608573212339556229006026077052049498985445592664565751424279784)],1652⟩⟩
private noncomputable def D026abd0441dfBand11 : Band 8 := ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(12, 4838065326605990637225316),(12, 33795309961426853959970290743)],#[(1, 0),(12, 4838065326605990637225316),(13, 10711152694645457720190206212369930166539598076884305539483)],3127⟩,⟨#[(12, 4836158284626950617580982),(12, 23605439371237398069469751930)],#[(1, 0),(12, 4836158284626950617580982),(13, 7480257632549050880232638264875198611634525775058645798960)],2682⟩⟩
private noncomputable def D026abd0441dfBand12 : Band 8 := ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(15, 574700599257025451187653644611484503),(15, 1267805348636386422288394765312),(15, 1267805348636386422288394765312)],#[(1, 0),(15, 574700599257025451187653644611484503),(16, 381947813763096236934933018007812085532096990167502457112899099968388951),(17, 4159009370544069104832998721683363323424081606757595353988779569073979057894829165467394779262049895639755457367)],31575⟩,⟨#[(15, 755458592833217072524058618046185472),(15, 778823928735007190472288823217750016),(15, 778823928735007190472253638845661184)],#[(1, 0),(15, 755458592833217072524058618046185472),(16, 1019693635320933970303989648306001535418968075614063743072459831937859584),(16, 7982146775352679597508492825785108937845170015960678742327995985074000003234687442164379985904646955728896)],20672⟩⟩
private noncomputable def D026abd0441dfBand13 : Band 8 := ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2617819395987400398709535351375943),(14, 161754592848471720502917400611),(12, 8384044444784149805150599703)],#[(1, 0),(16, 2617819395987400398709535351375943),(16, 13592538914558674644200574272528570222500765426365533936116497977450),(16, 60684593478791756202523535864802147979436804155786052151052488961107345130020789169230553486729085983361)],45008⟩,⟨#[(16, 2547463837443968238676166894748587),(13, 2290287309892718374437069739),(12, 24187273797268293391930153101)],#[(1, 0),(16, 2547463837443968238676166894748587),(16, 13227226401091689254261506566066850965186612797635572576948679346006),(16, 175051407693266713594220739178180003046362959201521254655691001655830245586552937253893625574942789930979)],42944⟩⟩
private noncomputable def D026abd0441dfBand14 : Band 8 := ⟨18,192,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(14, 2920756116422057817850553053337595),(14, 2920756116422057817850553074522107)],#[(1, 0),(14, 2920756116422057817850553053337595),(15, 30330634214257412735714314706669678246383430342469214090705361678326)],5947⟩,⟨#[(14, 1929422553218992071285618021245952),(14, 1929453347043582425880131169952768)],#[(1, 0),(14, 1929422553218992071285618021245952),(15, 20036200620668329072932435620400514376293372589610187504135469811712)],5896⟩⟩
private noncomputable def D026abd0441dfBand15 : Band 8 := ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 35073149600768524804231034800164),(13, 1155275725717949002807044131),(12, 5780870966865398833666083)],#[(1, 0),(15, 35073149600768524804231034800164),(16, 11654899234114366648624560280097734827615078207498992153262350274631),(16, 60515696680358669068721174880843872996945784460697191069647381638750815802871354393112064202237614186)],33826⟩,⟨#[(15, 34100101565895092619249659577259),(12, 15464881455919621132624812),(11, 30565221927834653093231733)],#[(1, 0),(15, 34100101565895092619249659577259),(15, 1383269369834451933638442260597654332799771744853019649894549335),(15, 13539941729978606621295007119377224131128882268304636378512106048112704363978050879830556359461836)],31520⟩⟩
private noncomputable def D026abd0441dfBand16 : Band 8 := ⟨20,256,(-7),(-11),#[39],{19,59},(1, 18446743523953737727),⟨#[(14, 3894341488562743757134070768742400)],#[(1, 0),(14, 3894341488562743757134070768742400)],(-256)⟩,⟨#[(15, 83076749736559603455915353014564864)],#[(1, 0),(15, 83076749736559603455915353014564864)],(-256)⟩⟩
private noncomputable def D026abd0441dfBand17 : Band 8 := ⟨21,384,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(14, 1266143312606019947763850228540416),(14, 1266143315143111340685567119598592)],#[(1, 0),(14, 1266143312606019947763850228540416),(15, 13147982657584332080499381238831537550197124331769910999635084724224)],3611⟩,⟨#[(15, 195526231531002787575059291343702016),(15, 195528395516229031316228933681170432)],#[(1, 0),(15, 195526231531002787575059291343702016),(16, 259897851586854660294149603246002216393226591463058416210751312311128064)],4436⟩⟩
private noncomputable def D026abd0441dfBand18 : Band 8 := ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 4776668868398744543713477),(12, 24758802261447145300955049413)],#[(1, 0),(12, 4776668868398744543713477),(13, 7848091802548880014498878653496007705936514152691550738058)],3525⟩,⟨#[(12, 6046663708621707816473046),(12, 49797634734487023637836483556)],#[(1, 0),(12, 6046663708621707816473046),(13, 15781458390250333386232038675203050749034215364268858322362)],3044⟩⟩
private noncomputable def D026abd0441dfBand19 : Band 8 := ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2913980457271784399180314133895911),(14, 2092439494085300067007690927341568)],#[(1, 0),(16, 2913980457271784399180314133895911),(16, 178007414094816775189163690880408099534816832775065834174961284541160167)],46257⟩,⟨#[(16, 2851785400676247285534298287506347),(14, 208524928128166165846669329323)],#[(1, 0),(16, 2851785400676247285534298287506347),(16, 14807366368961295248796101167320197716318912988072921024561785669462)],46774⟩⟩
private noncomputable def D026abd0441dfBand20 : Band 8 := ⟨24,256,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-1024)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def D026abd0441dfBand21 : Band 8 := ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773903096517484007372726317),(13, 12677279714812288478604437754925)],#[(1, 0),(13, 773903096517484007372726317),(14, 514267256274171257405147948485692197758326019970135214785991770)],5165⟩,⟨#[(13, 773902265558968250339598805),(13, 17909453013858545517938555756054)],#[(1, 0),(13, 773902265558968250339598805),(14, 726496465178534849457820755482660915276895693225095668935876587)],7702⟩⟩
private noncomputable def D026abd0441dfBand22 : Band 8 := ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 4280385702223676395816784),(12, 29710562713736571859144306000)],#[(1, 0),(12, 4280385702223676395816784),(13, 9417480216959034889429615220162353469446701201459122541728)],3408⟩,⟨#[(12, 7255149076747065047831254),(12, 42407273154938420151404882790)],#[(1, 0),(12, 7255149076747065047831254),(13, 13439710849621259456098328103868468337796298884158065372732)],2918⟩⟩
private noncomputable def D026abd0441dfBand23 : Band 8 := ⟨27,576,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(14, 44573341156018737050836633670),(14, 2190589371597292048944599865860934)],#[(1, 0),(14, 44573341156018737050836633670),(15, 11374190318688671714413108602938312467815271223425855453231489362828)],9030⟩,⟨#[(14, 44571282410616250921774497825),(14, 3651011994743040865348769368534305)],#[(1, 0),(14, 44571282410616250921774497825),(15, 18956906722292579141368296596148974966320993385272913262337832594754)],11553⟩⟩
private noncomputable def D026abd0441dfBand24 : Band 8 := ⟨28,384,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(17, 7788682976369964217899833943467520)],#[(1, 0),(17, 7788682976369964217899833943467520)],0⟩,⟨#[(16, 7975367976566518637037717279196895232)],#[(1, 0),(16, 7975367976566518637037717279196895232)],0⟩⟩
private noncomputable def D026abd0441dfBand25 : Band 8 := ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(16, 2122955341140107869650094567938791),(14, 3154988667670663006754636288219228)],#[(1, 0),(16, 2122955341140107869650094567938791),(16, 268401387397789765112740702051285682651392627011881106754904114667418435)],33226⟩,⟨#[(15, 32198700511070254139832917689259),(13, 12304583430650118883814277175061)],#[(1, 0),(15, 32198700511070254139832917689259),(16, 133976718816068473556198403095739702737142997675863642167295039264332480)],32543⟩⟩
private noncomputable def D026abd0441dfBand26 : Band 8 := ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(15, 29368678910163682516112768224743),(14, 3493467084952257631335649402611592)],#[(1, 0),(15, 29368678910163682516112768224743),(16, 297193786027228414841009021224055056374934152767557126782053059115578735)],30966⟩,⟨#[(15, 28395624641767645864526076609451),(14, 2805767234463304107377637618132544)],#[(1, 0),(15, 28395624641767645864526076609451),(16, 238689485712473111313514547714499287799832156680249475118492969445698027)],30283⟩⟩
private noncomputable def D026abd0441dfBand27 : Band 8 := ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 3926489312927585638297095801143296),(14, 4235136857460844762637328770401230)],#[(1, 0),(14, 3926489312927585638297095801143296),(15, 42376375493651578909581459801790749051229247846912062309906391696334)],13363⟩,⟨#[(15, 2535447449526267144167796167885),(15, 2535447487306338945597337687245)],#[(1, 0),(15, 2535447449526267144167796167885),(16, 842524044924206618040190352956590908391089321524321671311649319322)],21709⟩⟩
private noncomputable def data : Array (Band 8) := #[D026abd0441dfBand0,D026abd0441dfBand1,D026abd0441dfBand2,D026abd0441dfBand3,D026abd0441dfBand4,D026abd0441dfBand5,D026abd0441dfBand6,D026abd0441dfBand7,D026abd0441dfBand8,D026abd0441dfBand9,D026abd0441dfBand10,D026abd0441dfBand11,D026abd0441dfBand12,D026abd0441dfBand13,D026abd0441dfBand14,D026abd0441dfBand15,D026abd0441dfBand16,D026abd0441dfBand17,D026abd0441dfBand18,D026abd0441dfBand19,D026abd0441dfBand20,D026abd0441dfBand21,D026abd0441dfBand22,D026abd0441dfBand23,D026abd0441dfBand24,D026abd0441dfBand25,D026abd0441dfBand26,D026abd0441dfBand27]
private noncomputable def bank (j : J) := data[j.val]?.getD D026abd0441dfBand0

private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h19 : q 19 = (7,5)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0)) (m15 : ([40] : List ℕ).contains (ix (q 15)) = false) :
    siteScore q ≤ 137617 := by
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137617:ℤ)+1)) := by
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
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e15 : i = 15
    · subst i; unfold more; rw [m15]; simp
    simp [more,e15]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D026abd0441df

namespace TileEight.Pack.Df80c61b8d92c
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[365954,376194,379394,351634,380674,419148,328657,414387,399522,427937,318899,389760,312911,393423,450810,356352,313019,477719,328405,415744,446808,424402,300724,610944,406999,423362,439438,329846,327125,871808,335317,441133,415754,390107,427696,846720,365954,405994,412371,484443,365954,644096,365954,462833,486850,387361,365954,909440,328656,471129,412306,466497,365954,490067,424969,620416,421559,406909,365954,1110144,365954,408957,478967,465695]
private noncomputable def cols : Array ℤ := #[0,0,(-121100),(-170588),(-170479),(-120387),(-4812),0,0,(-170664),(-250631),(-286950),(-286886),(-250469),(-169058),(-535),(-121393),(-250854),(-317377),(-345474),(-345474),(-317050),(-250365),(-119054),(-170421),(-286950),(-345474),(-361858),(-361858),(-345474),(-286603),(-168613),(-170247),(-286908),(-345474),(-361858),(-361858),(-345432),(-286562),(-168357),0,(-250331),(-316980),(-345474),(-345432),(-316625),(-249842),0,0,(-168333),(-249819),(-286626),(-286521),(-249657),(-166728),1611,0,(-4124),(-119461),(-167359),(-167313),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,some (5,0),none,none,none,some (7,5),none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (0,1),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 31 || !([5] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[],#[13],#[2,5,14],#[15],#[],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[0,1,4,6,16],#[],#[],#[],#[0,7,18],#[1,5,11],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[2,5,14,23],#[1,7],#[],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def Df80c61b8d92cBand0 : Band 8 := ⟨4,64,(-52),(-72),#[3,7,27,31,39,43,51,63],{11,15,19,23,35,47,55,59},(4, 54518775349236323923247237861270911006553538059664890678491329870248200898696),⟨#[(15, 25929426047080663463977445624971),(13, 12239614569998759077214666342400),(17, 56129059865172439160264913684668974497792),(16, 182018703154356661401912454103417519597),(17, 45667970053487250352702421030108193030335),(15, 829492796696842225284430922221241740),(15, 728524017868449139398106177193787364),(16, 182018703154356721612997089615936519661)],#[(1, 0),(15, 25929426047080663463977445624971),(15, 8135029078606383702092823848336787131891647656045936825119827168395),(17, 26244036228757557101780361185884239136522949553526771649126158498448434421390871934148450693491459858748114734219),(18, 6518056801747089355826263233102065314585529854032901031279340333336160252145267746621686182100202989090192025315496922595749868173457226252072463639228222072),(18, 860647466699440524372169926528875272176197229427171792648191433626060376675923008599086238168926980280293046243508202826275100820378586479489612729677590613584733651531169928017490479058511825719),(18, 80966280242932989858574714867043280456278371354540140508263006248839280986895398031016663913301951160134479066741301611787027082370825151946788973514070114630847700864307288101449452939075573573585537455685306267394952184029957443779),(18, 7466931259944949364429544204509664607029544071620115149280491781846547821558052879805247600316229686912558329537249969448192710195642022525108467883433103018287701254328492663845316457337310553415767307145749765375876384464518305083174533272018082659953401234020532097191),(19, 52700990437293936532388751485015964614774024964026732057757048929865909919547833369015064846232354818788440345284310043170493509667952132184924145475611324037689105190691414724274345966366162753970402874883982815138153375780689176238662482463429714528781822809465443230383394031681750048672144299629519555043606568471827746452)],280062⟩,⟨#[(15, 24370778538091614035848955168527),(12, 57228804214772116872121811576),(15, 926530047096819463951544626926092288),(15, 1212762923705144539960267244959004298),(16, 186811286589106191495760985116859573934),(10, 302231527245271330194114),(10, 380226741482193592255236),(13, 12333883624623328069486714484023)],#[(1, 0),(15, 24370778538091614035848955168527),(15, 4868539624400302639517913607719285643512167644021077897420732107143),(16, 3611405583419997413192577997575599302190185724076520014058059303870038113757377854067421805063289081170311),(17, 10866528694032222477108182510603998826787104941838005480497890823144620693016813567188581210658289877382488929426663018121588268216335905188766580753),(17, 11887434895675674707151541106953211789847978357858215310170200526693466290632790163435994317399430238399844946376026397006741077525192717059874517196711945696566219290585646655814543039),(17, 7922618408079364820900149463850420067143151598465762057712263210499856685622185389041578884940278756601313372432912027909174714125682413508488327474101281695104636914992558359908202971906625069115147185815365898553567617),(17, 5283926688806966883314902928577891335849496044136210227239390995040566572255869822940184559060961589504728774513038155360819331962190321681066381320043855834700252702415830386269851897973141779880628350130030539339534267428088403244760453077524353443998853),(17, 3701387967137288368512240826945557053282919881507726514607174940965954486015795239811908919438071089180434824527555176805762080365040170227893499572292545034080360900053656778194731491193741336825376264597325483569940156871745432441235603246532041384187962061594831158107177557962183520469436)],120303⟩⟩
private noncomputable def Df80c61b8d92cBand1 : Band 8 := ⟨5,128,(-56),(-60),#[4,9,14,24,34,39,44,49,54],{19,29,59},(4, 69475253542284404761606490942861754042477961245525003913642039860212473567641),⟨#[(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786)],#[(1, 0),(10, 154793665372254671786),(11, 1495610128486410036649102840141726006575003476),(12, 236873153280938800425795719771306321685284240077770407570479080435949734654),(12, 4581793135597770033675929279884782360136318428599004273964003638819902549430526883366541676047904424),(13, 1522190184774605353703685514299527550789634907357573195103859673796667244592645808907523785920117280591743869610051086771403685468148306),(13, 3768760354279390422306549625526801068683593945018988173968493162690716697155288877896324784693878549897094744894903761395924964679797146067405319157089907510269436),(13, 9330998682067624524439139507268648694576509144901325074479724196457527652669542452406780609554808891208333511328196824224512748411379392876650919730438994230295131003383495616901865130957222),(13, 23102433750101253346786738674454457386819210240183311249256540645456554013964230260799829175688493574375866142867039713404771321707323316439559008622133070138813803382163934298419775680029409391502042670817181968194896),(14, 263750961050092694902969214212355470378784251631846668887682921125929192693748053953259433585429031144640912778248861891880057032414305886449491655853097296300648521654217410909061434062760612286955318877972564746383132514848646963459986738190923593353411484786938)],4690⟩,⟨#[(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690)],#[(1, 0),(10, 127069426798119506690),(11, 1227739657712724656950756062802909408382465540),(12, 194448110902263194379384546080923099890904973198169737557855961551899035910),(12, 3761173469520557490330986722293478056828321098103660224895823882613352839084760874405370032576637960),(12, 72751675509647015149330521066249041283678228946844512013966883314350916373162737495924106421561266344516281228217953733431050),(13, 3093758499781589152639704916477224757874592044418572381615927223104319676769266989317878554599452540960301656257010550399639896378937955726974515725969327060668940),(13, 7659775037518199236479890640295159376144895566710042971587833295599462998460072162423476619783798343529229001836579482572361211382475621018146277390658875860690032913225257595964217644815630),(13, 18964684421724909463780158613358136660821739749404210727001637843285230906985562154387919472580106665532427430711749018466603323789593767226503663794288341158727749045059946065866980035845037560188243983506641914189840),(13, 46954284356129947445020944041467660645600381195305205336475177706637753351062087829603160289164282377592051574513841114448929898467729512596932476898150535799330720440606650561176119552989666090704775113406403576316582493003070406618134550453010)],3630⟩⟩
private noncomputable def Df80c61b8d92cBand2 : Band 8 := ⟨6,64,(-18),(-28),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(12, 3628548934994892816178211),(16, 155251690763136440659938043291723203225),(12, 1148017166324864912252365)],#[(1, 0),(12, 3628548934994892816178211),(16, 806115021628575145876949014147922109544349754666049303304123951610236604),(16, 4185588494419785358294710696625443251232321596914048325445846865686210174603522032418892025743732947262601)],35942⟩,⟨#[(11, 78494883664193402210064),(13, 8765608136841848402108583727128),(10, 295148083749230906345)],#[(1, 0),(11, 78494883664193402210064),(13, 21703581705947939513673427547041503909891983551703957182248),(13, 53735465579403440550688022939496378902612885462369414031553516899527113393280439696145)],5348⟩⟩
private noncomputable def Df80c61b8d92cBand3 : Band 8 := ⟨7,192,(-61),(-61),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(15, 35386359537966192680913037036642),(15, 905273331489037762995729886461034496),(15, 790668798483343136571162873607767515),(16, 248605774654982565862324298978486428994),(12, 34478564376405610023004671881),(15, 35386359537966192716097409158243),(16, 256046327892762554501982634641463493398)],#[(1, 0),(15, 35386359537966192680913037036642),(16, 601659109195217551983669840732305260296502382357188099356289518894582882),(17, 12273347628844753945320732474181553177970912270558927154037457616916080432426110107660618387318803980710938825277),(17, 17498747334247904490576386961694445664942068907700466044545534560685962018591377205355652740318789789233524640031261915635062355393704154535878129535),(17, 11860990335151103242097063005681334629203529348242253647642594200498372484183361566492639775123824713814730176194999400188280200027278043861237221168405592539236398922303574812411627272),(18, 34669540005924302232923329485109347429951151991815007905464039751030560551492659542646711956649032899477238192472013357532117054098847800491961365253835791330065829364270817399939689378526981052649211823806732906290862427301976806251),(18, 4539407068561392865091999473583678879622505749920621618267211410495416079557666205561803648152981128824109760490832009109282560814518856430675141305116900431405313024496260347475109389722111092955898203213203441362696183123793440661152098274173709657996889798189352081025)],201799⟩,⟨#[(15, 33878500022738738306557012870928),(15, 1057842072002849643032485370897170432),(14, 3211154460918550719401674159751168),(16, 295955116105273597288571060916790624256),(12, 46472657635615228282113645938),(15, 33878500022738738306557012903696),(14, 2781380321788939887712505195695778)],#[(1, 0),(15, 33878500022738738306557012870928),(16, 703056514754839426080697036544921347304424485284752804958441840421373712),(16, 5068818133068972922990484184595951050618857917769182214408440087188692086172273578394895208723812720838416),(17, 18185730552792956853587316791243219002312510479723710923067449655759035598983021071693360492137403006510495203702674279881308668806578263638077867792),(17, 12397966476044503271275550379414251268746795702929568139475755481964994991868096070334448230799650264637578769896208352062869544879543763464678784273234112678368250922443859747921990786),(18, 36239118797767944279887598583733958556099040694669084409760622663994510023835595817784776862662360451842838032150677680837088001545160786877891039281307251846732932834559044312541159633323725978467229248531315856780300722362693458834),(18, 3365862435880301951321635344015688370539954587612114077865431905198355747911736750476682289221517267021889970824178133070726344531215036876590113326609904402699834141755348116069356895894023679097697014610396986857472900002640634204785749926313612384036775170054441675316)],162181⟩⟩
private noncomputable def Df80c61b8d92cBand4 : Band 8 := ⟨8,128,(-34),(-40),#[7,31,39,63],{15,23,47,55},(3, 2802277560440482483854930828331908574420333602201643665700),⟨#[(13, 496664429872742970176856044),(13, 54124931521996421589122700),(13, 496633510855357621146247148),(13, 160825660094132977537146861)],#[(1, 0),(13, 496664429872742970176856044),(14, 10072555983561548650354165612367335539026420313042555485816),(15, 3347054392800558508544492079427448359273906942705293018534907631592932834207823542661311979108),(15, 135772656320965945686026136607361448531696756743572949689409332747807396098190090687414081685093083227792439264249040604495441)],12655⟩,⟨#[(13, 1267650619122307747574214226551),(13, 48357035090875960328646775),(12, 9903520904867188538718817280),(13, 154780286148941622528635351)],#[(1, 0),(13, 1267650619122307747574214226551),(14, 51426136955886864809603864835574438711535680679258412692513518),(14, 32594875862748095352956897050622990051851186566185031699221790169570190711513495142997405422),(15, 2772796622031492269445142793212311350735659022688042606683188647532076411883932971588522872989607222979384764231650965527303733445)],5751⟩⟩
private noncomputable def Df80c61b8d92cBand5 : Band 8 := ⟨9,192,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(13, 1693318013340901348810550429),(11, 5108715333047786),(14, 4154350152615808319005664993342735),(16, 225032147952325968948411283920990480900),(16, 317539759581976857064980133890938826652),(14, 2918609766717698493158740986732869)],#[(1, 0),(13, 1693318013340901348810550429),(13, 4192452335915754992375329770619068953394464271697392263),(15, 874991803713399292212744172155477476508010231158028279409876105106908497494233596321651469811206038),(16, 41028553646391335302049959070804826890463175122884645356332085230517991926839911606085643245955436934388468716743392997201365660234123375002),(17, 15249850949671967113693062195535561472763970045030848185816022926030100330926690287756736972311295714600481373577971001909135901691315056754203035102651652651543193969873043701481201974),(18, 48065711915700617422283480906436900936580973443261447957811835508275668135306807276088303687813382278891208825706593893256139313262524672203681380173401846983769010241179129364062958313880425053212555855338584705449563014112560415355)],135208⟩,⟨#[(13, 1648273198356407411720767248),(11, 228001594561605131697082368),(13, 8696591741099894778152734896854),(14, 2548461401534981143406624972857643),(15, 787306889243574596371467636072300610),(14, 2514221506991773556330825371979494)],#[(1, 0),(13, 1648273198356407411720767248),(13, 9249222586622171035709529323887203844467493926362616874768),(14, 159800356300830256779175647358365506023153169327452440494916690824319734510913810387777559014),(15, 35366606923743005499591968339717064252057817657100556689432453078899228201211147067721085522806127669743034749807978837698590522129),(16, 122538969785503051213982487761741040601740251224213940259429340372421166190865861832286913712244688671327512930286677929647218712315394691724563107331687916670546470294420307),(16, 791712445114926111992948246059274603805827029636750018560139032968746914704125495097369925359286803155572487650184608493354297905391805149790508122621785935663773396707079873897496475003468782235871755209273)],48970⟩⟩
private noncomputable def Df80c61b8d92cBand6 : Band 8 := ⟨10,128,(-14),(-18),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(13, 7728476288016574506070351221994),(11, 281178513005261794706541097),(15, 1010982364080023190918264657487618955)],#[(1, 0),(13, 7728476288016574506070351221994),(13, 30537939627467335075428077522771606069283320354335545374483),(16, 4186009012564089465579693604388073657818245136061523415188132118232595761850754807436683556230770841123486)],32698⟩,⟨#[(13, 6689089620875147476904726212253),(12, 69339152261872289060577345536),(12, 30900256317691446765956025300)],#[(1, 0),(13, 6689089620875147476904726212253),(14, 631282564934533899954514424566938990497354153961667382653439645),(14, 250894946683712008597071649147213952857785050429198203061687921664221790770438045332070488689)],10825⟩⟩
private noncomputable def Df80c61b8d92cBand7 : Band 8 := ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(16, 2508085942786068274708187171851363),(12, 56359866703611047027934322494),(12, 10920991949652481294945374),(11, 13672556213520050018299),(12, 2002816490638259379148985)],#[(1, 0),(16, 2508085942786068274708187171851363),(16, 78548545725150868794040050773262369437208766824695624038538985222642593),(16, 407847367260656747456573790405391138839004566314678990429951469502876794221479815041737979730470858991615),(16, 2117664603789208137069691211743222836646374326018234399649695975470941823797011951228069006348570396969158830436491966429418752953253900282),(16, 10995543269685105842531238623560129922862707783596504105169873520112245185590690842102198932201681458501377804061513305929096822164198714443632822809151103889757791437797555)],41817⟩,⟨#[(15, 37681587869227540663769807980304),(12, 43802820328212352355186011305),(11, 97372564116401485809424),(10, 538186759126994),(11, 90690918986946260580837031)],#[(1, 0),(15, 37681587869227540663769807980304),(16, 61050772285371771594298638844189141642693736948820537189389416918487993),(16, 316993733175057166458806304734779250606144215671603376456335210851764500346745612999407718843643126684361),(16, 1645925564940076695947487707441700929921508429764180225044246641905274689066363758626551648882846439124468965153374530844236741061271821979),(16, 10810546147298613061480476300736492379905029416072295766217455796348754633097004742783642280604147955704679348746920902030976619558674213959782561399880762049337668983203138)],36885⟩⟩
private noncomputable def Df80c61b8d92cBand8 : Band 8 := ⟨12,128,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-128)⟩,⟨#[],#[(1, 0)],(-6272)⟩⟩
private noncomputable def Df80c61b8d92cBand9 : Band 8 := ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2634378419250324328177427498273949),(13, 13700733096278839032234214472030),(12, 10609296232780369663831133),(12, 23062517300760321770608674934)],#[(1, 0),(16, 2634378419250324328177427498273949),(16, 149185339563045603812352046113792977286896875230591790751755562496828923),(16, 774614569976837977361329412952437005531352300649938504201528609393189869661230249534192592697912457245272),(16, 4888433777917232846771337274884765541722417551527891319331661509386736609457029482379064280775965085153842625118596179147806200227551460046)],45457⟩,⟨#[(16, 2533281767865994219875263139809039),(13, 8560177357348248866780966187077),(12, 12011967869519742688397072),(10, 57892944583394415300)],#[(1, 0),(16, 2533281767865994219875263139809039),(16, 93215111328318772597832749396310726650926306146816196212303309274683220),(16, 484000529751151647222311597727024668320627799787081611101344851494993435088273895431698690848663954333284),(16, 2513074430156097075288245343776827514255174223068154351728350074702596137838409041422447977635876196780475640513017094097939945826685624616)],40586⟩⟩
private noncomputable def Df80c61b8d92cBand10 : Band 8 := ⟨14,192,(-26),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(15, 950795983038002361010275512064),(15, 950795983038002361010275512064)],#[(1, 0),(15, 950795983038002361010275512064),(16, 315946517001747268466960686381845547546049478333742009952929635840)],768⟩,⟨#[(15, 950795983038002358617978728192),(15, 950795983037913590839495388928)],#[(1, 0),(15, 950795983038002358617978728192),(16, 315946517001747268466960686381845547546049478333742009952929635840)],768⟩⟩
private noncomputable def Df80c61b8d92cBand11 : Band 8 := ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(14, 3557898359002232981360524018512475),(12, 38283938192860387888236580412)],#[(1, 0),(14, 3557898359002232981360524018512475),(15, 21729602234708654206927876951196630553986914348081406747063748378775)],14870⟩,⟨#[(12, 4836568846877164260435042),(12, 38574453456520037137576545324)],#[(1, 0),(12, 4836568846877164260435042),(13, 12225443020364875605043127991359380317135246439551347576974)],3116⟩⟩
private noncomputable def Df80c61b8d92cBand12 : Band 8 := ⟨16,256,(-18),(-14),#[31,63],{15,47},(2, 141784319550391026433849381059715312298),⟨#[(15, 1267805353358897022545206201344),(15, 1267805350997641723516345666560)],#[(1, 0),(15, 1267805353358897022545206201344),(16, 421274878565672281449497308214379241329197765552351769495452293120)],15360⟩,⟨#[(12, 59430794473423322101378449408),(12, 59430794473423322101378449408)],#[(1, 0),(12, 59430794473423322101378449408),(13, 37666442025373763945617106496514532638313579331762392137728)],3072⟩⟩
private noncomputable def Df80c61b8d92cBand13 : Band 8 := ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2634378419248332049699180502191261),(14, 166668118387292448034628373602),(12, 11417008857960028161301661)],#[(1, 0),(16, 2634378419248332049699180502191261),(16, 13678519434027863367708783226607649212236762552543823886621461715199),(16, 71022933487164536093364341012850908731415137380902959921228554119552447020170049613931207129716565404)],46314⟩,⟨#[(16, 2533281767864020387860078733035279),(13, 2286661602475635150590756658),(12, 11549052622559770167437072)],#[(1, 0),(16, 2533281767864020387860078733035279),(16, 13153588873205881615943087978489553306418946475588012860110110068289),(16, 68297338185262620542721858977829993067593386548050800279499705458575685631200851831279802268428408145)],43528⟩⟩
private noncomputable def Df80c61b8d92cBand14 : Band 8 := ⟨18,192,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(14, 2920756116422057817850553051387568),(14, 2920756116422057817850553071048368)],#[(1, 0),(14, 2920756116422057817850553051387568),(15, 30330634214257412735714314706387868483912099901796250166625987210592)],5616⟩,⟨#[(14, 1885369006045936041368602867147776),(14, 1885402488685651454178120733565952)],#[(1, 0),(14, 1885369006045936041368602867147776),(15, 19578743373382880662086309919308972911490871602982419601854660888576)],5757⟩⟩
private noncomputable def Df80c61b8d92cBand15 : Band 8 := ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 35386357989078417904495076379746),(13, 1211500812231598261740612701),(12, 10470338043735767519001693)],#[(1, 0),(15, 35386357989078417904495076379746),(16, 11758980153062880541314626168049199993743293613890470313240915024063),(16, 61056115709299535487131421689261268344312175979766417215740442411159998121832081054537115464792548636)],35433⟩,⟨#[(15, 34137239502655718632091481081692),(12, 13178740566607436379387664),(12, 7976917571294898242738993323)],#[(1, 0),(15, 34137239502655718632091481081692),(15, 1384775178478466258068143385449115178246270962407061907288690284),(16, 57733207983370386941895598471346421537995578738777104432782767827335260005445836880106493659759743145751)],32143⟩⟩
private noncomputable def Df80c61b8d92cBand16 : Band 8 := ⟨20,256,(-7),(-11),#[39],{19,59},(1, 18446743523953737727),⟨#[(14, 3894341488562743757134070768742400)],#[(1, 0),(14, 3894341488562743757134070768742400)],(-256)⟩,⟨#[(15, 83076749736559603455915353014564864)],#[(1, 0),(15, 83076749736559603455915353014564864)],(-256)⟩⟩
private noncomputable def Df80c61b8d92cBand17 : Band 8 := ⟨21,384,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(14, 1339988469481861226660313381217280),(14, 1339988467219847681365753328575488)],#[(1, 0),(14, 1339988469481861226660313381217280),(15, 13914811183045437437021755466224899722290150978693305783795033589760)],3844⟩,⟨#[(15, 241810732337781718868776808846739456),(15, 241814224663762176746195162031473705)],#[(1, 0),(15, 241810732337781718868776808846739456),(16, 321421374662015917191207482331230558091219298243435513687017179316259881)],5577⟩⟩
private noncomputable def Df80c61b8d92cBand18 : Band 8 := ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 3062958208305994005189417310),(12, 31185739982873965605238656780)],#[(1, 0),(12, 3062958208305994005189417310),(13, 10852351093079090522446018087574734582438707436818646644842)],4010⟩,⟨#[(12, 5706245087983686612743055),(12, 35283861562739547932997941935)],#[(1, 0),(12, 5706245087983686612743055),(13, 11183356573371648840449062581303638678172929258936550805054)],2735⟩⟩
private noncomputable def Df80c61b8d92cBand19 : Band 8 := ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2936164681283013926433615738543367),(14, 1807200699439553659029873766858752)],#[(1, 0),(16, 2936164681283013926433615738543367),(16, 153743207037282952126203823414161632204371581732077105637534467802373383)],45901⟩,⟨#[(16, 2836811049473997633557598795335440),(14, 208428208148109021580301960976)],#[(1, 0),(16, 2836811049473997633557598795335440),(16, 14729615060851550076701741600341894069935305155916881440772600499744)],46621⟩⟩
private noncomputable def Df80c61b8d92cBand20 : Band 8 := ⟨24,256,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-1024)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def Df80c61b8d92cBand21 : Band 8 := ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773907419100100322739241106),(13, 13018951165650621286070789035292)],#[(1, 0),(13, 773907419100100322739241106),(14, 528127942938884232509661016274141843630828535205709422422365614)],5404⟩,⟨#[(13, 773901442949545060016947340),(13, 12702041538276038901194042823830)],#[(1, 0),(13, 773901442949545060016947340),(14, 515271653838593596705648530852454365894070291052760870687380770)],5270⟩⟩
private noncomputable def Df80c61b8d92cBand22 : Band 8 := ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(13, 464328917333340634546776284),(13, 6133219182135618542132781986441)],#[(1, 0),(13, 464328917333340634546776284),(14, 248798697550325905042861800324627966192154705571452040113331045)],4745⟩,⟨#[(12, 7255811015297215072986269),(12, 44705162371980620968526237092)],#[(1, 0),(12, 7255811015297215072986269),(13, 14169267836754199676539704161717483688610866822583783871041)],3492⟩⟩
private noncomputable def Df80c61b8d92cBand23 : Band 8 := ⟨27,576,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(14, 44571282399168382710945695841),(14, 3651011994743040875337342646777185)],#[(1, 0),(14, 44571282399168382710945695841),(15, 18956906722292571708262404976891273556198634622845284737730415246786)],13665⟩,⟨#[(14, 32597350176785503683524461042),(14, 2920800685890415571081206569592306)],#[(1, 0),(14, 32597350176785503683524461042),(15, 15165517433997863446252184486330167338214239610322009295075148965860)],9714⟩⟩
private noncomputable def Df80c61b8d92cBand24 : Band 8 := ⟨28,384,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(17, 7788682976369964217899833943467520)],#[(1, 0),(17, 7788682976369964217899833943467520)],0⟩,⟨#[(16, 7975367976566518637037717279196895232)],#[(1, 0),(16, 7975367976566518637037717279196895232)],0⟩⟩
private noncomputable def Df80c61b8d92cBand25 : Band 8 := ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(16, 2142921142747085830080820688477460),(14, 3061810661419738742222819074677367)],#[(1, 0),(16, 2142921142747085830080820688477460),(16, 260475145799585979875502710510254699816614660762018339169421540635408267)],33489⟩,⟨#[(15, 31977102481356869031962033030928),(13, 12042053665350459760099855964687)],#[(1, 0),(15, 31977102481356869031962033030928),(16, 131118847225361791477894247841065210495134605251344394920274108789825823)],32294⟩⟩
private noncomputable def Df80c61b8d92cBand26 : Band 8 := ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(15, 29680663299353605741790137831444),(14, 3548613251917090359617955161615223)],#[(1, 0),(15, 29680663299353605741790137831444),(16, 301884991998544636515393279979185958026903162273179985890567389704846219)],31697⟩,⟨#[(15, 28174044293133956350430538663696),(14, 2920493153263750909640331915963151)],#[(1, 0),(15, 28174044293133956350430538663696),(16, 248449061691901592117119773175514519875216292015327210522816167453667871)],30502⟩⟩
private noncomputable def Df80c61b8d92cBand27 : Band 8 := ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(15, 861169221769873344978517140883636224),(15, 861169221769871847287778157246021632)],#[(1, 0),(15, 861169221769873344978517140883636224),(16, 1144680354522099883372593684774116119004437588005527583699534072084692992)],21229⟩,⟨#[(12, 75255023527987764458610044928),(12, 75253364528929248592174723072)],#[(1, 0),(12, 75255023527987764458610044928),(13, 47695991815292752557041670358475842294781015078135310475264)],3890⟩⟩
private noncomputable def data : Array (Band 8) := #[Df80c61b8d92cBand0,Df80c61b8d92cBand1,Df80c61b8d92cBand2,Df80c61b8d92cBand3,Df80c61b8d92cBand4,Df80c61b8d92cBand5,Df80c61b8d92cBand6,Df80c61b8d92cBand7,Df80c61b8d92cBand8,Df80c61b8d92cBand9,Df80c61b8d92cBand10,Df80c61b8d92cBand11,Df80c61b8d92cBand12,Df80c61b8d92cBand13,Df80c61b8d92cBand14,Df80c61b8d92cBand15,Df80c61b8d92cBand16,Df80c61b8d92cBand17,Df80c61b8d92cBand18,Df80c61b8d92cBand19,Df80c61b8d92cBand20,Df80c61b8d92cBand21,Df80c61b8d92cBand22,Df80c61b8d92cBand23,Df80c61b8d92cBand24,Df80c61b8d92cBand25,Df80c61b8d92cBand26,Df80c61b8d92cBand27]
private noncomputable def bank (j : J) := data[j.val]?.getD Df80c61b8d92cBand0

private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h15 : q 15 = (5,0)) (h19 : q 19 = (7,5)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0)) (m31 : ([5] : List ℕ).contains (ix (q 31)) = false) :
    siteScore q ≤ 137617 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,15,19,23,29,35,41,47,55,59} : Finset I) := by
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137617:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h15]; exact Option.some.inj ((show seat pins 15 = some (5,0) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e31 : i = 31
    · subst i; unfold more; rw [m31]; simp
    simp [more,e31]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Df80c61b8d92c

namespace TileEight.Pack.D79b2033ecb64
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[364462,374702,377902,349373,379183,416956,326695,397601,398653,427212,316475,389760,310949,387920,438346,356352,311057,454223,326652,415744,441521,419198,298474,610944,405670,420034,428188,344583,325201,871808,335897,415744,414117,388146,426271,846720,364462,403994,411599,443036,364462,644096,364462,444141,453063,385915,364462,909440,326695,448291,410371,446899,364462,453024,423573,620416,420831,405456,364462,1110144,364462,408011,435766,275503]
private noncomputable def cols : Array ℤ := #[0,0,(-119727),(-169071),(-168962),0,(-5592),0,0,(-169147),(-248817),(-285458),(-285394),(-248978),(-167809),(-807),(-120020),(-249362),(-315886),(-343982),(-343982),(-315559),(-248873),(-117348),(-168904),(-285458),(-343982),(-360366),(-360366),(-343982),(-285112),(-166908),(-168730),(-285417),(-343982),(-360366),(-360366),(-343941),(-285071),(-166652),0,(-248840),(-315488),(-343982),(-343941),(-315094),(-248351),0,0,(-166159),(-248328),(-285134),(-285030),(-248166),(-164821),1816,0,(-4367),(-117007),(-165612),(-165566),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,some (5,0),none,none,none,some (7,5),none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,some (0,5),none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (0,1),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[],#[13],#[2,5,14],#[15],#[],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[0,1,4,6,16],#[],#[],#[],#[0,7,18],#[1,5,11],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[2,5,14,23],#[1,7],#[],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def D79b2033ecb64Band0 : Band 8 := ⟨4,64,(-52),(-62),#[3,7,27,39,43,51,63],{11,15,19,23,31,35,47,55,59},(3, 5492464018440509703230661571686240210603473397311397163519),⟨#[(15, 26246317579306277644232089570674),(13, 16154381479786529471460507181056),(16, 175668406953817649939618017403862188032),(17, 46577832260182497399369429779941007622533),(15, 754081750493189927781495003314863134),(15, 685321611427003003471317009935121576),(18, 15799705366801254155692729707253294686535680)],#[(1, 0),(15, 26246317579306277644232089570674),(15, 10736664034441287082858275679291653849139219271512826873558149533042),(16, 5649327662893238090763306031756550943231698029107303018843902050798809232405218656890844479442608438185330),(18, 5784133691784353783255280944207247574378042892790949952306862050440962794895671863937862072077103959497350475699466078836623067577083615165330043127338700535),(18, 574883437692915502774978629481036415018438963130329820842212954317485436771702186925051257914778248260650171523498361354314843682908991163830234833240439347523382629215634193877982571703553837845),(18, 55309077712759245591512045261200444593225450475374815877828299203050415356329037292147443961828414916191817556111583541776943247469338696970170689085964646984565326474408321146634697015023935621853988706521975880319360967208645789629),(19, 6020052775596928388415346507611942131574009550536482424356720794498826141836986166365369845244892079085966388991432810662036001201875614732758940952076174162288511932737108632812539958069360061318646402116361567847567587494170436907586553158392714336660577685896804827970937852645705661)],347327⟩,⟨#[(15, 24635748935320605445956169336780),(14, 5020831697766462937872015522086912),(16, 276057973964857630583730396607980175360),(16, 316438955569186980013853536997462608622),(15, 693760392421223256870281332451198240),(15, 687432087506237698802763704627217540),(16, 1855532274729905939922930432261580)],#[(1, 0),(15, 24635748935320605445956169336780),(16, 427114178729725139591643035604248886312436050227232513961728974037387212),(17, 20258727451774936956748776157559274166187024964708301457178601097693775405656853396631765301678491881565852665804),(18, 6806116065319710232058579145029456703727195095953594616589305764327648082228922500421905005761743446695061645353257157209937398045272196970047278189800362682),(18, 655198716659604673516897804337250065463558162324773911381716377923856488815958994282958806799758149949949098088964709678712950393174680739390512591607217429208362367283914120602513480285869627354),(18, 62161255796964855339787991714357534823763549450819159610127451085133363895877132845381896528033359163359667823270887589856228601036469695429921914934674835915585620019384372078250929356328860115503834767204879655243329912495283706974),(18, 5288095246323741336684016919126884834174325293917132680683485377807232396933771249427362054544670352605845225989371931008430444458974419860402424331212672590208365357476330065519020533436441153078410655370558943779186622427064562214593876186310424134156077652106318043690)],238403⟩⟩
private noncomputable def D79b2033ecb64Band1 : Band 8 := ⟨5,128,(-56),(-60),#[4,9,14,24,34,39,44,49,54],{19,29,59},(4, 69475253542284404761606490942861754042477961245525003913642039860212473567641),⟨#[(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786),(10, 154793665372254671786)],#[(1, 0),(10, 154793665372254671786),(11, 1495610128486410036649102840141726006575003476),(12, 236873153280938800425795719771306321685284240077770407570479080435949734654),(12, 4581793135597770033675929279884782360136318428599004273964003638819902549430526883366541676047904424),(13, 1522190184774605353703685514299527550789634907357573195103859673796667244592645808907523785920117280591743869610051086771403685468148306),(13, 3768760354279390422306549625526801068683593945018988173968493162690716697155288877896324784693878549897094744894903761395924964679797146067405319157089907510269436),(13, 9330998682067624524439139507268648694576509144901325074479724196457527652669542452406780609554808891208333511328196824224512748411379392876650919730438994230295131003383495616901865130957222),(13, 23102433750101253346786738674454457386819210240183311249256540645456554013964230260799829175688493574375866142867039713404771321707323316439559008622133070138813803382163934298419775680029409391502042670817181968194896),(14, 263750961050092694902969214212355470378784251631846668887682921125929192693748053953259433585429031144640912778248861891880057032414305886449491655853097296300648521654217410909061434062760612286955318877972564746383132514848646963459986738190923593353411484786938)],4690⟩,⟨#[(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690),(10, 127069426798119506690)],#[(1, 0),(10, 127069426798119506690),(11, 1227739657712724656950756062802909408382465540),(12, 194448110902263194379384546080923099890904973198169737557855961551899035910),(12, 3761173469520557490330986722293478056828321098103660224895823882613352839084760874405370032576637960),(12, 72751675509647015149330521066249041283678228946844512013966883314350916373162737495924106421561266344516281228217953733431050),(13, 3093758499781589152639704916477224757874592044418572381615927223104319676769266989317878554599452540960301656257010550399639896378937955726974515725969327060668940),(13, 7659775037518199236479890640295159376144895566710042971587833295599462998460072162423476619783798343529229001836579482572361211382475621018146277390658875860690032913225257595964217644815630),(13, 18964684421724909463780158613358136660821739749404210727001637843285230906985562154387919472580106665532427430711749018466603323789593767226503663794288341158727749045059946065866980035845037560188243983506641914189840),(13, 46954284356129947445020944041467660645600381195305205336475177706637753351062087829603160289164282377592051574513841114448929898467729512596932476898150535799330720440606650561176119552989666090704775113406403576316582493003070406618134550453010)],3630⟩⟩
private noncomputable def D79b2033ecb64Band2 : Band 8 := ⟨6,64,(-18),(-28),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(12, 6046991006864754810240103),(15, 1015611159298258813286935433812540819),(12, 1148017166323086361575347)],#[(1, 0),(12, 6046991006864754810240103),(16, 674980050703277702355621088419378152832384631946118562301148979188369914),(16, 3504696796840307484066094782034004766342812042983810889545229640873041159648588504806880112898766326569389)],35142⟩,⟨#[(11, 92447435871486127534029),(15, 1085263409950235417936320832262138513),(10, 295148187047489342441)],#[(1, 0),(11, 92447435871486127534029),(15, 44023589787699331305072667038067446396256658185347404626253866562142),(15, 1785808960594509912610372998183393482586804210247502968023320307888675458855198015153280572939564615)],28750⟩⟩
private noncomputable def D79b2033ecb64Band3 : Band 8 := ⟨7,192,(-61),(-61),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(15, 35703281859724963860973030608201),(15, 1015003644654088115329501090267561984),(15, 841578563902078527809966101450802342),(16, 333641267930808116663781612042986258432),(13, 4254161299976499630656285421654),(15, 35703281859724963896158476471625),(16, 265750896228995527426728241548883773267)],#[(1, 0),(15, 35703281859724963860973030608201),(16, 674586983028776224448733991642122581857429021389732734044230737198320969),(17, 13435885650141647564373805528603342162519002231133362377801536349369310400132342417375779894519318287272870433263),(18, 5762399821450563996846276411148720974702097979752104452448036274283813371210048070413499918259619472429320357921299399259828166028073949856083077582813680111),(18, 497865355255032446392127414785867078449604005464121718896594127467983368185232071269537822321152264802086765163012813339585068947196482599435173924227029358768704455702395386672187347017528271429),(18, 42353700373686692750978367197209810050638693670380051097302856340688281927956190775462358190457392879765495912972714644808433952549447592960821937948690626859209015831625918594479622737814664582681192361144275863183674472260207931278),(18, 5253368411756244284462495634671146581020586058270175740590311554633378100086071307945077465617578303735929368726118446630794058634872723434730094932177084772063218423295450958557184367987631625932578119276180014353955730588046346438952360383570969952476199988583334229729)],224017⟩,⟨#[(15, 34144665253902178368305744283597),(15, 1130779592707865961728940008485158912),(14, 4456061401903999191604155369819469),(16, 231299633091058730085268561529788121375),(12, 37129776670095414972314152012),(15, 34143427276082808168383630739404),(16, 259878423139202689880792740493734818433)],#[(1, 0),(15, 34144665253902178368305744283597),(16, 751531326973912753033218713131559944631361140108875890411880193281427405),(17, 12310922350371313797623342668370499669210534832780260548641292922239420615783613234144973555398667563095248344346),(17, 16873415813826311848129833579548648056223801269886950754719941085833745227976821935079370221744889834479631304866584853854729886175139172715317319225),(17, 11463151502422905171582778378601566304496466519785193063605798421341058297776391525340473841217067845829568196173326848354616901733173537909045810655693474229270210026211134365008552581),(18, 33506661681381148031565351489095547588062637568583091396917135566755917233168643325397495816178445571804416735191787299331347237316663311664168534757678309089771344170391973944408322964898204509328974379556710873930866603985816283729),(18, 4464276882128285868641083864199748779663894381951999603148399075807635392606573149855592673903162065446860020755282362151028557530049379809665888569016503361842888675347194974307751112948378282807938245408890695626185148816735565779353226233042474466492424322834475588818)],196459⟩⟩
private noncomputable def D79b2033ecb64Band4 : Band 8 := ⟨8,128,(-34),(-30),#[7,39,63],{15,23,31,47,55},(2, 255211775190703243134621148259238756351),⟨#[(14, 52771615760537768535482820351),(14, 31395310202455720862690961151),(14, 162259277433823862915478840535295)],#[(1, 0),(14, 52771615760537768535482820351),(15, 136998136412235805439301117345936128662022739326641729845284350),(15, 34182392873619402895713810743875046611457505105745096025722796063431718415406468518087268516951805)],5887⟩,⟨#[(15, 20769187453484484973335870027057152),(15, 172973033850975531283124446254089728),(15, 58088821313710825336112459922819992)],#[(1, 0),(15, 20769187453484484973335870027057152),(16, 128762459420149602535634980484220207191439579189239183936987203557690880),(16, 869033126882985445367993521484206559723680760557960505432142826949543961669044309728995516291308586588568)],23616⟩⟩
private noncomputable def D79b2033ecb64Band5 : Band 8 := ⟨9,192,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(13, 1753137995544270899138178377),(12, 19364521832984575275215874388),(14, 3847253767443206640801566581844872),(16, 234684750378309623611766557056857649252),(16, 282356246393775236909940727108460008513),(14, 3389894934557341525926888279762515)],#[(1, 0),(13, 1753137995544270899138178377),(14, 100575753760263261489732712379398272167912234847086474488862365),(15, 877128259316270259617738760190822418190717008940243326455425950842561643185007789703866008664064549),(17, 11382380907386221049929460395669619584398412701195579713460585604491778982827337878680991623218184937673885656939216548256977328120885629789099717257),(17, 14616396826628407858324637132817898673829993516061524071965560359330048898163833785424338340979641691709298299071835720118588854229082392953319857294142642880888081413811724091445331658),(18, 46777754047210754285116654341761405308393730768207129994220011623701784496765670443692849599443855339518926791511480905723120910716158421934648011125259323197676239837817765080405990136159931328824460222567267334997388854228236496157)],130668⟩,⟨#[(13, 1639192489402542592985597982),(12, 55560792083214723003370242048),(14, 3138323747685865562312448211399470),(16, 207845692808244927184485464527775571939),(16, 328848825053411921658329460825473281643),(14, 2445130332288691556250607969420676)],#[(1, 0),(13, 1639192489402542592985597982),(14, 288496230161174486675136156773832607709466413013591111502268446),(15, 852696394179573830649397292891218015043995199251015854491552341963671350671494456998737358197308236),(17, 10302442217821184984190870296813756055596231524323234087294960335215998668918865044796599160505672943818410428392733117576580106289353176928836836143),(17, 15059749640248603781945808160417000242161416115250283460916277058845033659527292142521247709150500343713538642820993545997557195117055332475010421048283966843549983619444611056082209178),(18, 46943770474395662683901362616604129589468080213625006603539473516401905846710979710862882291053076747885889182077313500893890424665620353249892885724101643512916075653937520051147777106863255676228405643360083633187661104278849048350)],135988⟩⟩
private noncomputable def D79b2033ecb64Band6 : Band 8 := ⟨10,128,(-14),(-18),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(13, 9347470047875445344062004614339),(11, 259714838273740604996405801),(15, 987819521782660888023181036381365516)],#[(1, 0),(13, 9347470047875445344062004614339),(13, 33675810972346528377767151063351629637538989288982896867052),(16, 4177746794656559337173497542704318644976259096226629488661493400621435385048578017418837506163571697875960)],32902⟩,⟨#[(12, 68606360814322148237377485811),(14, 4768865810358061259435355999485952),(15, 988959273369787143175483785773700522)],#[(1, 0),(12, 68606360814322148237377485811),(15, 30595799943203653681361137121952120082245638415819377384209379167219),(16, 6015486230322847595898454337867416178358671651865964612274419013760934319685872823125053278280392974557597)],40437⟩⟩
private noncomputable def D79b2033ecb64Band7 : Band 8 := ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(16, 2528368640127309977759024462237001),(13, 12806846735306143770079963723016),(12, 10722604115523859382320452),(12, 861209822728539472099952),(12, 1549501655121428001028511)],#[(1, 0),(16, 2528368640127309977759024462237001),(16, 139452099872908742001188677124236475920112162911514043774025179395334737),(16, 724076700134883480982288402768764583979218836051627463610016461736253296761540735830331763689481513807765),(16, 3759621175448619898929280098120016107747536701670992744231140819090647871636339722434766550271709099795963187479796888933438651671105321477),(16, 19521069218562885119085001066922073629078549498903699945425707242142677069811357972444527331275179712926036390815470353416600040546774945907641494886603555221624514122105764)],45133⟩,⟨#[(15, 37946531783615533923539765397453),(13, 8716161787091349222738479870354),(11, 111251287155195435182028),(10, 107498677908675538),(11, 9079272104149528629605704)],#[(1, 0),(15, 37946531783615533923539765397453),(16, 94913070034233515176195905647125869891344538463985200513544151924021599),(16, 492816835390997135002989725737486078659947923153445289285775548544188868681007489669328314632610392645931),(16, 2558851306233749684935096403090819353999986065024334711659947612416539880216056253657154300190122839097312106972574833901816028065295705341),(16, 13512756799523047819363910561985583763110626243011060781259955282634607264953335209611189338932265607950741858480039075254856093186080914660919063316978476394071926489688645)],38634⟩⟩
private noncomputable def D79b2033ecb64Band8 : Band 8 := ⟨12,128,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-128)⟩,⟨#[],#[(1, 0)],(-6272)⟩⟩
private noncomputable def D79b2033ecb64Band9 : Band 8 := ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2654740367715148342440229404544387),(13, 13950827521545376196001991948673),(12, 12007458965261355895074116),(12, 18073441003615171078964562327)],#[(1, 0),(16, 2654740367715148342440229404544387),(16, 151908441451332935295151138859237559676361649209432886399995251047999236),(16, 788753723366510095837014015388623174847436702107167821632559339804909252946588379816472583343869870683208),(16, 4774321207337716445774133499223704913228460278628858368178171174787408651834264979352731289421276271496986089536206301872080962410797743583)],46400⟩,⟨#[(16, 2550316082729596826841112338958285),(13, 11853497168118350849759835649399),(11, 112729536693146012812842),(11, 191373606597422421697509302)],#[(1, 0),(16, 2550316082729596826841112338958285),(16, 129072475981462659101374082237285505557031620682393799450301924136328516),(16, 670182611561893855622685431680800507255431585855813891352454637507031087501937042348901153457901657400174),(16, 4399978934629306331584364296607115064771308104295908091187920268779347625828677942555738058928316314001230041982447619567286832734873201444)],42381⟩⟩
private noncomputable def D79b2033ecb64Band10 : Band 8 := ⟨14,192,(-26),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(15, 950795983038002361010213383936),(15, 950795983038002361010187038464)],#[(1, 0),(15, 950795983038002361010213383936),(16, 315946517001747268466960041206477865446722751775486319320276459008)],768⟩,⟨#[(15, 950854013248285339131624584448),(15, 2852329913590629436098164585728)],#[(1, 0),(15, 950854013248285339131624584448),(16, 947829908788477759420016842232340102975585276647887989258911279616)],2304⟩⟩
private noncomputable def D79b2033ecb64Band11 : Band 8 := ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(14, 3426371581961133990431079351415629),(13, 4857960245039463715364102705340)],#[(1, 0),(14, 3426371581961133990431079351415629),(15, 21018722571620271142958166993752942645553338716960681426727406453769)],15095⟩,⟨#[(14, 3477397632813142770567039900511731),(12, 39812392326743011741131741985)],#[(1, 0),(14, 3477397632813142770567039900511731),(15, 21441630148966787274621350860289602695183442481772456799112870377748)],13821⟩⟩
private noncomputable def D79b2033ecb64Band12 : Band 8 := ⟨16,256,(-18),(-4),#[63],{15,31,47},(1, 9223372036854775807),⟨#[(17, 25961959667996158069422797340357632)],#[(1, 0),(17, 25961959667996158069422797340357632)],(-4096)⟩,⟨#[(15, 1038479654464744535828048082108420096)],#[(1, 0),(15, 1038479654464744535828048082108420096)],0⟩⟩
private noncomputable def D79b2033ecb64Band13 : Band 8 := ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2654740367713174510706056118013315),(14, 171620180794336742833858612553),(12, 12503418385721160118062468)],#[(1, 0),(16, 2654740367713174510706056118013315),(16, 13784246322038077497325264813475608756809236269038512249437363837644),(16, 71571898875757020541033081663719227885394183398002765931452953725968462598468941693343026494062143568)],47058⟩,⟨#[(16, 2550236854565090283744256383649740),(14, 150476976002514457795006498798),(12, 12559885828026078582847436)],#[(1, 0),(16, 2550236854565090283744256383649740),(16, 13241626053663199548380981976779574796897244283876830853122413039546),(16, 68754453360891347636202532508102612215368790919247138674798350970107989919087248904416311291598083974)],44171⟩⟩
private noncomputable def D79b2033ecb64Band14 : Band 8 := ⟨18,192,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(14, 2920756116422057817850553051385043),(14, 2920756116422057817850197352697043)],#[(1, 0),(14, 2920756116422057817850553051385043),(15, 30330634214257412735714314704792692459675808419466285957333840927142)],3091⟩,⟨#[(14, 1460363202023863121775598191044067),(14, 1307353814981578847095624071914496)],#[(1, 0),(14, 1460363202023863121775598191044067),(15, 14370654106658707072181182356912498486526370566868597327946291726819)],4416⟩⟩
private noncomputable def D79b2033ecb64Band15 : Band 8 := ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 35703280310838334617342609886537),(13, 1288882949594662655152000329),(12, 28131316588860869621179955554)],#[(1, 0),(15, 35703280310838334617342609886537),(16, 11864295658660302366481354394647114160456715553733493414206933703314),(16, 203601512163025704991710631390432105120640108259516537375382033654142096111578226399938132909122448794612)],35220⟩,⟨#[(15, 34143429353973637733559441229772),(12, 14189573790373672730122188),(12, 3837432783398533269750454418)],#[(1, 0),(15, 34143429353973637733559441229772),(15, 1385026598174647689552307860144142153420503460486150180670869400),(16, 27776175635614807018438585836881995307546631439928093045256260955329171855727640926105153525630916368426)],32336⟩⟩
private noncomputable def D79b2033ecb64Band16 : Band 8 := ⟨20,256,(-7),(-11),#[39],{19,59},(1, 18446743523953737727),⟨#[(14, 3894341488562743757134070768742400)],#[(1, 0),(14, 3894341488562743757134070768742400)],(-256)⟩,⟨#[(15, 83076749736559603455915353014564864)],#[(1, 0),(15, 83076749736559603455915353014564864)],(-256)⟩⟩
private noncomputable def D79b2033ecb64Band17 : Band 8 := ⟨21,384,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(14, 818961712496099350463953003095040),(14, 973615082097165878602794274530792)],#[(1, 0),(14, 818961712496099350463953003095040),(15, 9307282317729179050939981977811905505048379421887401391833262344680)],2688⟩,⟨#[(15, 207046640185876936375861330074159104),(15, 207049155756803553814108877688424448)],#[(1, 0),(15, 207046640185876936375861330074159104),(16, 275211334957226087403839194326020144294782080401354502070525747305418752)],4720⟩⟩
private noncomputable def D79b2033ecb64Band18 : Band 8 := ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(13, 386950726902546515687902384),(13, 5868179725614148450216178505202)],#[(1, 0),(13, 386950726902546515687902384),(14, 238050074085433383665585389914638505849529594922673301878514338)],5618⟩,⟨#[(12, 5413570226741551696372812),(12, 40277781532198862152861174894)],#[(1, 0),(12, 5413570226741551696372812),(13, 12765038668588582018373774163833498777512668383081670611130)],3182⟩⟩
private noncomputable def D79b2033ecb64Band19 : Band 8 := ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2956764317867489382936673260969483),(14, 1815123999290803993040545359904768)],#[(1, 0),(16, 2956764317867489382936673260969483),(16, 154417322947950428549996096669030229456337540295977980718562769724415499)],46186⟩,⟨#[(16, 2853766134971399118302200724260813),(14, 206687271139157216183410083789)],#[(1, 0),(16, 2853766134971399118302200724260813),(16, 14817650333040727227572463173012837648797684436775326013827191541658)],47050⟩⟩
private noncomputable def D79b2033ecb64Band20 : Band 8 := ⟨24,256,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-1024)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def D79b2033ecb64Band21 : Band 8 := ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773901436242934247280730383),(13, 12310804732929080198641564480635)],#[(1, 0),(13, 773901436242934247280730383),(14, 499402172055201809310793756371180716499850826850820151148975498)],5243⟩,⟨#[(13, 773895476328385585185213206),(13, 11587759599015626519748199308638)],#[(1, 0),(13, 773895476328385585185213206),(14, 470073762622900610081717031390934861774835009737804930168465524)],7518⟩⟩
private noncomputable def D79b2033ecb64Band22 : Band 8 := ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(13, 464336001747862204907096581),(13, 6672961039265494678661621716108)],#[(1, 0),(13, 464336001747862204907096581),(14, 270694564892874857774233995408052230163216013935778142540406417)],5260⟩,⟨#[(12, 7255985148957539699852634),(12, 48093486955986316638381215504)],#[(1, 0),(12, 7255985148957539699852634),(13, 15242145695688758052333035453266630252088685979992989111402)],3856⟩⟩
private noncomputable def D79b2033ecb64Band23 : Band 8 := ⟨27,576,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(14, 44571282410626239873840893571),(14, 3203820952803229334091132427056640)],#[(1, 0),(14, 44571282410626239873840893571),(15, 16635028933825551174378945434126198906124790394823497798492514010243)],13824⟩,⟨#[(14, 355625922932705334154376364687360),(14, 3738802157095122122186045406587315)],#[(1, 0),(14, 355625922932705334154376364687360),(15, 21258995418948866067601231897586369561953168015540956691467484113331)],11797⟩⟩
private noncomputable def D79b2033ecb64Band24 : Band 8 := ⟨28,384,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(17, 7788682976369964217899833943467520)],#[(1, 0),(17, 7788682976369964217899833943467520)],0⟩,⟨#[(16, 7975367976566518637037717279196895232)],#[(1, 0),(16, 7975367976566518637037717279196895232)],0⟩⟩
private noncomputable def D79b2033ecb64Band25 : Band 8 := ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(16, 2163283046480990425401119743499797),(14, 3049767245645809755622402227771960)],#[(1, 0),(16, 2163283046480990425401119743499797),(16, 259450757918751218847577861850309191249062278440522703293477274637924429)],33708⟩,⟨#[(15, 32242029734657126539607451305932),(13, 11418120701621737605304403843536)],#[(1, 0),(15, 32242029734657126539607451305932),(16, 124324925032707998457302965606628276231826289810504928848829984308339100)],32470⟩⟩
private noncomputable def D79b2033ecb64Band26 : Band 8 := ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(15, 29998803008785520379025683042581),(14, 3375568383623443416835435631094536)],#[(1, 0),(15, 29998803008785520379025683042581),(16, 287164742225340938000505615688779863156160527480187397595423573513436189)],31408⟩,⟨#[(15, 695144709904168434362335186636832768),(14, 2679945909993615451177696159574814)],#[(1, 0),(15, 695144709904168434362335186636832768),(16, 689971062937107170452474537748622855292683357207885331460275577538751262)],28174⟩⟩
private noncomputable def D79b2033ecb64Band27 : Band 8 := ⟨32,512,(-14),(-4),#[63],{31},(1, 9223372036854775807),⟨#[(17, 10384910635159952290533111924623360)],#[(1, 0),(17, 10384910635159952290533111924623360)],0⟩,⟨#[(16, 265848195327695513818016434833502248960)],#[(1, 0),(16, 265848195327695513818016434833502248960)],0⟩⟩
private noncomputable def data : Array (Band 8) := #[D79b2033ecb64Band0,D79b2033ecb64Band1,D79b2033ecb64Band2,D79b2033ecb64Band3,D79b2033ecb64Band4,D79b2033ecb64Band5,D79b2033ecb64Band6,D79b2033ecb64Band7,D79b2033ecb64Band8,D79b2033ecb64Band9,D79b2033ecb64Band10,D79b2033ecb64Band11,D79b2033ecb64Band12,D79b2033ecb64Band13,D79b2033ecb64Band14,D79b2033ecb64Band15,D79b2033ecb64Band16,D79b2033ecb64Band17,D79b2033ecb64Band18,D79b2033ecb64Band19,D79b2033ecb64Band20,D79b2033ecb64Band21,D79b2033ecb64Band22,D79b2033ecb64Band23,D79b2033ecb64Band24,D79b2033ecb64Band25,D79b2033ecb64Band26,D79b2033ecb64Band27]
private noncomputable def bank (j : J) := data[j.val]?.getD D79b2033ecb64Band0

private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h15 : q 15 = (5,0)) (h19 : q 19 = (7,5)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h31 : q 31 = (0,5)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137617 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,15,19,23,29,31,35,41,47,55,59} : Finset I) := by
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137617:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h15]; exact Option.some.inj ((show seat pins 15 = some (5,0) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h31]; exact Option.some.inj ((show seat pins 31 = some (0,5) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D79b2033ecb64

namespace TileEight.Pack.D71228ba37ca5
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[1457849,1498809,1511609,1563655,1517535,1675000,1312938,1677347,1597096,1722389,1273817,1559040,1249531,1574387,1844911,1795951,1249908,1989814,1312645,1662976,1833818,1698346,1200518,2443776,1621902,1695330,1797240,1573808,1306214,3487232,1418752,1950699,1661035,1560267,1700850,3386880,1457849,1615455,1648613,1878599,1457849,2576384,1457849,1914941,2087865,1544259,1457849,3637760,1312938,1955015,1651033,1923429,1457849,2147518,1694378,2481664,1684468,1620543,1457849,4440576,1457849,1629869,2118255,1962912]
private noncomputable def cols : Array ℤ := #[0,0,(-474796),(-673961),(-673651),(-475331),(-16710),0,0,(-673442),(-996070),(-1140454),(-1140127),(-995844),(-670605),536,(-476363),(-996002),(-1262126),(-1375929),(-1375929),(-1261997),(-995647),(-467125),(-672979),(-1140386),(-1375929),(-1441465),(-1441465),(-1375929),(-1140354),(-670097),(-672403),(-1140386),(-1375929),(-1441465),(-1441465),(-1375929),(-1140354),(-669522),(-476917),(-994868),(-1261218),(-1375929),(-1375861),(-1260863),(-994367),0,0,(-662971),(-994180),(-1140386),(-1140286),(-993954),(-660887),6105,0,(-8889),0,(-665414),(-665431),(-472189),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,some (7,2),none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (0,1),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,false,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[0,4,12],#[13],#[2,5,14],#[15],#[],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[0,1,4,6,16],#[],#[],#[],#[0,7,18],#[1,5,11],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[2,5,14,23],#[1,7],#[],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def D71228ba37ca5Band0 : Band 8 := ⟨4,256,(-62),(-78),#[3,7,15,27,31,39,43,51,63],{11,19,23,35,47,55,59},(4, 62238247965057403618151970195183438196771537037374261614447098353576559839641),⟨#[(14, 3265638790602918943749849740214272),(14, 3265638790602918943749849740214272),(14, 3265638790602918943749849740214272),(14, 3265638790602918943749849740214272),(14, 3265638790602918943749849740214272),(14, 3265638790602918943749849740214272),(14, 3265638790602918943749849740214272),(14, 3265638790602918943749849740214272),(14, 3265638790602918943749849740214272)],#[(1, 0),(14, 3265638790602918943749849740214272),(15, 33911518893296639516083476068943739137823355928199189371582830084096),(15, 2063423448777434729359003387425735549385114699592392246392403666737255774848866250790176714104242176),(16, 29957825654981904293341915393509170257543621658966796934799931627344395270334738499505216729577830067646931888658637748731800473845326938112),(16, 194437426238451029676958903926133366935862720250372027796311444115840622883610636195152227066325352419942331077064545429948531563945892208579412119529559950216334174909890560),(16, 1211492292956903772198512005631859294452016617914475402184957573661393925053482504764103290985913354572554522517058072099411617859200632200812302669138421541751769244142883803368355749613022165143630502690816),(17, 4131364600212472786950556873028890035746090237747414432745952983012982486845269580761800735278569845990013667244352739422070589101765797838855592576609688214807059068022598114218719341906017627074260071679459885388323842108049831755724925853709813780840448),(17, 3138014625301798053064672670593656478420789582969266862810065705540354893042801247681728297185785212791116394935982555913481669229980270587630440858232538210479611155425755464208948508277326471939834257911499358940875427729802343336863456355027062177329452548837201835881866646788123524071424),(17, 2346264536779980088672721700379634768528724167627201183763487705834835375107869185336748003867735793858732630256159522830397561371822439957890376359870011938908640248660850967067545922389230907688011390303093402215022656716914660064535864875016472439888045137894165863071188744177470508396582495536035711867613397641908000391168)],46080⟩,⟨#[(12, 1549692799949830281169144),(12, 1549692799949830281169144),(12, 1549692799949830281169144),(12, 1549692799949830281169144),(12, 1549692799949830281169144),(12, 1549692799949830281169144),(12, 1549692799949830281169144),(12, 1549692799949830281169144),(12, 1549692799949830281169144)],#[(1, 0),(12, 1549692799949830281169144),(13, 245498671507685791561428641258577346034536726794670576),(13, 607825270101466431935068019738893079363653348359296965484374413061861265124891368),(14, 201959934316456811332680259617992222372739283558634764576971884258958653284496454346869510148822142976006024239391712),(14, 64003657989577565423829339984560439149821399358759792511647724586576366839349109740206073138582993170861463754938145394871107876094365592379993304),(14, 20283568866822577778154372801990830390407636552039451485503941492009927249923101508407077278643062246317940679178615216508886906907777847203116432944371583242313457321818338768),(14, 6428119562199566899179034236816763792930969686842448236110764658570705104260123525264989516923390480646229344538446317167375226177634485871734031862750141518832970276725244836153134488850288125336122048200),(15, 73391670694829075818193160426648073268877253462282232741912801993007951096935750628852731835171558094626436316284030871106385698747146632084606176560626686764596115412132486285841086652176660155070731606764863524070848917306219604225423466868110018496),(15, 2977119853057684221948864722692094177342312911309120349599778968357051210405735020947940242358560052941524922251404997884026670273042245461450792859215828618905319874848910958671286264197958456228624293165501420764418945009904674333554931719157878060402522614912848313299055985316024)],7872⟩⟩
private noncomputable def D71228ba37ca5Band1 : Band 8 := ⟨5,512,(-56),(-66),#[4,9,14,24,34,39,44,49,54],{19,29,59},(4, 69475253542284404761606490942861754042477961245525003913642039860212473567641),⟨#[(12, 1785926458478767824030294),(12, 1785926458478767824030294),(12, 1785926458478767824030294),(12, 1785926458478767824030294),(12, 1785926458478767824030294),(12, 1785926458478767824030294),(12, 1785926458478767824030294),(12, 1785926458478767824030294),(12, 1785926458478767824030294)],#[(1, 0),(12, 1785926458478767824030294),(13, 282922249481418381738475690230921453661752691245077676),(13, 700481561275470461193462534942992634144698066096994673637480268711535238467100418),(14, 232746509669575227694369323584149573344193442637694942103949305639897472382742865070477667183703567210153284031981912),(14, 73760313170915608933559422299280018288513685846375614540862316749164227638030376468896023312147473837151321034654326095308776759645335957072065454),(14, 23375576316033336585799856460830895998701483587411319090001493548718757623386988933469131741850846125329821880272916316586461130521768372691396376990769690443885630694046744068),(15, 2085043814485708056631179844852298176280002598885837828555187255765641402437459437224658734502061526585169552310773672898817339800295325836073889642982369827090001521372398387170911618709369184253792110437018384936749146),(15, 84579425373918873961210410491685889315962200636410621879399509613893309495858883346665648273459905365148758925473669723409188396726894594292625410792429535356760157395689267731853447422325541276270538254137556134447502715676070153650030702671175570096),(15, 3430949098950623889928874588956132923888397196569656988258281859874894382723682432677809181742486890280172014058021613415128296839054782879354877136535314688860399124063683970663860389837891147726890191513901027588263296383365752738060256676346578984244370574503221531789765739175174)],13230⟩,⟨#[(12, 1464648682879412765739130),(12, 1464648682879412765739130),(12, 1464648682879412765739130),(12, 1464648682879412765739130),(12, 1464648682879412765739130),(12, 1464648682879412765739130),(12, 1464648682879412765739130),(12, 1464648682879412765739130),(12, 1464648682879412765739130)],#[(1, 0),(12, 1464648682879412765739130),(13, 232026183437142059097691703628533467288738979592524020),(13, 574469005278824981402045994265417239642477249973725790549256305027978634721696110),(14, 190876767189334181442472196590175576023015786290173100667260012561820678409127746486370573616264830251713010714059240),(14, 60491262124295869760326510351261390659892176223218096581130471408044736951823853717877691076099780130997115134240320342713547078016016261090847330),(14, 19170446185106704607401998684808406771421851619305579147884822751594748315476102035384737671888260049873663446784666820480960186406741258027335653087668264649747474907816112860),(14, 6075356903298371154711892114064624316489635984515728515836393427307678604636092356195569360506862954269302124411336458298433902789837471403163261821501658142799453615197639936608145401047528411140847057750),(15, 69364079010356748486706950403234459491926672479596012652417587249489222073323422850440081917387753077238400176975760884277376727474437365689719252237177661271417060298052044965276636774923062951438801213710694184335253549893073406432564861979006419920),(15, 2813741324536225941476061170837040228585722568615327159682717927410627668371273952725187424180346391499611969201023016292830084709277731991005322519380813633721491345131592674353959578967582687289248569760077562307834978515458686107933014734569945727819457349460313954642400473926730)],9300⟩⟩
private noncomputable def D71228ba37ca5Band2 : Band 8 := ⟨6,256,(-18),(-28),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(14, 75733756942051397775922978928),(15, 874334114047770811032138750954798747),(14, 8956949188121901978907814505)],#[(1, 0),(14, 75733756942051397775922978928),(16, 581105167973278008415987623040063066216054120824785861603550685162675979),(16, 3017270538146004912987745136617118993667725208767968535225758645814546329410278035528098013682078254483828)],39173⟩,⟨#[(12, 7096057076281334035655490),(15, 699844350907137042720790260957498568),(12, 4835703342157764578126180)],#[(1, 0),(12, 7096057076281334035655490),(15, 28389186419542814597619947008673849789602636625742981647761613871114),(15, 1151602214551189410965698679419285622763885417984552793135139398599352320576500939972677754441654638)],20134⟩⟩
private noncomputable def D71228ba37ca5Band3 : Band 8 := ⟨7,768,(-61),(-61),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(17, 569732159980018915189123117028484775),(17, 60874473890510696046385595551915077009408),(15, 1161614162997848427920490423348095628),(19, 4154828356128763157703025042845502916115562496),(14, 3162738942739849805206121682156737),(17, 569732159980018915189123117017867862),(16, 162593578024011099037331384940911364931)],#[(1, 0),(17, 569732159980018915189123117028484775),(18, 662864682366362290339353254043773586272735014703907644108816354122532073249973927),(18, 74020293166601660662559565905289475170485319794672697195766773229295044144241922566616918128101811356185053396706824499),(20, 1893735041590024921288898717462310844967436436147072927971194880564382825644638991748101911776367614685235358423195041142298760151542975676554976062636053342744784528874705203),(20, 2691972360972564615258086685944091732113761533402191727973713309080290095763189894056757957075949396924335618265123790398707804353969616967875284681333650603739239536020752286368263349210250185322728113831276933336564),(20, 3752061856471727611795505825647179306085875569321540156178881276276904512099608584529668459781874688359728716954306650375892069773940250167345393291001732305077760434419659446716408520037899191839653555661573877976300508187242194471737944498505097173078701130),(20, 5549599716037098463596095984297548975077393519340632670544714096472006372662943348786368592509167586003455334311619035751225401673209431230368613717948228458185273338332759445091543981242182168540465677262468967986885956015212063092496538452373938917195181406352807280847868259724424557662075200044941)],780798⟩,⟨#[(17, 546417352301420381039008466530863938),(17, 67125864248282560692463025769448899084288),(15, 1230084552026327247753374080784957440),(18, 16859864661138550432314596300184376278515712),(14, 4894369954093817721462409138994970),(17, 546422422903821589104519632696511298),(16, 189267299428942546016807155120209154100)],#[(1, 0),(17, 546417352301420381039008466530863938),(18, 730936089561296839872192094657380630416215351561153090966898052958924155392363330),(18, 80849784275674029603835670906194241463656740438806398303027324505748128392019051564831286010448339013915799920560048962),(19, 4632599496323487179167711413878514727799173963380327357116637529532252272561302573982066124055882477687854185094007189434610764632275994196312036493154491245592578882),(19, 52808716468390966560138028733721122566168111013771880755712067209156691327388607014079749177650007744488769845363563187510278880778603250012037091749519260186301928122523182659923188635664966598935438707292),(20, 2529031913005727057140201665729574871365669597435541185191647937936885787135938179702236302274881777835081212067193541583151774140079515511143676662157171140856689859372018582028947255881340148159357075625207144280763386995323448678349917079478780031629546910),(20, 3897438294036596185265081841866423444463721287915582948702595635355444688920676847989632844179071958957075012661415942178419775073888203856220183582396653481837741925815176440253285106910078680057663498457045123145189544162344475447974569953013562153187331622073807318728531047836432417834582215271890)],597792⟩⟩
private noncomputable def D71228ba37ca5Band4 : Band 8 := ⟨8,512,(-44),(-40),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(15, 3202764455432382298277071177822),(16, 144493646664538192738709747893693716468),(16, 88529396463898012299083405164253907704),(17, 36994824806764951177127271273024778092490),(15, 224364015419660685792759760944913913)],#[(1, 0),(15, 3202764455432382298277071177822),(16, 750253908068912833117704019955182211764705104886692631166343341390979154),(17, 13174843064063173831861587292656325168788572031660915117101819825897988113055269710921562266592000172501911006026),(18, 5265784793029978548132557191362123792069132569957314494382962361265237584342117109868414726031889967471928288619773025598540109861323531376856472893955386132),(18, 472606939321607285812130190252116534171291518137530504798521351495009286342243188990041057244255180011121282951468858498068514236950702188157183787275427011777918681794454528860453636258743879949)],164358⟩,⟨#[(12, 39614082241951804437065046607),(16, 633460238265585488493969289155623146),(15, 976384279390154376633123419549753428),(18, 18820577091715527788251710474675912158878971),(15, 948231435703679215330038598313631134)],#[(1, 0),(12, 39614082241951804437065046607),(16, 58503926890666682211904138344848478051769003758111795368100505881527097),(17, 7702984599839283004176885642371633276050138135263183871162737420777619068502200471481929394667464118459146380173),(19, 3479255674998549266742137998448770042344180109108893520993248075792535897574921757349337396604899855160891905260049160287807573076371096147594847746439285654790815880),(19, 41464227392527553558813054987094916617711483375861837808941466470120345400452057518657328749472941661478574108348638959995287276127624489169768287099060928703106874151747928243277430525446777244767260745254)],318533⟩⟩
private noncomputable def D71228ba37ca5Band5 : Band 8 := ⟨9,768,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(15, 25005935091222148420085613895708),(13, 169030952154314885371637820),(14, 2829576146460614398612614455189879),(15, 1108865908944907928562582773651436649),(17, 45373544812032192567794053918865240429648),(14, 1826479074910796535934965849251877)],#[(1, 0),(15, 25005935091222148420085613895708),(15, 1014361236217672201579955003953608887445224107687350742242472024),(16, 1249839781997168829947974467748944978710153752544127907972815036116492101825475582191808936880390570529231),(17, 7075332028051354777871923620016695390428876383290703903830819699248865359248526965056706583660606533892341504302012207085281104225706959128415094328),(18, 465749781217849141684159276014801179851692814513139865939024446888676686400453830681974561320436512945033991167954967571683808358939366857200202746908002684547438453512398563228460126370574752392),(18, 41805983484665263228889897743187270151917298930079487384890105926149730504861491339250135926230682754231406404664524630570447895372667204472181314625994689772766766861948180524672248144981535131898296286109986364965728210304239270573)],140311⟩,⟨#[(15, 25694229635011229331083568581441),(15, 761303195201714319923044537374459485),(14, 2999237314355958540420090389248909),(16, 158071980699588519914908829336211591104),(17, 55655866076007107612244790485634915837007),(13, 17348133522521067449743428288512)],#[(1, 0),(15, 25694229635011229331083568581441),(16, 505973577758282091148907831048038981237522276259886402297459783006179742),(16, 3951854262586585677385214598864668438071997072644428702592822527516376324343180887504263666739933446507819),(17, 11447765278060354911515651591736604484988300853046691721213950073403905850477566719098383471266253535108926531742116315562981644267129591615025519851),(18, 634529548805038753398250691803497879981503235342665791132849706011163249669358500219402769792657862395172169619956971268418916442233494898441010515023908195001642801261325439333766729987294118202),(18, 56635317675214461543432783566855773211803395838542259699121452044253108323893043619698110628751174343633035218665744495096361615913039354211651498203024965044118427232397835591627121629490818369691947886011547412490045902570213491002)],182251⟩⟩
private noncomputable def D71228ba37ca5Band6 : Band 8 := ⟨10,512,(-14),(-24),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(15, 619197760995861167720758230322991462),(12, 35802614178573546752825167889),(15, 876605743886228376770114670301367617)],#[(1, 0),(15, 619197760995861167720758230322991462),(15, 28162127274810927781873418446884317024330920280802131652268309336439),(16, 5420829301981396030159058750552090272068405175941993174263123842265444661397433721397746388562712813149880)],42465⟩,⟨#[(12, 11151131760701940997295207687),(18, 16946125852386154311731453660129751145119744),(15, 894391951249428581598381885665561383)],#[(1, 0),(12, 11151131760701940997295207687),(18, 1445785582088703501037183580673149517469700730413372498204621439326320120911627527),(18, 136567877898849991825839917145491341156214339282514377979277679123494620011935215735703777786512642167095007002744082478)],218439⟩⟩
private noncomputable def D71228ba37ca5Band7 : Band 8 := ⟨11,1280,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(17, 632547343738898843696627155250061650),(14, 3460879238387681034786224047401280),(14, 122448139436286084868739637276),(13, 8375902482701145932816279813876),(13, 3682509543616836117452792060821)],#[(1, 0),(17, 632547343738898843696627155250061650),(18, 79031846275860277593701154039596919779614531873179403351118478001787305035844242),(18, 6723285928258538253470489698502345234110316547847551078741116595341034274772246798142950858285595485328682598246673070),(18, 749136675011316408896202100366839308383687022884503540135970143135908346997322704512827993428865145015673939698696131661260700774698124796515641230190479778),(18, 70354866517866418414395169612802122967295476874438381075959553824257615392963506414086282441083419921003116186560643203259817835757384444786270702233666057669445407525977280118517044406888998199)],158330⟩,⟨#[(17, 608725501546150458960054104459709249),(14, 2904614807865244255591156496918165),(13, 1663080465454490312614103873),(12, 50426716788501381112656751862),(13, 12581139612768043804842506737312)],#[(1, 0),(17, 608725501546150458960054104459709249),(18, 66330723339166540467879509896380492640037022655383200578006786709331880344826326),(18, 5642793884381266205748058717117926377764161926508529022743770880485339953368282334958229798316727023905478421432253719),(18, 616576004652116324095895121083194741233715649096769968088788806373617053769136067227109518200743558582900193574958017884430721923963431757329606240661424653),(18, 75091010181438144723263389031737081010800346560901486852103221772968105688507260584292179185673917288912652309415986509359658824807184546438344107602777278764623143531460833014865935061979783341)],145384⟩⟩
private noncomputable def D71228ba37ca5Band8 : Band 8 := ⟨12,512,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-512)⟩,⟨#[],#[(1, 0)],(-25088)⟩⟩
private noncomputable def D71228ba37ca5Band9 : Band 8 := ⟨13,1536,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(18, 42524107300556004453688620005057896718),(15, 682402681298358401924043601545017576),(14, 115116553288115497370338746396),(13, 8076320871133530859409373353748)],#[(1, 0),(18, 42524107300556004453688620005057896718),(18, 121744989779333926224452979775417591923867660241243125775037820317770435772570102),(18, 10356918320719302725830003335566521623082670697943951831089639668753492014971827375380347320026505099519354980447844882),(18, 1051914624376301816896019011759736599855321968827345388393978024407932941914159609290548938642113884821892313613171965840942485212147680144554044018376872230)],167184⟩,⟨#[(18, 40952133734564250110132864638198483777),(14, 4358445284245214907809968581899857),(14, 189164702113541992498634017602),(13, 13394623868731632068505230120960)],#[(1, 0),(18, 40952133734564250110132864638198483777),(18, 99527164174433989465123037379248123916847273444822207026151246681141869698892178),(18, 8466834749583389500719151893958574981830522463189357325612264447504901387026464722296657594094354180409788153339858132),(18, 1003624414127003094901441444100722092223685862573660104966685034941927607146138145196852107783851116566400111265687385247458746254174107934164448440381891796)],162241⟩⟩
private noncomputable def D71228ba37ca5Band10 : Band 8 := ⟨14,768,(-26),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(17, 2041694201644476651391361600552215621632),(17, 2041694201644476651391361352921581203456)],#[(1, 0),(17, 2041694201644476651391361600552215621632),(18, 44464247076435573295799862119529886071362400644469260193789508719004063440789504)],3072⟩,⟨#[(17, 15577212098758283201524639178546050),(17, 56476919271030993625734317066541954)],#[(1, 0),(17, 15577212098758283201524639178546050),(18, 307488099739288900151343502860368191697478431649161448208506797993539909380)],11138⟩⟩
private noncomputable def D71228ba37ca5Band11 : Band 8 := ⟨15,1024,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(14, 79239063916775620438940407565),(14, 2590839818386838447797827916199676)],#[(1, 0),(14, 79239063916775620438940407565),(15, 13452615993302732617305427610681468563997128550229326959873819463177)],14076⟩,⟨#[(14, 68095584471428497134475920071),(14, 2941049670894454628541641467750151)],#[(1, 0),(14, 68095584471428497134475920071),(15, 15270925092909919534653984439486530203115082345671217485222351677902)],9991⟩⟩
private noncomputable def D71228ba37ca5Band12 : Band 8 := ⟨16,1024,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(17, 20769821265484127514786974513434624),(17, 20769821265484127514786975570792448),(17, 20769821265484127514786975570792448)],#[(1, 0),(17, 20769821265484127514786974513434624),(18, 113079937590630867738009101476291550866687883135695589685024156134974562304),(18, 9619777203652968769943172851088099513386153319236262661109087690536626353414934359576563949062155521557600088064)],69632⟩,⟨#[(16, 242094807720840609278339592426111369216),(16, 285974908473423395766178587970031845376),(16, 285974908473423395766178587970031845376)],#[(1, 0),(16, 242094807720840609278339592426111369216),(17, 44922882664170189432275929476884566026582208074732135542732278025784580374528),(18, 96521131365375682034295986991612815405422760483642817873654494836489054771704691691790801945572275726959295097487753216)],55076⟩⟩
private noncomputable def D71228ba37ca5Band13 : Band 8 := ⟨17,2048,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(18, 42454660331309260834486908889990963470),(16, 2573925265134423160990098329772270),(14, 128444777024859586135281934674)],#[(1, 0),(18, 42454660331309260834486908889990963470),(18, 3611645847923165117839061446059140090820788759234554613803568687746849718780),(18, 307244849402884763509598591094888615224043167225424266677623371170787278705396981983546445676488010528290444698446)],176517⟩,⟨#[(18, 40952133734562465048792881813841251137),(15, 34525963403120738749596803173186),(13, 9816350353035557632436956814014)],#[(1, 0),(18, 40952133734562465048792881813841251137),(18, 3483824533755081591802237406551474665875917453979840137206246252921840211587),(18, 2440767439462065553301526017363420513256323029193263077438051544332307685413149570523172751415518320385249568503116097)],165078⟩⟩
private noncomputable def D71228ba37ca5Band14 : Band 8 := ⟨18,768,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(16, 191410291733946988854131048920968749474),(16, 191410291733946988854131048921344008610)],#[(1, 0),(16, 191410291733946988854131048920968749474),(17, 32566711446252329601897820228426673937086430944563979210443894406723500557124)],24226⟩,⟨#[(16, 127606861158440539314658135293856616448),(16, 127607347936271026954748310027887480832)],#[(1, 0),(16, 127606861158440539314658135293856616448),(17, 21711161669459916252124187739952223231581247122406066180125466725319184556032)],23808⟩⟩
private noncomputable def D71228ba37ca5Band15 : Band 8 := ⟨19,2304,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(17, 569732161875701374491018262375440622),(14, 271880179637802063064945877230),(14, 112306347346787541682474557468)],#[(1, 0),(17, 569732161875701374491018262375440622),(17, 378652331203107331970865824800731922925971642492572162739366475339022812),(18, 263881028602771218882387745592432079103327488356441264461075917440548385587154546153732856221081887422916139966968)],132624⟩,⟨#[(17, 546417352997848427280939138190150465),(15, 21495016349437555492084113148737),(13, 6659136972537992678524855981507)],#[(1, 0),(17, 546417352997848427280939138190150465),(17, 363157068688689389242038648274438242848932888484532071999937772433577602),(18, 1655759314268732584791993880574529795134896628949415951336187491462977050824987299690178919483198695438096359494790213)],128617⟩⟩
private noncomputable def D71228ba37ca5Band16 : Band 8 := ⟨20,1024,(-7),(-17),#[39],{19,59},(1, 18446743523953737727),⟨#[(16, 255213722311929318472174731895125360640)],#[(1, 0),(16, 255213722311929318472174731895125360640)],(-1024)⟩,⟨#[(19, 340283989519277502302120460604913508352)],#[(1, 0),(19, 340283989519277502302120460604913508352)],(-9216)⟩⟩
private noncomputable def D71228ba37ca5Band17 : Band 8 := ⟨21,1536,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(16, 139971286890463432350466415733355089920),(16, 166492945895096478940615648971188380660)],#[(1, 0),(16, 139971286890463432350466415733355089920),(17, 26070927983466226466027728567316235971321815533379376791625361195642479260660)],30529⟩,⟨#[(17, 20609776827100100167350383866532233027584),(17, 20609799229192420497294204930474538770432)],#[(1, 0),(17, 20609776827100100167350383866532233027584),(18, 448840590739835388287773875861643860015330765065461596608586961984285377699135488)],29474⟩⟩
private noncomputable def D71228ba37ca5Band18 : Band 8 := ⟨22,1280,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(14, 79933048618398879220048782027),(14, 1622592774336762739335486488835787)],#[(1, 0),(14, 79933048618398879220048782027),(15, 8425447958384486107456619965710249195494523347123182707832198486422)],14027⟩,⟨#[(14, 99039837616742382517384956026),(14, 2178851575660041407018519659635541)],#[(1, 0),(14, 99039837616742382517384956026),(15, 11313446198817515657145370127038936894848027978852712826053214350287)],9045⟩⟩
private noncomputable def D71228ba37ca5Band19 : Band 8 := ⟨23,2816,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(18, 47446430075569586075974936620911978337),(16, 130230877086800064034868795894650437632)],#[(1, 0),(18, 47446430075569586075974936620911978337),(18, 181516065594394330768866805124132260643481127117106175269183698914092521006720865)],182618⟩,⟨#[(18, 45954612593569407896162995746562116418),(16, 3183184839480120032382496808110913)],#[(1, 0),(18, 45954612593569407896162995746562116418),(18, 3909389130977768342355196280673992527407795341382235291195336508462950520451)],181816⟩⟩
private noncomputable def D71228ba37ca5Band20 : Band 8 := ⟨24,1024,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-4096)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def D71228ba37ca5Band21 : Band 8 := ⟨25,2560,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(15, 12677362208451033907767674702105),(15, 830780173871578536446851897449077017)],#[(1, 0),(15, 12677362208451033907767674702105),(16, 552152345489062138911485083720670095903482783784921752702111084606284338)],22809⟩,⟨#[(15, 12677349211759420845080788305007),(15, 859338678129904515717922789290694447)],#[(1, 0),(15, 12677349211759420845080788305007),(16, 571132437553798040517937165202354749891740009592063695629064454407084958)],22319⟩⟩
private noncomputable def D71228ba37ca5Band22 : Band 8 := ⟨26,1536,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(15, 4756601620197022608821874928178),(15, 287200078931698181692012501087241690)],#[(1, 0),(15, 4756601620197022608821874928178),(16, 190880915570502301568696477222941187436729919887566498752636019085701132)],17882⟩,⟨#[(14, 118852538420793489543803177641),(14, 3845553329039625307576794913962511)],#[(1, 0),(14, 118852538420793489543803177641),(15, 19967470193418061446367490599557191590427654844423932558708505560248)],14863⟩⟩
private noncomputable def D71228ba37ca5Band23 : Band 8 := ⟨27,2304,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(16, 730200962651046276686093790552453),(16, 150256249042802946692852711427170931343)],#[(1, 0),(16, 730200962651046276686093790552453),(17, 12782383670336600626286784792407515110646357636532235060483092961503836943380)],37519⟩,⟨#[(16, 15063454073304676929184881973898772480),(16, 191411021915548170790884270823257965739)],#[(1, 0),(16, 15063454073304676929184881973898772480),(17, 17564818173571565939277432896903056197434102599773445369687698494070709453995)],36864⟩⟩
private noncomputable def D71228ba37ca5Band24 : Band 8 := ⟨28,1536,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(19, 127606861155190960878675655654166009856)],#[(1, 0),(19, 127606861155190960878675655654166009856)],0⟩,⟨#[(18, 522673715598167499538987587363996986204160)],#[(1, 0),(18, 522673715598167499538987587363996986204160)],0⟩⟩
private noncomputable def D71228ba37ca5Band25 : Band 8 := ⟨29,3584,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(18, 34468883693590394898529595241018517291),(16, 207361595597024581772175540727086081543)],#[(1, 0),(18, 34468883693590394898529595241018517291),(18, 289021089541447507582710228946256770178041484343924784653581392325992752255454514)],131883⟩,⟨#[(17, 515263889925534042918212232540195650),(15, 906858309244976304888725222892659348)],#[(1, 0),(17, 515263889925534042918212232540195650),(18, 161786682189020731597029401892399895669547097856792316575717885645514981151894998)],127317⟩⟩
private noncomputable def D71228ba37ca5Band26 : Band 8 := ⟨31,3840,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(16, 13257145472668691485017699560590409728),(16, 233375318665320688326461511216452248985)],#[(1, 0),(16, 13257145472668691485017699560590409728),(17, 20981070186051846829582576544946105208187238956270141178488506345413416232345)],44946⟩,⟨#[(17, 452955847957585882765085369685773121),(16, 200575584798689830393209016401031180277)],#[(1, 0),(17, 452955847957585882765085369685773121),(18, 279561820996377808428426805263212466193176992738154669034060119119568853198486326)],119014⟩⟩
private noncomputable def D71228ba37ca5Band27 : Band 8 := ⟨32,2048,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(17, 46206945950094782408885264513056821477376),(17, 46206934581804194809062126882324274216960)],#[(1, 0),(17, 46206945950094782408885264513056821477376),(18, 1006294825964591641742432613296437150484791092882668362315452502591423735536812032)],69524⟩,⟨#[(16, 649056566634890946001020768612345),(16, 649056567843833899841911546048505)],#[(1, 0),(16, 649056566634890946001020768612345),(17, 27607406641093501344472418974487520191012267388980778015274113031331826)],61433⟩⟩
private noncomputable def data : Array (Band 8) := #[D71228ba37ca5Band0,D71228ba37ca5Band1,D71228ba37ca5Band2,D71228ba37ca5Band3,D71228ba37ca5Band4,D71228ba37ca5Band5,D71228ba37ca5Band6,D71228ba37ca5Band7,D71228ba37ca5Band8,D71228ba37ca5Band9,D71228ba37ca5Band10,D71228ba37ca5Band11,D71228ba37ca5Band12,D71228ba37ca5Band13,D71228ba37ca5Band14,D71228ba37ca5Band15,D71228ba37ca5Band16,D71228ba37ca5Band17,D71228ba37ca5Band18,D71228ba37ca5Band19,D71228ba37ca5Band20,D71228ba37ca5Band21,D71228ba37ca5Band22,D71228ba37ca5Band23,D71228ba37ca5Band24,D71228ba37ca5Band25,D71228ba37ca5Band26,D71228ba37ca5Band27]
private noncomputable def bank (j : J) := data[j.val]?.getD D71228ba37ca5Band0

private noncomputable def test := oneRow pins free more 128 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h19 : q 19 = (7,2)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137617 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,19,23,29,35,41,47,55,59} : Finset I) := by
    decide +kernel
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 128 := by decide +kernel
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 128 * parityCharge 8 (bank j).d)) -
        128 * (∑ d ∈ range (64+1), parityCharge 8 d) < 128 * (4*((137617:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,2) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 128 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D71228ba37ca5

namespace TileEight.Eight

theorem step (q : Layout) (h59 : q 59 = 0) (h29 : q 29 = 63) (h47 : q 47 = 7) (h35 : q 35 = 56) (h23 : q 23 = 48) (h11 : q 11 = 47) (h41 : q 41 = 8) (h55 : q 55 = 1) : objective q ≤ 550468 := by
  apply cap
  by_cases s_19_61 : q 19 = 61
  · by_cases s_15_40 : q 15 = 40
    · by_cases s_31_5 : q 31 = 5
      · exact (Pack.D79b2033ecb64.cap (physical q) (placed h11) (placed s_15_40) (placed s_19_61) (placed h23) (placed h29) (placed s_31_5) (placed h35) (placed h41) (placed h47) (placed h55) (placed h59)).trans (by decide)
      have f_Df80c61b8d92c_31 : ([5] : List ℕ).contains (q 31).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ s_31_5
      rw [← indexed] at f_Df80c61b8d92c_31
      exact (Pack.Df80c61b8d92c.cap (physical q) (placed h11) (placed s_15_40) (placed s_19_61) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h55) (placed h59) f_Df80c61b8d92c_31).trans (by decide)
    have f_D026abd0441df_15 : ([40] : List ℕ).contains (q 15).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 40 → ([40] : List ℕ).contains i.val = false) _ s_15_40
    rw [← indexed] at f_D026abd0441df_15
    exact (Pack.D026abd0441df.cap (physical q) (placed h11) (placed s_19_61) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h55) (placed h59) f_D026abd0441df_15).trans (by decide)
  by_cases s_19_58 : q 19 = 58
  · exact (Pack.D71228ba37ca5.cap (physical q) (placed h11) (placed s_19_58) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h55) (placed h59)).trans (by decide)
  have f_D264068c09ad6_19 : ([58, 61] : List ℕ).contains (q 19).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 58 → i ≠ 61 → ([58, 61] : List ℕ).contains i.val = false) _ s_19_58 s_19_61
  rw [← indexed] at f_D264068c09ad6_19
  exact (Pack.D264068c09ad6.cap (physical q) (placed h11) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h55) (placed h59) f_D264068c09ad6_19).trans (by decide)

end TileEight.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact TileEight.Eight.step
