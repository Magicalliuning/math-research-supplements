import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Standalone packed coordinate-price certificate for oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1. -/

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

namespace TileEight.Pack.Dbe5a86006f1b
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[1450063,1491023,1503823,1558607,1511503,1672783,1310287,1683220,1595117,1708584,1268303,1559040,1247311,1658447,1842137,1735051,1247311,2014838,1310287,2043747,1833800,1691925,1197135,2443776,1619023,1699132,1789441,1979983,1302607,3487232,1336399,1939024,1656911,1559631,1703976,3386880,1450063,1613391,1637967,2152115,1450063,2576384,1450063,1911927,2079902,1534031,1450063,3637760,1310287,1957967,1637967,1924490,1450063,2145477,1693263,2155206,1684559,1611855,1450063,4440576,1450063,1621071,2110688,1953163]
private noncomputable def cols : Array ℤ := #[0,(-709),(-464975),(-662607),(-662607),(-464975),1575,0,0,(-662607),(-988239),(-1132623),(-1132623),(-988239),(-661898),14966,(-464975),(-988239),(-1253455),(-1368143),(-1368143),(-1253455),(-988239),(-456113),(-662607),(-1132623),(-1368143),(-1433679),(-1433679),(-1368143),(-1132623),(-662607),(-662607),(-1132623),(-1368143),(-1433679),(-1433679),(-1368143),(-1132623),(-662607),(-464975),(-988239),(-1253455),(-1368143),(-1368143),(-1253455),(-988239),0,0,(-655675),(-988239),(-1132623),(-1132623),(-988239),(-653391),512,0,(-709),(-464975),(-662607),(-662607),(-464975),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 17 || !([2,5] : List ℕ).contains (ix s)) && (i != 55 || !([1,6] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def Dbe5a86006f1bBand0 : Band 8 := ⟨6,256,(-18),(-28),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(12, 4838064750000730781253632),(15, 827562877457622740103324886778341297),(13, 309485009821908156142327808)],#[(1, 0),(12, 4838064750000730781253632),(15, 33571014403551412069495755768956204906624382862916287996230226208689),(16, 2855860294577013490692597237746044128753300247586457674587235601791001354002391629221736276995856904847281)],28593⟩,⟨#[(12, 4838064750000730781253632),(12, 39618916960698928058370885632),(13, 12677743980100511821355238298624)],#[(1, 0),(12, 4838064750000730781253632),(13, 12556502588263337644365558235212323724492793455392210290688),(14, 228163944785838095880028262633354102559552550736097236823296381324876230207230182054336404480)],7168⟩⟩
private noncomputable def Dbe5a86006f1bBand1 : Band 8 := ⟨7,768,(-61),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(17, 545195329656423444753672952526929920),(16, 239264690118342265836422582779781054464),(15, 946868788385449018755381177198524915),(16, 260532135222900411779165215756307121152),(14, 4318698182462299621392223044564283),(17, 545195329656423444753672952526929920),(17, 63947652915595843528568847217660622227417),(16, 205794448692800085283425806108832469425)],#[(1, 0),(17, 545195329656423444753672952526929920),(18, 333485457452602140649222112374076779397691648190656365255295232213429196398002176),(18, 42740510466252180869481172208344057966466755762403999157648799581690991496209694531849138299512625367430066622415256051),(18, 6263900895282086102911741166567759499408160383404182944082949861255694603467871993275571091331305866766570148022175277017462944352050122500376984307899366899),(18, 593589200492251906705066698856694454327857726377624985855637644925402923467896622775895763375375006528068420331024237326147149876438958441057727203989259751552919570724263978138003768084776170286),(19, 222087321169679443978230362603366968351408822247763860490645118064648017135000711519688629695667467101126016139202070823104713897671544845539947792811105759619987202452636661829052601655610978009051122375108607311255575309601933434913206664508206),(19, 4164857046253589689365854631184490586990853040302433305136908787883004030899898454618980681343261357844372394900501709167815330177246843048563436110315173972561368005765380624712541690371345594188770910700902645983424353788060950249774479383613936952095290191999214487720336670171233031),(19, 53185287203892340659346397271628314146298708139376698078004969449064644575998126433309620860585641446773701655984941825447396268791567771999280548847152634088980565161781753035919129667904381279739405872982682426997505589208823115713205976973959092331452157609801939001552771176639086952685902051763251201008232068359104171192)],483348⟩,⟨#[(17, 545195329656423444753672952526929920),(16, 271166648814817888391565789738203611136),(15, 1278155329788846379694596044303925248),(16, 215950921479452136881112413848477278838),(13, 18333439541361839818320553811180),(17, 545195329656423444753672952526929920),(17, 60518218522270536876759703624475046267825),(16, 175460772762528598540216160814821154422)],#[(1, 0),(17, 545195329656423444753672952526929920),(18, 377949789337696819605046877639375160204558285996406803450879166632719353766739968),(18, 51550586396999821927504894792812053469316843761937218733559355888767822527139785432598447152120331203871905071537061888),(18, 6563692244328885826791885974355431836839640511868572839394851448102400784306331789969356783744577751750644062537571329318524614991090549658295503715290358390),(18, 591365893311600393195226276546739284763890118688577557391891108229757703084518446421532643527929427999962299308551124391727780990388492153757861146274093601574793792809262398360205010446085308258),(19, 221255484782575686491497552191087444094099959881066855288369780904566107019875253320709158292495377109129013739158945705823205782901974060880997867452588264104467858157171070660117973434906620260977313280577131081910576047864143464791281276862306),(19, 4062134332197195088974856745803022348170111863276073153616275388824928945412803292161568065834778423415097790993207244455258764810207326186687240084752583087037299461798068975309625655228733510130093935881449004347918458552119146772819120206120074104102593815225525702027977707098868499),(19, 50912013028818119357090020365280254420291771238755572561541593608044707244517057064590824813858339558999633158675331023077774619908797278895211344747657819217478936452579250708585055468387306071801794475309463558306944496123859910346441046645031829052007402639183349079659448216972773629984181581797514313863661215915287652745)],471847⟩⟩
private noncomputable def Dbe5a86006f1bBand2 : Band 8 := ⟨8,512,(-44),(-42),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(12, 38092323088190248042863243973),(17, 49183801734107855048053214856297997795328),(15, 1231824065436749442800602271024037534),(17, 64902707322483248285547992047160282137974),(14, 4992859020725345446010691034021888),(15, 1028912647396813910351135427466177300)],#[(1, 0),(12, 38092323088190248042863243973),(17, 33557980205294514162216018626744694312111402654843504690701371103062545400517),(17, 31217651906608266848515620161581014863509239502904803019097280807615817970292126469244406493107854536137182036323),(18, 10683968580411544383726142646162380205072933318899322570375128867918659764457958389431062677609024066723375203032568110030913721258677819321641443979566352089),(18, 979083876505497990242045118515825239705300200680940388783687154100014506732749746338326704699069259167838928855140803496899192792425406363865135735316502963286464338827930596157158848243479709401),(18, 92905067752537270290610900448055024655382453395152115738840667170684765355852037908082217870507760432373311806379145497091999024457281365316165060405866340671161795652187157564890863714063478854146346189795426898647219429800299049453)],215809⟩,⟨#[(12, 15248461163767401825446134548),(17, 72089909231459780552325774312800807),(15, 1185461499145906767349265401016281481),(17, 67468138519042557737484240405363568902203),(15, 686985788389666033078705680906630616),(15, 814809434645438513994053612175246808)],#[(1, 0),(12, 15248461163767401825446134548),(17, 348119439299130881597285615572083453085198035563815505184072168700879242555),(17, 8810362991906606327625583678554155713104484709930002054301397696421669771562782708928538042420988906562251747012),(18, 6888552313451777117368003022722693573855380554853113221707549855574405597737401471232593328051668330253348492036992684431811069310463931157579605824389443327),(18, 661467544324394795465505572963322732864153128248560498797929134253559219853031964322612868569490875876368177162579682346339928207812059139008929408442234222490134272036944386028944813066282018007),(18, 63884716011358738906389038146244578244504500849110279557557524437266496815281495065990897173035841170337823225974103045831903894358544113946862019557284817201566114509287233702176678569072779975147969896603084522208521101735544187567)],233373⟩⟩
private noncomputable def Dbe5a86006f1bBand3 : Band 8 := ⟨9,768,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(14, 297123744422654741262651883520),(10, 790996385880665573294080),(15, 737612617722678574257060720308585302),(16, 171369139839249669272938149749069281595),(17, 46697510723828242026235133633370713566720),(13, 17652405990189880975734958523327)],#[(1, 0),(14, 297123744422654741262651883520),(14, 67388800215326659562301667204778859820598316916406875733360640),(16, 2639192306156950690861941870773027025037605746220626694715650059438090333547053939108348622650421703738198),(17, 10117882218543056565144044680403202642840881428892120419168240118046054621332694990840070139558351633233014585826715615056474548085896745129542319249),(18, 544104568870098376193531383166516910661255224498291732096289091797904719278355200311587034164016221021577915211797555699668096145718247794481993306415294623673608369185223840046723086760582425233),(18, 48989432329497779749208194945606525772643810276512653919463241689623030553715847397402592928957939021689839418965220152624988212080569701399288281378967841474834569866320957928903582278948423838738497807394397577313990091716958465616)],148251⟩,⟨#[(15, 27059719167529436350956837076992),(14, 3370242638764316261817188641409064),(13, 2182679776261684858332818787),(15, 1287728919284498740044755714655157248),(17, 52142024401606262178799029102526373632630),(13, 15213664112797680888785154342912)],#[(1, 0),(15, 27059719167529436350956837076992),(15, 17499927157065759272275383775967462499900897250866323761178243041320),(16, 1488659753055062971801936630706943822688829985988602196091177748860308126459968786582941494156219630032267),(17, 8268436874399005718012950787786378231772992425208610168497628383155523292606926655320998118005488479330316971433395216938511677893434321278072426891),(18, 538370418107704970355738341537625128020326606025428825487222623366820654406729515950892802976649806566854848059986558977431702480745307296563695580253826355344642149427330802280951959923572190209),(18, 48128276060541012940998888525395202677900341650800220979885027567537934736234425367550706727548935525788848679987940256477705308252559142087776664389104778736402972400270965579866035164275404620750408940481646988062007527287135513601)],155287⟩⟩
private noncomputable def Dbe5a86006f1bBand4 : Band 8 := ⟨10,512,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(15, 788471750781281413903615841997278189),(14, 5092566130818945235442214026267884),(12, 26668995281004398722159416674),(14, 3569748301474525519901583181097984)],#[(1, 0),(15, 788471750781281413903615841997278189),(16, 957250916483208076682106173107867179870853760682545176620538504342427865),(16, 5163254010810090011368237306368772447908027300636311640753891358028620588105244447292694828631764840898107),(16, 34996383897924276683945613321623558895626041953672106675879699737945484318523573070143153625125875411346675713391520301997004723232459885115)],48149⟩,⟨#[(14, 3101832853748250056079981277816379),(15, 941804792522332336058966999968570033),(15, 679803865664936162882178229396439040),(15, 456928852490205245678193182855155023)],#[(1, 0),(14, 3101832853748250056079981277816379),(16, 889800070503037784313233240169511186784841688227867147829670858180100332),(16, 6965994555552411592694632369211863390684269617606639560434764066975716626615880334336797817663728092479724),(17, 11906831527479481835197168883907712652153795599352283101755165105647619656930109546037691910858094338115546464636763641698229896334721860550789090875)],69553⟩⟩
private noncomputable def Dbe5a86006f1bBand5 : Band 8 := ⟨11,1280,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(17, 607503525788977230582967797534425088),(14, 4318832268982036735883197337761083),(13, 1238091173461828251980660736),(13, 18918199962296740501387474902489),(13, 13456408227056563640051131970875)],#[(1, 0),(17, 607503525788977230582967797534425088),(18, 98622358754885633221956664858971095266199186086967545910446616583605394086835515),(18, 8389862417109605356743001044891384255390408521302020120184376065017492792820872714842799914277286725530540384061240635),(18, 1113923729133507966055303093414360982484996699707106969837884594244415835386601073946446205356746549420377480760643442257842633896506984210109585373755626260),(18, 118977931394648882425958767930849448857822159829291378777830175421342647422330574332834119302597977983520213312532627689999639275203067888856538334906790327746739453405819532261146715010310629455)],153423⟩,⟨#[(17, 607503525788977230582967797534425088),(13, 18333653823463366511341770480876),(13, 1857136750968244441209372672),(1, 0),(10, 837039459868959641900741)],#[(1, 0),(17, 607503525788977230582967797534425088),(18, 53586301248221540262630897566335707284244256551618428548520302206002742252543212),(18, 4558618355839164435643531470993916939422080606513333326482425853150993963638032783763835488375469960385525702051503340),(18, 387804361003546943441572695794828046582289199951834114427157244295680488769532564435592398858383430287424344103860234633998497397039171060161591406855462124),(18, 36149713983335502805580418442927995398774053981813038950101639483840720150911225421064365797863274281136034332023812283634985927119492088519577449033931377062836676423903233211097950534404153265)],136881⟩⟩
private noncomputable def Dbe5a86006f1bBand6 : Band 8 := ⟨12,512,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-512)⟩,⟨#[],#[(1, 0)],(-25088)⟩⟩
private noncomputable def Dbe5a86006f1bBand7 : Band 8 := ⟨13,1536,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(18, 40873924397937400635945071942031114240),(14, 5042704938558440293996346944912935),(14, 3245383619079811124824584759552000),(13, 15211807429435405240957629634560)],#[(1, 0),(18, 40873924397937400635945071942031114240),(18, 115151912166288618898264422456122953383640601373557948528364086892394764635487783),(18, 16100386347445080005834214868196910738674695091573661989187947195168094891031578485056928449946921554371377898987480615),(18, 1691458011507326667988140122887970502039108027169602349166662409894907663323428246282984732266584551588607005746411534461353399779664145038285505066514021927)],164391⟩,⟨#[(18, 40873924397937400635945071942031114240),(14, 3644669174118750472131814736211180),(14, 3245383619079811124824584759552000),(12, 48763234766912266460307757529)],#[(1, 0),(18, 40873924397937400635945071942031114240),(18, 83229358789798933209113537106964236303710793534826636189707976861926293280664812),(18, 13384715842167103436516070890552722886608186484589662579730123025320722307003899291469991727118472965608811072014275820),(18, 1270681684071619298726595156821206078746915268245264749771865528566040183089992535829128293963260595620394247322809475940086472556051662413228038391525039813)],156357⟩⟩
private noncomputable def Dbe5a86006f1bBand8 : Band 8 := ⟨14,768,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(16, 243396343167402934568825726743552),(16, 730181601295280466498132822248448),(16, 243396343167402934606715928228864)],#[(1, 0),(16, 243396343167402934568825726743552),(17, 31058174500445588328351074939710589216231740099743704198333316810768384),(18, 21644278531302157929610348424989761331235807922876257756170056888997295452396731922004178205689935599637341811712)],55296⟩,⟨#[(16, 21268215840027915121156068454931946496),(16, 243396343167404664041749799291904),(16, 243396343167404664041749799291904)],#[(1, 0),(16, 21268215840027915121156068454931946496),(17, 1809275550708563866158711122158412733462865945956878094120597972509201115136),(18, 2521745231014220601989997271917266271975578310630986928807697353163519361715336649546441859435054334485261025810740224)],56320⟩⟩
private noncomputable def Dbe5a86006f1bBand9 : Band 8 := ⟨15,1024,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(14, 79231696808298999566954153905),(14, 2820932444047699980424456406149750)],#[(1, 0),(14, 79231696808298999566954153905),(15, 14647288750874520189182053677233479710156850687161864995674818589223)],10870⟩,⟨#[(14, 79232535028421771936266273477),(14, 3220583688219868590411171097340535)],#[(1, 0),(14, 79232535028421771936266273477),(15, 16722333324079475323305045858938424323173463121475082190349995486524)],10871⟩⟩
private noncomputable def Dbe5a86006f1bBand10 : Band 8 := ⟨16,1024,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(17, 28157745329432024886824753624064276),(17, 28157745329431729736667757277683988),(17, 28157745329431729736667757277683988)],#[(1, 0),(17, 28157745329432024886824753624064276),(18, 153303468740906295145995159502166125567288851036337109615784652579149070888),(18, 13041616800086424010607317906116854493954572316141617421759910550991439518134555490317314901287357717983507211068)],75461⟩,⟨#[(17, 43923291678224773558030553127129618317312),(17, 43922627059156240013259805792482728345600),(17, 43922627059156240536261893770295935762432)],#[(1, 0),(17, 43923291678224773558030553127129618317312),(18, 956554570834507846854767762978058034206706130235495320076079256872701739011145728),(18, 122061699564082977822974275189850924622200412568866299465141050345808788999659995645983016470312871556446032903855407104)],66088⟩⟩
private noncomputable def Dbe5a86006f1bBand11 : Band 8 := ⟨17,2048,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(18, 40873924397937400635945071942031114240),(15, 34227610746405404498051979018240),(14, 198082496281771791969209548800)],#[(1, 0),(18, 40873924397937400635945071942031114240),(18, 3477171199516035573547234865428348420228000091160676660647588808022160310272),(18, 295805011490298820778437372140685616535857745764985618281705112650096545851962829380744662986985333541746769920000)],167936⟩,⟨#[(18, 40873924397937400635945071942031114240),(15, 34227610746405404498051979018240),(14, 198082496281771791969209548800)],#[(1, 0),(18, 40873924397937400635945071942031114240),(18, 3477171199516035573547234865428348420228000091160676660647588808022160310272),(18, 295805011490298820778437372140685616535857745764985618281705112650096545851962829380744662986985333541746769920000)],167936⟩⟩
private noncomputable def Dbe5a86006f1bBand12 : Band 8 := ⟨18,768,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(16, 191410291733946988854131048920851026590),(16, 223312250418043211016420437233808321182)],#[(1, 0),(16, 191410291733946988854131048920851026590),(17, 35280609243148937946544691511522121181413859696935591202575737744865980071228)],10142⟩,⟨#[(16, 95704902474344430489164309463702736896),(16, 95705876037433046005056940581159211008)],#[(1, 0),(16, 95704902474344430489164309463702736896),(17, 16283386781063709577237371495714997874884141039580521450580821755324266520576)],17664⟩⟩
private noncomputable def Dbe5a86006f1bBand13 : Band 8 := ⟨19,2304,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(17, 545195329656423444753672952526929920),(14, 178274246653594612772288593920),(1, 0)],#[(1, 0),(17, 545195329656423444753672952526929920),(17, 362344684629716194556660743233598812491377216760435278292286415482912768),(17, 240819349466837534568884220904980868130338828775341010420582007428740482485417996936892120823509923640901632)],114432⟩,⟨#[(17, 545195329656423444753672952526929920),(15, 22818407156005876118766974140416),(12, 39623752664265687319969794048)],#[(1, 0),(17, 545195329656423444753672952526929920),(17, 362344921584180267902687274322866310615405690106868698093306458612432896),(17, 601472307729279656300495166959150784042579767063090927512477611572547974313590140686356334883906100728975853568)],125696⟩⟩
private noncomputable def Dbe5a86006f1bBand14 : Band 8 := ⟨20,1024,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(16, 188954460106691855430738603335638630400),(16, 188954822100166383104497068237947715584)],#[(1, 0),(16, 188954460106691855430738603335638630400),(17, 32148871226704930130292363479583346383533071576306549919063813824887100899328)],35367⟩,⟨#[(16, 151839635118252118362307514164641316864),(16, 151840004876086572433971063234257534976)],#[(1, 0),(16, 151839635118252118362307514164641316864),(17, 25834123849064353531610232191114770467319662759966554404703903911277936869376)],28219⟩⟩
private noncomputable def Dbe5a86006f1bBand15 : Band 8 := ⟨21,1536,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(16, 147239929980974031687597672604031291392),(16, 147240187872578129205014117477848748032)],#[(1, 0),(16, 147239929980974031687597672604031291392),(17, 25051431348814954428983282688024347387251388893433791700594117488728334213120)],26821⟩,⟨#[(17, 21045080127836400823935349956834874171392),(17, 21045147227474498835888219499499888910336)],#[(1, 0),(17, 21045080127836400823935349956834874171392),(18, 458321226758806429510772631632005753947415102356135433459293048870267283373703168)],30129⟩⟩
private noncomputable def Dbe5a86006f1bBand16 : Band 8 := ⟨22,1280,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(14, 573928815298828378669248464340755),(14, 3245284577832039196328072596219904)],#[(1, 0),(14, 573928815298828378669248464340755),(15, 19830489663992190937069213935738861771228374390218659357277620383507)],12051⟩,⟨#[(14, 85327194012134942099065798656),(14, 3245284577832039196328072494278656)],#[(1, 0),(14, 85327194012134942099065798656),(15, 16850702417049440420389647928906040499897531209167085787378540881920)],10240⟩⟩
private noncomputable def Dbe5a86006f1bBand17 : Band 8 := ⟨23,2816,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(18, 45858554735258897045328647900857783296),(16, 148876699618471521879903181881275842560)],#[(1, 0),(18, 45858554735258897045328647900857783296),(18, 207504116678162393167176727477713441532358687302744041908506850680228612694758400)],181248⟩,⟨#[(18, 45858554735258897045328647900857630720),(16, 3164090560944114676791129877250048)],#[(1, 0),(18, 45858554735258897045328647900857630720),(18, 3901217406750251957869024864377831803784069130350872505621658470091864408064)],181248⟩⟩
private noncomputable def Dbe5a86006f1bBand18 : Band 8 := ⟨24,1024,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-4096)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def Dbe5a86006f1bBand19 : Band 8 := ⟨25,2560,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(15, 12677279733696889791860296384512),(15, 830780173871579425369492437763903488)],#[(1, 0),(15, 12677279733696889791860296384512),(16, 552152345475358947862226528047670986697572901938848535060976504359899136)],20480⟩,⟨#[(15, 12677279733696889791860296384512),(15, 830780173871579425369492437763903488)],#[(1, 0),(15, 12677279733696889791860296384512),(16, 552152345475358947862226528047670986697572901938848535060976504359899136)],20480⟩⟩
private noncomputable def Dbe5a86006f1bBand20 : Band 8 := ⟨26,1536,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(14, 249727174290401996448210029445908),(14, 3320060722317696849386647429589228)],#[(1, 0),(14, 249727174290401996448210029445908),(15, 18535489428910121369607612507568868200825410672415470217533054790656)],11264⟩,⟨#[(14, 118847358849218884455599112192),(14, 3320095771495059116715680397469932)],#[(1, 0),(14, 118847358849218884455599112192),(15, 17239140368637865393970087986860625498064636535460073211740214274284)],10476⟩⟩
private noncomputable def Dbe5a86006f1bBand21 : Band 8 := ⟨27,2304,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(16, 730193235378373306927530529014705),(16, 155828211544008997052564779479464261868)],#[(1, 0),(16, 730193235378373306927530529014705),(17, 13256344011329494235933969740487615442975330049340937536547381650281093725341)],47340⟩,⟨#[(15, 138983652614657007317463467066130432),(15, 1028906064891679873260704175474365874)],#[(1, 0),(15, 138983652614657007317463467066130432),(16, 776190150611642637196671962499177704847527812497841425417975033287038386)],25364⟩⟩
private noncomputable def Dbe5a86006f1bBand22 : Band 8 := ⟨28,1536,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(16, 279344154375439647435890705219321462784),(16, 279344447652861586622100871759414689792)],#[(1, 0),(16, 279344154375439647435890705219321462784),(17, 47527656996791589377675373780085237679510032191292868689223999848083917635584)],53799⟩,⟨#[(16, 291208733736305310772752373123683188736),(16, 291208733721449803624277814791544766464)],#[(1, 0),(16, 291208733736305310772752373123683188736),(17, 49546282693572606340135909846657064181887253098270729492963944273225994731520)],56084⟩⟩
private noncomputable def Dbe5a86006f1bBand23 : Band 8 := ⟨29,3584,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(17, 514041786195746696990576822014006272),(16, 212678588711040599909757845032174377984)],#[(1, 0),(17, 514041786195746696990576822014006272),(18, 296431677931685403075371622174104225247083772789859591727088450197276782716104704)],128000⟩,⟨#[(17, 514041865423909211254879231185780736),(15, 955415581427612984801417304140176384)],#[(1, 0),(17, 514041865423909211254879231185780736),(18, 170449404257466158940543366956879404569361338719959020059753977686982149227437056)],128000⟩⟩
private noncomputable def Dbe5a86006f1bBand24 : Band 8 := ⟨31,3840,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(17, 451733867364179581172524847399510016),(16, 239263473149006395912416914616814181376)],#[(1, 0),(17, 451733867364179581172524847399510016),(18, 333484948600323970051061887957725504593581563554921061200904974745237477447023616)],119808⟩,⟨#[(17, 451733867364179581172524847399436288),(16, 207362001250168414962725545170085911552)],#[(1, 0),(17, 451733867364179581172524847399436288),(18, 289020616715229291095237122728345125042060371348533124110464357088920533853051904)],119808⟩⟩
private noncomputable def Dbe5a86006f1bBand25 : Band 8 := ⟨32,2048,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(16, 309818315706158601768974849159727480832),(16, 309818315706158433940497266550226878464)],#[(1, 0),(16, 309818315706158601768974849159727480832),(17, 52712501302125971076029861533953363534025183427726562230502957027220557266944)],59668⟩,⟨#[(17, 41539103171852398295574066616542917),(17, 41539103171852368497507131742824133)],#[(1, 0),(17, 41539103171852398295574066616542917),(18, 226158406911690283703218781163361082257716180114613594895447206515961908618)],75461⟩⟩
private noncomputable def data : Array (Band 8) := #[Dbe5a86006f1bBand0,Dbe5a86006f1bBand1,Dbe5a86006f1bBand2,Dbe5a86006f1bBand3,Dbe5a86006f1bBand4,Dbe5a86006f1bBand5,Dbe5a86006f1bBand6,Dbe5a86006f1bBand7,Dbe5a86006f1bBand8,Dbe5a86006f1bBand9,Dbe5a86006f1bBand10,Dbe5a86006f1bBand11,Dbe5a86006f1bBand12,Dbe5a86006f1bBand13,Dbe5a86006f1bBand14,Dbe5a86006f1bBand15,Dbe5a86006f1bBand16,Dbe5a86006f1bBand17,Dbe5a86006f1bBand18,Dbe5a86006f1bBand19,Dbe5a86006f1bBand20,Dbe5a86006f1bBand21,Dbe5a86006f1bBand22,Dbe5a86006f1bBand23,Dbe5a86006f1bBand24,Dbe5a86006f1bBand25]
private noncomputable def bank (j : J) := data[j.val]?.getD Dbe5a86006f1bBand0

private noncomputable def test := oneRow pins free more 128 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m17 : ([2,5] : List ℕ).contains (ix (q 17)) = false) (m55 : ([1,6] : List ℕ).contains (ix (q 55)) = false) :
    siteScore q ≤ 137608 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,59} : Finset I) := by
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 128 * parityCharge 8 (bank j).d)) -
        128 * (∑ d ∈ range (64+1), parityCharge 8 d) < 128 * (4*((137608:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e17 : i = 17
    · subst i; unfold more; rw [m17]; simp
    by_cases e55 : i = 55
    · subst i; unfold more; rw [m55]; simp
    simp [more,e17,e55]
  apply account q 128 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dbe5a86006f1b

namespace TileEight.Pack.D49f47b20ceb8
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 27
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[1451180,1492140,1504940,1558266,1512620,1670429,1306510,1676300,1588941,1704077,1266573,1559040,1243533,1667046,1841869,1743228,1243533,1618432,1306509,2035507,1832723,1688859,1193358,2443776,1617069,1692074,1702742,1996597,1390365,3487232,1410052,1945024,1655581,1554829,1699469,3386880,1451180,1609614,1641357,2165754,1451180,2576384,1451180,1911643,2075670,1530253,1451180,3637760,1306509,1945320,1646877,1922294,1451180,1949473,1690252,2082186,1684212,1615021,1451180,4440576,1451180,1623213,2101426,1950630]
private noncomputable def cols : Array ℤ := #[0,(-8778),0,(-661277),(-661277),(-465646),(-6627),0,0,(-660652),(-988332),(-1133740),(-1133740),(-988332),(-661092),10710,(-467879),(-988332),(-1254572),(-1369260),(-1369260),(-1254572),(-986284),(-464107),(-661277),(-1133740),(-1369260),(-1434796),(-1434796),(-1369260),(-1133740),(-661277),(-661277),(-1133740),(-1369260),(-1434796),(-1434796),(-1369260),(-1133509),(-661277),(-467186),(-988332),(-1254572),(-1369260),(-1369260),(-1254572),(-988332),0,0,(-659660),(-988332),(-1133740),(-1133740),(-988332),(-660100),3477,0,(-1608),(-465646),(-661277),(-661277),(-464030),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,some (0,2),none,none,none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 55 || !([1,6] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[],#[1],#[2],#[0,3],#[4],#[5],#[6],#[],#[8],#[2,9],#[10],#[0,3,11],#[12],#[],#[14],#[0,5,15],#[2,16],#[6,17],#[18],#[],#[20],#[8,21],#[4,22],#[0,2,9,23],#[24],#[],#[25],#[0,3,11,26],#[6],#[12],#[2],#[],#[],#[14],#[8],#[0,3,5,15],#[],#[],#[],#[0,6,17],#[4,10],#[18],#[],#[],#[2],#[5,20],#[12],#[0,8,21],#[],#[1,4,13,22],#[6],#[0,2,3,9,23],#[14],#[24],#[],#[],#[],#[25],#[2,4,16],#[0,3,11,26]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def D49f47b20ceb8Band0 : Band 8 := ⟨4,256,(-76),(-84),#[3,7,15,19,27,31,39,43,51,55,63],{11,23,35,47,59},(4, 77677193193329543963558890758428656660203801332854802053510884590601958525883),⟨#[(11, 16987589940957447661130),(11, 16987589940957447661130),(11, 16987589940957447661130),(11, 16987589940957447661130),(11, 16987589940957447661130),(11, 16987589940957447661130),(11, 16987589940957447661130),(11, 16987589940957447661130),(11, 16987589940957447661130),(11, 16987589940957447661130),(11, 16987589940957447661130)],#[(1, 0),(11, 16987589940957447661130),(12, 21019348137363647404808557220504538113116892490900),(13, 426218939400418534588614769938857951992805701593409457504286935988500277374161630),(13, 1055266981171054470836514455024335082436475355585935173294151839619018281767804209198717955842866099884939560),(13, 2612714496254919636954087076782771169265791258897327125924535260994279598927675642154705005683783392060455895599341417592707818340851570),(14, 14223234266369490515169224830664301798151696362710590980688739460860619717933882155285450530755805843454653525033785060356841428624356417246087742613431293127231997512250664380),(14, 4507522863737501179302371568499559976750375085285863092394743510583116384084842715887035331988962837038514479401959307769805798844072962653959839415952843138206046230630507049741527233035263014717402655750),(14, 1428491015939827714466718617586101469109438033734321936032409959113457843093791970588202085971330830138286989587956070461121967727796734153139922428307052943312619199661057930427913862815023088020982861419147256061757332141165308981840),(14, 452706873444188953937932233349565359605375954293468163016172178051968017310164570218281117348124456442294104022367449515913530727278286223010321498852331180217531044630373167978239774883842841985072562253236491728866570734441707474595499625253077809487198817171610),(14, 143468534962242803188100791347115807275129368844242890642238608801938980945911431990531647537588827589802699621890025900709821255570831989473173928071462067958789537092806771782591890731552604866503024647836187548300783236302503366185542103701555854566122611914987226208563319227780236174147300),(15, 3435179224867400886903245898540390688641204327024982210470810843426542177819769263928016204749242788047370477745797835873034402388512835301607971714457313567222650659286597809111899398079812285516847670321240267163811359689623654498970974032449417380577254751940131112538277184912371318838419126597934632530194392270868637369342548231157958591790)],8970⟩,⟨#[(12, 2541874165771367961185974),(12, 2541874165771367961185974),(12, 2541874165771367961185974),(12, 2541874165771367961185974),(12, 2541874165771367961185974),(12, 2541874165771367961185974),(12, 2541874165771367961185974),(12, 2541874165771367961185974),(12, 2541874165771367961185974),(12, 2541874165771367961185974),(12, 2541874165771367961185974)],#[(1, 0),(12, 2541874165771367961185974),(13, 402677698997362670305026246942422598068843777486380396),(14, 1045283458201851694897067472275759634305663155717572069211327282226595828381603277712418),(14, 331263550799554160051774328275853096452846751690687510190277054058901693497131379386023769695324124759424515368270552),(15, 1803460239375177002871911026907335002214543307025703460316021935036077614936514984718373631979419287443467013116341058790978700387677785986898389011405621646),(15, 73157038557814060923279279350590385860110786129869733730192656222618623254950719961448077540287253208205202342527470415490209955156418230800585200666881486348020059809466763199263276357700),(15, 2967602042839446916580885599287133383171008989948626327414525776724643054262839093192768251751611379107992643235968878358634203207827738888380297957472261817392647667985053789148017065782118045313598294748983838878230266),(15, 120380240347006228018865610699806900666634031593621467119356974000726456372412908043666980875982616630820191274880514050778157030262088073358286960334198650851685091743070968359093001886801960864109919525730172487652794870459591911808773857240985335216),(16, 22519110296363534988074340195463339389302827598995603985599097824238962588930738136678811495182276567335840906802170233259692899144752869569817395699189223196802836565107353093225480127701586254611084414102829521429522045884356167791465727769622939136377097766587695309171333608862369920054733101106278),(16, 116925905648807673900772255860217534080094349568846012368469177999290960484688929189601809122458076634434092066532648000983827563931631151312749327524045740136322322907601860868513575376114568900789678047124640942465184981007148931188150312954748738301701066446637807192521259954165640218079240850007331796943878879863347231038109815580),(16, 607114012581643741473200760874554880731579820719697337099473269488656201103389280432943881434932987264031164771114124643790076752617124166801362156931502069220944724097072031467798278056718371122788064377778696908035284248762264431800395406299796807979769442889500720748986114664690591545630594609439780890583158809289587423005703501382797795751999139059300673368138194)],18830⟩⟩
private noncomputable def D49f47b20ceb8Band1 : Band 8 := ⟨6,256,(-18),(-24),#[5,53],{11,17,23,29,35,41,47,59},(2, 226854830150987227702234709165506994858),⟨#[(13, 2536969683960649702215116784640),(14, 324597784238866417326577697169808)],#[(1, 0),(13, 2536969683960649702215116784640),(14, 205728187866397411103348009605372589506947352440919883801699728)],5520⟩,⟨#[(15, 83078017387158651021635239599409152),(15, 83078017387158651021635239599432704)],#[(1, 0),(15, 83078017387158651021635239599409152),(16, 110429205309004841887391954529388324749966273923194420911010430551354368)],2048⟩⟩
private noncomputable def D49f47b20ceb8Band2 : Band 8 := ⟨7,768,(-61),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(17, 557603188395906965673615639606853632),(16, 180944811796029153772539082558283382784),(15, 844848433963039428550777264889775084),(16, 216314387813822644416841834162808016540),(14, 3894441140318940088775125730603008),(17, 557608259036993799969046756356784128),(17, 70405753818168830180929752602143478874578),(16, 200607409743084728163579676422222615789)],#[(1, 0),(17, 557603188395906965673615639606853632),(18, 252199168280897245402224848482837705572921921336049711068742773590274044214378496),(18, 34277056128004215910221862492661170039709099888360753137962821156654073636141614838505775462680118078944404441832113132),(18, 5097889014541641440579960154524901571511804155789368576075117886885967415726991178286071759945689273072453709968040431985643878824063680422325059698594484872),(18, 488429931306340093810766628248915527043840596900321763862888551656896903238228517080695513748246483947360869947731450373878115459810603942301786176130694969949368820756758308030540262430578918024),(19, 182742634748008514865072312354430308497010298786284106617201192086169113339795743419764096738474582062453793125657713886070227819839748622058610515146821418287564028505360023001221116136037682445628175044426947670136801144461728889697970453299848),(19, 3912815271197871099765160052975072087506389680124995592152066251561717385371273394451139966758478166335629739477993345818039978672852054378528538151673590631431982040595950056161048735110574653021079988291377512947503764842048244386076595957769760461165358406786834371046940766792500314),(19, 50243334138294856060096270503745391188338508689605075852521680403922045451804920392879808916359636568466199932716091405570958505821581737829442955109454871293895546694718827100649620815252631549580241692257825993556224184321490732981692358851172728793903059237091603455954230413332877431305127700995116337485277955845221210439)],495823⟩,⟨#[(17, 557603188395906965673615639606853632),(16, 298577202172914833199805046580341374976),(15, 1229922287660071331938872815739961344),(16, 176919830422962618402297533568611091737),(14, 3777825795935686552013731877367440),(17, 557608259036993799969046756356784128),(17, 56548448825480578495304511666779451896924),(16, 215821112084892473514031489244101026123)],#[(1, 0),(17, 557603188395906965673615639606853632),(18, 416154155072816578917438561805757275255883515347990146713362690771807948873924608),(18, 54068636207969585276138886432202362343877732749579942093212864633427163712430939158364966376728185946557435198989664256),(18, 6384205494719908594377747686014713759618418881074644225630924832860208281438900129595324858469811861469328795119553120497053942999070071145991494666452763929),(18, 596218002075795047102625787236592344917265534557294781230274173352938188307884279647240816176554171533471762105011857225253260322596043819988098586663337244070692827553194478334524056814923854761),(19, 223070862958056813570901512823524091720353017453563316192967071753648391821334446099055013672243324573724445092216884440112552278977381673156468679764805826027358107776091577942279277419213527620482505304418903178276421036461043097358519889343401),(19, 3973479577678957996125072996545968537774754984201700031997651457104716698449198195402482350902738448157250845119215160872943723142613439704054849605903727063676368095878379027193116378736346704931668088299301538968672602655571900756244300198815177835944723775546513061767263902159726597),(19, 51483050304373068026932053006032429312226694214272419792698850133613776541791766601786434145864682569764784968493602630326596841716236478893214676243465279721268034503135280552959513542437564491447633220836060085675775538109859641716034107066994449700783611470881585002414948843690133842851127042170219688026731809140079987024)],479631⟩⟩
private noncomputable def D49f47b20ceb8Band3 : Band 8 := ⟨8,512,(-44),(-42),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(13, 4004455631802503485706977689600),(17, 47352773705539467611108974061912864587776),(15, 1138883412055179227569096292141351045),(17, 64105161945558877946709705756846795606944),(14, 3956478074353011314217227107958784),(15, 1250156106913962672818219699740035900)],#[(1, 0),(13, 4004455631802503485706977689600),(17, 32185578627077618914586972599479616447902120044255180621195013320925546807296),(17, 29632965593559407795518492517591648234233051676390142323891469344748130155227052688183380261864186809444783505541),(18, 10338402398232568899710708629187578705033143288997037245939300982112262399367507061622464074092505764269437717413307448101507834293908415809964790565065559077),(18, 935116788807918278966742606505740625184757071406693008176917254110092213597513262952557383899583251083057709934235704321005785502999189872741380864331358780981249000998095357979422501178911853605),(18, 91232014021051431529510548495792724989691508278060287735413682356335329088343414118531820757074407747345623562275335938211974708566204238749862666547399386036407473346468719119906084334847046997738669518445694221241557468017679783777)],218011⟩,⟨#[(13, 9340759476926337193034482434048),(16, 1723082769375389418503124191341833),(15, 1293854392681449771752691754216454774),(17, 66560935087856388203992160654992675129141),(17, 59630952061816808190673982597994581939290),(15, 826817376309131999989407540249054589)],#[(1, 0),(13, 9340759476926337193034482434048),(17, 1666222785023049332070267330673495856086487858218441165840400947685912145161),(17, 10470812133433675023891485297293886903270379731935989971779127770935350454512012801844175593390366697783702546303),(18, 7113292580966027046695684960795759312342899721777503345557481212601855634467652919072003132408394598153693413784187211319451193553428014297840915743184694964),(19, 34527707960430890373914571280272130648559389228125341289210042954957747038242815344546955404935880282955555813397458346704035755367262818318129910004418117699374682465828555322021851949220849066776894636814),(19, 409950378400766026009829538346839037980473199338130277645734229602164557514358619664435438044473278310816817958164206437394936446976843736630326596099578146046688869317234613461309706827488002712207789910844595654703487544536026107513571741814923)],308034⟩⟩
private noncomputable def D49f47b20ceb8Band4 : Band 8 := ⟨9,768,(-35),(-45),#[8,26,44,53,62],{17,35},(3, 4385564380627853433569030276430552507294570794073065970541),⟨#[(15, 124928729211353405016272462986838016),(14, 1860741178045123796335886794515921),(16, 177054669955319102123643686426007870805),(18, 12698712583640375693308949251489835797077933),(14, 3894341486144892144929632080672802)],#[(1, 0),(15, 124928729211353405016272462986838016),(16, 241303790928277358900534434525648016114815653423940116098612125509887441),(17, 12637944373574337251400979189552330770682993835877826415359351311556943457080941116904201851356523681105073324838),(18, 10072710676033570715707432236818217276520291201564866021484748796692467187378157515505465255719365949923692363826671703507991328174418429961961264473111732947),(19, 31323678818178775062910549015372482026404128478711785164145589958378482610658324537256728323306312734778548229040522328926136195016175479501495662640131118590230109995268643354228497177868914084543390243573)],257303⟩,⟨#[(15, 32352206882549873829154950287458304),(17, 86252262978109597954716720033532806),(16, 171904020414914317755906109461704647314),(18, 11169726232655343349131152143810956230271522),(12, 1506802779807836204692908)],#[(1, 0),(15, 32352206882549873829154950287458304),(17, 352104291393590223058941519341835177542717754737455781154035422542032636806),(18, 20873332359194118841643049077140832056744480399843763479869743042125574656753020059532436348375741500354641541558578712),(19, 2322611309940566945096133186782300896096664038862637942786255042812220250247946600447858099910007383842149620983281214760443777006380750165060216122686547294827073594),(19, 25290997567485360974656823871204310171772936412600842107945910286893243700243603487361387398653198940184700690630095829677162096810687312255977980659360644000145545253635885698012526695017572609950857057766)],285067⟩⟩
private noncomputable def D49f47b20ceb8Band5 : Band 8 := ⟨10,512,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(15, 657169125531415118952144619423416136),(15, 999446586001081815272815059770811031),(12, 53030726423044118517701925557),(15, 775156373100048340256245091398437541)],#[(1, 0),(15, 657169125531415118952144619423416136),(16, 1101006769621131461079939531484958268644790723822690372133759564176122335),(16, 6100457450005872566268703691553227316500584166931009574149694881092778530166705307336744570287837495979156),(16, 45564759170952151951659034507663862687027182718908280133822543245567714978461003924703216498409061945064233275573461954371778582817558083385)],62689⟩,⟨#[(15, 740246418723651968545874667899963208),(15, 1014749142979834378553575554831854376),(12, 9671406556917033406038016),(15, 858255670838174954602518350417418593)],#[(1, 0),(15, 740246418723651968545874667899963208),(16, 1166384976002295414983181563082704451683388685743421284759365321323147888),(16, 6056226583921056218588922859818320408437690765700019798722505992183839703361559253157906745961767995732592),(17, 12569039043446394083619253483687178352735707118754734434143911812298896261212855385684348727072963898044310470092661366711331508659987411482284575697)],66144⟩⟩
private noncomputable def D49f47b20ceb8Band6 : Band 8 := ⟨11,1280,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(17, 619916455168943118276848268349538304),(14, 3953092747070544012759501944811705),(13, 1238091173461828251980660736),(12, 58672210005211268710152539097),(13, 10600180742816729129435319505081)],#[(1, 0),(17, 619916455168943118276848268349538304),(18, 90270890042219568240252186150813231575538932145039172285128536692992975671931065),(18, 7679398031906562475795948098188884471139820155380440484033205684468435608997131812379803440941566558506087106937630905),(18, 812142640097440566661206512037021400301190996799091908886037234512903286678048677863516614900165118405456863362712612520840568227436170898073681347117333650),(18, 88163559251761127869236386638367585476769784117198565993349361532402328651706915223665476641575764007821894079465029930792583844239084097811200945454642325051549767726433154366053074768134688075)],148955⟩,⟨#[(17, 619916375940780604012475490433499136),(14, 3777829355013299497482022222573200),(13, 2287264610729782643002564608),(12, 52122263690442655529238006406),(12, 68567665743241013604477177304)],#[(1, 0),(17, 619916375940780604012475490433499136),(18, 86268810691017989819655688168521157066799217752526755468662997425741783747276432),(18, 7338938773397935485286326787801341017217221306434122749409474365739878613866689682097486841515449022902537125269352080),(18, 765424631129131164607973771108179937224198232024848106309372487438458697636491666499016560369215065543951456806645661136044264551738862386397675518181259542),(18, 80905508355630832906162910723688639174213051464603502527546499268032120529144532080380066887608074929874702853313177027102732707269660732578345630802422154003915338699634239691288108520240072430)],148749⟩⟩
private noncomputable def D49f47b20ceb8Band7 : Band 8 := ⟨12,512,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-512)⟩,⟨#[],#[(1, 0)],(-25088)⟩⟩
private noncomputable def D49f47b20ceb8Band8 : Band 8 := ⟨13,1536,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(18, 41668348847782005830970631502073692160),(14, 5043953459116499229753937461181995),(14, 1749583456657536998671567454213520),(11, 189742885827499032773606631)],#[(1, 0),(18, 41668348847782005830970631502073692160),(18, 115180927881184343993198023408405622384830690187765084568659604717535606868819499),(18, 13196945689333365255990482544568632887251039869476181011302052640366379016533788969171960874387013478293151110910464955),(18, 1188401912969712930958752635143681425893849853559901617593403713031206352683949046972212379773727082193503263664178758324360020523521055216208931851770288290)],163378⟩,⟨#[(18, 41668348847782005830970631502073692160),(14, 5075982797809815834871817778249360),(13, 13668526554993720997271361951120),(13, 13858315520040800659888440088029)],#[(1, 0),(18, 41668348847782005830970631502073692160),(18, 115911868232811063162230950050950403709943569487631750301192877697149598164860560),(18, 13259127217565755804005253894601068366348344701446319044006278185772572843612326884565279063958909261818191049396343840),(18, 1421101592182663851809991634570135357741201708796638639924657983795125322249934529098774816067159502647488685467495048153870895516389633639995491008134801917)],161677⟩⟩
private noncomputable def D49f47b20ceb8Band9 : Band 8 := ⟨14,768,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(16, 628267921305698215014927118812940441),(16, 503652798991811738942775426002487449),(16, 628267921305698215014927118812940441)],#[(1, 0),(16, 628267921305698215014927118812940441),(17, 96293572881711766382812905656356473684593273734560970139191665162047394098),(17, 99520034019898910917041244331835958018575888359902434333918796502813848799951547162452685992151111887382485451)],35090⟩,⟨#[(16, 243396343167404663977982330138081),(16, 243396343167406393461257529322977),(16, 243396343167404664041750367694305)],#[(1, 0),(16, 243396343167404663977982330138081),(17, 10352777491636403325339035115830352715772649539272782029608699753257922),(18, 7214777858772943616740552761495200801403479499449491510786554916004152648535789049948724620318538035205304666531)],60897⟩⟩
private noncomputable def D49f47b20ceb8Band10 : Band 8 := ⟨15,1024,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(14, 79235461774924720345858966496),(14, 3394240950653314923440621952544182)],#[(1, 0),(14, 79235461774924720345858966496),(15, 17624097344944432664226158250849775372048626411972328430850011771286)],11702⟩,⟨#[(14, 87743308969959344427644223488),(14, 3108389762743827991119067303257240)],#[(1, 0),(14, 87743308969959344427644223488),(15, 16139829028808437877392554799632176511489137575858845051825618166936)],9808⟩⟩
private noncomputable def D49f47b20ceb8Band11 : Band 8 := ⟨16,1024,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(17, 20769821265484127514786975570792448),(17, 20769821265484127514786975570792448),(17, 20769821265484127514786975570792448)],#[(1, 0),(17, 20769821265484127514786975570792448),(18, 113079937590630867738009101476291550866687883135695589685024156134974562304),(18, 9619777203652968769943172851088099513386153319236262661109087690536626353414934359576563949062155521557600088064)],69632⟩,⟨#[(16, 334662987228928890679235080611772301312),(16, 334663713909635471511739488596884783104),(16, 334663713909635471511739488596884783104)],#[(1, 0),(16, 334662987228928890679235080611772301312),(17, 56939709992781946866922695160774821510248008123068787250676275576468110704640),(18, 119043134795259676257662878149252491114226340699052166325691337533228882009314133965347207432270093125157240430848638976)],66694⟩⟩
private noncomputable def D49f47b20ceb8Band12 : Band 8 := ⟨17,2048,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(18, 41668348847782005830970631502073692160),(15, 37258180449404353614494403395584),(1, 0)],#[(1, 0),(18, 41668348847782005830970631502073692160),(18, 3544753615354755683079081862172334158234292603473048388256039762289410179072),(18, 301554287596117535267786713660100883372112369571159298101059845946169688565303612102675676225348751356928448266240)],162592⟩,⟨#[(18, 41668348847782005830970631502073692160),(15, 37258180451765464798335188074496),(14, 225628342580424606117030789120)],#[(1, 0),(18, 41668348847782005830970631502073692160),(18, 3544753615354755683079081862172334158234292603473048388256039762289410179072),(18, 301554287596306187163444257428724318158908755715182129176019720623269537335719983090537819699655080671075578675200)],174256⟩⟩
private noncomputable def D49f47b20ceb8Band13 : Band 8 := ⟨18,768,(-7),(-17),#[53],{17,35},(1, 18437736874454810623),⟨#[(16, 191410291733946988854131048921344020480)],#[(1, 0),(16, 191410291733946988854131048921344020480)],(-768)⟩,⟨#[(18, 3987722017133883992165172468064143360)],#[(1, 0),(18, 3987722017133883992165172468064143360)],(-6912)⟩⟩
private noncomputable def D49f47b20ceb8Band14 : Band 8 := ⟨19,2304,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(17, 557608259036993799969046756356784128),(15, 24581287571969668457371091337216),(10, 738377049098274933760625)],#[(1, 0),(17, 557608259036993799969046756356784128),(17, 370594764818113616717595694348526842855036730171410709786147167901057024),(17, 183727591598593380426038792076316281328992111294808784811869926491433541753476110374418486784830603685779341937)],128145⟩,⟨#[(17, 557608259036993799969046756356784128),(14, 225608999427178165013368258560),(9, 4066210061856014561720)],#[(1, 0),(17, 557608259036993799969046756356784128),(17, 370594554166212124429835780154259415323551782023914072586737748048609280),(17, 129417129876007696791025088318891094154452718113298645881426801270838615738722811955582368668926256943392096696)],119767⟩⟩
private noncomputable def D49f47b20ceb8Band15 : Band 8 := ⟨20,1024,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(16, 169187084344412632493780693420332859392),(16, 169187747959724294322681468712606810112)],#[(1, 0),(16, 169187084344412632493780693420332859392),(17, 28785665009236772771683296187621901570228077621665135728735613401584585768960)],31560⟩,⟨#[(16, 170142481544587385752877513725142155264),(16, 170143130581694702606331080037183307776)],#[(1, 0),(16, 170142481544587385752877513725142155264),(17, 28948215559279888336165583653269630975441662829874754906833955633758912741376)],31744⟩⟩
private noncomputable def D49f47b20ceb8Band16 : Band 8 := ⟨21,1536,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(16, 165163999322038983768745064884875595776),(16, 165164009542627901919204887124114444288)],#[(1, 0),(16, 165163999322038983768745064884875595776),(17, 28101021565237101079747439870755877104826887188455135826866968851127795261440)],30273⟩,⟨#[(17, 23489550572953821193847061043414422331392),(17, 23489596000683443654108874099285221777408)],#[(1, 0),(17, 23489550572953821193847061043414422331392),(18, 511556733097660499051523919676566777285081794171212554291523292008200324922884096)],33807⟩⟩
private noncomputable def D49f47b20ceb8Band17 : Band 8 := ⟨22,1280,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(14, 79853396323701202502369148928),(14, 3303916996513020865449652155476153)],#[(1, 0),(14, 79853396323701202502369148928),(15, 17155115839473143649858461018223399695760902677852393976585598576825)],10425⟩,⟨#[(14, 99041466932624596763298365440),(14, 3303925507350790952439042070702265)],#[(1, 0),(14, 99041466932624596763298365440),(15, 17155165654552515678557021983751167259055805646702683746844731812025)],10425⟩⟩
private noncomputable def D49f47b20ceb8Band18 : Band 8 := ⟨23,2816,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(18, 46652979185103502240354207460095057296),(16, 161587636281666110398379431808688193536)],#[(1, 0),(18, 46652979185103502240354207460095057296),(18, 225220441495787837560293226592168838836280231650358416070696617635830788863974800)],186144⟩,⟨#[(18, 46652654665311899051957546693106073600),(16, 3358044062274598510386043358806016)],#[(1, 0),(18, 46652654665311899051957546693106073600),(18, 3968772215498272211741121369265986781502118853902752430911327438576543334400)],186143⟩⟩
private noncomputable def D49f47b20ceb8Band19 : Band 8 := ⟨24,1024,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-4096)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def D49f47b20ceb8Band20 : Band 8 := ⟨25,2560,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(15, 12677357105668790102050333523968),(15, 913859458986710018150444745623623680)],#[(1, 0),(15, 12677357105668790102050333523968),(16, 607367158773728071258002505349790647111649212838271310121154145733859328)],22528⟩,⟨#[(15, 12677357105668790104249423888384),(15, 830780173871581067179817543754078208)],#[(1, 0),(15, 12677357105668790104249423888384),(16, 552152345488214511984536566715989718344951867302988938513847381651380224)],22528⟩⟩
private noncomputable def D49f47b20ceb8Band21 : Band 8 := ⟨26,1536,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(14, 118849716634593255854692106240),(14, 3952973912079428704715266635755705)],#[(1, 0),(14, 118849716634593255854692106240),(15, 20525313258706612385285590900148992058557826700737688379810006216889)],12473⟩,⟨#[(14, 118849716634593255854684897280),(14, 3952982422917198791704656567234745)],#[(1, 0),(14, 118849716634593255854684897280),(15, 20525313258706612385285610064851897045812088957995578936995661000889)],12473⟩⟩
private noncomputable def D49f47b20ceb8Band22 : Band 8 := ⟨27,2304,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(16, 37557186432855329980795389217756676096),(16, 181114540131196561081122202533245250560)],#[(1, 0),(16, 37557186432855329980795389217756676096),(17, 18602422304833734937123806850930143197266843872222895632918576281232156421120)],34881⟩,⟨#[(17, 67295304588237438922605935564027276034048),(17, 67295280897489216889775420642401584545792)],#[(1, 0),(17, 67295304588237438922605935564027276034048),(18, 1465556927857403154996649190330819467632769741090402510456554225259608221023207424)],101254⟩⟩
private noncomputable def D49f47b20ceb8Band23 : Band 8 := ⟨28,1536,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(16, 213375016178590251673792459400584691712),(16, 213375471811849846643536922199447306240)],#[(1, 0),(16, 213375016178590251673792459400584691712),(17, 36303682290719320196949422914273005561479221294481825741603093624412633563136)],41094⟩,⟨#[(17, 44917583973989929510167765068295564165120),(17, 44917583973514556908277049871629979484160)],#[(1, 0),(17, 44917583973989929510167765068295564165120),(18, 978215131854764715834973528301562663319298911727858256855752484275371711043469312)],67584⟩⟩
private noncomputable def D49f47b20ceb8Band24 : Band 8 := ⟨29,3584,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(16, 103099382272668380796294197482321084416),(16, 202044602483008563634593218829802818160)],#[(1, 0),(16, 103099382272668380796294197482321084416),(17, 25958696522866707203455364658273953787434595959142876610039828612401088973424)],38912⟩,⟨#[(17, 526449724162788264653363769623052288),(15, 773033618815634202979805893717150320)],#[(1, 0),(17, 526449724162788264653363769623052288),(18, 137911770614851463199521425751577287724982559889948256579177947522212060733393520)],128399⟩⟩
private noncomputable def D49f47b20ceb8Band25 : Band 8 := ⟨31,3840,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(16, 44613431590246486151106241074300977152),(16, 233946480035269639639230605972652199536)],#[(1, 0),(16, 44613431590246486151106241074300977152),(17, 23697156436273215977011742525916749805441831303794817578982983882804738166384)],45056⟩,⟨#[(17, 462970368398220888954964101996347392),(16, 189334247124753597995438601742409830000)],#[(1, 0),(17, 462970368398220888954964101996347392),(18, 263893698676117917471567261205749235588000846095056252593869463010318594705493616)],121000⟩⟩
private noncomputable def D49f47b20ceb8Band26 : Band 8 := ⟨32,2048,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(16, 301541525688396597315579883897580683264),(16, 301541776370128022526074167338757521408)],#[(1, 0),(16, 301541525688396597315579883897580683264),(17, 51304318047906626004364159891886247345483896642818626910800699657260226838528)],58074⟩,⟨#[(16, 398372613300539776737205033631207),(16, 649054345804271815231802806894055)],#[(1, 0),(16, 398372613300539776737205033631207),(17, 27607352004839463595480372389900270606631796594460036392188528609852366)],64999⟩⟩
private noncomputable def data : Array (Band 8) := #[D49f47b20ceb8Band0,D49f47b20ceb8Band1,D49f47b20ceb8Band2,D49f47b20ceb8Band3,D49f47b20ceb8Band4,D49f47b20ceb8Band5,D49f47b20ceb8Band6,D49f47b20ceb8Band7,D49f47b20ceb8Band8,D49f47b20ceb8Band9,D49f47b20ceb8Band10,D49f47b20ceb8Band11,D49f47b20ceb8Band12,D49f47b20ceb8Band13,D49f47b20ceb8Band14,D49f47b20ceb8Band15,D49f47b20ceb8Band16,D49f47b20ceb8Band17,D49f47b20ceb8Band18,D49f47b20ceb8Band19,D49f47b20ceb8Band20,D49f47b20ceb8Band21,D49f47b20ceb8Band22,D49f47b20ceb8Band23,D49f47b20ceb8Band24,D49f47b20ceb8Band25,D49f47b20ceb8Band26]
private noncomputable def bank (j : J) := data[j.val]?.getD D49f47b20ceb8Band0

private noncomputable def test := oneRow pins free more 128 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h17 : q 17 = (0,2)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m55 : ([1,6] : List ℕ).contains (ix (q 55)) = false) :
    siteScore q ≤ 137617 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,17,23,29,35,41,47,59} : Finset I) := by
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 128 * parityCharge 8 (bank j).d)) -
        128 * (∑ d ∈ range (64+1), parityCharge 8 d) < 128 * (4*((137617:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h17]; exact Option.some.inj ((show seat pins 17 = some (0,2) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e55 : i = 55
    · subst i; unfold more; rw [m55]; simp
    simp [more,e55]
  apply account q 128 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D49f47b20ceb8

namespace TileEight.Pack.Dc704ed9d6543
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[362701,372941,376141,389837,378061,417126,327296,420582,400334,426086,316801,389760,311552,415206,460672,434176,311553,404608,327297,510899,458470,421760,333798,610944,404915,422400,442368,499508,346854,871808,352486,484966,413465,389607,424934,846720,362701,400793,409241,537575,362701,644096,362701,478746,519937,383233,362701,909440,327297,486989,409241,481177,362701,529716,422630,533300,420992,402637,362701,1110144,362701,405453,522880,489114]
private noncomputable def cols : Array ℤ := #[0,(-2970),(-116198),(-165606),(-165606),0,(-1997),0,0,(-165299),(-247219),(-283341),(-283341),(-247219),(-165299),1587,(-116198),(-247219),(-313549),(-342221),(-342221),(-313549),(-247219),(-116198),(-165606),(-283341),(-342221),(-358605),(-358605),(-342221),(-283341),(-165606),(-165606),(-283341),(-342221),(-358605),(-358605),(-342221),(-283341),(-165606),(-116198),(-247219),(-313549),(-342221),(-342221),(-313549),(-247219),0,0,(-165120),(-247219),(-283341),(-283341),(-247219),(-165094),(-230),0,(-973),(-116198),(-165606),(-165606),(-116198),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,some (0,5),none,none,none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 55 || !([1,6] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def Dc704ed9d6543Band0 : Band 8 := ⟨6,64,(-18),(-18),#[5,53],{11,17,23,29,35,41,47,59},(2, 226854830150987227702234709165506994858),⟨#[(11, 193556647766844117693656320),(11, 38723423610778765164441037)],#[(1, 0),(11, 193556647766844117693656320),(12, 574868291753665771290571016740426485920962855276489421)],1741⟩,⟨#[(11, 193503698225438620205974784),(11, 154836998366199509819065344)],#[(1, 0),(11, 193503698225438620205974784),(12, 862262639101489346815758523542958665582880559053408512)],1280⟩⟩
private noncomputable def Dc704ed9d6543Band1 : Band 8 := ⟨7,192,(-61),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(15, 33562816660945490088420296589312),(14, 3667238416786307222924514713550848),(13, 12550785575079572422724517735424),(14, 3083114433290117295529680674662836),(12, 59434783692798097313461439488),(15, 33561578683126119888498183045120),(15, 1202580098688935028229394980946767309),(14, 3253613442043128694903111883859994)],#[(1, 0),(15, 33562816660945490088420296589312),(16, 311969455986180688220792006241283639121263678340099148290578265259048960),(16, 2329427984890570129533155826130148363904225853013836473870709627268106239626808421731353679448671118625792),(16, 19165876609847520414201248795764598160509690068043525034406192500343854654371046565910600056724639903173804410079268164218523119057305810356),(16, 111108710388617240451678181870428544612297790512443050197790735160914552567947995051775319912034093046727016387465212632411257151737390746309696794903063586388259113287762356),(17, 2537237224689770221453138340843159379497975777677554295369880175744185675363204133277520668156036161537752703014204785055533738847394682597932913893686882120542954508455891699104737491159064507040615055004786568956625332),(17, 3384296943644443988970862719132456350685537958823604562354833855327073018937909534673326935555071288569732373453932100041830780873003217309302702848885271626100722814772751793100348041202857094758597881729998373326662137546087069085306234146488682988744577),(17, 2640056422288865664984298525853111974272869887863529446778204079619652471603412806779609242990383564865188339740248098691442059831916895467936707637346906064530500226252480013511395856992782148108902842008270644251045250289652458499469257467463031714995262797742912601281404050208219273156507)],125275⟩,⟨#[(15, 33561578683126119888498183045120),(14, 3918864106438512229800761289506816),(14, 2677441485741452957688793204260864),(14, 2896452381306758283867875043812838),(12, 61910663771404895456370941056),(15, 33561578683126119888498183045120),(15, 1122625065911430320266876219416208922),(14, 2677441485136381268172555505634048)],#[(1, 0),(15, 33561578683126119888498183045120),(16, 333375979860210096729111269084690570693437104156584126738112131017080832),(16, 2913590321902845212506802844921850616509794321222661433931600552480783323257422909516077657572983397810176),(16, 21770906336166407729496963090884420091855963173987597249980310510877651402366916723483456025150033090593344188919793850499565847563972912614),(16, 125117872614482633669471807977433739234242702415585854762254713459514850851625190477257349402098361617832747865963215464048235162531224178053854855236863946623051749193953894),(17, 2857147496013843012973860061612668825424587548315203665220874321587692131477659532098851051733280897360608261548610569724402541048503372379128852881267342972500740305541557497656695420685105260833601471068984518513275494),(17, 3484018367465664350325938151730910834933484130382866702673053074467605276489282610850689731058594536849091049966150292546328735934333759770293774872983059254894256792857161886286570143423799410250397348800719795072105362394179862042500959684147311075432576),(17, 2637125191904928201535839306337422149794064967682582707176960684573766292779348172445640110423132691271428368551136609134735681787779032660425751495506887747318556147696487177780101483423151306025963255820330993025872175022047677291489379460685720889461999134186761945119211497382266192831360)],123865⟩⟩
private noncomputable def Dc704ed9d6543Band2 : Band 8 := ⟨8,128,(-44),(-42),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(11, 46437907336155914678829363),(15, 706174303512682058587868921727221760),(13, 20031881743209081862938432222106),(15, 1045751753907972808051730213892642995),(12, 65372179829925984630011330867),(13, 19142932280669717656850791191091)],#[(1, 0),(11, 46437907336155914678829363),(15, 29151018318673285349514022540862192810493458872098312228538436845875),(15, 1722526490448506724246355654014495521442166255930667353154599959726866105276150690194523720185910477),(16, 37493824280401444059528698247451924867801139025530613323295164350853056857662388228666973400884220501955840908685162440669374342287554145664),(16, 207431479645446713540552192651342125564577896273732168146791828130732575883266982464260875365941631689635714732146283165483554386970397599670694407464716445845526549385277107),(16, 1228541199259085829989264432732279463045004656405436658483098212585116325614693527069818998357737142574377622247119805962120084956105794464211631367398042607551856920594915594756734745174030775634680578080998)],57062⟩,⟨#[(10, 827452778156778009600),(15, 4627702279181181587316128793421),(13, 19650983105164228143987443113728),(15, 1047861822704934738730296101930525210),(10, 846129322139065621622784),(13, 12044150935414757545249307890432)],#[(1, 0),(10, 827452778156778009600),(15, 187721906300210242219287143626313280365155316786584286315496269),(15, 529748566224443915943910080692937820562939523303306017542138915245987999109510604759846598491333197),(16, 24543579166176787446907926754496675744136361485243841331171623893340673844145902600026853313848101512504202657357185867885508121242761479271),(16, 130139747330187099987994474300115300762650155209963975245915884973061218808772644245954591263902613769761787269742628138088475397255611442526661808005059079189975350648292455),(16, 771038329303370855901671786586573994586283409046275410166041137093819763494700870774676811060917551955229959937506544330264545760769555012396738434221267971545986717036853657378177654258945629991989320931175)],57293⟩⟩
private noncomputable def Dc704ed9d6543Band3 : Band 8 := ⟨9,192,(-35),(-39),#[8,26,44,53,62],{17,35},(3, 4385564380627853433569030276430552507294570794073065970541),⟨#[(13, 1462337459155904217707495424),(12, 3867618156844900588454938),(14, 2580148817998536815756288513287885),(15, 717574886674400474110289618179378227),(13, 14960791890198870281654663288730)],#[(1, 0),(13, 1462337459155904217707495424),(13, 3620738185885109975358720475556074844778980474389267482),(15, 543434891404975840426275098179106145630022973325388215782005827740145521640155008378349600201157351),(16, 18774584382942221929683334238138384527293620127760930726900708995621489295959302536583836631933111052977498003313686795341888653465590200090),(16, 120285844423124314643769017762074530084724317417508589432282884445974375480903192838430027274050899666324740794497503860053414434558155723680079773563598102518189567531191988)],40666⟩,⟨#[(12, 19223573943781742006394880),(14, 29711195252629014019669026253),(14, 2515173291270322427276459765260032),(15, 988634143758281107367315623380204800),(12, 48538254188661100007804270003)],#[(1, 0),(12, 19223573943781742006394880),(14, 24951124964150677475817658477922924144283360973964176057805),(15, 529749242404187269459766635040666477814304047476504392498004567536837841527493053056239330175599821),(16, 23482382117856151404509523755194708117507151887892741781438604686878727740026525107203335888315247785089829406179157930433063457915160199629),(16, 131396515111057126279231238516078034472736988471051849290745718536483110693815652528711319498875690332927539191859297726266353451547601103060144503460202562093440966230181760)],48372⟩⟩
private noncomputable def Dc704ed9d6543Band4 : Band 8 := ⟨10,128,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(13, 10142388642453141833519797899264),(13, 14579049903583670950829462915610),(8, 16573500508114183910),(13, 12550615303532725832781212627917)],#[(1, 0),(13, 10142388642453141833519797899264),(14, 1002789447828408581131751273609000539976233696071237757913438746),(14, 325117706241624506365744031163851332283993677942179011350683748097015301582643148227403062016),(14, 154167599786853010861591637596186250486693972918445189192777685322072077997020195968569180203198717369632609867214009626317)],15283⟩,⟨#[(13, 10459301292510775714970325332096),(13, 14578755832378049692282727802624),(13, 10902630873504859586921132089344),(13, 12551613574028272612822256038861)],#[(1, 0),(13, 10459301292510775714970325332096),(14, 1015644952230373912169837510265905613115336874844068676505917312),(14, 462021593255370614588276947251364447656808174077985262623682849742353916166158673079480145792),(15, 53028926214459218809151806031442025206432504589773849844674138841401892091009000227414028767131291357728748534042789436879817157453)],19584⟩⟩
private noncomputable def Dc704ed9d6543Band5 : Band 8 := ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 37364685231038229367978523295744),(12, 65375322388942264438613032243),(11, 128525882507881619023872),(10, 937390641688016223994650),(11, 154804854923664867251454976)],#[(1, 0),(15, 37364685231038229367978523295744),(16, 91111466200010952268962747259500270118390806944552650654668932081323315),(16, 473077779750188739004887254654074686862544643982580802947047257423839322924339130338674359295462916820275),(16, 3033479022863567411078351127442648757289753686885634973911954217474635762070798410015566979416802592011047346784771401161010165808100479053),(16, 19615320092925742293200886361950143971740678744490482052639859088151235679297630792798536766341027521136587209141482294261750547141194516477290971325897158710610921790837837)],37824⟩,⟨#[(15, 37364685231038229367978523295744),(12, 61912113537915136491139894400),(11, 128525882507881619023872),(1, 0),(11, 174147668039751833371700352)],#[(1, 0),(15, 37364685231038229367978523295744),(16, 86285562109138429266057273045218093963158951942786635647363408162327680),(16, 448020253099560964497931463686861834957297973772090388899651001850465754918245361778696739946613447199872),(16, 2326254152728828766640930024570030125963158222962144223384063278773517089248900861332856751772206202467899425286998040198902645952757501056),(16, 16426273182957430226654390134566274656417782734869302458111999434553949416765862611537876677888286649599087669124947042232271590034469792704916263138499589062491096926785792)],36979⟩⟩
private noncomputable def Dc704ed9d6543Band6 : Band 8 := ⟨12,128,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-128)⟩,⟨#[],#[(1, 0)],(-6272)⟩⟩
private noncomputable def Dc704ed9d6543Band7 : Band 8 := ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2512999060860079112409442582659072),(13, 10902630711062831273559942656307),(12, 53495938790904289542349314765),(9, 2365803934652571975936)],#[(1, 0),(16, 2512999060860079112409442582659072),(16, 118719504729373443765310280984864705576198071485519416905328182032929075),(16, 1003488705805012301712090919452218386769228424726562768971018741488281555042871697372956973474166646119424),(16, 5396484807403310988345606029408644068791929784380224504899807731388520337963121816201163495740678137816822070261501841010963994670396742912)],40678⟩,⟨#[(16, 2634772747853447665930901890990080),(13, 10459394077567431138034364452992),(12, 53495938790904289542349314765),(11, 158671551668631969623704602)],#[(1, 0),(16, 2634772747853447665930901890990080),(16, 113894232923633348633344324326311232908725776816058382022484530324508800),(16, 978434462166491330716883946486688967617503308075862145984599485618339060884976536357219100302305567972173),(16, 5843514490090083690752295373023477824664140709908116684679977057002202730220028498948704830873467149162505520066920583312874063237678505831)],41294⟩⟩
private noncomputable def Dc704ed9d6543Band8 : Band 8 := ⟨14,192,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(14, 14857094083408903940027624755),(14, 30216225085543270960404951117),(14, 14857094083408903940040617267)],#[(1, 0),(14, 14857094083408903940027624755),(15, 78442234144897317058964622317597048283230644415097484879322496),(16, 3336487692350407679159054693389058805563983192062235326015387828261633632537957514871774961827285683)],13133⟩,⟨#[(14, 592360749955232780331053157365658),(14, 14857094136888926438003063040),(14, 14857094136882170626245146880)],#[(1, 0),(14, 592360749955232780331053157365658),(15, 3075580444589958139293874964423476274832581128336430883122738720922),(16, 261635815404439037067152585281087671433818620906079365435045061177106706870733588671438687634143187741082)],16461⟩⟩
private noncomputable def Dc704ed9d6543Band9 : Band 8 := ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(12, 4836559459646673571860685),(12, 45055575610971307187852175846)],#[(1, 0),(12, 4836559459646673571860685),(13, 14279237751752686906379489100566263248450616408908609514163)],2534⟩,⟨#[(12, 4713777931092062795464704),(12, 49021820384436279158157347302)],#[(1, 0),(12, 4713777931092062795464704),(13, 15536018057692549706574626565055313401394059404203372890598)],2534⟩⟩
private noncomputable def Dc704ed9d6543Band10 : Band 8 := ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(15, 1267805348636386422288394765312),(15, 1267805348636386422288394765312),(15, 1267805348636386422288394765312)],#[(1, 0),(15, 1267805348636386422288394765312),(16, 421274878173347436631450630020776959058267954219076601014156036096),(16, 2187384226519114118616760369056083686251142831927580971223770703009311701251298889765674786729544704)],17408⟩,⟨#[(15, 698910665438909964576657363349536768),(15, 698909905343725843353167914915921920),(15, 698910665462144716740739739846443008)],#[(1, 0),(15, 698910665438909964576657363349536768),(16, 928999375078991513775201531598280708881224430801184125836792347385397248),(16, 7235462473492035143062792315335667999545685388451309852800708459557993808593623107886409890891253476753408)],18382⟩⟩
private noncomputable def Dc704ed9d6543Band11 : Band 8 := ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2512999060860079112409442582659072),(13, 2158800573041233709217136640),(12, 13060531931563173306224640)],#[(1, 0),(16, 2512999060860079112409442582659072),(16, 13048272319321167594204479955456105507130488579906358193985058897920),(16, 67750503373529478973451543390183773200655581421499418615974326699450626672101310994131498201665372160)],42649⟩,⟨#[(16, 2512999060860079112409442582659072),(13, 2159102841389217595183128576),(12, 13060531931563173306224640)],#[(1, 0),(16, 2512999060860079112409442582659072),(16, 13048272325598365112023988775761931335151204628516779593365465726976),(16, 67750503406122551925628396711233925122064784360428304285565427179301723152184010708492382462334599168)],42650⟩⟩
private noncomputable def Dc704ed9d6543Band12 : Band 8 := ⟨18,192,(-7),(-11),#[53],{17,35},(1, 18437736874454810623),⟨#[(14, 2920756116422057817850553076556800)],#[(1, 0),(14, 2920756116422057817850553076556800)],(-192)⟩,⟨#[(15, 62307562302419702591936514760923648)],#[(1, 0),(15, 62307562302419702591936514760923648)],(-192)⟩⟩
private noncomputable def Dc704ed9d6543Band13 : Band 8 := ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 33561578683126119888498183045120),(13, 1454817582488227386909892608),(9, 2837116458397142771507)],#[(1, 0),(15, 33561578683126119888498183045120),(15, 1361426747718836485841772065564919686821181521726748977123229696),(15, 20547977044881529004506630127470759450357069098863723363914983361056136975334342192038657345225011)],31654⟩,⟨#[(15, 33561578683126119888498183045120),(13, 1454817582488227386909892608),(9, 2837105656794911500083)],#[(1, 0),(15, 33561578683126119888498183045120),(15, 1361426747718836485841772065564919686821181521726748977123229696),(15, 20547977044881529004506630127470759450357069098863723363914983361056136975334342192038657345225011)],31654⟩⟩
private noncomputable def Dc704ed9d6543Band14 : Band 8 := ⟨20,256,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(14, 2287852829636387508413543835774976),(14, 2287911265423520048087373631729664)],#[(1, 0),(14, 2287852829636387508413543835774976),(15, 23758465860089466420431955492808109701622002400147313562715926061056)],6963⟩,⟨#[(14, 2287871651342262915918576859754496),(14, 2287892444866360287540381805981696)],#[(1, 0),(14, 2287871651342262915918576859754496),(15, 23758416999129558170508889795023239451942103801187858847194429808640)],6963⟩⟩
private noncomputable def Dc704ed9d6543Band15 : Band 8 := ⟨21,384,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(14, 2287911266632445867701453000287232),(14, 2287932061425756693508065870226432)],#[(1, 0),(14, 2287911266632445867701453000287232),(15, 23758519849441636152730072214449102662654007078039685637249748191232)],6835⟩,⟨#[(15, 323995964727496858883143403709679616),(15, 324000147813932263195345588429277184)],#[(1, 0),(15, 323995964727496858883143403709679616),(16, 430664443516058209750712519880710636030552705981416973713319475355357184)],7603⟩⟩
private noncomputable def Dc704ed9d6543Band16 : Band 8 := ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 5201155991253094046367744),(12, 55463341068710109547322043187)],#[(1, 0),(12, 5201155991253094046367744),(13, 17577628479669903421247379659772475615201582097429787208499)],2867⟩,⟨#[(12, 6046459591686760539619328),(12, 55463341068710109547321310003)],#[(1, 0),(12, 6046459591686760539619328),(13, 17577762423371961523838027191080024390503833145947466394419)],2867⟩⟩
private noncomputable def Dc704ed9d6543Band17 : Band 8 := ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 8873554333844622451425226526208),(14, 2344717361349731112433340850470912)],#[(1, 0),(13, 8873554333844622451425226526208),(14, 1103046685731325042970723692631527551980067056147231432194493952)],10982⟩,⟨#[(16, 2817320624099847651640920427134976),(14, 197576227620834365188272128000)],#[(1, 0),(16, 2817320624099847651640920427134976),(16, 14628411464877899393068688758740610688171539510360372945924672389120)],45773⟩⟩
private noncomputable def Dc704ed9d6543Band18 : Band 8 := ⟨24,256,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-1024)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def Dc704ed9d6543Band19 : Band 8 := ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773901436738323051209293824),(13, 12677279714812382977230798590976)],#[(1, 0),(13, 773901436738323051209293824),(14, 514267256257336927867594457572770655489706551346652824102507520)],5120⟩,⟨#[(13, 773901436738323051209293824),(13, 12677279714812382977230794396672)],#[(1, 0),(13, 773901436738323051209293824),(14, 514267256257336927867594457572770655489706551346652824102507520)],5120⟩⟩
private noncomputable def Dc704ed9d6543Band20 : Band 8 := ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 6410378256126327637671936),(12, 65387418139440988495779102004)],#[(1, 0),(12, 6410378256126327637671936),(13, 20722884833989578355826223044699762513912151347854978747700)],3380⟩,⟨#[(12, 7255680703356945811111936),(12, 65368070603960671559337852211)],#[(1, 0),(12, 7255680703356945811111936),(13, 20716888047056624581426990409562133839224498466260666182963)],3379⟩⟩
private noncomputable def Dc704ed9d6543Band21 : Band 8 := ⟨27,576,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(13, 2600687975578262968795295383552),(13, 19714899440168556323649198496512)],#[(1, 0),(13, 2600687975578262968795295383552),(14, 905177225403248676135896857480631377430717781624976496721402624)],7962⟩,⟨#[(14, 3066995477711675484297347479896064),(14, 4527328962555667823782214470996480)],#[(1, 0),(14, 3066995477711675484297347479896064),(15, 39430899241148818560976164898955740826477203829364515426272028922368)],14285⟩⟩
private noncomputable def Dc704ed9d6543Band22 : Band 8 := ⟨28,384,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(14, 3586055802123921595483551025430528),(14, 3586083537784077183170332556525568)],#[(1, 0),(14, 3586055802123921595483551025430528),(15, 37238899451243478773561888334891283799143271148257574813043869614080)],11315⟩,⟨#[(14, 4803074657707664118927489828388864),(14, 4803074655652128647329790394630144)],#[(1, 0),(14, 4803074657707664118927489828388864),(15, 49876688115419899039926596440128927939914921425919605578879203278848)],15155⟩⟩
private noncomputable def Dc704ed9d6543Band23 : Band 8 := ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 1452163095666892308553088188284928),(14, 3407583466929120962466091219556378)],#[(1, 0),(14, 1452163095666892308553088188284928),(15, 25232886817670527301255476754783816448365101210382488446267590252570)],10752⟩,⟨#[(15, 31661418138349053396421006557184),(13, 15278346612076603528326909270042)],#[(1, 0),(15, 31661418138349053396421006557184),(16, 166355930293629942347290819217379270190675323356414874745381930372503578)],32743⟩⟩
private noncomputable def Dc704ed9d6543Band24 : Band 8 := ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 559742025470894204837881607880704),(14, 3650982285995486745499383449527834)],#[(1, 0),(14, 559742025470894204837881607880704),(15, 21862944908255779744840041248152748600229017406153127743285002839578)],11520⟩,⟨#[(15, 27858359949240669978303445303296),(14, 3091314545965208674220653701768730)],#[(1, 0),(15, 27858359949240669978303445303296),(16, 262980589778102084698280336738686228096397469893554241336610984751605274)],30183⟩⟩
private noncomputable def Dc704ed9d6543Band25 : Band 8 := ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 4235469261952396255771723763499008),(14, 4235455392308758120590376152596480)],#[(1, 0),(14, 4235469261952396255771723763499008),(15, 43982362330367493194288550739471051490033398573106280402222475280384)],13364⟩,⟨#[(15, 2535455950045351560927607014221),(15, 887707472463475853006031209293)],#[(1, 0),(15, 2535455950045351560927607014221),(16, 842524044945661884374937333990954204000543544013890448139414767258)],17229⟩⟩
private noncomputable def data : Array (Band 8) := #[Dc704ed9d6543Band0,Dc704ed9d6543Band1,Dc704ed9d6543Band2,Dc704ed9d6543Band3,Dc704ed9d6543Band4,Dc704ed9d6543Band5,Dc704ed9d6543Band6,Dc704ed9d6543Band7,Dc704ed9d6543Band8,Dc704ed9d6543Band9,Dc704ed9d6543Band10,Dc704ed9d6543Band11,Dc704ed9d6543Band12,Dc704ed9d6543Band13,Dc704ed9d6543Band14,Dc704ed9d6543Band15,Dc704ed9d6543Band16,Dc704ed9d6543Band17,Dc704ed9d6543Band18,Dc704ed9d6543Band19,Dc704ed9d6543Band20,Dc704ed9d6543Band21,Dc704ed9d6543Band22,Dc704ed9d6543Band23,Dc704ed9d6543Band24,Dc704ed9d6543Band25]
private noncomputable def bank (j : J) := data[j.val]?.getD Dc704ed9d6543Band0

private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h17 : q 17 = (0,5)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m55 : ([1,6] : List ℕ).contains (ix (q 55)) = false) :
    siteScore q ≤ 137613 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,17,23,29,35,41,47,59} : Finset I) := by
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 32 * parityCharge 8 (bank j).d)) -
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137613:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h17]; exact Option.some.inj ((show seat pins 17 = some (0,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e55 : i = 55
    · subst i; unfold more; rw [m55]; simp
    simp [more,e55]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dc704ed9d6543

namespace TileEight.Eight

theorem step (q : Layout) (h59 : q 59 = 0) (h29 : q 29 = 63) (h47 : q 47 = 7) (h35 : q 35 = 56) (h23 : q 23 = 48) (h11 : q 11 = 47) (h41 : q 41 = 8) (big : 550468 < objective q) : q 55 = 1 ∨ q 55 = 6 := by
  by_contra h
  obtain ⟨n55_1, n55_6⟩ := not_or.mp h
  have bound : objective q ≤ 550468 := by
    apply cap
    by_cases s_17_2 : q 17 = 2
    · have f_D49f47b20ceb8_55 : ([1, 6] : List ℕ).contains (q 55).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 6 → ([1, 6] : List ℕ).contains i.val = false) _ n55_1 n55_6
      rw [← indexed] at f_D49f47b20ceb8_55
      exact (Pack.D49f47b20ceb8.cap (physical q) (placed h11) (placed s_17_2) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h59) f_D49f47b20ceb8_55).trans (by decide)
    by_cases s_17_5 : q 17 = 5
    · have f_Dc704ed9d6543_55 : ([1, 6] : List ℕ).contains (q 55).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 6 → ([1, 6] : List ℕ).contains i.val = false) _ n55_1 n55_6
      rw [← indexed] at f_Dc704ed9d6543_55
      exact (Pack.Dc704ed9d6543.cap (physical q) (placed h11) (placed s_17_5) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h59) f_Dc704ed9d6543_55).trans (by decide)
    have f_Dbe5a86006f1b_17 : ([2, 5] : List ℕ).contains (q 17).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 2 → i ≠ 5 → ([2, 5] : List ℕ).contains i.val = false) _ s_17_2 s_17_5
    rw [← indexed] at f_Dbe5a86006f1b_17
    have f_Dbe5a86006f1b_55 : ([1, 6] : List ℕ).contains (q 55).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 6 → ([1, 6] : List ℕ).contains i.val = false) _ n55_1 n55_6
    rw [← indexed] at f_Dbe5a86006f1b_55
    exact (Pack.Dbe5a86006f1b.cap (physical q) (placed h11) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h59) f_Dbe5a86006f1b_17 f_Dbe5a86006f1b_55).trans (by decide)
  exact big.not_ge bound

end TileEight.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact TileEight.Eight.step
