import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-! Standalone packed coordinate-price certificate for oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1. -/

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

namespace TileEight.Pack.D1d62167b0376
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 27
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[247710,257950,261150,274722,263070,300318,211230,304800,283001,310320,200734,389760,195486,295231,345535,326503,195486,372644,211230,396994,343554,307677,182942,610944,289379,308376,329494,375138,231838,871808,237529,375011,297945,272995,309168,846720,247710,287006,293721,423081,247710,644096,247710,363339,404104,274078,247710,909440,211230,371776,296478,366223,247710,413114,306864,415260,305448,288158,247710,1110144,247710,291033,400637,377588]
private noncomputable def cols : Array ℤ := #[0,112343,(-1290),(-50078),(-50078),(-918),117135,0,113318,(-50078),(-131683),(-168350),(-168350),(-131683),(-49983),115611,(-1538),(-131486),(-198558),(-227230),(-227230),(-198558),(-131683),2183,(-50078),(-168350),(-227230),(-243614),(-243614),(-227230),(-168350),(-50078),(-50078),(-168350),(-227230),(-243614),(-243614),(-227230),(-168350),(-50078),(-1538),(-131683),(-198558),(-227230),(-227230),(-198558),(-131683),0,0,(-49459),(-131683),(-168350),(-168350),(-131683),(-49814),115999,0,113643,(-372),(-50078),(-50078),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (7,6),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 13 || !([9] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[],#[1],#[2],#[0,3],#[4],#[5],#[6],#[],#[8],#[2,9],#[10],#[0,3,11],#[12],#[1,4,13],#[14],#[0,5,15],#[2,16],#[6,17],#[18],#[],#[20],#[8,21],#[4,22],#[0,2,9,23],#[24],#[],#[25],#[0,3,11,26],#[6],#[12],#[2],#[],#[],#[14],#[8],#[0,3,5,15],#[],#[],#[],#[0,6,17],#[4,10],#[18],#[],#[],#[2],#[5,20],#[12],#[0,8,21],#[],#[1,4,13,22],#[6],#[0,2,3,9,23],#[14],#[24],#[],#[],#[],#[25],#[2,4,16],#[0,3,11,26]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def D1d62167b0376Band0 : Band 8 := ⟨4,64,(-76),(-84),#[3,7,15,19,27,31,39,43,51,55,63],{11,23,35,47,59},(4, 77677193193329543963558890758428656660203801332854802053510884590601958525883),⟨#[(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0)],#[(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0)],0⟩,⟨#[(10, 143241899299698352996),(10, 143241899299698352996),(10, 143241899299698352996),(10, 143241899299698352996),(10, 143241899299698352996),(10, 143241899299698352996),(10, 143241899299698352996),(10, 143241899299698352996),(10, 143241899299698352996),(10, 143241899299698352996),(10, 143241899299698352996)],#[(1, 0),(10, 143241899299698352996),(11, 1383997432330707795108125016250552423994779336),(12, 219196052289823964573124397400313312604292878877936795065219447567595276844),(12, 4239868274732264807282203214221738900424652874225944253518928740400506836786457712966053491268210064),(13, 1408593902328739282531768684874189673865035287405515493976705966796915957682746867944275742194735393980419700236166677310851171627241716),(13, 3487509581571973226612030996756144272513176486435481593821590687863051271994446424321972188821201046173430957962448256814139519554439150092225817727456332322935896),(13, 8634655496838697321122785812696361478563336820654957531608102987766667380082263164913737280483554496342039965706689598536116274649336154602273985422197278242959673465817563108177845345064892),(13, 21378371529944443395533996982330990417653597535692019364983664477885169386056451883128200132726665695691100012802335257180534655908269337600785948277197766397111280741703939201522777494952587795121293217771123612359456),(13, 52930284183273758938023609646745362909585884256525867833844745778391649232106353553370835235057918316558312683997420892651520976454531450563814792139733331264700084860320224268962171132461078138612655582385400395120511173930733912914988038692484),(14, 77348253631817859110106513595836348270069746681243993215815597788871450596926163334025757802873976613632759796149405268208773198655578985629015509047223027942999576519600172613223454133532708710636413288398640243431726614354393119160900960256490982461735669032427895868964572105411953415627240),(14, 24512640035744808456211744514657967748082707625465099803245235558143363712829117575420832651582198425346714190774257952276781707969417620867347080597035503385599153572656532949106649299738450939905399940422688355120714689736679380680614070419571567926572667907744383229354808883717920285511312918198393439233309736036476236)],4340⟩⟩
private noncomputable def D1d62167b0376Band1 : Band 8 := ⟨6,64,(-6),(-16),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(13, 1547517331251204614386614272),(13, 17114830650920956275935730991104),(13, 17114830650920956275935733088256)],#[(1, 0),(13, 1547517331251204614386614272),(14, 694270994896729760142975027244323845574031592589140352324075520),(15, 922784990193660938612523110530232813245579771686220011763318078332910523661074395496984015466921984)],2816⟩,⟨#[(12, 4558787241783398967017472),(14, 3637966917433502197638182538839767),(14, 3083079770969294011895115912577024)],#[(1, 0),(12, 4558787241783398967017472),(14, 1152953899473837184541638431865044119081052119426148358625281751),(15, 1415603825033583044377838987509500136077865768527464961228044608797232856541976210100281459287492311)],13015⟩⟩
private noncomputable def D1d62167b0376Band2 : Band 8 := ⟨7,192,(-49),(-51),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(15, 34227610749947287446595269820416),(14, 117263290844066666836466532171),(14, 88908820855280105722171237432),(14, 3494492164341361171415030726699794),(12, 63691293444561074509633670364),(15, 34227610749947287446595269820416),(15, 1116540157537293076017080989204507524),(14, 324023347034694215955427690979514)],#[(1, 0),(15, 34227610749947287446595269820416),(16, 11373939104532513313031966569425677111479432307103096558766751694667),(16, 59056868283916296907231236210091984216653961479412886950705071516901729603753886308223656189860471683),(16, 8014552702565178632263807173980772907482494844603267477740690625226211171485418069298566401198402431126749108467994653574569988822586986133),(17, 1856690390584216933207849235189470125433974653612303451691533965273196191563711605647745627816302366642291803966198783904929350221265570373552517344572128936761305101602186691289979761),(17, 1233982423442971768197914542830392833726307747818413308361702763878500209597943048476096069495069719255506687487881087042615480606005313205785642912947601631098490818588434739703548820536953188618086603000073154879200113),(17, 2396648402619644321134218986169509452247959382502251746619248938742079889618655538858346900963145509913440094082518240353563563844400957927228155372117352800837988722637751125769748124866185823972982050079649694662421509632093173208355143254523489274234613),(17, 1631751494012281215043194079640542166181250986525269223817472845414192738800874106400092876826890191191903723999749725281757192442839526158930799511728654888266424932171330971035050215225310793739109301502158337660775488686564195417362233912006283346550035713342803291872186457151731906062255)],130799⟩,⟨#[(15, 34227610749947287446595269820416),(14, 102136391542365353034081301323),(12, 21037106560403558483363891580),(14, 4015528364623379184759197365416318),(12, 62279263364864152074109664403),(15, 34227610749947287446595269820416),(15, 1222133604324389734206339807163446703),(14, 3728398829994419829401413645840421)],#[(1, 0),(15, 34227610749947287446595269820416),(16, 11373934195772481892014904645909185399889579151187352304147789198155),(16, 152224037117835804337901074813326994907621164009623588049959276337505995671250532894076153460184903531719),(16, 9999579547590046163053406506651257486661515241478858893146763144535325935465739726065512544183483516449153229645224664491549492496799460933),(16, 64069355889594869985222797644892291287068535494762424931193110075116128881907114221363777772922446240572595282096626419245743512034016151740860792097441500996818730835540696),(17, 1463056104188413280848076347795239076826219996658089881327642685298741412122172200988410443776795779503241114107979826158813117669161916528773847820066584984956719243220624260560281484795471107452942609622745898678254296),(17, 2697989248698040955802466136074419934961645702187767314587978881205973625522601907478826684711562022712654332495043048329856123461873806096962117739537412329129222675113848501176288740265047162671671292696802545152623830404334740767752204828414854889926791),(17, 2240952470457950363445870838645071021398077004873357424512917546068359156127858201507455160920260537406577185373184461277712689224822801113790842407310955951643187001156587255529218944530374095287206249091934746996685454798830227194185175391195720851904533894739080420415531183428173102129324)],129004⟩⟩
private noncomputable def D1d62167b0376Band3 : Band 8 := ⟨8,128,(-44),(-42),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(9, 1144616895192844318844),(14, 4708656778477570022858173841506304),(13, 14059734646772076006565671957995),(15, 993138093965004463944474338042830687),(10, 944103423923385999879900),(12, 73945831445135189251040784043)],#[(1, 0),(9, 1144616895192844318844),(14, 1504687568898351063230175146939667011245716311805878275442507900),(15, 1379021816170780186352842930645920022489354045833751627945026706662521290119087553115359025531623015),(16, 32810726695757448178100674278990270033631948510652702186387398862724576497426682152053366140902891788178121318828987040944061388675632362950),(16, 173378475138051861646222088778903965197707479961730685354439003325234622448715214960361391716730465072588615463019539016151686708888329757658283560296751033722505400492259490),(16, 975127782661334747078957912572620432185878877811830673316141071984747874301023288608796642808739907444688620801949467464559028886981624848141114157119103253582609226751176354731396183669536665923669533624141)],49725⟩,⟨#[(10, 1025721576384241806404608),(14, 66620681937948747636711289119),(13, 16421354048346607802422621878561),(15, 1060918060619430425242401036906226558),(10, 739738744471544073231787),(13, 10830134308992993152606799753295)],#[(1, 0),(10, 1025721576384241806404608),(14, 87202822987206851140907743989461839490837810190616752400281887),(15, 500644255544317806406523418354718210233640896677543142390279319332367357306518220565011459777350208),(16, 24460715025903939931460348334258225869394278166620631836340110867988460417417079500774715300820428987942700966640460295139150375272394436030),(16, 129369830313901490827960756641360639436843931786943558553580447153252181968494126395339674204802986891067278926759047473057531641633426187352584850645196705323964105956634473),(16, 757438733795241483466156828484939823267970526641615243873023038469809614475433163541683274247064543490435817716245147682856179051015780971329294544651791381589312691960573718262297721615206305595530826792888)],50830⟩⟩
private noncomputable def D1d62167b0376Band4 : Band 8 := ⟨9,192,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(13, 1392825855998130001274732544),(14, 21690057541081295765050139699),(13, 11566586860845747127710475536309),(14, 2735426035600691022060355620415179),(15, 437145102131234279256413073213440673),(12, 5101401169289698576337951)],#[(1, 0),(13, 1392825855998130001274732544),(14, 28249101518687523899478813384268656377180558791933600523315),(15, 311806259953015597198110498008713185691655647957494026089357912170828419916494674481196458984090600),(15, 36019109158134427850164981708529093829810468428684250255078648174566778467019505697849921051044710157525444223236964587505175876275),(16, 90871119208566565276039749490949863934987691036200402872434338173436486405566986995931918177594910575847767842717723668595931475039969764319831365938946531101438461724628308),(16, 471829826798184008754862782524128442725547912180080849472935604889418794981717152180220519832542313467715688589803896665600863447088436347764717818948797607243008863392851434047568784054773881417009877721459)],47544⟩,⟨#[(13, 1761895251098581408203390976),(13, 16654433368792586699463814027829),(12, 14915043779487854384107295),(14, 2765804387066722927100042655687996),(15, 846409877984128309790004863840603277),(14, 2696487116895209087512494897835324)],#[(1, 0),(13, 1761895251098581408203390976),(14, 675593546705561101460337965372983352496197393564345057626872373),(15, 448983351076142592841752937596551510598591418667093270953946305915435587032125137011103026247182676),(15, 41843618775665395611475130745546289952912660856081223526076060493328333395802518550665310622303350333610454701112747595068617477776),(16, 137065194465690714937167016292732072848192135612116662703066364844399183178857395332390594479536911988368586252103733345462905306977715456687462415898713140384808826492918557),(16, 878404519432733370286664022777486049208764843782550018199636554487746511294714523456241450811617981520370618771814018567923533437412863323871123731547340464823683308983098242237242945457999243897016583440473)],56768⟩⟩
private noncomputable def D1d62167b0376Band5 : Band 8 := ⟨10,128,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(13, 10922360523696392531314590839099),(12, 66631668851568637918102061056),(10, 311980559437167606645000),(13, 11791623277023941080292815156784)],#[(1, 0),(13, 10922360523696392531314590839099),(13, 48156690823941868033262643072079042942215706526776319832379),(14, 258432884270478423001441670976513388261806198510189008900624081456734521776465414713722458691),(14, 129937552106069910948710416305037765242772835932112679259905179031680984974700304455795725534971409410565703539258123806835)],13799⟩,⟨#[(13, 10268728039695108174302312558643),(13, 12265622541001136584727215467264),(13, 10706857706698902151588082384896),(13, 11790387126245043873505661277338)],#[(1, 0),(13, 10268728039695108174302312558643),(14, 914102238864606424077056426635464383692270443235522318787468083),(14, 427326206705793093475056261189369852464378451113833786729333661439380600817304990302389787443),(15, 49246174483642564080918598311632160581525613708516374564220197688999331617474310150059255056155550714259935429669063953169509822413)],18699⟩⟩
private noncomputable def D1d62167b0376Band6 : Band 8 := ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 38030717297859396926075610071040),(12, 58642380041693993345201568727),(11, 127935298326340520257536),(10, 992219028603122128782152),(11, 188067359758463447897400540)],#[(1, 0),(15, 38030717297859396926075610071040),(16, 81729482922501669906091335046111717025438003414698129092170662083496919),(16, 424363737451290261675474727410266323677997103866471480518864364703115235507293579446358459115043791768535),(16, 2813976345565070483729988008016848168492928037017821633228729487481257966524080533196999526110564516112073045628275682245365426116525756191),(16, 19305881433744072855857864708225473230344409546885674792200142593700063669172175718408603403881815590489038415813951833040614842618432034961719367099836543147427724038706171)],38272⟩,⟨#[(15, 38030717297859396926075610071040),(12, 53534630674815994538259970767),(11, 127935298326340520257536),(9, 4583745131910573232112),(11, 177035837866218805193383059)],#[(1, 0),(15, 38030717297859396926075610071040),(16, 74611948397415937655996110506611747723866999389747134891451900549335759),(16, 387407385296174437821640488218399324219979668472228635219911227991547515096071485033877500969254629870287),(16, 2372051657957751782992113362028613710274459340136544781922503700502552773229410739158882549329562866736704149152791403247460624398079167679),(16, 16735773805710439107552345263434449557285365543865528870456388245653019947534147160493207521945346320054674881197075493831058428666148559353450519436383590567108669917499730)],37591⟩⟩
private noncomputable def D1d62167b0376Band7 : Band 8 := ⟨12,128,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-128)⟩,⟨#[],#[(1, 0)],(-6272)⟩⟩
private noncomputable def D1d62167b0376Band8 : Band 8 := ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2555624462704768778452769156628480),(12, 77309823913252147513278451612),(12, 53341158497838382013836188357),(10, 760301729248580684915332)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 107746860326939698513213042075148507828727505692512968608578370631634844),(16, 945395589285189871245815147846133390846691672736183549465200683027172650384212715935794505080833352735329),(16, 5376865829270662402409434860403035471661048206189546847378697216640715272296232589954103261665705975780022468668535352032606184385857002725)],41189⟩,⟨#[(16, 2555624462704768778452769156628480),(12, 73346511377674262162801753807),(12, 53341158497838382013836188357),(10, 888672742564027825898224)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 102219986926778429152343644231976183181674263930713901142111150500941519),(16, 916698421892012811056284772716085152631185709645957097623210557929174988701256165350345276217625859594644),(16, 5306361397201731622850925254052938855793956983167369454982802642073388950339681652418416836093736962639544207224255787784585188059065359492)],41092⟩⟩
private noncomputable def D1d62167b0376Band9 : Band 8 := ⟨14,192,(-14),(-16),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(14, 5135234237070931533126302674452480),(14, 5135234240697819672434632455880704),(14, 5159002685825210834404365860782080)],#[(1, 0),(14, 5135234237070931533126302674452480),(15, 53325809491418109668335390935326486881702318291285058952999896875008),(16, 6815085663753024732283029371088891372566670352756294586978585575360529711511796689565302763888227818078208)],16278⟩,⟨#[(14, 4161590891585467979517080434114560),(14, 4185359343878085644230114709520384),(14, 4185359340339747280795143620444160)],#[(1, 0),(14, 4161590891585467979517080434114560),(15, 43338864188657249071297018526592748585714037723974884199198752079872),(16, 5535468849652571721067908171854343898778977912773223980196456899297785715706127067398566714242577652711424)],14049⟩⟩
private noncomputable def D1d62167b0376Band10 : Band 8 := ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(12, 4043642196737297886478336),(12, 41476281542500987927861954656)],#[(1, 0),(12, 4043642196737297886478336),(13, 13144926923540331175772326988059714533501028899892016973920)],2144⟩,⟨#[(12, 4836395634990981744820320),(12, 39618918141002248048066562144)],#[(1, 0),(12, 4836395634990981744820320),(13, 12556502456009929407540836592380407862196182304051173001408)],2144⟩⟩
private noncomputable def D1d62167b0376Band11 : Band 8 := ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(14, 19810912098586682882595749279),(14, 19810913279250365592359943583),(14, 19810913279250365592359943583)],#[(1, 0),(14, 19810912098586682882595749279),(15, 51427044202961954362385732915677899863863561640216427738168126),(16, 2187357630571585142304450392110116164173097857183852963543701488174263345966973920128254904854558941)],15776⟩,⟨#[(14, 4260472614543929125937587314229248),(14, 4260495709862787043813340901015552),(14, 4260495729206780821330117460492288)],#[(1, 0),(14, 4260472614543929125937587314229248),(15, 44242330959032961059600322288052132876290092938221056103230931468288),(16, 5645500424082407495826846662349954904338775033951009487824687782958107786242968083058322585486952845279232)],13443⟩⟩
private noncomputable def D1d62167b0376Band12 : Band 8 := ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2555624462704768778452769156628480),(13, 2321420949353610543976415232),(12, 13022742997859859197349888)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 13269599436545398980665813959578660100341134858647500418923230134272),(16, 68899699468997446493473630992026292419740979845165147318740987646855999130255396917175340625041555456)],43717⟩,⟨#[(16, 2555624462704768778452769156628480),(13, 2321420949353610543976415232),(1, 0)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 13269599436545398980665813959578660100341134858647500418923230134272),(16, 68899699468390193899864694612784319342211434330995438295481578852799058131228072572369825792278921216)],40960⟩⟩
private noncomputable def D1d62167b0376Band13 : Band 8 := ⟨18,192,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(14, 2920756116422057817850553051387904),(14, 2920756116422057817850553076553728)],#[(1, 0),(14, 2920756116422057817850553051387904),(15, 30330634214257412735714314706834502720691045836322841405263209050112)],5952⟩,⟨#[(14, 59427397107334834623658899570),(14, 25669924654732342466807476582595)],#[(1, 0),(14, 59427397107334834623658899570),(15, 133444211026785601347072920467679906204205875625391511156396060981)],5123⟩⟩
private noncomputable def D1d62167b0376Band14 : Band 8 := ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 34227610749947287446595269820416),(13, 1452399427859368872546705408),(9, 2911047831905863104315)],#[(1, 0),(15, 34227610749947287446595269820416),(15, 1388444205835365243003910941102055570069268354978499748350132224),(16, 44154704285120791300914786514832244072037293056187547420910745073464914653401326904063773191232835748155)],32192⟩,⟨#[(15, 34227610749947287446595269820416),(12, 14510652475139988570243072),(9, 2911036748828737697595)],#[(1, 0),(15, 34227610749947287446595269820416),(15, 1388441549939541414122960295043992172410428887128044044516589568),(15, 21083085951214909567188596982111465129760881929648395361464526716590382183524193308011012546199867)],30459⟩⟩
private noncomputable def D1d62167b0376Band15 : Band 8 := ⟨20,256,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(14, 2390855727702885420090018116939776),(14, 2390907876692063686958980767166464)],#[(1, 0),(14, 2390855727702885420090018116939776),(15, 24828060143310838604064983211187613126519936361687058657976810233856)],7288⟩,⟨#[(14, 1856236621964550804708949418323968),(14, 1856231070238357339185882123481088)],#[(1, 0),(14, 1856236621964550804708949418323968),(15, 19275940204523837186259909261286865511723259607569613215610831921152)],5601⟩⟩
private noncomputable def D1d62167b0376Band16 : Band 8 := ⟨21,384,(-7),(-9),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(15, 747702156600474111256011099304239803),(15, 747702156595071723999609767156490939)],#[(1, 0),(15, 747702156600474111256011099304239803),(16, 993862847800325950746325357707620072952593233710864141955977182679549302)],8507⟩,⟨#[(14, 3095039000775645782139534399512809),(14, 2920726404047726249334980508016323)],#[(1, 0),(14, 3095039000775645782139534399512809),(15, 31235612205494572451937461663615841061083904734463966067746922905516)],8041⟩⟩
private noncomputable def D1d62167b0376Band17 : Band 8 := ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 3117827798686544472047616),(12, 42635925045259980687261337756)],#[(1, 0),(12, 3117827798686544472047616),(13, 13512624073279332757784272906026506369533949968052812744860)],2204⟩,⟨#[(12, 6045695018065724503080960),(12, 42637606207727882280954874012)],#[(1, 0),(12, 6045695018065724503080960),(13, 13513088012359087079606627483739803816675828676360608876700)],2204⟩⟩
private noncomputable def D1d62167b0376Band18 : Band 8 := ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2859866796573078786706471301191680),(13, 2536461807022220710027036989952)],#[(1, 0),(16, 2859866796573078786706471301191680),(16, 27622255920140625738277570130465230068370259531571456251569406168052224)],39936⟩,⟨#[(16, 2799019567762123775434629547294720),(14, 207983296273138390977279426560)],#[(1, 0),(16, 2799019567762123775434629547294720),(16, 14533385503865798623135394491324411795290731203714056694375160741888)],46848⟩⟩
private noncomputable def D1d62167b0376Band19 : Band 8 := ⟨24,256,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-1024)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def D1d62167b0376Band20 : Band 8 := ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773901436774356246274768896),(13, 12677279714812346944035733115904)],#[(1, 0),(13, 773901436774356246274768896),(14, 514267256257337110566449496534900742521078500594850398522577920)],5120⟩,⟨#[(13, 773901436774356246274768896),(13, 12677279714812346944035733115904)],#[(1, 0),(13, 773901436774356246274768896),(14, 514267256257337110566449496534900742521078500594850398522577920)],5120⟩⟩
private noncomputable def D1d62167b0376Band21 : Band 8 := ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 7254916129735909776031744),(12, 52540654580510542699275340444)],#[(1, 0),(12, 7254916129735909776031744),(13, 16652213636043750137195590702221913265396493996673811581596)],2716⟩,⟨#[(12, 7254916129735909774573568),(12, 52542335742978444292971416220)],#[(1, 0),(12, 7254916129735909774573568),(13, 16652213636043750137195590702221913265396493996673808665244)],2716⟩⟩
private noncomputable def D1d62167b0376Band22 : Band 8 := ⟨27,576,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(14, 44571282410626239870619471479),(14, 3207624136717671388304424080258560)],#[(1, 0),(14, 44571282410626239870619471479),(15, 16654775591133562751730305288905879603795517955670118799563990746231)],13824⟩,⟨#[(14, 368002616375172347307940793810944),(14, 2886242039548465959152474824810250)],#[(1, 0),(14, 368002616375172347307940793810944),(15, 16896672143156537416875557881851371631716914466215484654310459252490)],9107⟩⟩
private noncomputable def D1d62167b0376Band23 : Band 8 := ⟨28,384,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(15, 1304886657139503576558213711085),(15, 1901475902113447717648701310189)],#[(1, 0),(15, 1304886657139503576558213711085),(16, 631890008394288257128077310007707045673855086057591381552839559642)],17645⟩,⟨#[(14, 35494218620221924227390244485527),(14, 7159091307791826827748964647)],#[(1, 0),(14, 35494218620221924227390244485527),(15, 184320718017130088273543294802111199827186202640159954979738055358)],14743⟩⟩
private noncomputable def D1d62167b0376Band24 : Band 8 := ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 69332500955723591215407431680),(14, 3245314286579593316032314007889920)],#[(1, 0),(14, 69332500955723591215407431680),(15, 16850660890098272252879786577955538980121746351230725370471021291520)],10240⟩,⟨#[(16, 2068841061468062149887350758440960),(13, 12678517768182928347025800958976)],#[(1, 0),(16, 2068841061468062149887350758440960),(16, 138047775250728166663236850339439768046163533382522161298918403272086528)],32768⟩⟩
private noncomputable def D1d62167b0376Band25 : Band 8 := ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 74285470089776679606928015360),(14, 3470014117392501183753793811081925)],#[(1, 0),(14, 74285470089776679606928015360),(15, 18017372083120285613385950171604424218972001749561880637458060847813)],10949⟩,⟨#[(15, 28523132465814035318532110024704),(14, 2739847371661041048491846041430725)],#[(1, 0),(15, 28523132465814035318532110024704),(16, 233081773609905491470662902263157088769519637454160314408373824923183813)],30149⟩⟩
private noncomputable def D1d62167b0376Band26 : Band 8 := ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 4687384573618659179098734721990656),(14, 4687414324680881474030253989953536)],#[(1, 0),(14, 4687384573618659179098734721990656),(15, 48675484650433567563190119734886710319022972571862930391135110037504)],14790⟩,⟨#[(14, 1279121736144150967922064090),(14, 31010840172173551907027434202)],#[(1, 0),(14, 1279121736144150967922064090),(15, 80503148062362995665710812726573592584315401299675797473818036)],15066⟩⟩
private noncomputable def data : Array (Band 8) := #[D1d62167b0376Band0,D1d62167b0376Band1,D1d62167b0376Band2,D1d62167b0376Band3,D1d62167b0376Band4,D1d62167b0376Band5,D1d62167b0376Band6,D1d62167b0376Band7,D1d62167b0376Band8,D1d62167b0376Band9,D1d62167b0376Band10,D1d62167b0376Band11,D1d62167b0376Band12,D1d62167b0376Band13,D1d62167b0376Band14,D1d62167b0376Band15,D1d62167b0376Band16,D1d62167b0376Band17,D1d62167b0376Band18,D1d62167b0376Band19,D1d62167b0376Band20,D1d62167b0376Band21,D1d62167b0376Band22,D1d62167b0376Band23,D1d62167b0376Band24,D1d62167b0376Band25,D1d62167b0376Band26]
private noncomputable def bank (j : J) := data[j.val]?.getD D1d62167b0376Band0

private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (7,6)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m13 : ([9] : List ℕ).contains (ix (q 13)) = false) :
    siteScore q ≤ 137616 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,59} : Finset I) := by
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137616:ℤ)+1)) := by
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
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e13 : i = 13
    · subst i; unfold more; rw [m13]; simp
    simp [more,e13]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D1d62167b0376

namespace TileEight.Pack.D574b0256b6c7
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[31035,32315,32715,34427,32955,37643,26475,38214,35483,38782,25163,48720,24507,34800,43272,40563,24507,46658,26475,49669,42940,38318,22939,76368,36219,38398,41126,49395,29179,108976,29787,46562,37403,34171,38638,105840,31035,35947,37003,54176,31035,80512,31035,45605,50836,34331,31035,113680,26475,46683,37131,45909,31035,51953,38350,52304,38206,36219,31035,138768,31035,36475,50940,47050]
private noncomputable def cols : Array ℤ := #[0,14151,(-155),(-6331),(-6331),(-155),14693,0,14256,0,(-16507),(-21115),(-21115),(-16507),(-6328),14448,(-155),(-16507),(-24891),(-28475),(-28475),(-24891),(-16507),397,(-6331),(-21115),(-28475),(-30523),(-30523),(-28475),(-21115),(-6331),(-6331),(-21115),(-28475),(-30523),(-30523),(-28475),(-21115),(-6331),(-155),(-16507),(-24891),(-28475),(-28475),(-24891),(-16507),0,0,(-6331),(-16507),(-21115),(-21115),(-16507),(-6331),14814,0,14397,0,(-6331),(-6331),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,some (1,1),none,none,none,none,none,none,none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (7,6),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 15 || !([49] : List ℕ).contains (ix s)) && (i != 39 || !([15] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def D574b0256b6c7Band0 : Band 8 := ⟨6,8,(-6),(-16),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(9, 3467791543006478336),(10, 1173214762176525714325633),(10, 1020769570846831406055424)],#[(1, 0),(9, 3467791543006478336),(11, 22689331336852386282774347666230635478652308490369),(12, 13442740538429568792877695641578966069920818117755975397499988144252624953282689)],481⟩,⟨#[(9, 2258575043040690176),(11, 198329976370600549611405440),(11, 178991881019443533333069824)],#[(1, 0),(9, 2258575043040690176),(11, 29976814843519139120330266586686191170221863534720),(12, 18068197986964757908549957080606953186337587855052619991921158874974791112982656)],1472⟩⟩
private noncomputable def D574b0256b6c7Band1 : Band 8 := ⟨7,24,(-47),(-49),#[6,20,27,34,48,55,62],{13,41},(3, 6179021927235092185487472836282371034437040838313442017279),⟨#[(12, 16324484034532487141523456),(11, 46743423739843171611918),(11, 228598599613089653367719400),(9, 4140141153889642838976),(12, 16324484034532487141523456),(12, 73617521650359437042098622204),(11, 43570945483077409575076896)],#[(1, 0),(12, 16324484034532487141523456),(13, 2586459779982806519575537801870492244773116505184388366),(13, 22956981637872798133593006129296857137975476006436727904776801402041938790414449298166),(13, 73675141960288810712499977443727286517906774735344279632122425207410973279910690670901847216081494200383302978742),(14, 6266531027969839697158330214168514084264798029070465524575585715738450314886832815612551700738529737344161303726324646410261447778580177715655393250486),(14, 5840891801614649138619581564822537976848336505290610732629987900988112038556591481065422859410235889470635293094411553927067362796340010001768451760099564291389842287163950523784114),(14, 1943521469798691185517246642340411797795479394480764655503198360995795980562806649209070744957175322288770873118901209544314275528116483549790471880244603877119981046830394649226045942432600540091310350492016594)],15034⟩,⟨#[(12, 16324484034532487141523456),(9, 115877391951502266144),(11, 226178531477183647263409624),(9, 4112416994376988982205),(12, 16324484034532487141523456),(12, 73153035788941482767822905029),(11, 189144328758310172170329399)],#[(1, 0),(12, 16324484034532487141523456),(12, 4806597024151283023837694418443259568494571346854176),(13, 22896265742634296770782841168761465208975352815931479614894084851914146229809547511544),(13, 73412072878170362320203899726068328640866312586934059512241073265984472114333591597033648772625586303593836095669),(14, 6244152968512559619991430951947138307049891503000217134691261041658104164980362785610397912662057349301582612837868122780321716178953089702145179863221),(14, 5809484859629506581251351997768592956533123267215306475501350941400564711473976754647168351077938596869357095716038133618857395531656966579350564328914461316436874578466699621603194),(14, 2242761331865629909132002772363401710853652522426735959296157244604062271890443498427710139593291198372126714827407106052975508862195815612085183144272030676324487584874218353557468990613018056565074940574588081)],14233⟩⟩
private noncomputable def D574b0256b6c7Band2 : Band 8 := ⟨8,16,(-44),(-42),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(7, 28430500167162546),(11, 266848080630032806235346944),(10, 770271037694449074946669),(12, 51580516141695601331811805683),(7, 47622477119937589),(9, 3794675070973371940732)],#[(1, 0),(7, 28430500167162546),(11, 41467676881646692174587014435401445458314679920690),(12, 17858077368681977591245322031922116378303413555213657311831228537092412065587871),(13, 192904717393465553976349608802497865080522135586429122217320469868167931350484430859412603478082923221354126945426),(13, 485424870912722202534788853767053537748597761404171872386126984913948500693669034359526290192246674126959871104349049607920453274562236861639),(13, 1296536868292621213884333196035733713771325888214901115805826584358250961083044357428424013346018118598828011978415632714870830512072451551261840628862610469558399061571)],5569⟩,⟨#[(7, 33482346214726331),(11, 52119175628092352905034),(10, 819695696374854113238730),(12, 58002614825594975239871953802),(11, 203501307803940929946688854),(9, 4124106232509096239571)],#[(1, 0),(7, 33482346214726331),(11, 1355856042420491476448200735893816484252366929797),(12, 5452043660480375169248406865858959858659936887991451459974048762990863069792847),(13, 140970578392089881868653563445559755116766151330043095827009148345514932408609413202642101921991045595641518675417),(13, 474267125030169434047669456992584444495419806709643744901081624552430856137454431091475323964837962653287152740343672511663377812868224097071),(13, 1277205037825541120728654808475081542048708510612415570591666303757486509451465965523711002037564628330607659961455344636667880889274150554777883845021349173760497286402)],7451⟩⟩
private noncomputable def D574b0256b6c7Band3 : Band 8 := ⟨9,24,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(10, 664731798200174314496),(11, 31685543140019610778848),(10, 878201808233986449962204),(11, 126529050329710636914615358),(11, 202323265269912461536853984),(10, 359045452145819675305)],#[(1, 0),(10, 664731798200174314496),(11, 6428090171909631687587443095095486296641572064),(12, 5379426369481426424742704587401828095563692824964235662788049103229794004227516),(12, 221248497873453333575286411359524393701786107112136180282159846968850336311832784330534805218996686928378),(13, 271516857170239063520206642542857243335831499028041009723195213915386895807876549093599220415733660852968772114971750139915119386171397075418),(13, 672243177663937462546083357247741567937545498627587055317755452314305313618751915007078928799949864420969175976618549171928877387304116806986352645446011406278286939267)],6220⟩,⟨#[(10, 664731868431479537664),(10, 604979923537118667798950),(10, 182217014521606126993888),(11, 126519828290739271995763717),(12, 46665549000204063269034575940),(10, 186937392838823266056734)],#[(1, 0),(10, 664731868431479537664),(11, 11704150630394256217676799541101397025170927858086),(11, 2300375484683344324068043003642493127891634300740694847540604902411481990),(12, 210467092194333260375284289633870858934317073351678811615183773985196083557312653457957954724076296386443),(13, 364284431656438671533323919333582326526896058997931218440762266592073035182626443053651148286381769477526945028230859018180244457271419072463),(13, 938323423523822663591218252789225368539507876489413609072536273852916657564623128659915424307479942912225228896973901326950279877032661725463333073109660911982627631597)],5399⟩⟩
private noncomputable def D574b0256b6c7Band4 : Band 8 := ⟨10,16,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(10, 680684856953819628107328),(10, 820131494326975653694464),(2, 65523),(10, 642943502492216710496864)],#[(1, 0),(10, 680684856953819628107328),(11, 29015841006901756031166463899164503277777356626496),(11, 4395107598364207623956106924173395741374473865603640319860878712374342211),(11, 948010550528374730862684241460281873653320823556023871126730690391601779704409996191722112267427)],1881⟩,⟨#[(10, 677139623323851817547325),(10, 686219533689841805004000),(7, 36310271995682816),(9, 4427235468048070607328)],#[(1, 0),(10, 677139623323851817547325),(11, 26365575214145375165327637275303803856303932631837),(11, 4205216853737317270996495077488763560875183949964834176476993049480325917),(11, 885907666583709164608389559617952977673520341710209184995133524690309988855771288211770523118845)],1698⟩⟩
private noncomputable def D574b0256b6c7Band5 : Band 8 := ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(12, 18138463203915170648686592),(9, 4140141153889642840512),(8, 36170086419038208),(2, 65523),(8, 13889102078677990848)],#[(1, 0),(12, 18138463203915170648686592),(13, 2749441075194058749184459425040897861221529693816020795840),(13, 6807286385280676666324416179462569857464945471240966259353901242601028841179048313280),(13, 16966768557087243888199726132074775788500800003956300122078720236937189202911224780240659191806100331849026396611),(13, 59872653538883583588871789442856293282087828004832330839864018731442439889444288915164885489287488143639300012505238618069103254570766721667)],4699⟩,⟨#[(12, 18138463203915170648686592),(9, 4112416994376988982205),(8, 54254853676908544),(2, 65523),(8, 13672084858686455229)],#[(1, 0),(12, 18138463203915170648686592),(13, 2731048883563088130416047882352949626087058135927223722429),(13, 6761749538896078863540293047687032440644175788497766834318568510789857604619854127549),(13, 16854024786282681226765391311398174476098232800050645709584512656879731302472531368645131608802011647654749536704),(13, 59314373337911392470622369833802938921486938161479500825586362410958246390189316636847197622486320843753439046765725570029690980478548419197)],4757⟩⟩
private noncomputable def D574b0256b6c7Band6 : Band 8 := ⟨12,16,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-16)⟩,⟨#[],#[(1, 0)],(-784)⟩⟩
private noncomputable def D574b0256b6c7Band7 : Band 8 := ⟨13,48,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 1218753083291008184467587072),(10, 680684856953819628110400),(9, 1186367487239598014592),(6, 156374441799715)],#[(1, 0),(13, 1218753083291008184467587072),(13, 3534318279625975701555365834951756907246312156868468802112),(13, 10693454283235780692904478651983800972934565895062105945737824437166565941325402735296),(13, 27791054841827265644506393823842626060742740546716374142713833310846015011620225483706091686605583549920552706787)],5155⟩,⟨#[(13, 1218753083291008184467587072),(10, 677139623323851817547325),(8, 9259541571370516608),(6, 156374441799715)],#[(1, 0),(13, 1218753083291008184467587072),(13, 3515926087995005082786954292263808672111840598979671728701),(13, 10647917422370103484373099057380705532884071440350472807863332532126318570228245570237),(13, 27678311035169286966181119180398129274266871701092961508096899932218593624626485051094485095136025824379972879072)],4960⟩⟩
private noncomputable def D574b0256b6c7Band8 : Band 8 := ⟨14,24,(-12),(-14),#[27,55],{13,41},(2, 226853613206411008601973243533410871978),⟨#[(10, 855412957040536717459456),(10, 855472751178913375473664)],#[(1, 0),(10, 855412957040536717459456),(11, 33081556406512352682776092293239958512608938860544)],628⟩,⟨#[(8, 6917635407014289408),(8, 13862080065369587808)],#[(1, 0),(8, 6917635407014289408),(9, 24532325595296232769191311470158478934112)],192⟩⟩
private noncomputable def D574b0256b6c7Band9 : Band 8 := ⟨15,32,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(9, 30031251601445683200),(9, 2391217747349790064896)],#[(1, 0),(9, 30031251601445683200),(10, 365705934584425948166871118882007626752065792)],259⟩,⟨#[(9, 2307092295352909824),(9, 2391217747349790066435)],#[(1, 0),(9, 2307092295352909824),(10, 361520461471298405066271611213977879230942467)],259⟩⟩
private noncomputable def D574b0256b6c7Band10 : Band 8 := ⟨16,32,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(11, 1494197537771544381312),(12, 605053385832055056631936),(12, 605053385832055056631936)],#[(1, 0),(11, 1494197537771544381312),(13, 95827746494145179161261365833053857669979682196426752),(13, 237258008519183090000033242675201650008168110911001473768535966971177868460038272)],2176⟩,⟨#[(11, 281956250154223083481989120),(11, 291476543217473703668740096),(11, 291476543217473703668740096)],#[(1, 0),(11, 281956250154223083481989120),(12, 1419461162679286745475789419061802598942810608618954752),(13, 86838486036421928342102134570351084668003726696101636284155276628545476215597201604608)],1990⟩⟩
private noncomputable def D574b0256b6c7Band11 : Band 8 := ⟨17,64,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 1218753083291008184467587072),(10, 1107886564896104448000),(9, 5775866522186711040)],#[(1, 0),(13, 1218753083291008184467587072),(13, 3017556642401154442800221138749039337495817601854996480),(13, 7471108380414663316474388158709705106633208743858879505092383879477516357718245376)],5440⟩,⟨#[(13, 1218753083291008184467587072),(10, 1107886564896104448000),(1, 0)],#[(1, 0),(13, 1218753083291008184467587072),(13, 3017556642401154442800221138749039337495817601854996480),(13, 7471108376879890657394497545978476179191601404234294153108405382744773584053862400)],5120⟩⟩
private noncomputable def D574b0256b6c7Band12 : Band 8 := ⟨18,24,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(11, 174127826240381456411788032),(11, 174127826240381456412181248)],#[(1, 0),(11, 174127826240381456411788032),(12, 862186613892369383460921464465929454448155638709356032)],744⟩,⟨#[(11, 21865456534051342534472),(11, 2362340108815577925448)],#[(1, 0),(11, 21865456534051342534472),(12, 27052948674800132573688695312970692288677591453328)],688⟩⟩
private noncomputable def D574b0256b6c7Band13 : Band 8 := ⟨19,72,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(12, 16324484034532487141523456),(10, 664731727625271705600),(7, 36312488333024960)],#[(1, 0),(12, 16324484034532487141523456),(12, 315774292225772316665423842933345826585352561229824),(13, 977856783028516099439262417954287180094543056177286036462539464411500010356298219584)],4024⟩,⟨#[(12, 16324484034532487141523456),(9, 6931066266442727424),(6, 272473764663165)],#[(1, 0),(12, 16324484034532487141523456),(12, 315770009437091493506689180120649222092987269906432),(12, 447673024487048322550807910779923624521045293035467108696061633384630514864189)],3829⟩⟩
private noncomputable def D574b0256b6c7Band14 : Band 8 := ⟨20,32,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(11, 116075768148936576552570449),(11, 103873182380572754050549248)],#[(1, 0),(11, 116075768148936576552570449),(12, 544520456870343979852268169802063007284258533916613713)],736⟩,⟨#[(11, 43842459650333824094045696),(11, 43826070943203431802209792)],#[(1, 0),(11, 43842459650333824094045696),(12, 217053649032052556590589981103087900623967822805994496)],258⟩⟩
private noncomputable def D574b0256b6c7Band15 : Band 8 := ⟨21,48,(-7),(-9),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(12, 44571282023183813498447500274),(12, 44571282023183813503130047474)],#[(1, 0),(12, 44571282023183813498447500274),(13, 28249544141023243291258908895531665249183119884740941801444)],962⟩,⟨#[(11, 194373051984631168178324466),(11, 174113652223405900420846444)],#[(1, 0),(11, 194373051984631168178324466),(12, 912316666823220196497902490350363690347478511215593310)],962⟩⟩
private noncomputable def D574b0256b6c7Band16 : Band 8 := ⟨22,40,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(9, 2887955294275582464),(9, 2954421028250150060352)],#[(1, 0),(9, 2887955294275582464),(10, 446668884976118033695603237424245355842073920)],320⟩,⟨#[(9, 2887955294275584000),(9, 2954366985054621614400)],#[(1, 0),(9, 2887955294275584000),(10, 446668884976118029981783119568104531144704320)],320⟩⟩
private noncomputable def D574b0256b6c7Band17 : Band 8 := ⟨23,88,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 1363847796936364802896827136),(10, 151669273889228143952704)],#[(1, 0),(13, 1363847796936364802896827136),(13, 788110233181215262346123628644298313189888724121312564800)],4992⟩,⟨#[(13, 1334833577265613702704660480),(11, 99205451913979971108864)],#[(1, 0),(13, 1334833577265613702704660480),(13, 3304969719811650241306537960680585001318110155318231040)],5856⟩⟩
private noncomputable def D574b0256b6c7Band18 : Band 8 := ⟨24,32,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-128)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def D574b0256b6c7Band19 : Band 8 := ⟨25,80,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(10, 369656020914950963291),(10, 648513734796207924246144)],#[(1, 0),(10, 369656020914950963291),(11, 12546639882871661272617112227860783074513138877147)],640⟩,⟨#[(10, 369656020914950963200),(10, 755947572281492352860800)],#[(1, 0),(10, 369656020914950963200),(11, 14625727703051235917341807943815561636051964265088)],640⟩⟩
private noncomputable def D574b0256b6c7Band20 : Band 8 := ⟨26,48,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(9, 3465546353130699264),(9, 3545294425261074383232)],#[(1, 0),(9, 3465546353130699264),(10, 536002661971341639691959861337866262071014784)],384⟩,⟨#[(9, 3465546353130700800),(9, 3545240382065545937280)],#[(1, 0),(9, 3465546353130700800),(10, 536002661971341635978139743481725437373645184)],384⟩⟩
private noncomputable def D574b0256b6c7Band21 : Band 8 := ⟨27,72,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(11, 21271427105857665348246),(11, 130606500193020059442394614)],#[(1, 0),(11, 21271427105857665348246),(12, 323366038394906688665536965827474438114026359017359500)],1526⟩,⟨#[(11, 29049665111698440897232896),(11, 190779937316772558436594734)],#[(1, 0),(11, 29049665111698440897232896),(12, 544165151728880098789651511253517090989453765244150830)],1262⟩⟩
private noncomputable def D574b0256b6c7Band22 : Band 8 := ⟨28,48,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(11, 14180944648856775234507),(11, 42175455061889803293365474)],#[(1, 0),(11, 14180944648856775234507),(12, 104429330689222245563849691654481433766737839039465645)],1250⟩,⟨#[(10, 32529953756511940876),(10, 453568543337405164929676)],#[(1, 0),(10, 32529953756511940876),(11, 8773607068102522865056535292681077019872946471832)],652⟩⟩
private noncomputable def D574b0256b6c7Band23 : Band 8 := ⟨29,112,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(11, 33081949929286553960448),(11, 174137273279190205990306944)],#[(1, 0),(11, 33081949929286553960448),(12, 431160562434994652558158569765833605502405357405996160)],1152⟩,⟨#[(12, 15418011174900776517238784),(10, 605274854776934295601664)],#[(1, 0),(12, 15418011174900776517238784),(13, 3141376786387197599753191987713051540317809855486336958976)],3968⟩⟩
private noncomputable def D574b0256b6c7Band24 : Band 8 := ⟨31,120,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(11, 35452359922107487813632),(11, 203163303477834498455569728)],#[(1, 0),(11, 35452359922107487813632),(12, 503016761928830879745287233546217213076606190873609536)],1344⟩,⟨#[(12, 13604290341019712130121728),(11, 159641973971707848166147104)],#[(1, 0),(12, 13604290341019712130121728),(13, 6476206832913096393848160100392157719718470966362317259808)],3744⟩⟩
private noncomputable def D574b0256b6c7Band25 : Band 8 := ⟨32,64,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(11, 300848300618089233786601472),(11, 300848300611580124950167552)],#[(1, 0),(11, 300848300618089233786601472),(12, 1489435032024607747226467122138412897415106579502465024)],1990⟩,⟨#[(12, 1124492977347412945688659),(12, 1124492977321643141912659)],#[(1, 0),(12, 1124492977347412945688659),(13, 178137875746306538903761215582859913949782264834887846)],2131⟩⟩
private noncomputable def data : Array (Band 8) := #[D574b0256b6c7Band0,D574b0256b6c7Band1,D574b0256b6c7Band2,D574b0256b6c7Band3,D574b0256b6c7Band4,D574b0256b6c7Band5,D574b0256b6c7Band6,D574b0256b6c7Band7,D574b0256b6c7Band8,D574b0256b6c7Band9,D574b0256b6c7Band10,D574b0256b6c7Band11,D574b0256b6c7Band12,D574b0256b6c7Band13,D574b0256b6c7Band14,D574b0256b6c7Band15,D574b0256b6c7Band16,D574b0256b6c7Band17,D574b0256b6c7Band18,D574b0256b6c7Band19,D574b0256b6c7Band20,D574b0256b6c7Band21,D574b0256b6c7Band22,D574b0256b6c7Band23,D574b0256b6c7Band24,D574b0256b6c7Band25]
private noncomputable def bank (j : J) := data[j.val]?.getD D574b0256b6c7Band0

private noncomputable def test := oneRow pins free more 4 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h13 : q 13 = (1,1)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (7,6)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m15 : ([49] : List ℕ).contains (ix (q 15)) = false) (m39 : ([15] : List ℕ).contains (ix (q 39)) = false) :
    siteScore q ≤ 137611 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,13,23,29,35,41,47,59} : Finset I) := by
    decide +kernel
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 4 := by decide +kernel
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 4 * parityCharge 8 (bank j).d)) -
        4 * (∑ d ∈ range (64+1), parityCharge 8 d) < 4 * (4*((137611:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h13]; exact Option.some.inj ((show seat pins 13 = some (1,1) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e15 : i = 15
    · subst i; unfold more; rw [m15]; simp
    by_cases e39 : i = 39
    · subst i; unfold more; rw [m39]; simp
    simp [more,e15,e39]
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D574b0256b6c7

namespace TileEight.Pack.Dcaa16544f721
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[494553,515033,521433,548825,525273,600736,421593,610029,564021,620098,402649,779520,390105,556800,687977,614400,390105,753029,421593,792588,662775,618385,365017,1221888,577497,615607,632303,784089,465881,1743616,476121,752719,596441,544729,617794,1693440,494553,573145,586969,834836,494553,1288192,494553,702852,805865,533465,494553,1818880,421593,734261,586969,707821,494553,818773,614617,846396,609714,578521,494553,2220288,494553,583129,812965,756342]
private noncomputable def cols : Array ℤ := #[0,226146,(-473),(-99289),(-99289),(-473),235599,0,226265,0,(-262105),(-335833),(-335833),(-262105),(-98816),226974,(-473),(-262105),(-396249),(-453593),(-453593),(-396249),(-262105),5317,(-99289),(-335833),(-453593),(-486361),(-486361),(-453593),(-335833),(-99289),(-99289),(-335833),(-453593),(-486361),(-486361),(-453593),(-335833),(-99289),(-473),(-262105),(-396249),(-453593),(-453593),(-396249),(-262105),0,0,0,(-262105),(-335833),(-335833),(-262105),(-97648),235874,0,228431,(-473),(-99289),(-99289),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,some (1,1),none,some (6,1),none,none,none,none,none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (7,6),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 39 || !([15] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[],#[9],#[],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def Dcaa16544f721Band0 : Band 8 := ⟨6,128,(-6),(-16),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(13, 773846872449440057495912448),(14, 4355527062344241431844900927701820),(14, 4092790439276099341063884643385344)],#[(1, 0),(13, 773846872449440057495912448),(15, 22614987842623810178808731381749017088895196440425640477237209596732),(15, 1779403468480657071441055437205947128611926948690707737155795586283220044060384628516323178995123004)],5551⟩,⟨#[(13, 464324083696231962881556480),(15, 918364567066312081603151964650573423),(15, 750021394209134418630772656690724864)],#[(1, 0),(13, 464324083696231962881556480),(15, 37253791703376367800414638266980051947042119316261293813656146382447),(16, 5757354990944730993138784270720323623344045795264541720050369311985430485381002415702139661186531282849391)],24744⟩⟩
private noncomputable def Dcaa16544f721Band1 : Band 8 := ⟨7,384,(-47),(-49),#[6,20,27,34,48,55,62],{13,41},(3, 6179021927235092185487472836282371034437040838313442017279),⟨#[(16, 4381067324170928947085104524558336),(15, 10195023595806622046799764770491),(15, 1017721242660331420277633457366000128),(13, 16580163741622679843238373038632),(16, 4381067324170928947085104524558336),(17, 45126980918317649161458300176182208172426),(15, 199431721243141260793134021840655245)],#[(1, 0),(16, 4381067324170928947085104524558336),(17, 186348784823336094711461276496150910461446973798493472401696045386845883),(17, 7365209580734421011018762897977073639800804872347765185841586670894324936031567431645020243071268352084088893627),(17, 6201483120587002783290075986157225641814507733773512143824797812540305669278346614736405770391007598642026084055555340773510794759498804080958425827),(18, 141615359540030335592380989679523565193488220502637951661162051501834376762370917221860542510639200831003063617952494055883741515091473126096564491464730382321359376917680747980086619072713509603),(18, 37783344444605191537100111502053977144572189933703202046684736723754968609931753979410423173598434289380670656146467860662505260729526448120506845394050975870717797332517425263105912012592781097308444404725981350871099089336258649197),(18, 3372766229107759333205332056890805637713567468872517903357216119331721757448951445418394264029465203301049435893035289605013674007787636611083594956452071815183967752118123592029025351439779340605710993104978924594297366174489026074215897193782067188443569461432632881146)],253562⟩,⟨#[(16, 4381067324170928947085104524558336),(13, 1249879628361243738193063975),(15, 1065669152279291413780764344514995870),(13, 14856950904702840708950792533872),(16, 4381067324170928947085104524558336),(16, 333537470348799200245495183940034296556),(15, 1069686901646625391791672839205087413)],#[(1, 0),(16, 4381067324170928947085104524558336),(16, 22747828060534033857978993575207598480056825572472794607893323649063),(17, 7712209394667676309534519707407847887164573033698739970603998373127013735577719143216371559763325287550545458885),(17, 6296306956204740202099861998948286103556420311288557057561091837608596033711853655031319702726747817492905703571160299054331938092395358148010610229),(18, 143780744890324193427578993787254917878966456114601113210530455085050106369258936813673152402188835783128895348291636064797436317046586333203036725461141268289788811610892204021935074015593139765),(18, 36579152844328554095015829911574910039998283028824998007511359141663332744255940457628676816488594376538404601714650194059575650199257897516797628913680434575980180799044074310046258480879748381218217954310587674421984850730576873761),(18, 3962069676526026030212508657244175615036664214529124777646290376724409988245702840714300873891966422832248683106332317492017766924569043626582484667011659432522289807397663382875599397165227442710622886384859896868349304744242642169747872733932633646735390090253504737750)],237654⟩⟩
private noncomputable def Dcaa16544f721Band2 : Band 8 := ⟨8,256,(-32),(-40),#[7,31,39,55,63],{15,23,47},(3, 3699006286245332089510662113102083562365875103920807140205),⟨#[(11, 83282179574540143959292455),(14, 4381184091854296439253815834471857),(14, 2683780117949285289148900702159400),(12, 41152209601676431822078889984),(15, 867540336177974194450723468201544507)],#[(1, 0),(11, 83282179574540143959292455),(14, 1443819591860671802386399465230215871116938959806929168680497112),(15, 1524807529086481481773429539118954001797947565808109921562157345946529708533950267024016169853006336),(15, 67612964030588631650836794253168638813648194635620680671118029650111895185132662959264157952640039019562470442726281496067659969024),(16, 174948471666853351703712094553442556825107673283672786395816101751063994313464399114970714868378208151549996409705121372161504975880302000445888946782350974873202517302345019)],42811⟩,⟨#[(10, 273243176906850022400),(15, 688603652335643867527624125526231001),(16, 267692949185772732705589738282218998587),(11, 83322836194320081313214385),(14, 4730763119509405980981099438505945)],#[(1, 0),(10, 273243176906850022400),(15, 27933304219067837685249925182822916497804561175752969452609473824729),(17, 20118356921392159363896228973587344918215154562200795205786708183887795803494596745113969711906877029888281482004),(17, 13478447660461314553450184758492950991709722278976351676605578760265973830403254387250756138348327794101649990104680716474995589649618691414811810501),(17, 10893599093241176288939537527331859496751698530827276358216341174940847721045978809236568796313530854448619318874112187047005429546564378938666085098998963562552735297086777684488837790)],87082⟩⟩
private noncomputable def Dcaa16544f721Band3 : Band 8 := ⟨9,384,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(14, 180517785095538992762977796641),(15, 2249758261191093334836881638233),(15, 596323290021135109098127358664638464),(15, 669819393967390386527158458852395474),(16, 190347314990472375636148868226836830495),(12, 1316692385475732180578)],#[(1, 0),(14, 180517785095538992762977796641),(15, 468640393907698425518901527151424746530810503937940397794084218),(16, 2057816814758807853606618211583431633976733724158702138707771423619171512967972631258679534221220426433914),(16, 22686539930363695416292017272474577474454322664898179949467785012448262846206268208136488794190488800829632771073377463927560263180456070988),(17, 8801069228427440355837452214683292435061475132112992321785527375148981924133984597838968929756623913626586173020486447831868967130915065421711087728127288792817744294444405294617798763),(17, 5849313805633451241544931597765365885663419707241846713819767072657308276787070994885186434827275128098902950346092975802120338387780897392922752165794456893437663112990757023716940611240161850875943772558159935337871053)],101945⟩,⟨#[(14, 214911405926103400515383164928),(13, 13229751686673476227602485090223),(15, 784185933815895581700949027296666624),(15, 669815461040801404793683755835345628),(16, 231782232779852747907273178776067878879),(13, 7240644912196906012322356370596)],#[(1, 0),(14, 214911405926103400515383164928),(15, 8792757091747309570615338423513732318344001579098050714160612415407),(16, 3454042795949034395099912718600473570562809552865318866366700825573192620881978481100788268532137320610735),(16, 29936159706302416018440761940560146691002222772389547949887722419883215143103406483755211774754744080086289279538664158964487031034779649675),(17, 11129226328743113961561658401343125614882538637882005624364059383009774757113299768323578128505979989177170479870271645964429595335108501161771900377313913426390884451176693618956138090),(17, 7648637889160775659524915498122024144291959338106257543118849339244259108842812102753930115849505106545948908578440026852074293098275092239080627753540217736638351591889375199818269094349877389107254832209442957091771150)],109039⟩⟩
private noncomputable def Dcaa16544f721Band4 : Band 8 := ⟨10,256,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(14, 2770913821258819745374187813462567),(14, 3287204928240364183909841980424192),(16, 200207637161636757425597722744106358430),(14, 2953942821627750685196839091971177)],#[(1, 0),(14, 2770913821258819745374187813462567),(15, 31454743933165731976017030160333360985608187631783577989625689776679),(16, 8073423097886344352735538224893772184511787435520621379970814969613077968960701146150511624929124119328965),(17, 13071251124473694626842490817792166922871770271751706003158806949768129368678060309549784232404363481233319619418252144349832364973174720587096186158)],66994⟩,⟨#[(13, 19928172555112798219711544172400),(14, 3582441829593889254043868921483593),(15, 987377831868017352132651563919793940),(15, 718953499181205627022503743995267860)],#[(1, 0),(13, 19928172555112798219711544172400),(15, 31844752266167037038759669370961379463954467186651028455088897962169),(16, 6116276281671668847809566640908690248976964557343606380028229302896558541667490080152850432782454619541453),(16, 44639492754073555707518536862929926931157467813418269987031453405069010612905386349875058150314699660045949319450448435505087404891115805409)],62912⟩⟩
private noncomputable def Dcaa16544f721Band5 : Band 8 := ⟨11,640,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(16, 4867853820352182559923677972922368),(11, 303512987143288401814276056),(12, 9673768316759992380162048),(13, 10398696484968761956004108701800),(11, 247980908777333682845550185)],#[(1, 0),(16, 4867853820352182559923677972922368),(16, 54161674305630093965580207985152561031162733214601631065880487729301464),(17, 589626296719831365057904209891400436213127139414653169089492702315723016430384209000976014172802564079628584920),(17, 1211339136807109797772930362343079739034737119793750263682408483966608254498181312347808810728594617259477769406695509342284333057138730722484295744),(17, 1017866915272792215883677952132882584716878025915507962666781849310968629571087165422267690346965909255669558000959746349588819145668688722965413286116358007581535395838733275318329001)],71721⟩,⟨#[(16, 4867853820352182559923677972922368),(13, 12321173689700296396751451853680),(12, 14510652186839243674353664),(15, 904298546770755474677928005732423444),(11, 216352195171831417524979095)],#[(1, 0),(16, 4867853820352182559923677972922368),(17, 2198181571795504246114467551465565763560642567298224202506203069132457382768),(17, 1460942242559533678749186803168026150839465181503269962344582511178846215542689390867537248040002413549410325360),(17, 5320372015605138220039805551270418498451422207442824516045791027411172356579485997613684718135235190464979332963130587864206810711622743453466126980),(17, 3721556280642401615141538864030395279976706691584188274593811418808395653221758354240584297676509403827541384305032024272242951950147707432783391197241581361856863869087283885743960091)],93595⟩⟩
private noncomputable def Dcaa16544f721Band6 : Band 8 := ⟨12,256,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-256)⟩,⟨#[],#[(1, 0)],(-12544)⟩⟩
private noncomputable def Dcaa16544f721Band7 : Band 8 := ⟨13,768,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(17, 327117316637004539531002937912328192),(13, 16384545339130296543076838750681),(13, 12678053616226060055440103838720),(12, 59421125428193867261175991296)],#[(1, 0),(17, 327117316637004539531002937912328192),(17, 2923046463073250359435252412848670252884181459706855670326445833080437610969),(17, 3445776316404345752452525483930102518800555544738694949627625784182673801450554148646511792028119525574585757145),(17, 2889491468058051354832031749521005830077317492206433288074713428718498236209972827826410307946494571258387233343316115087028925585856702851337828825)],82393⟩,⟨#[(17, 327117316637004539531002937912328192),(13, 19928315231122794932911746195312),(13, 12678053616226060055440103838720),(15, 904255316666605219514703848985876243)],#[(1, 0),(17, 327117316637004539531002937912328192),(17, 3555140822994970174082009054468221473741691313360721312384810393949446348656),(17, 3865875075997194193677630418583433831086909312568040946544924601634454079522443832250527392133605011807314916208),(17, 6918528929926006605217102581806675577608811530432214061402597668890878740845612192556423490599522369954192490324391464178619572763277085134081657475)],103043⟩⟩
private noncomputable def Dcaa16544f721Band8 : Band 8 := ⟨14,384,(-12),(-14),#[27,55],{13,41},(2, 226853613206411008601973243533410871978),⟨#[(14, 4381178746822025670007210654040064),(14, 4381178746821804295566702623588352)],#[(1, 0),(14, 4381178746822025670007210654040064),(15, 45496067029164432803898627647806135261590732928536571508286711398400)],12288⟩,⟨#[(13, 11409784027116392992519237926912),(13, 15213200111963457577643415700992)],#[(1, 0),(13, 11409784027116392992519237926912),(14, 1079918863680741363365544995431573199154982979886640062548411904)],6144⟩⟩
private noncomputable def Dcaa16544f721Band9 : Band 8 := ⟨15,512,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(13, 252805839747997111120799203328),(13, 16124280308425346352496974502154)],#[(1, 0),(13, 252805839747997111120799203328),(14, 664313330405933178330212957384917537336425383441051997291321610)],6512⟩,⟨#[(13, 4811841306452972561139992756224),(13, 16124633314764673824215963218393)],#[(1, 0),(13, 4811841306452972561139992756224),(14, 849230709566462210736490884268475558807368096094852466483548633)],6512⟩⟩
private noncomputable def Dcaa16544f721Band10 : Band 8 := ⟨16,512,(-16),(-12),#[31,63],{15,47},(2, 141784319550391026433849381059715312298),⟨#[(15, 2535455950045207441204041500672),(15, 2535610697272628716194171471872)],#[(1, 0),(15, 2535455950045207441204041500672),(16, 842549756346688886678159014188860368862728073332735410190193561600)],16384⟩,⟨#[(15, 1298917544854531021510503438819665172),(15, 913869600810494389133651937702445056)],#[(1, 0),(15, 1298917544854531021510503438819665172),(16, 1470632768363744913346427401328736458927550179382123013269716364768322836)],29972⟩⟩
private noncomputable def Dcaa16544f721Band11 : Band 8 := ⟨17,1024,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(17, 327117316637004539531002937912328192),(14, 297123744422657687953814323200),(13, 1547613966827285314975825920)],#[(1, 0),(17, 327117316637004539531002937912328192),(17, 217407063529860668000543566026613022115641953569946404284913692379709440),(17, 144491777662907290172977511478268906609493257732653883977716481125479698573246892157666932329395678217240576)],87040⟩,⟨#[(17, 327117316637004539531002937912328192),(14, 297123744422657687953814323200),(13, 1547613966827285314975825920)],#[(1, 0),(17, 327117316637004539531002937912328192),(17, 217407063529860668000543566026613022115641953569946404284913692379709440),(17, 144491777662907290172977511478268906609493257732653883977716481125479698573246892157666932329395678217240576)],87040⟩⟩
private noncomputable def Dcaa16544f721Band12 : Band 8 := ⟨18,384,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(15, 747702156600474111256012641304131354),(15, 747702156600474111256012641345222426)],#[(1, 0),(15, 747702156600474111256012641304131354),(16, 993862847800325950746325357708287393752366492468998141396789512401219124)],13722⟩,⟨#[(15, 3803268169128423556601679307259),(15, 69893183494187198350430602662734006)],#[(1, 0),(15, 3803268169128423556601679307259),(16, 46453960719469339466246186592597852820364044325247172547311681649363633)],7990⟩⟩
private noncomputable def Dcaa16544f721Band13 : Band 8 := ⟨19,1152,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(16, 4381067324170928947085104524558336),(14, 178274246432220173088891863040),(10, 651141243370754540084775)],#[(1, 0),(16, 4381067324170928947085104524558336),(16, 22747859954974621898903309549108630653315068562023924859740151087104),(16, 77250500147346313053926040941786285267405354866008383665967377617664520352413155504813313690135693820455)],63911⟩,⟨#[(16, 4381067324170928947085104524558336),(13, 1857136760192742377970991104),(11, 154783235339610479656961024)],#[(1, 0),(16, 4381067324170928947085104524558336),(16, 22747840671423847157372213569611686973675367230809385963130372227072),(16, 143463964325136244016291759424948592593784188518970611382941220218454117702372021137991727252565410186240)],61312⟩⟩
private noncomputable def Dcaa16544f721Band14 : Band 8 := ⟨20,512,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(15, 532581623082660483551004834023138121),(15, 498475710381288696002422540855173120)],#[(1, 0),(15, 532581623082660483551004834023138121),(16, 685251420494425504854141152738206649163815775030131060066131236933452617)],12617⟩,⟨#[(15, 263595265966200526657901397337464832),(15, 263593168831776466647866286285021184)],#[(1, 0),(15, 263595265966200526657901397337464832),(16, 350375825071610018164630279577839623599139297219412874248228202480713728)],5986⟩⟩
private noncomputable def Dcaa16544f721Band15 : Band 8 := ⟨21,768,(-7),(-9),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(16, 191410291733946988854131029129430057285),(16, 191410291733946988854131048921130418501)],#[(1, 0),(16, 191410291733946988854131029129430057285),(17, 32566711446252329601897820228426390032640210355119739437513748103292681224842)],15941⟩,⟨#[(16, 226173736434106663800899643350534101504),(15, 747698353532616548100989526093903833)],#[(1, 0),(16, 226173736434106663800899643350534101504),(16, 1671294500745016892174861028505288610399116253687051652722524879740064217)],38656⟩⟩
private noncomputable def Dcaa16544f721Band16 : Band 8 := ⟨22,640,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 6574670769909003402084352),(12, 68574926971006445226356547033)],#[(1, 0),(12, 6574670769909003402084352),(13, 21734481485339774239850529300547844462986861561779431615961)],3545⟩,⟨#[(13, 3900760945285365391248200828455),(13, 8778542398029782531943125691865)],#[(1, 0),(13, 3900760945285365391248200828455),(14, 514267255888796775467983148086761439457031773040453183157457920)],5120⟩⟩
private noncomputable def Dcaa16544f721Band17 : Band 8 := ⟨23,1408,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(17, 358271493932652881753009804562923520),(15, 1100793555271631395068038211159719936)],#[(1, 0),(17, 358271493932652881753009804562923520),(17, 11986620048543267006109068279287487414060938207852329067171993836819371261952)],93696⟩,⟨#[(17, 366059939220455123195805548855427072),(15, 26621262247937819572989365059584)],#[(1, 0),(17, 366059939220455123195805548855427072),(17, 243288967762523567257577179783609163323935516574531960433466453201518592)],93696⟩⟩
private noncomputable def Dcaa16544f721Band18 : Band 8 := ⟨24,512,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-2048)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def Dcaa16544f721Band19 : Band 8 := ⟨25,1280,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(14, 99047292991358410188264570880),(14, 3245284571787557681213341150750720)],#[(1, 0),(14, 99047292991358410188264570880),(15, 16850738028616764918982206975034917785926041799788487576579397920768)],10240⟩,⟨#[(14, 99047292991358410188264570880),(14, 3245284571787557681213341150750720)],#[(1, 0),(14, 99047292991358410188264570880),(15, 16850738028616764918982206975034917785926041799788487576579397920768)],10240⟩⟩
private noncomputable def Dcaa16544f721Band20 : Band 8 := ⟨26,768,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(13, 928585846683474513352458240),(13, 16383970003747151612198765935065)],#[(1, 0),(13, 928585846683474513352458240),(14, 664628712128398281269728651103523261911764743508502742025263577)],6617⟩,⟨#[(13, 928585846683474513331167232),(13, 16384755503298446217505031272921)],#[(1, 0),(13, 928585846683474513331167232),(14, 664628712128398281269949749571430141678400071159681533378075097)],6617⟩⟩
private noncomputable def Dcaa16544f721Band21 : Band 8 := ⟨27,1152,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(15, 5704775898227365588338405980997),(15, 506054857165991771478110241707551744)],#[(1, 0),(15, 5704775898227365588338405980997),(16, 336332362347452426441284526962813530319255144974779686075325002964903749)],27648⟩,⟨#[(15, 254314317269422777583405803704942592),(15, 859298365997949940635637675479611970)],#[(1, 0),(15, 254314317269422777583405803704942592),(16, 740117644855819087865014495110608921656168261016082545488593005844773442)],21183⟩⟩
private noncomputable def Dcaa16544f721Band22 : Band 8 := ⟨28,768,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(14, 20566292605721570718487789292),(14, 2286218454765374297204686572)],#[(1, 0),(14, 20566292605721570718487789292),(15, 53386810363861838515603854031673156930081916787537951297994200)],16108⟩,⟨#[(14, 973555664602500401587041956977467),(14, 1947170743072667450542494137116475)],#[(1, 0),(14, 973555664602500401587041956977467),(15, 15165278546500786223004319899360351593256996246659814030302066197110)],13115⟩⟩
private noncomputable def Dcaa16544f721Band23 : Band 8 := ⟨29,1792,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(15, 415392622739921019517991959138402304),(15, 706165049421481344684839400550439936)],#[(1, 0),(15, 415392622739921019517991959138402304),(16, 745398715626216970605136716588335704770034085572905848365665168130055168)],17408⟩,⟨#[(16, 4137678409059337181143914575298560),(14, 2271827950850976026786517015862272)],#[(1, 0),(16, 4137678409059337181143914575298560),(17, 3166390092332947751990786041352292797079039447082656403787517304613522906112)],62464⟩⟩
private noncomputable def Dcaa16544f721Band24 : Band 8 := ⟨31,1920,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(15, 186932194751006043318805421994541056),(15, 810013522028778045511094636466158592)],#[(1, 0),(15, 186932194751006043318805421994541056),(16, 662579023221872346513769962633154259218929885037897121464818646407724032)],19968⟩,⟨#[(16, 3650895007765961290077538816622592),(14, 4868015998430887341871901536435200)],#[(1, 0),(16, 3650895007765961290077538816622592),(17, 6784899782837574708221708897642084921113085958904267858647180502846842878976)],58368⟩⟩
private noncomputable def Dcaa16544f721Band25 : Band 8 := ⟨32,1024,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 5017905029504652131744319975456768),(14, 5017905024670379283831978194894848)],#[(1, 0),(14, 5017905029504652131744319975456768),(15, 52107931832848429452671027576160762256184373891626510444959788695552)],15833⟩,⟨#[(15, 4631429774213993907858415998267),(15, 14359946154134971480854856697140893)],#[(1, 0),(15, 4631429774213993907858415998267),(16, 9545505756878801271288687682702301712014779685417115261125200801606616)],22173⟩⟩
private noncomputable def data : Array (Band 8) := #[Dcaa16544f721Band0,Dcaa16544f721Band1,Dcaa16544f721Band2,Dcaa16544f721Band3,Dcaa16544f721Band4,Dcaa16544f721Band5,Dcaa16544f721Band6,Dcaa16544f721Band7,Dcaa16544f721Band8,Dcaa16544f721Band9,Dcaa16544f721Band10,Dcaa16544f721Band11,Dcaa16544f721Band12,Dcaa16544f721Band13,Dcaa16544f721Band14,Dcaa16544f721Band15,Dcaa16544f721Band16,Dcaa16544f721Band17,Dcaa16544f721Band18,Dcaa16544f721Band19,Dcaa16544f721Band20,Dcaa16544f721Band21,Dcaa16544f721Band22,Dcaa16544f721Band23,Dcaa16544f721Band24,Dcaa16544f721Band25]
private noncomputable def bank (j : J) := data[j.val]?.getD Dcaa16544f721Band0

private noncomputable def test := oneRow pins free more 64 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h13 : q 13 = (1,1)) (h15 : q 15 = (6,1)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (7,6)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m39 : ([15] : List ℕ).contains (ix (q 39)) = false) :
    siteScore q ≤ 137612 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,13,15,23,29,35,41,47,59} : Finset I) := by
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 64 * parityCharge 8 (bank j).d)) -
        64 * (∑ d ∈ range (64+1), parityCharge 8 d) < 64 * (4*((137612:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h13]; exact Option.some.inj ((show seat pins 13 = some (1,1) by decide +kernel).symm.trans eq)
    · rw [h15]; exact Option.some.inj ((show seat pins 15 = some (6,1) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e39 : i = 39
    · subst i; unfold more; rw [m39]; simp
    simp [more,e39]
  apply account q 64 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dcaa16544f721

namespace TileEight.Pack.Df72ca3fa92c8
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[247992,258232,261432,274966,263344,300388,211555,305213,284483,311693,201862,389760,195812,278400,345615,330766,195811,375909,211556,322117,343933,308445,183268,610944,289953,308421,331478,388663,232629,871808,237493,372276,299197,273632,310072,846720,247992,285283,296757,606208,247992,644096,247992,364477,404124,267491,247992,909440,211556,370106,296757,366096,247992,414939,307787,425149,306314,288953,247992,1110144,247992,291001,407800,377996]
private noncomputable def cols : Array ℤ := #[0,111778,(-1759),(-50403),(-50407),(-1277),115971,0,113282,0,(-132280),(-168632),(-168632),(-132280),(-50086),0,(-2083),(-132280),(-198840),(-227512),(-227512),(-198840),(-132280),(-30),(-50357),(-168632),(-227512),(-243896),(-243896),(-227512),(-168632),(-50407),(-50357),(-168632),(-227512),(-243896),(-243896),(-227512),(-168632),(-50407),(-2083),(-132280),(-198840),(-227512),(-227512),(-198840),(-132280),0,0,(-50395),(-132280),(-168632),(-168632),(-132280),(-50012),114466,0,112796,(-877),(-50403),(-50407),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,some (1,1),none,none,none,none,none,none,none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (7,6),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 55 || !([8] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[],#[1,11],#[0,4,12],#[13],#[2,5,14],#[15],#[0,1,6,16],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[],#[],#[],#[],#[0,7,18],#[1,5,11],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[2,5,14,23],#[1,7],#[0,3,4,10,24],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def Df72ca3fa92c8Band0 : Band 8 := ⟨4,64,(-74),(-70),#[3,7,15,19,27,31,43,51,55,63],{11,23,35,39,47,59},(4, 69957720577508464268654158424972848731672977489535195015723088443923266931370),⟨#[(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0)],#[(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0)],0⟩,⟨#[(11, 11965172045370028352622),(11, 11965172045370028352622),(11, 11965172045370028352622),(11, 11965172045370028352622),(11, 11965172045370028352622),(11, 11965172045370028352622),(11, 11965172045370028352622),(11, 11965172045370028352622),(11, 11965172045370028352622),(11, 11965172045370028352622)],#[(1, 0),(11, 11965172045370028352622),(12, 14804932166317003824256462042268413801412767754460),(12, 286369036056060340813275422410086747112060051437304522585206052467342216522),(13, 743275004129177496850066703104096884150908728717049991624576513122960702810366443000836125419757861658087864),(13, 1840259775623030352985052636690473606178513843223334758259890053395970847940362843604618308351186563103451543856927433260950724222686758),(13, 4556262517860158570251201786084640097960762829052806598379820092208179887605647747904512053137375560323353348305779174224924211030799534797907923160063918034803348),(13, 11280759600708620693724929852071052899413391652791154194520263580791936415913924457387301930954321196833955439068417056152022874945100460044906335793515798994834412108568106641329120531455746),(14, 1006154541661965607580906156734558426068386788978087624509784405984261611222583909718646686640676497749576053535864710498703299008274221446994206232111924247028888305848223411866617590330581479388692276303921110791324729595081652413296),(14, 318863102165037437121500094794041688069873498241486271341825621062690516540202871197224091349548530189789760224450116615556486860082966817946400360061207179109739257522262840054238450135576262615572848195757876782940801995563289612541177996917385239725766123399134),(14, 101051750712536235289010122601012003385091120664205862104533280982235282231468052097678812613432130737165379733679061721369526275662933836063713810206855891344886543517542160994695157819615312992928217360649836447064029931656545849226338351302834993216138535348817089764292424847393035913964620)],5670⟩⟩
private noncomputable def Df72ca3fa92c8Band1 : Band 8 := ⟨5,128,(-68),(-56),#[4,9,14,19,24,34,44,49,54],{29,39,59},(4, 69475253542284404761606490943227129538922972906915399477612092099766722271641),⟨#[(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0)],#[(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0)],0⟩,⟨#[(5, 988530745472),(5, 988530745472),(5, 988530745472),(5, 988530745472),(5, 988530745472),(5, 988530745472),(5, 988530745472),(5, 988530745472),(5, 988530745472)],#[(1, 0),(5, 988530745472),(6, 1099143537022343181845430528),(7, 15098438236732698787630292346168433142176809472),(7, 11333949526623022738276000224733750242601885583280458363437568),(8, 273009615484563536768604763242582340764719458037095334436828944547146811308871839646720),(8, 23607340137098881024452403852162676902143804756827299648313955095150477777808135149578843411434386752512),(8, 1984629294998405900448200177470550118131509061167755083079200799730494510694558332069375719731305932546569733525721318400),(8, 163438906077326844892233536708970462867212617746963717535495949548616020860446258545280651771737545121192450889969331008474450603532616704),(8, 13249244234469688877050804310414684333215134643106264188835142854714120254000858662689446134609958425984631865892054558764456893409679950764752642068972544)],112⟩⟩
private noncomputable def Df72ca3fa92c8Band2 : Band 8 := ⟨6,64,(-6),(-16),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(13, 1533294154641978802728247296),(13, 14745137148510312409801542336847),(13, 17000926264549081745536074121216)],#[(1, 0),(13, 1533294154641978802728247296),(14, 598149858262826917724813843334732843482790382517351957976908111),(15, 855833007586137693250763402593999233013906382527122498937661070679407996287654668782914751949832527)],3105⟩,⟨#[(12, 975605498477131855679193088),(14, 3604350075256811850723914323854701),(14, 3164214361446307735633629439590400)],#[(1, 0),(12, 975605498477131855679193088),(14, 1147334036210057002318700620140904440775031745350163201464681837),(15, 1428955734237060123795737869136779665063607008298580649011246731015742162825893806405611963419100525)],13165⟩⟩
private noncomputable def Df72ca3fa92c8Band3 : Band 8 := ⟨7,192,(-47),(-49),#[6,20,27,34,48,55,62],{13,41},(3, 6179021927235092185487472836282371034437040838313442017279),⟨#[(15, 34170663770256258250178046787584),(14, 90978518368511356847745065787),(14, 4719434319198793960749108918860694),(12, 54134404274714547422497794798),(15, 34170663770256258250178046787584),(16, 171737839097378772704305858386258329907),(14, 890668039179003524217279625306352)],#[(1, 0),(15, 34170663770256258250178046787584),(16, 11355006982962224477754182543903687812316363640552342123030466339643),(16, 2084593200770986779605227208213901207547329516297848639067245142635582130747945537759734372183702128254673),(16, 12857552510458094234258056772361492054312733341769798795352187633596735269913760013333177291453136634777664955289914223834671291869705628095),(17, 2293819210975544216908752654888515241009811159092379156848244974929781291389134004664148431731720537410621724921360724051455672742075408628056277906177134242452109804607648713542887871),(17, 4374997956947053242145788249480125734066890153293130016219553473464164946608264681317940418167531237936764850227409643768194232818479827550983516950748198154868766586345498904727066828592914410499556473180429540278201074),(17, 3068636750925047318728587851170836590393562689602995614042429602755926924666150847118214648397751946622322349584616429371939650629453489351175048017495528875779886814078779900152890081995300694394163992645100882005167287823885647513907880192100059734150114)],123590⟩,⟨#[(15, 2062473523026391810641008852598784),(12, 35603472950076216912507832972),(15, 674897508136481161097663838599135508),(12, 60169343076856064941800762383),(15, 2062472285048572440441086739054592),(15, 1250164749793029515103832394610207854),(14, 3825696159063640662247818264047931)],#[(1, 0),(15, 2062473523026391810641008852598784),(15, 3111484654109453307470324435870636536225914065672554749454589627020),(16, 2593582959872615952765931060086268888629899827476792682864547483210858924481858201197819769008399619214240),(16, 15727155579992690359189954346590027155830619884544884379136384840314203027739433788620417452191010923244375162379080327693426617877372557231),(17, 2812253267700562696350539442773954639420555639148075814901980102606636927066338928967587514494986660973970333176452627558498491515228075990443288780419044063095374793048180289987565487),(17, 4525042079662553618225974325991508183191634894057154742815222764311400780232823544686806415719621756768403877602709936718952560909511056580830268342900610100158403936544398276706614796141635376239987322909551321829000221),(17, 3698812000602770553330040495414696122095911149468672478782578156044251002858528928880487256158152938132112470421507022789564019444547522980909446886642727375797928424139024199402552259678802208696906955958910061942317191845496896223772542321353119973832024)],121003⟩⟩
private noncomputable def Df72ca3fa92c8Band4 : Band 8 := ⟨8,128,(-42),(-28),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(6, 148238819172385),(14, 4027889157303755130783344369860641),(13, 17338228792500717177097559669582),(10, 626324627643867967020550),(12, 62589280989214921639743458455)],#[(1, 0),(6, 148238819172385),(14, 1279803538999805029396291422389191906617275500181193300128579650),(15, 1317944268482952785872396574065456927117027702832563079451429130712029241909798419505006269540637584),(15, 54897287954134498323431928354057035423312209061824976786972291031781048410778659463830111723837281529674291497332882006788154563990),(15, 2582231331614690553381406986492202906728193425134433293646043759750167252257883408008592452637575866783134920092919517667034442232896064942352131351772150138350125)],23498⟩,⟨#[(11, 179144256605882447108059136),(14, 28280716276310041373332662592),(13, 18521326522248494269912505104535),(12, 49432143062674305269903654912),(13, 10808030903070957494201852513388)],#[(1, 0),(11, 179144256605882447108059136),(14, 119030075891924007734391998937010900755996092647168905886492992),(15, 578405869252678548921450741720150792062248836478597872925499745339465272483418134417817518425063895),(15, 30381276454932497592058708868237114096640589009830846761459169288793030998755643152543449035082051468277810346118001924425151922647),(15, 1711863086981888427180815375471828062597929711588499060397201605724942509367497036127440969780733149871761884960786293168277073557742533705596008252966792945847875)],23776⟩⟩
private noncomputable def Df72ca3fa92c8Band5 : Band 8 := ⟨9,192,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(13, 1378897601023454782846287872),(14, 26545345487118974410708818800),(13, 10019048437208403609038800691200),(14, 2758579693323891743071387783522045),(15, 594618964381215036662012272979166202),(12, 9565127004734105434627397)],#[(1, 0),(13, 1378897601023454782846287872),(14, 27967199042403002226456494196504679424138423309338231741296),(15, 270086396280372682316478053751225724709030308515986758577598931317990595748426319945317541528804208),(15, 34524417486336167292380729277279265053480625773674126550224300649147509466870124089537830874220734423586982976211495851852788908653),(16, 103438603196314080087236348193732790460999290941268577851897874448850564912932420121842149748963180485419810599523537037337744657472132659904953676887923221988403588529489511),(16, 537083934430431451788110304002422590392947222416761682017460804032758271511165268144825990753635356534954274809571558615116554827697476871197013342793641122345002153828333885455080731747442139946334088500140)],46502⟩,⟨#[(13, 125496630929437132533165727744),(13, 14569392594484699616531000922692),(12, 9124199200156334735242939392),(14, 2859944194616688530764169030411072),(15, 832536301257162003063450379360784427),(12, 26552073815720828915055709739)],#[(1, 0),(13, 125496630929437132533165727744),(14, 596043749965021367360628534331270728207153901094877863290688068),(14, 203886031494262320655987307978163010983879382457975503732200726748822623687417841050746707524),(15, 41778612016571333903611545432025182901215381510390875467388254056665300246709617134548536083861751251218390623429202809960085504388),(16, 135683888974343612920585411372102913140219548907468992874367921006076228373347719523259686501513525332903134699956597549746076689583171284661239411639393627271271757160419759),(16, 731396512324056703099568219853483579847867223473794413469131589863964912548042532351237443348420796355692017123404426887456620695948102545557860266160123019278374021196268126097144246479967751890003214180314)],46852⟩⟩
private noncomputable def Df72ca3fa92c8Band6 : Band 8 := ⟨10,128,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(13, 10545905715911608044412708180206),(17, 51604328195972502000491553150216711569408),(13, 16015792677368166756877077707151)],#[(1, 0),(13, 10545905715911608044412708180206),(17, 36178234790895936374942843095007873851320860822097070753031917634949718348014),(17, 25943372426094299528666322278205513568287727765697325342173665906889766665511576264263586239533033133385513183869)],87935⟩,⟨#[(12, 70907228539303213848182029882),(14, 496919051335502339508687255669201),(13, 18780375994341804530952264341782)],#[(1, 0),(12, 70907228539303213848182029882),(15, 8611172290981269716508416729376529945282824302230511683085142988811),(15, 855621775644143021771043804791650691320485622449733582532691322037712486854385121989727681862250785)],23253⟩⟩
private noncomputable def Df72ca3fa92c8Band7 : Band 8 := ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 37973759323573371387561785229312),(12, 54712733608414107704121936652),(11, 122064079481467184503333671),(1, 0),(11, 160109695797810783113894947)],#[(1, 0),(15, 37973759323573371387561785229312),(16, 76256511313021667595575724206920727459783259630093356621725190064048908),(16, 508915293334862131523711832245485638185619520594306395261251819393073368110833968683798122637493688143411),(16, 2642439278842934946830938184518365866131958189134023891487053613581946861189356984906869976735444803248301529310756064419943417326036389427),(16, 17717016358898037868438776851268003954241856527472338350203181510887381842316787988290987767281693055108627568064256288256211634617423395178902031651774739307200251234357846)],36514⟩,⟨#[(15, 2066276610230564982064622556282880),(12, 50418303253793124169543772718),(11, 122497642098528420341727992),(10, 711410892387520360897114),(10, 881581429318662238218963)],#[(1, 0),(15, 2066276610230564982064622556282880),(16, 71619329727108868769341719373810650211547882333733109982416728833002030),(16, 485257628501088570687892372739348586237921752542749011131138247179995978574432711581570929597723955563814),(16, 2957165248762719624873248994143434604804322695692386530848641238070570587961205625419088337761059607059834367793966887120267875984001470336),(16, 18169898760119458157126581443990570799156768221596194319368717691378023615015818821954106979029576279012682177812949923661225907117679365431298514897079070144375122191389267)],36142⟩⟩
private noncomputable def Df72ca3fa92c8Band8 : Band 8 := ⟨12,128,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-128)⟩,⟨#[],#[(1, 0)],(-6272)⟩⟩
private noncomputable def Df72ca3fa92c8Band9 : Band 8 := ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2551979911617676353475086958854144),(12, 71760009097539762889261833853),(11, 718150337648781092200452),(10, 826414923120783340339900)],#[(1, 0),(16, 2551979911617676353475086958854144),(16, 100009218643122761128306702906827585925233206986295739984984335222509181),(16, 519837496514832760081116390797382682049220222074103485173154442234247468262446917876447276996429966675585),(16, 3207945470703106944922749136704753628074184184643906221391050040640771254410023462556179217736133005782732482278064370035479538747438993725)],39695⟩,⟨#[(16, 262174745713848753279128183458955264),(12, 78703729550387534707984060388),(11, 7820294236691562159407104),(10, 1013937783426733427885914)],#[(1, 0),(16, 262174745713848753279128183458955264),(16, 111036025654196421999989208958817090264553697971888467513992237080317924),(16, 583671302491170178891873577062665978827048478280524577403851933389148028218889335649129277167042805829604),(16, 3654231811735056802921192877372063077998392842950258675982031350037735339525234184316588707546339096599441774862000363347021616597509935934)],40257⟩⟩
private noncomputable def Df72ca3fa92c8Band10 : Band 8 := ⟨14,192,(-12),(-14),#[27,55],{13,41},(2, 226853613206411008601973243533410871978),⟨#[(13, 17115140211500171969494354231296),(13, 17115140154824855801502961238016)],#[(1, 0),(13, 17115140211500171969494354231296),(14, 1388474507884643486127330457753040011906369204650460302758903808)],6144⟩,⟨#[(11, 116056906380148712614133760),(11, 232170425777314039392633600)],#[(1, 0),(11, 116056906380148712614133760),(12, 862169097291891809358577298663172125574126516666630912)],1536⟩⟩
private noncomputable def Df72ca3fa92c8Band11 : Band 8 := ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(12, 4766413361600965468225536),(12, 45732739352782399963269478716)],#[(1, 0),(12, 4766413361600965468225536),(13, 14493802151069830657823573666304996731192114561291548854588)],2364⟩,⟨#[(12, 4837262697280589985579352),(12, 39309357573317177065019312456)],#[(1, 0),(12, 4837262697280589985579352),(13, 12458410836004583597594689340387523978080583009408398920352)],2376⟩⟩
private noncomputable def Df72ca3fa92c8Band12 : Band 8 := ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(14, 26503484137747669747748076732),(14, 26503484137749886498481143475),(14, 26503484137677824506128268979)],#[(1, 0),(14, 26503484137747669747748076732),(15, 68802006651218123726980708310488434060267759803745007611575151),(16, 2926407971822167548747760397959680688401083346793304641599420759429966044204359324192381171485096482)],16398⟩,⟨#[(14, 3722346462518158746304845791100928),(14, 4218978895345716992323847505051648),(14, 4218978895345716992323847505051648)],#[(1, 0),(14, 3722346462518158746304845791100928),(15, 41232614591149224108711317137861843606625953731700400349429454864384),(16, 5371127645459502914804474299179367173865774265117085699826789661417080572144104365808555321306798293516288)],13312⟩⟩
private noncomputable def Df72ca3fa92c8Band13 : Band 8 := ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2551979911617676353475086958854144),(13, 2308423408760277459260841984),(1, 0)],#[(1, 0),(16, 2551979911617676353475086958854144),(16, 13250675575465626025244746806760751875690105069865209705638510329856),(16, 68801441163954339292334578040836998939520648358296207674456072232091649296481888528950070336715620352)],40871⟩,⟨#[(16, 262170784306931984328888688417439744),(13, 126116633949897925593720193024),(12, 981670201393635500654346240)],#[(1, 0),(16, 262170784306931984328888688417439744),(16, 2709286480513350794871492485307952858320038572435774173052482716172288),(16, 21066728801928179708336267014262642468616931953554555276512313535682978357261531138894712196558800289792)],44044⟩⟩
private noncomputable def Df72ca3fa92c8Band14 : Band 8 := ⟨18,192,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(14, 2920756116422057817850553076555396),(14, 2920756116422057817850553076555396)],#[(1, 0),(14, 2920756116422057817850553076555396),(15, 30330634214257412735714314706834570384874430621004869163378890915080)],7620⟩,⟨#[(14, 59426496266785920132574345551),(14, 17467626487756154552018270543)],#[(1, 0),(14, 59426496266785920132574345551),(15, 154273028423692599731272104564143549246866827133821658346779294)],5263⟩⟩
private noncomputable def Df72ca3fa92c8Band15 : Band 8 := ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 34169425792436888050255933243392),(13, 1533709622594071423474089984),(6, 191521914534635)],#[(1, 0),(15, 34169425792436888050255933243392),(15, 1386084355807252747754291513722028203180750604393586214390235136),(15, 2926546436038292005484352505818375139522064537144312902821346355638341256372451332657658661306411)],32142⟩,⟨#[(15, 2062473523026391810641008852598784),(13, 127818707047347657171338821632),(6, 223117959687040)],#[(1, 0),(15, 2062473523026391810641008852598784),(16, 2734351172311507806060044395948826607504224978853181372422267305459712),(16, 21196872122411152982809957677068303426788093912040570159940451737679768903507055027050138789353208676352)],32250⟩⟩
private noncomputable def Df72ca3fa92c8Band16 : Band 8 := ⟨20,256,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(17, 31154335755600203550461857684869120)],#[(1, 0),(17, 31154335755600203550461857684869120)],(-6400)⟩,⟨#[(14, 3894341488562743757134070768742400)],#[(1, 0),(14, 3894341488562743757134070768742400)],(-256)⟩⟩
private noncomputable def Df72ca3fa92c8Band17 : Band 8 := ⟨21,384,(-7),(-9),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(15, 747702156600474111256011384928281797),(15, 747702156600474111256012641289348293)],#[(1, 0),(15, 747702156600474111256011384928281797),(16, 993862847800325950746325357707707187948945311844592141118797714586093962)],9029⟩,⟨#[(14, 2920726404047726239302424077541489),(14, 2920726404047726248807182712463473)],#[(1, 0),(14, 2920726404047726239302424077541489),(15, 30330557078877375156495526702128017034731009232321717481339570176226)],7921⟩⟩
private noncomputable def Df72ca3fa92c8Band18 : Band 8 := ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 6045549714481636208279552),(12, 40198135574740046695753705502)],#[(1, 0),(12, 6045549714481636208279552),(13, 12740615952347590578902661852581057547594747950023873644574)],2078⟩,⟨#[(12, 973422381390480599279468544),(12, 41165512353368705436113561630)],#[(1, 0),(12, 973422381390480599279468544),(13, 13353689006713277865730884662890930736983331292795940096030)],2128⟩⟩
private noncomputable def Df72ca3fa92c8Band19 : Band 8 := ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2856222245485986361728789103417298),(14, 2500647902422741867071502615347200)],#[(1, 0),(16, 2856222245485986361728789103417298),(16, 212732055364877638296292220094884006703275169986461990242653031543117778)],46756⟩,⟨#[(16, 262474947411428835806164614862012416),(14, 16053693175101115976792307466240)],#[(1, 0),(16, 262474947411428835806164614862012416),(16, 2710865796894074471031696598986034433169785699901074528215729841569792)],46855⟩⟩
private noncomputable def Df72ca3fa92c8Band20 : Band 8 := ⟨24,256,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-1024)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def Df72ca3fa92c8Band21 : Band 8 := ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773901435549227614048616448),(13, 12677279714813572072667959268352)],#[(1, 0),(13, 773901435549227614048616448),(14, 514267256257330898805378171822477783454432226156132868240184320)],5120⟩,⟨#[(13, 773901583172725848023139444),(13, 9894050798344748024644356903952)],#[(1, 0),(13, 773901583172725848023139444),(14, 401372968129117931478430117261012890055210313452827544276506756)],5136⟩⟩
private noncomputable def Df72ca3fa92c8Band22 : Band 8 := ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 6901018871861428099219456),(12, 57242105702227558254321183631)],#[(1, 0),(12, 6901018871861428099219456),(13, 18141925058688762739024036826530490479070623466799299160975)],2959⟩,⟨#[(12, 974632028034075614561435648),(12, 58209482480856216994680732559)],#[(1, 0),(12, 974632028034075614561435648),(13, 18755054234717323532524318658337939973727161597381015890831)],3009⟩⟩
private noncomputable def Df72ca3fa92c8Band23 : Band 8 := ⟨27,576,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(14, 44571282228880978073516299683),(14, 1472193675443442524768142902831048)],#[(1, 0),(14, 44571282228880978073516299683),(15, 7643717639577495001098809214425899776697805000027623245630364040555)],10184⟩,⟨#[(14, 44571282249413412083705299327),(14, 2820643790299587451439484004000835)],#[(1, 0),(14, 44571282249413412083705299327),(15, 14645553210043280129609180264137117058887747465082881317586635662786)],9283⟩⟩
private noncomputable def Df72ca3fa92c8Band24 : Band 8 := ⟨28,384,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(14, 29715157377259892187727748870),(14, 177183881942948601962240042606901)],#[(1, 0),(14, 29715157377259892187727748870),(15, 919942258590589464105911928501946641567372638012560667418398375995)],8501⟩,⟨#[(13, 3802951857366924642823185581946),(13, 11409783913751927287871834116986)],#[(1, 0),(13, 3802951857366924642823185581946),(14, 617092458252180212880635788225635596763477485363379528932334324)],6522⟩⟩
private noncomputable def Df72ca3fa92c8Band25 : Band 8 := ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 1608084118285964913842659042263040),(14, 3083045105021139849983907621507630)],#[(1, 0),(14, 1608084118285964913842659042263040),(15, 24357426968019582747552523429391435049237972073808873657304008299054)],9728⟩,⟨#[(15, 2060570867181982262266055979270144),(13, 11524602890174577326772510003708)],#[(1, 0),(15, 2060570867181982262266055979270144),(16, 126832246967134599087632721975849538010917471445886606658524098758382076)],32259⟩⟩
private noncomputable def Df72ca3fa92c8Band26 : Band 8 := ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 74285470112476207044806836224),(14, 3569847695820722922282426124217344)],#[(1, 0),(14, 74285470112476207044806836224),(15, 18535721837455604251245222528320955720173765128417835334478281583616)],11264⟩,⟨#[(15, 2056767818665165906501557882552320),(14, 2854258931689655970233948590580476)],#[(1, 0),(15, 2056767818665165906501557882552320),(16, 244162461435281337770620327029148302491191632788446984383140314985997052)],30467⟩⟩
private noncomputable def Df72ca3fa92c8Band27 : Band 8 := ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 4972306435746195127280444706390942),(14, 4678884938292271144202673718296576)],#[(1, 0),(14, 4972306435746195127280444706390942),(15, 50110480527680760278465277664280344361494575138321974997914796098462)],15689⟩,⟨#[(14, 280784610368699644064259765272493),(14, 39618964629715826085626346551)],#[(1, 0),(14, 280784610368699644064259765272493),(15, 1458064381615044820319239365947646659009029799202564067627130256356)],16301⟩⟩
private noncomputable def data : Array (Band 8) := #[Df72ca3fa92c8Band0,Df72ca3fa92c8Band1,Df72ca3fa92c8Band2,Df72ca3fa92c8Band3,Df72ca3fa92c8Band4,Df72ca3fa92c8Band5,Df72ca3fa92c8Band6,Df72ca3fa92c8Band7,Df72ca3fa92c8Band8,Df72ca3fa92c8Band9,Df72ca3fa92c8Band10,Df72ca3fa92c8Band11,Df72ca3fa92c8Band12,Df72ca3fa92c8Band13,Df72ca3fa92c8Band14,Df72ca3fa92c8Band15,Df72ca3fa92c8Band16,Df72ca3fa92c8Band17,Df72ca3fa92c8Band18,Df72ca3fa92c8Band19,Df72ca3fa92c8Band20,Df72ca3fa92c8Band21,Df72ca3fa92c8Band22,Df72ca3fa92c8Band23,Df72ca3fa92c8Band24,Df72ca3fa92c8Band25,Df72ca3fa92c8Band26,Df72ca3fa92c8Band27]
private noncomputable def bank (j : J) := data[j.val]?.getD Df72ca3fa92c8Band0

private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h13 : q 13 = (1,1)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (7,6)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m55 : ([8] : List ℕ).contains (ix (q 55)) = false) :
    siteScore q ≤ 137615 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,13,23,29,35,39,41,47,59} : Finset I) := by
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137615:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h13]; exact Option.some.inj ((show seat pins 13 = some (1,1) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (7,6) by decide +kernel).symm.trans eq)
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
end TileEight.Pack.Df72ca3fa92c8

namespace TileEight.Pack.Df06a26037a3e
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,5120,6720,13872,7892,26261,(-17521),28188,19073,31124,(-22436),194880,(-25201),139200,50032,37709,(-25201),51897,(-17403),30834,42012,28638,(-31678),305472,20595,28917,33614,1659,(-18140),435904,(-13283),45616,26013,13443,29833,423360,0,20485,24439,303104,0,322048,0,48507,211584,11491,0,454720,(-17521),53186,24827,49619,0,60296,28673,310208,28064,20478,0,555072,0,22264,59472,47707]
private noncomputable def cols : Array ℤ := #[0,177820,121756,97448,97506,122495,181119,0,0,0,57365,39376,39376,57639,97744,0,122100,57487,24364,10240,10240,24364,57796,122956,97679,39376,10240,2048,2048,10240,39704,98256,97860,39496,10240,2048,2048,10240,39825,98453,0,57928,24541,10240,10240,24715,58340,0,0,98285,58019,39825,39883,58340,99556,184578,0,179102,123038,98410,98788,123776,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,some (1,1),none,none,none,none,none,none,none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (7,6),none,none,some (5,0),none,none,some (0,7),none,none,none,none,none,none,none,some (1,0),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 19 || !([58] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def Df06a26037a3eBand0 : Band 8 := ⟨6,32,(-6),(-16),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(12, 14333602545661081558561755),(14, 4662686147946330285488909091433976),(12, 56954914837286162530405187584)],#[(1, 0),(12, 14333602545661081558561755),(15, 24209554270930416585201012468583011174986726011132425975270130430419),(15, 1178572996611349383825263152819334077017810703019134579854717089876464139347110052935190070231151059)],13651⟩,⟨#[(11, 75582428308278470904385),(14, 2633682585223556419907580741025792),(13, 12311307753949702166952136245248)],#[(1, 0),(11, 75582428308278470904385),(14, 834660667354686684665581482104069849194752191596978530702869057),(14, 422776415940554798150306074810029602949519681644203693194009401701981028420086031629215810113)],9763⟩⟩
private noncomputable def Df06a26037a3eBand1 : Band 8 := ⟨7,96,(-45),(-49),#[6,20,27,34,48,62],{13,41,55},(3, 5282293201430264880576773933696565766177085723623823732150),⟨#[(14, 256753043115592857281556202434),(14, 1232276134778559524154025182669241),(15, 1127901504356229632489659501999751168),(12, 39662872748278207024720841668),(14, 256753043115592857281556202434),(15, 863773054838391558294012771442813295)],#[(1, 0),(14, 256753043115592857281556202434),(15, 6398583519437308857788747478357655944910750461196484684131311496571),(16, 4436470444266366391452605624539630795194211132327856382474766509530813964515393301393442099840248804420987),(16, 24525513671791278678590890700202381397411644093800035288016854453978793038424949582021572949282558257136793799373446554214346425647318055231),(17, 4375451336072305942465266288020520605959157636928025281010961302442578713839297694308006441764142023901500878376098516348093266737738649996697640545915628565266933930084820768327744769),(17, 4743074950014300353965449077503439931440452805675966246677904336088670432331658833174720546388832006913788759841043902482630550539014734627778386194923323751929015338941559669485770399634764572828878489971421921772217968)],96731⟩,⟨#[(14, 256133957391413418407629963841),(13, 491190323197555754407286302),(16, 288659411286865382034160419446287237120),(12, 43319849740824521379334257408),(14, 256133957391413418407629963841),(13, 12254661195766143112359794693374)],#[(1, 0),(14, 256133957391413418407629963841),(15, 664943615405406458451456732816292513320694969261079466020411487),(17, 16320470147311802182069481230720931375240282894252463847060976811056351090259967514960952656108202812034300385375),(17, 11283665932773299894900277765214200778683739356338813150014673324215696294240074908930208197100084417816790503240742859678642462224099834168478147423),(17, 7499282326551070800807930377726399755400052315416082529178752412149146427209598630332668570606477869377733823331981744515590008741029119755347118942251721578421238439620588474883122592),(17, 5410646310107442509206742020781070870615595319882803355645181406724015896894625306558617626814590573464766781342072353223341904477509892256613386785834753303248204870300678219309652715865515079546867672000365703462140574)],95636⟩⟩
private noncomputable def Df06a26037a3eBand2 : Band 8 := ⟨8,64,(-40),(-28),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(12, 1209516475818528911475970),(14, 2775378413324969483923603380590772),(15, 665363496309861418944849340084018450),(15, 627555931048538861475262694874306926)],#[(1, 0),(12, 1209516475818528911475970),(14, 879552531345911752279949934367967836422354965039244589306879414),(16, 3521912909975426095975510900066587803559260485164773034630576800092389916612822516064721923765512850537160),(16, 29531183978770402020034974178432309719427480092469311592268752362294914799426964416146410677203386386148019855558076387968910448688315814966)],48309⟩,⟨#[(11, 12089267437544772622334624),(13, 195594728585926112513929443940),(13, 5351144035200221453823305232838),(12, 19388013358764113735808773439)],#[(1, 0),(11, 12089267437544772622334624),(14, 15969439295635748816014902018830428859362287661101178171088132),(14, 73847794436266412595644750362452102921569323968725562077434929222463593755345434092365180618),(15, 8995236072167574697581947723608565246446841934315535937505541201557687205772522779509023111327070586861886647918651653285823396873)],13664⟩⟩
private noncomputable def Df06a26037a3eBand3 : Band 8 := ⟨9,96,(-25),(-49),#[8,17,26,53,62],{35,44},(3, 4385564380627853449902583888635599055767997847255979055981),⟨#[(12, 9158018927730368635531982),(13, 2146617949043618723600662220724),(13, 17679911470464672839737371407523),(15, 1250246725556235230053424243302530211),(11, 71714700340352706502198817)],#[(1, 0),(12, 9158018927730368635531982),(13, 5316794420383606930542560013768813106987417112657631670914),(14, 254871620804041176427077107924179549645612359464765125671389895190150638874927049392337299237),(16, 28221419277850896263800409261077271750175942125629458235329792071937860781387248316046113298926706006603284045031425602557101537636744012744),(16, 148322872145377286059134247292225046877401248325154811305722724883528669081204895081419525038311741311094894017375499925441024028193933768743807479039859803166721702282045929)],46674⟩,⟨#[(12, 9110783814194650316317265),(13, 1901475900345802940091924050571),(13, 872015860447166131901870666),(14, 2405211755925184616606047201407024),(13, 464255852390523965908530571)],#[(1, 0),(12, 9110783814194650316317265),(13, 4709844612760745763754847840419028134825944189577420518620),(14, 24451528947375851428561418085086652969640301009923389252347448464424058213153052387109758758),(15, 22629054601028620432961087527836602269737313760639135070534419122882695003909198716964882301052698747490843707310465396669789230934),(15, 917943508722924218427808648892691915532355814913149745766045447483646715614628929120221869046194767780538832066635744465378736057279140306521796103073338961521889)],19358⟩⟩
private noncomputable def Df06a26037a3eBand4 : Band 8 := ⟨10,64,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(12, 56261424251833134719415205281),(15, 1280261480881244192316326795714505715),(14, 3761343939623754662976441518420129)],#[(1, 0),(12, 56261424251833134719415205281),(16, 929269515921935677531907841805754436592255212754933701222948228001839508),(16, 6486399201123081586720272147373773916732220055628484768361006240737498802627786321887484039501156266764853)],46661⟩,⟨#[(12, 32428540594597134997568768205),(15, 473814121939554855784579678854229985),(12, 44033783640927281410920474735)],#[(1, 0),(12, 32428540594597134997568768205),(15, 21978133998364317279535294331138398062445851948814029216514112698542),(15, 1043465746522785075642731092165056343570166246484843186036330103285191474794711464054109440354468125)],24923⟩⟩
private noncomputable def Df06a26037a3eBand5 : Band 8 := ⟨11,160,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(14, 286465677300914280554962518978),(12, 40107672447337140200680852436),(10, 208918995513421664189),(14, 3024166023765724029416547632261378),(11, 160265017389442853467023334)],#[(1, 0),(14, 286465677300914280554962518978),(15, 3411978734065765550524273948949818508483469471058064762378170863510),(15, 138406300486541754552891168786418129478343780860432080415164431501802275244430884116781412820292435),(15, 31451947692947185499628249438771145008882972211458670461493816106627083704855468495994728057853397569419234997631942995093071772757),(15, 1392273093375314937869025783807499081598198840085778563015299486834363027411598630877952431420225467708879937930819694323413662579538645471967538853835541848900667)],29874⟩,⟨#[(14, 285846865478170188636668052033),(12, 37205584626495876365363915033),(10, 462748597165245536833),(10, 130058769404318155503127),(11, 162241844271022400636698226)],#[(1, 0),(14, 285846865478170188636668052033),(15, 3165143910982937664812504103717941212349654031861558968713544010586),(15, 128393490514120536220777584676310162967952998929448575566091881835895039485682377568744020762267035),(15, 5506113197195019886496175598064334736060010000051254142918172110830405450663589702521224559040866944239250116893807700830687137714),(15, 341212929362526693524727614470387236877022911368417943596281827082224978026078023973250078884688170910559742436233988510193223640053215939317031228504521527399972)],19751⟩⟩
private noncomputable def Df06a26037a3eBand6 : Band 8 := ⟨12,64,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-64)⟩,⟨#[],#[(1, 0)],(-3136)⟩⟩
private noncomputable def Df06a26037a3eBand7 : Band 8 := ⟨13,192,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(15, 19284014985610457142851032384450),(12, 52780341550396979356794019338),(10, 292037419230418578370),(14, 3138263630222826810701334485723664)],#[(1, 0),(15, 19284014985610457142851032384450),(15, 4489855680602780847920444378015951232688981370193364605519277461964),(15, 182130183950536072253981644070892240914626241886404100950943407593227419239798913721109147395757454),(15, 34200395558471109594772243330810116800431012422241137895745104487451059018328205235404570532150909418343427824514675745987384524702)],30736⟩,⟨#[(15, 19244395124000347567840401850945),(12, 45331436191579520298706877131),(11, 58467861236678725364273),(9, 103042370288934353839)],#[(1, 0),(15, 19244395124000347567840401850945),(15, 3856315484798219461958374737835466419671439842834443137521696509196),(15, 156430740447165505593047830445909593029210965485075133391379016557149883370740924697607976907607869),(15, 6375370151413373289866186020597420746806805454018625808029381195996623418987529130342173903862742000962349759484555391043242430700)],20232⟩⟩
private noncomputable def Df06a26037a3eBand8 : Band 8 := ⟨14,96,(-10),(-14),#[27],{13,41,55},(1, 18446744073575333887),⟨#[(14, 486785258127903479328821244601728)],#[(1, 0),(14, 486785258127903479328821244601728)],0⟩,⟨#[(15, 475427007509640430773401045376)],#[(1, 0),(15, 475427007509640430773401045376)],0⟩⟩
private noncomputable def Df06a26037a3eBand9 : Band 8 := ⟨15,128,(-4),(-14),#[14],{29,44,59},(1, 18446744073709535231),⟨#[(14, 4056640382495676377934858129770496)],#[(1, 0),(14, 4056640382495676377934858129770496)],0⟩,⟨#[(15, 633902676679520574364534727168)],#[(1, 0),(15, 633902676679520574364534727168)],0⟩⟩
private noncomputable def Df06a26037a3eBand10 : Band 8 := ⟨16,128,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 154769368956033765019537758),(13, 65611126657120055549743454),(13, 65611126657120055549743454)],#[(1, 0),(13, 154769368956033765019537758),(14, 3138823647318205306320010895303892306631435385968379503292),(14, 994732920133370797477719656007413204666924971323407529230259092286442636662047766918170)],4447⟩,⟨#[(13, 15105187289449146968805226807296),(14, 2835882799226107253879462636224512),(14, 2835882799226125988853912497487872)],#[(1, 0),(13, 15105187289449146968805226807296),(15, 24762387205531550795366251244820334106652410182671159385140125106176),(15, 1601775363007202490769360924488424444346016207312465563140910888726149915234179956044645826901704704)],9712⟩⟩
private noncomputable def Df06a26037a3eBand11 : Band 8 := ⟨17,256,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(15, 19284014985547046460037526258626),(12, 15535719673162709650011074),(10, 136083152122530312911774)],#[(1, 0),(15, 19284014985547046460037526258626),(15, 782256222842874203132592489892398622748997712232510791300810628),(15, 7708169758880697967226616291509889899347511833041464306976951197718098770577618387229898239183650)],20505⟩,⟨#[(15, 19244397164061515210837081489985),(12, 15644297193288854212334145),(10, 138573527874675583670966)],#[(1, 0),(15, 19244397164061515210837081489985),(15, 780649271002600786106908111161816368593556735711014136620057730),(15, 7841607837111166594837713065177355295162494649510999302116628452503435539144471624485105141811000)],20142⟩⟩
private noncomputable def Df06a26037a3eBand12 : Band 8 := ⟨18,96,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(13, 11409551771660361537144389374464),(13, 11409413047422560758446591840768)],#[(1, 0),(13, 11409551771660361537144389374464),(14, 925638685941397890734765000942595342180541473569812032918660096)],4512⟩,⟨#[(13, 601944461431823975739459810613),(13, 1077007834179384778093131380213)],#[(1, 0),(13, 601944461431823975739459810613),(14, 68102864212389977741659256439385131255229716011609176354237226)],1160⟩⟩
private noncomputable def Df06a26037a3eBand13 : Band 8 := ⟨19,288,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(14, 256752960465676091983379383234),(11, 72717228246541010156482),(11, 79533874958998516043267536)],#[(1, 0),(14, 256752960465676091983379383234),(14, 81368588134930149831927415778164071675576976052244816709508),(15, 35138396881468998671377095973117198524724851410702880443383704647108188696990959139955662730267988)],15612⟩,⟨#[(14, 256133878283343577254308364865),(12, 8464601255011190990897729),(11, 104633031455665393556833525)],#[(1, 0),(14, 256133878283343577254308364865),(14, 81172718683884366238489481474579096924243933432793401427074),(15, 46219102651629023120440627098540066833147730435828871071783328761126730502026690697634196747946359)],16113⟩⟩
private noncomputable def Df06a26037a3eBand14 : Band 8 := ⟨20,128,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(16, 243397581050773822183758387783680)],#[(1, 0),(16, 243397581050773822183758387783680)],(-3200)⟩,⟨#[(13, 15212735695547148716192519165952)],#[(1, 0),(13, 15212735695547148716192519165952)],(-128)⟩⟩
private noncomputable def Df06a26037a3eBand15 : Band 8 := ⟨21,192,(-7),(-9),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(14, 2920756116422057817850553031363898),(14, 2920756116422057817850553031363898)],#[(1, 0),(14, 2920756116422057817850553031363898),(15, 30330634214257412735714314703168380027130531290417071654782679784052)],3194⟩,⟨#[(13, 15309306825966637229859606455370),(13, 14185120040465166420583375733380)],#[(1, 0),(13, 15309306825966637229859606455370),(14, 1196419565726035318869885488205361339754453468319033883029112526)],2027⟩⟩
private noncomputable def Df06a26037a3eBand16 : Band 8 := ⟨22,160,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(11, 47249737639441215664454),(11, 193475354806144534906287686)],#[(1, 0),(11, 47249737639441215664454),(12, 479080281399856082425561757406200692127292653851166604)],1606⟩,⟨#[(11, 45989663713678870565050),(11, 202244369698433362887978484)],#[(1, 0),(11, 45989663713678870565050),(12, 500784400578272210276214721937424994130349558252889774)],1524⟩⟩
private noncomputable def Df06a26037a3eBand17 : Band 8 := ⟨23,352,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(15, 21185587603657105985994571959241),(13, 6322119073582703223736473681920)],#[(1, 0),(15, 21185587603657105985994571959241),(15, 4201960731810441324084868803899181461288811919129531588607313234889)],21954⟩,⟨#[(15, 21799604616399851296652742132289),(13, 1448720261602314082783863361)],#[(1, 0),(15, 21799604616399851296652742132289),(15, 884302207746081210691712002154438894897868991128264525379863682)],22730⟩⟩
private noncomputable def Df06a26037a3eBand18 : Band 8 := ⟨24,128,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-512)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def Df06a26037a3eBand19 : Band 8 := ⟨25,320,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(12, 6047482195909976509895357),(12, 49523646200610710643436936381)],#[(1, 0),(12, 6047482195909976509895357),(13, 15695628227489826772498443122779206200490615020984023863162)],3261⟩,⟨#[(12, 6047481060717333150544283),(12, 47298679691757973728965856040)],#[(1, 0),(12, 6047481060717333150544283),(13, 14990594214878644927132334775103452145683965820841760419011)],2856⟩⟩
private noncomputable def Df06a26037a3eBand20 : Band 8 := ⟨26,192,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(11, 56695518204751207793056),(11, 232170425767782787219523488)],#[(1, 0),(11, 56695518204751207793056),(12, 574896335101231769829491924668733704936185996979210560)],1952⟩,⟨#[(11, 54697214051133547176108),(11, 230204989746356693554288287)],#[(1, 0),(11, 54697214051133547176108),(12, 570028799860680800168866286081388911111878041978320715)],1695⟩⟩
private noncomputable def Df06a26037a3eBand21 : Band 8 := ⟨27,288,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(13, 348255661473367613913984067),(13, 7628769555219263332865906677836)],#[(1, 0),(13, 348255661473367613913984067),(14, 309461957377073556550681222954637664469390988228512836657341583)],6220⟩,⟨#[(13, 10164380363492033183163006058496),(13, 13722582921831237878379134035357)],#[(1, 0),(13, 10164380363492033183163006058496),(14, 968935284868507912487254859229319817429400332700483124212483485)],5542⟩⟩
private noncomputable def Df06a26037a3eBand22 : Band 8 := ⟨28,192,(-12),(-14),#[27],{55},(1, 18446744073575333887),⟨#[(15, 31153781180226727460003805048892416)],#[(1, 0),(15, 31153781180226727460003805048892416)],0⟩,⟨#[(16, 60850942758580221297125876601600)],#[(1, 0),(16, 60850942758580221297125876601600)],0⟩⟩
private noncomputable def Df06a26037a3eBand23 : Band 8 := ⟨29,448,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 241918102036587636230378154907),(13, 11691991311158788610407723856947)],#[(1, 0),(14, 241918102036587636230378154907),(15, 7770937684089336171948062239559393640958897194047740998878732173262)],15885⟩,⟨#[(14, 241260406248151533455688090177),(12, 53109855874938174824004693242)],#[(1, 0),(14, 241260406248151533455688090177),(15, 4517674185170650339672577776966994174258128483082279498461375991611)],15730⟩⟩
private noncomputable def Df06a26037a3eBand24 : Band 8 := ⟨31,480,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 212205047564756771032198899029),(13, 11563191160094834686208622670905)],#[(1, 0),(14, 212205047564756771032198899029),(15, 7685291699491786779119516462792082348293400088080958717128868313486)],14227⟩,⟨#[(14, 211566626110941164788753908289),(13, 10300509855683130680759355445888)],#[(1, 0),(14, 211566626110941164788753908289),(15, 6846057106605442706962724066377165629420849904117906402535106712769)],14073⟩⟩
private noncomputable def Df06a26037a3eBand25 : Band 8 := ⟨32,256,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 3355942531379462262421275851882496),(14, 3355942549623029350242089974104064)],#[(1, 0),(14, 3355942531379462262421275851882496),(15, 34849428369380827342091671414576468565488283708793829071053672939520)],10589⟩,⟨#[(13, 232732765173809541866457570645),(13, 235208645252379416209883831638)],#[(1, 0),(13, 232732765173809541866457570645),(14, 18982538414831401442069903224130179597820954695938120307882667)],7604⟩⟩
private noncomputable def data : Array (Band 8) := #[Df06a26037a3eBand0,Df06a26037a3eBand1,Df06a26037a3eBand2,Df06a26037a3eBand3,Df06a26037a3eBand4,Df06a26037a3eBand5,Df06a26037a3eBand6,Df06a26037a3eBand7,Df06a26037a3eBand8,Df06a26037a3eBand9,Df06a26037a3eBand10,Df06a26037a3eBand11,Df06a26037a3eBand12,Df06a26037a3eBand13,Df06a26037a3eBand14,Df06a26037a3eBand15,Df06a26037a3eBand16,Df06a26037a3eBand17,Df06a26037a3eBand18,Df06a26037a3eBand19,Df06a26037a3eBand20,Df06a26037a3eBand21,Df06a26037a3eBand22,Df06a26037a3eBand23,Df06a26037a3eBand24,Df06a26037a3eBand25]
private noncomputable def bank (j : J) := data[j.val]?.getD Df06a26037a3eBand0

private noncomputable def test := oneRow pins free more 16 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h13 : q 13 = (1,1)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (7,6)) (h44 : q 44 = (5,0)) (h47 : q 47 = (0,7)) (h55 : q 55 = (1,0)) (h59 : q 59 = (0,0)) (m19 : ([58] : List ℕ).contains (ix (q 19)) = false) :
    siteScore q ≤ 137594 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,13,23,29,35,39,41,44,47,55,59} : Finset I) := by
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
        16 * (∑ d ∈ range (64+1), parityCharge 8 d) < 16 * (4*((137594:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h13]; exact Option.some.inj ((show seat pins 13 = some (1,1) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h44]; exact Option.some.inj ((show seat pins 44 = some (5,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e19 : i = 19
    · subst i; unfold more; rw [m19]; simp
    simp [more,e19]
  apply account q 16 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Df06a26037a3e

namespace TileEight.Eight

theorem step (q : Layout) (h59 : q 59 = 0) (h29 : q 29 = 63) (h47 : q 47 = 7) (h35 : q 35 = 56) (h23 : q 23 = 48) (h11 : q 11 = 47) (h41 : q 41 = 62) (big : 550468 < objective q) : q 13 = 9 ∧ q 39 = 15 ∧ q 55 = 8 ∧ (q 19 = 58 ∨ q 44 ≠ 40) := by
  have h13 : q 13 = 9 := by
    by_contra n13_9
    have bound : objective q ≤ 550468 := by
      apply cap
      have f_D1d62167b0376_13 : ([9] : List ℕ).contains (q 13).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 9 → ([9] : List ℕ).contains i.val = false) _ n13_9
      rw [← indexed] at f_D1d62167b0376_13
      exact (Pack.D1d62167b0376.cap (physical q) (placed h11) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h59) f_D1d62167b0376_13).trans (by decide)
    exact big.not_ge bound
  have h39 : q 39 = 15 := by
    by_contra n39_15
    have bound : objective q ≤ 550468 := by
      apply cap
      by_cases s_15_49 : q 15 = 49
      · have f_Dcaa16544f721_39 : ([15] : List ℕ).contains (q 39).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n39_15
        rw [← indexed] at f_Dcaa16544f721_39
        exact (Pack.Dcaa16544f721.cap (physical q) (placed h11) (placed h13) (placed s_15_49) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h59) f_Dcaa16544f721_39).trans (by decide)
      have f_D574b0256b6c7_15 : ([49] : List ℕ).contains (q 15).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 49 → ([49] : List ℕ).contains i.val = false) _ s_15_49
      rw [← indexed] at f_D574b0256b6c7_15
      have f_D574b0256b6c7_39 : ([15] : List ℕ).contains (q 39).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n39_15
      rw [← indexed] at f_D574b0256b6c7_39
      exact (Pack.D574b0256b6c7.cap (physical q) (placed h11) (placed h13) (placed h23) (placed h29) (placed h35) (placed h41) (placed h47) (placed h59) f_D574b0256b6c7_15 f_D574b0256b6c7_39).trans (by decide)
    exact big.not_ge bound
  have h55 : q 55 = 8 := by
    by_contra n55_8
    have bound : objective q ≤ 550468 := by
      apply cap
      have f_Df72ca3fa92c8_55 : ([8] : List ℕ).contains (q 55).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 8 → ([8] : List ℕ).contains i.val = false) _ n55_8
      rw [← indexed] at f_Df72ca3fa92c8_55
      exact (Pack.Df72ca3fa92c8.cap (physical q) (placed h11) (placed h13) (placed h23) (placed h29) (placed h35) (placed h39) (placed h41) (placed h47) (placed h59) f_Df72ca3fa92c8_55).trans (by decide)
    exact big.not_ge bound
  have h19_44 : q 19 = 58 ∨ q 44 ≠ 40 := by
    by_contra c
    obtain ⟨n19_58, nh44⟩ := not_or.mp c
    have h44 : q 44 = 40 := not_not.mp nh44
    have bound : objective q ≤ 550468 := by
      apply cap
      have f_Df06a26037a3e_19 : ([58] : List ℕ).contains (q 19).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 58 → ([58] : List ℕ).contains i.val = false) _ n19_58
      rw [← indexed] at f_Df06a26037a3e_19
      exact (Pack.Df06a26037a3e.cap (physical q) (placed h11) (placed h13) (placed h23) (placed h29) (placed h35) (placed h39) (placed h41) (placed h44) (placed h47) (placed h55) (placed h59) f_Df06a26037a3e_19).trans (by decide)
    exact big.not_ge bound
  exact ⟨h13, h39, h55, h19_44⟩

end TileEight.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  exact TileEight.Eight.step
