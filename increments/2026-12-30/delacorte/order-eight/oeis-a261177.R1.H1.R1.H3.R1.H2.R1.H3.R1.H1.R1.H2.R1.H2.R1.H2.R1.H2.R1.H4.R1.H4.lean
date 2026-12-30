import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-! Standalone packed coordinate-price certificate for oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4. -/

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

namespace TileEight.Pack.D1831aca5dc01
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,640,840,1696,960,3352,(-2136),3552,2435,4104,(-2760),24360,(-3120),17400,6075,5472,(-3120),7893,(-2136),3760,6032,3608,(-3904),38184,2624,4016,5235,2590,(-2288),54488,(-1616),7516,3312,1744,3816,52920,0,2472,3016,37888,0,40256,0,7272,7831,1360,0,56840,(-2136),7856,3016,7456,0,10443,3672,38776,3600,2496,0,69384,0,2784,9752,7642]
private noncomputable def cols : Array ℤ := #[0,22355,15328,12272,12272,15408,22666,0,0,0,7232,4960,4960,7232,12272,0,15344,7232,3072,1280,1280,3072,7232,15616,12272,4960,1280,256,256,1280,4960,12288,12272,4960,1280,256,256,1280,4960,12288,15344,7232,3072,1280,1280,3072,7232,0,0,12304,7232,4960,4960,7232,12384,23136,0,22560,15421,12272,12304,15616,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,some (1,1),none,none,none,none,none,none,none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (7,6),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (1,0),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 19 || !([58] : List ℕ).contains (ix s)) && (i != 44 || !([40] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def D1831aca5dc01Band0 : Band 8 := ⟨6,4,(-6),(-16),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(9, 5480328813176987648),(10, 699464092499017545547952),(9, 3842407035686323494912)],#[(1, 0),(9, 5480328813176987648),(10, 826348187440532350042723161720697528558813360),(11, 3480691862181340024516466247375898290438938513009332644376722509673267376)],336⟩,⟨#[(8, 27110317566734352),(10, 718371987054326051831840),(10, 680556125692188403253248)],#[(1, 0),(8, 27110317566734352),(10, 848387468216959016953535508043761726825513008),(11, 4087991673538891873343771485480188963749971755699012513909651454755602480)],720⟩⟩
private noncomputable def D1831aca5dc01Band1 : Band 8 := ⟨7,12,(-45),(-49),#[6,20,27,34,48,62],{13,41,55},(3, 5282293201430264880576773933696565766177085723623823732150),⟨#[(11, 121660341397466345865216),(10, 350975142488498029104),(12, 72012133359328054304920870912),(8, 17361377598332006640),(11, 121660341397466345865216),(9, 1739528576040814368)],#[(1, 0),(11, 121660341397466345865216),(12, 150578211027243355606821953798919108685955083141680),(13, 56499119021430295494336718625957194207205139641982995486543098909515582707710072980016),(13, 148904547773545877659127300008333418670119657691167993775167053714836967901658492937036707361273747374914770436896),(13, 368669805304601631421702453160223046057210525251909611823746760809367033142445059819559967215977293201430486132575637517694802001794023162656),(14, 4014111723688086192363903808370632930010313522505736166057555576943331762994683039179619258185255364840411677466953245523199000856715386556712049364593538229188101111783407196308544)],8222⟩,⟨#[(11, 122841509760548543397904),(8, 10416984888675664106),(13, 10934690660539307757514856071168),(9, 2366083176557606723856),(11, 122841509760548543397904),(10, 567459419081755750728352)],#[(1, 0),(11, 122841509760548543397904),(11, 3308548406151150035640388631366717627625876705530),(13, 69219111732725638693084814539392627903638270652896237906491605709767505341774482456826),(13, 180999024638073251936215419566702451533378697982335089364610706961087315968494649701903861354711288455046227771914),(14, 15396429607913384541021110329198782468552955594520268762956465219677078929177537532851389942776149031472819731459248894712394807120623540074310468272666),(14, 5365624345648842358163877552080000485669073711718623791029383072122330995668426297501069682490862372184522843164157467510020770582401535778219576951934829488881770640512009009530042)],8910⟩⟩
private noncomputable def D1831aca5dc01Band2 : Band 8 := ⟨8,8,(-40),(-28),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(8, 9078257882271776),(10, 888709708800949544714240),(10, 232576843231660380323429),(10, 233757436281764383621734)],#[(1, 0),(8, 9078257882271776),(10, 1049203235668689466487994978263271867651915808),(11, 3276532457175957983151061313092086102634306959559662881852452371068693125),(12, 160602004571199947332282899062808441858655300872266240693597615022069200868553207533707935455146393777387)],1595⟩,⟨#[(8, 9078189431222288),(9, 1445092560581632896),(9, 1183248192542823629248),(9, 346216424471150912)],#[(1, 0),(8, 9078189431222288),(10, 109039418157266724634560280857338822771088),(11, 442062443090440053948097813902010164972044748604725557878467483095892816),(11, 66802587666744450981860174828758346558482090387506631644491205067046613877166239110871378265232)],929⟩⟩
private noncomputable def D1831aca5dc01Band3 : Band 8 := ⟨9,12,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(8, 58670577412526080),(9, 639074894894498208),(9, 2395249031985575937760),(12, 50263914926281669899985816214),(11, 114158955195996376301306982),(10, 469263927318561666630394)],#[(1, 0),(8, 58670577412526080),(10, 283438517766205152667622452797297641767328),(10, 426937005004209917492327370975266505113429042514242666798631436928),(12, 400039195710539608105092775081042890998632532026465635159638619303216987202150599207338288832170820529430),(13, 336087097122568109477669774294867732500477016628590245069220096483422407355063183169221808708196872992271081311913516927232854124395340861820),(13, 923569234076526996510031845465745460352832707232178895619708265304190429112536447769015182847490285520580477324166338399048215729156591133834509796947908259364907570294)],5393⟩,⟨#[(9, 5140759824970430992),(9, 3546969764339644391680),(8, 66759241541475021),(10, 264777964408773449108915),(11, 139401030754668475339285428),(9, 1066117338490984356621)],#[(1, 0),(9, 5140759824970430992),(10, 536129242646043751347558450077038851109975312),(10, 632950214568886438997023945569967936366953923197903049830000470493),(11, 317288100351339527183440124487855058255668262906962720329719093637491282270028871000360548101008),(12, 4143958577532293399178872857233439682287058590386567702547924474045573581764905375152284103007122709351206369676091627027917248324),(12, 86180325862829181985265887498415291954985778290736539035156665571849740579865444212474294637882654522488116880320332884300378105399527301117843616350726225)],2578⟩⟩
private noncomputable def D1831aca5dc01Band4 : Band 8 := ⟨10,8,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(9, 3104529405215758262608),(12, 78781544280597031010850309488),(9, 2734884338689730715976)],#[(1, 0),(9, 3104529405215758262608),(13, 27024236260505224644070989212848452640347804326407999850176),(13, 71401738543520131080864609825273037122850373328325746985379795660660644188402638456840)],4704⟩,⟨#[(7, 36419972087426128),(12, 28480935045445997118744724944),(9, 2734881242809240649984)],#[(1, 0),(7, 36419972087426128),(12, 574852494152399053288679814970341321482856328320353824),(12, 13261941127746257089302280869529703094550631493075197667809016959674845061809952)],2720⟩⟩
private noncomputable def D1831aca5dc01Band5 : Band 8 := ⟨11,20,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(11, 135835515239182288650240),(9, 2365794945079795908864),(1, 0),(6, 140772393485344),(7, 63543006292097136)],#[(1, 0),(11, 135835515239182288650240),(12, 95972475486182947719690681089487544418203170953691392),(12, 1856377657401258026535081143704735009096073325949561262460131015285690675167488),(12, 40388149472591198708595646522653661633247216392889607094560711451857041843353632305115530731968711164192),(12, 1084555231405059368941202154841845149225051268127001781572228522976452366039670219772239821778668238053994823563702264168555741584)],2252⟩,⟨#[(11, 137017836523769227247632),(9, 2513658255047189995792),(7, 283678329544720),(6, 142937329699888),(8, 9263905054392348816)],#[(1, 0),(11, 137017836523769227247632),(12, 101961710623561172284246427351951818527394038603383072),(12, 1972226313365115782565809135742794448826805373682019999158090948812544235929904),(12, 42628988374388957683233491064590416437127160658900003734508764970504116579050439566841615162610471731552),(12, 1171232902949761584079326667808271851028309659024384054897820812806882002403533813320813901453652327344247039345904411166555374064)],2428⟩⟩
private noncomputable def D1831aca5dc01Band6 : Band 8 := ⟨12,8,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-8)⟩,⟨#[],#[(1, 0)],(-392)⟩⟩
private noncomputable def D1831aca5dc01Band7 : Band 8 := ⟨13,24,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 142924832387134618632192),(9, 2661519313214770397472),(7, 63546824284977264),(6, 142970871482400)],#[(1, 0),(11, 142924832387134618632192),(12, 107956793195085032472119631380573761783874183097942304),(12, 2898930634997853941329625541897986098252813093368642336006996568925386394698128),(12, 60554056879513388214399021677003055443251229783905714358290878626046446654187706360199505432930208186800)],2464⟩,⟨#[(12, 9220421134404506439254032),(1, 0),(7, 63546824284977264),(6, 211106777989168)],#[(1, 0),(12, 9220421134404506439254032),(12, 178348882833632269714019286260150309649920219021328),(12, 814192328966202869292111985918612866922401332820734676681700037508680336343168),(12, 22469645123082940110534488480846439196636260890634436760092797773980563435104486143394650552833681916080)],2208⟩⟩
private noncomputable def D1831aca5dc01Band8 : Band 8 := ⟨14,12,(-10),(-14),#[27],{13,41,55},(1, 18446744073575333887),⟨#[(11, 29017761446459328437945520)],#[(1, 0),(11, 29017761446459328437945520)],0⟩,⟨#[(12, 226895073756614121752880)],#[(1, 0),(12, 226895073756614121752880)],0⟩⟩
private noncomputable def D1831aca5dc01Band9 : Band 8 := ⟨15,16,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(8, 18085457137016157),(8, 4828773594219700384)],#[(1, 0),(8, 18085457137016157),(9, 5721538410447124687210414797877006465789)],160⟩,⟨#[(8, 5575457292122365277),(8, 11556307013120073136)],#[(1, 0),(8, 5575457292122365277),(9, 20204328085492577595323475819291025775373)],253⟩⟩
private noncomputable def D1831aca5dc01Band10 : Band 8 := ⟨16,16,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(10, 74075558979138257856),(10, 74075559065205605312),(10, 74075559065205605312)],#[(1, 0),(10, 74075558979138257856),(11, 715018494298865855555020141598579060358121344),(12, 113188673800467036767736947626232819148863269152707312062228558057979775808)],960⟩,⟨#[(10, 434937692797281528626176),(11, 196231112759245403188457472),(11, 193208798210208830247497728)],#[(1, 0),(10, 434937692797281528626176),(11, 38063835049874611584526112138899631606450381748224),(12, 21311032075642219519029675423957735315299035501359997922170101399598394321334272)],1409⟩⟩
private noncomputable def D1831aca5dc01Band11 : Band 8 := ⟨17,32,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 142924832387134618632192),(9, 7219860689916207104),(7, 63546824284977264)],#[(1, 0),(11, 142924832387134618632192),(12, 176893805902123954173463339623873061372288684326912),(12, 814164183685050452812052402295179429343167558531392958356216797146103003742320)],2512⟩,⟨#[(12, 9220421134404506439254032),(9, 7508652918661398544),(7, 63546824284977264)],#[(1, 0),(12, 9220421134404506439254032),(12, 178356021337568327618122801592038778474005498888224),(12, 814192467044950416829042107867284117937685146620381478642893912537972877688976)],2544⟩⟩
private noncomputable def D1831aca5dc01Band12 : Band 8 := ⟨18,12,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(10, 680352923012946840552000),(10, 680352923012946840552000)],#[(1, 0),(10, 680352923012946840552000),(11, 26316667054130045658883852552419266234521927484544)],564⟩,⟨#[(11, 17938994515136717718528),(11, 15133719652816498656256)],#[(1, 0),(11, 17938994515136717718528),(12, 22206549290551706617209350635160717115684811573248)],436⟩⟩
private noncomputable def D1831aca5dc01Band13 : Band 8 := ⟨19,36,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(11, 121660341397466345865216),(8, 67818912035696672),(7, 45247124150167632)],#[(1, 0),(11, 121660341397466345865216),(11, 18386098314946054625560268064795801445784125472),(11, 278983148079158972783145265790657791564276827235189449550051353652822128)],1932⟩,⟨#[(11, 122841509760548543397904),(9, 4620708645271896080),(6, 214457124916272)],#[(1, 0),(11, 122841509760548543397904),(11, 18564678586218313528606703577216540059270152224),(11, 168528246583842801544394504979138364694385446536040724094969862461718608)],1932⟩⟩
private noncomputable def D1831aca5dc01Band14 : Band 8 := ⟨20,16,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(13, 116089942167180368107541760)],#[(1, 0),(13, 116089942167180368107541760)],(-400)⟩,⟨#[(10, 907137230683929120736000)],#[(1, 0),(10, 907137230683929120736000)],(-16)⟩⟩
private noncomputable def D1831aca5dc01Band15 : Band 8 := ⟨21,24,(-7),(-9),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(11, 174127826240381456411820624),(11, 174127826240381456411787856)],#[(1, 0),(11, 174127826240381456411820624),(12, 862186613892369383460907516904160496425221857155613856)],568⟩,⟨#[(10, 680242134462113627111926),(10, 680242134462240452499958)],#[(1, 0),(10, 680242134462113627111926),(11, 26315596095686953906873738557022393950726883599340)],478⟩⟩
private noncomputable def D1831aca5dc01Band16 : Band 8 := ⟨22,20,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(8, 22624310126473248),(8, 10394395900906594480)],#[(1, 0),(8, 22624310126473248),(9, 12287461680709497381198643413773948436688)],176⟩,⟨#[(8, 22606649490427920),(8, 12713749709541372096)],#[(1, 0),(8, 22606649490427920),(9, 15015042730557745343520827536319461859536)],192⟩⟩
private noncomputable def D1831aca5dc01Band17 : Band 8 := ⟨23,44,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(12, 10278581818312792746559392),(10, 964045760797902610448384)],#[(1, 0),(12, 10278581818312792746559392),(12, 305575217504418942643201174189844022664604753250420640)],2768⟩,⟨#[(12, 10354158133287480187027472),(10, 701463068576588595216)],#[(1, 0),(12, 10354158133287480187027472),(12, 200288182607816608725533449812654285181676606128160)],2800⟩⟩
private noncomputable def D1831aca5dc01Band18 : Band 8 := ⟨24,16,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-64)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def D1831aca5dc01Band19 : Band 8 := ⟨25,40,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(9, 2893582590535618621),(9, 2465522640355892220232)],#[(1, 0),(9, 2893582590535618621),(10, 372725668761149734685091109996247675451195781)],328⟩,⟨#[(9, 2893581493184081976),(9, 2954361360516821135736)],#[(1, 0),(9, 2893581493184081976),(10, 446669097590269778319115710442570537014739376)],376⟩⟩
private noncomputable def D1831aca5dc01Band20 : Band 8 := ⟨26,24,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(8, 27145639916765216),(8, 12704760101934756048)],#[(1, 0),(8, 27145639916765216),(9, 15017711601586453842291842364274869706992)],208⟩,⟨#[(8, 27127979280719888),(8, 15024113910569533664)],#[(1, 0),(8, 27127979280719888),(9, 17745292651434701804614026486820383129840)],224⟩⟩
private noncomputable def D1831aca5dc01Band21 : Band 8 := ⟨27,36,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(10, 166633943261243506931),(10, 525861657726741184283312)],#[(1, 0),(10, 166633943261243506931),(11, 10168576529169060879020521804290473509723607761827)],688⟩,⟨#[(10, 223183911191441150459904),(10, 695881676801726434804112)],#[(1, 0),(10, 223183911191441150459904),(11, 17773452853914746592157571341401643218595241591184)],589⟩⟩
private noncomputable def D1831aca5dc01Band22 : Band 8 := ⟨28,24,(-12),(-14),#[27],{55},(1, 18446744073575333887),⟨#[(12, 1856910169716680645070425472)],#[(1, 0),(12, 1856910169716680645070425472)],0⟩,⟨#[(13, 29028390662154373196419680)],#[(1, 0),(13, 29028390662154373196419680)],0⟩⟩
private noncomputable def D1831aca5dc01Band23 : Band 8 := ⟨29,56,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(11, 114581409554653986719024),(10, 793874330157743631434400)],#[(1, 0),(11, 114581409554653986719024),(12, 251628253007674436575418431783624030291896288676612048)],2000⟩,⟨#[(11, 115761424996231443185680),(9, 3845001099163241513392)],#[(1, 0),(11, 115761424996231443185680),(12, 155825353111886764620713230673018311356854253857341888)],2016⟩⟩
private noncomputable def D1831aca5dc01Band24 : Band 8 := ⟨31,60,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(11, 100403929025091381920864),(10, 718224232711460776952416)],#[(1, 0),(11, 100403929025091381920864),(12, 227659618303755514099866584093902228653576827937949376)],1728⟩,⟨#[(11, 101585673848925882875920),(10, 623776903054067855901280)],#[(1, 0),(11, 101585673848925882875920),(12, 197722217693884994979593622275185653333225194724786800)],1744⟩⟩
private noncomputable def D1831aca5dc01Band25 : Band 8 := ⟨32,32,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(11, 176579793344884488790081536),(11, 176579940914544585155543040)],#[(1, 0),(11, 176579793344884488790081536),(12, 874203096727596656270021266588837511636220011967152128)],1168⟩,⟨#[(11, 9453963099776827462882),(11, 9453963098419617797346)],#[(1, 0),(11, 9453963099776827462882),(12, 11697724181134079308522966557988096644597215939012)],1250⟩⟩
private noncomputable def data : Array (Band 8) := #[D1831aca5dc01Band0,D1831aca5dc01Band1,D1831aca5dc01Band2,D1831aca5dc01Band3,D1831aca5dc01Band4,D1831aca5dc01Band5,D1831aca5dc01Band6,D1831aca5dc01Band7,D1831aca5dc01Band8,D1831aca5dc01Band9,D1831aca5dc01Band10,D1831aca5dc01Band11,D1831aca5dc01Band12,D1831aca5dc01Band13,D1831aca5dc01Band14,D1831aca5dc01Band15,D1831aca5dc01Band16,D1831aca5dc01Band17,D1831aca5dc01Band18,D1831aca5dc01Band19,D1831aca5dc01Band20,D1831aca5dc01Band21,D1831aca5dc01Band22,D1831aca5dc01Band23,D1831aca5dc01Band24,D1831aca5dc01Band25]
private noncomputable def bank (j : J) := data[j.val]?.getD D1831aca5dc01Band0

private noncomputable def test := oneRow pins free more 2 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h13 : q 13 = (1,1)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (7,6)) (h47 : q 47 = (0,7)) (h55 : q 55 = (1,0)) (h59 : q 59 = (0,0)) (m19 : ([58] : List ℕ).contains (ix (q 19)) = false) (m44 : ([40] : List ℕ).contains (ix (q 44)) = false) :
    siteScore q ≤ 137609 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,13,23,29,35,39,41,47,55,59} : Finset I) := by
    decide +kernel
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 2 := by decide +kernel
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 2 * parityCharge 8 (bank j).d)) -
        2 * (∑ d ∈ range (64+1), parityCharge 8 d) < 2 * (4*((137609:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h13]; exact Option.some.inj ((show seat pins 13 = some (1,1) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e19 : i = 19
    · subst i; unfold more; rw [m19]; simp
    by_cases e44 : i = 44
    · subst i; unfold more; rw [m44]; simp
    simp [more,e19,e44]
  apply account q 2 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D1831aca5dc01

namespace TileEight.Eight

theorem step (q : Layout) (h59 : q 59 = 0) (h29 : q 29 = 63) (h47 : q 47 = 7) (h35 : q 35 = 56) (h23 : q 23 = 48) (h11 : q 11 = 47) (h41 : q 41 = 62) (h13 : q 13 = 9) (h39 : q 39 = 15) (h55 : q 55 = 8) (n19_58 : q 19 ≠ 58) (n44_40 : q 44 ≠ 40) : objective q ≤ 550468 := by
  apply cap
  have f_D1831aca5dc01_19 : ([58] : List ℕ).contains (q 19).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 58 → ([58] : List ℕ).contains i.val = false) _ n19_58
  rw [← indexed] at f_D1831aca5dc01_19
  have f_D1831aca5dc01_44 : ([40] : List ℕ).contains (q 44).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 40 → ([40] : List ℕ).contains i.val = false) _ n44_40
  rw [← indexed] at f_D1831aca5dc01_44
  exact (Pack.D1831aca5dc01.cap (physical q) (placed h11) (placed h13) (placed h23) (placed h29) (placed h35) (placed h39) (placed h41) (placed h47) (placed h55) (placed h59) f_D1831aca5dc01_19 f_D1831aca5dc01_44).trans (by decide)

end TileEight.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  exact TileEight.Eight.step
