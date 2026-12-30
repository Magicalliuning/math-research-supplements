import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-! Standalone packed coordinate-price certificate for oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3. -/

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

namespace TileEight.Pack.De55fa4808670
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[62080,64640,65440,68864,65920,75179,53152,75958,71222,77548,50528,97440,49216,69600,86518,83062,49217,93067,53153,103936,86315,76673,46081,152736,72502,76855,82219,72428,52853,217952,59904,91883,74997,68598,66400,211680,62080,72534,73942,151552,62080,161024,62080,91286,101430,67136,62080,227360,53152,92737,73942,91778,62080,103766,76694,155104,76470,72374,62080,277536,62080,73270,100993,92277]
private noncomputable def cols : Array ℤ := #[0,27787,(-501),(-12853),(-12853),(-480),28907,0,0,0,(-33099),(-42240),(-42240),(-33077),(-12725),0,(-651),(-33099),(-49792),(-56960),(-56960),(-49792),(-33003),555,(-12875),(-42240),(-56960),(-61056),(-61056),(-56960),(-42240),0,(-12875),(-42240),(-56960),(-61056),(-61056),(-56960),(-42240),(-12683),(-789),(-33099),(-49792),(-56960),(-56960),(-49792),(-33077),0,0,(-12811),(-33099),(-42240),(-42240),(-33077),(-12469),30965,0,28267,0,(-12853),(-12853),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,some (1,1),none,none,none,none,none,some (7,2),none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,some (3,7),some (7,0),none,none,none,some (1,7),none,some (7,6),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (1,0),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[],#[9],#[2,10],#[11],#[0,3,12],#[13],#[],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def De55fa4808670Band0 : Band 8 := ⟨6,16,(-6),(-16),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(11, 94465788792415051186176),(12, 51382371825328024537022858144),(11, 261222458965325281279213568)],#[(1, 0),(11, 94465788792415051186176),(12, 994087177350067044934678970771385394161343838404084640),(13, 66546904280798653817234672570219590888000016682992271894513305570133033480556958712736)],1632⟩,⟨#[(10, 492923319928224088256),(12, 44575316277966439019298599019),(12, 42504421330268908458567966720)],#[(1, 0),(10, 492923319928224088256),(12, 862278265572927272779488836811521819084232236422050091),(13, 68321261461278799556367836473042161659505349414481853595384273662694643186528514908459)],2923⟩⟩
private noncomputable def De55fa4808670Band1 : Band 8 := ⟨7,48,(-39),(-35),#[6,20,27,48,62],{13,34,41,55},(3, 4385564382089310485743089745592994470182579914566642359149),⟨#[(13, 2034568283342667471699664896),(12, 4989254657745396587518709),(14, 4577152274685779781637730706031456),(13, 2034568283342667471699664896),(12, 25172959434259543702255786581)],#[(1, 0),(13, 2034568283342667471699664896),(14, 41263823606816343282590282179143045523725497908152041999093),(15, 964040780693701615662027024927564570675162355979975620917546417520870930057387053124808383302471253),(15, 39106139991618820425834370322825686705186672847283218940381928784720854801418436061016526363797436415799698066396747658808777510485),(16, 59414784669562510070010854874249997359443035632992842795905877726340729823190606670784735970431678209140168454030236796117605092710623950106842722299241806680784119549728938)],33978⟩,⟨#[(13, 2085953903334979679423471808),(10, 51258578854483394036288),(15, 692744947964577935209544707500670976),(13, 2085953903334979679423471808),(10, 202521663640198919356800)],#[(1, 0),(13, 2085953903334979679423471808),(13, 268786020175219646429790547366015824380361463558257943296),(15, 1142801997376068031002657969244858188481050872707026589585332137800733767537082683191032591930786560),(15, 46357556429739957023966748273981671689511305039813378263940353187054819403224759032423865460776392170100500314470164280483006546880),(15, 1899268555064162963303428719124937763950907626721685798747061398313378410646836351994276841796425604859340876753327585060200280463002147750962496233955416717559104)],31962⟩⟩
private noncomputable def De55fa4808670Band2 : Band 8 := ⟨8,32,(-40),(-28),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(10, 147862980878678753280),(12, 30744241967837346673857701514),(12, 14236311693604448397084854880),(12, 14236311693793599581434415712)],#[(1, 0),(10, 147862980878678753280),(12, 594680126714958612957665539832691125601607471966758538),(13, 35291461863370895353025880425806275602337555093529700470753622595451931181269151207658),(13, 115037241268030474851891091930599372150928838122261731713676130302989262352669977885626721137696344969758591507274)],5195⟩,⟨#[(10, 443299304646451615947),(12, 2070791473655906622144868118),(12, 11551084423359868148741658837),(11, 30700941922466880023322443)],#[(1, 0),(10, 443299304646451615947),(13, 656275557879535820206052104942613103203688163442180329441),(13, 10686694891021682883016813467800173018809064782950337508509826699799569629172848933046),(14, 9149625488425767153976037834630183960166259093188393415910431253748985191231748252944134555827818700969705477329794572289)],6582⟩⟩
private noncomputable def De55fa4808670Band3 : Band 8 := ⟨9,48,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(10, 1120231728219760307200),(12, 4586980459848358891706133),(11, 203227064655288715378425856),(12, 40856254885503477975478962624),(13, 9746231036360983749143222554848),(12, 14028576378920517996023647072)],#[(1, 0),(10, 1120231728219760307200),(12, 88738201329806207248320371965919659843543548954389),(13, 20402313050606846958853118939301235832046891534154978609087840497284531368961079248661),(13, 129885320316738648150406759744380782320252967576476491032378694833916745117811705933042410755727404502173489565909),(14, 23631420260856909781041494610528144243791229349331515673103035217384064474360597692993618423944474052234298408920520678097022991421449616565593123594677),(14, 8223613211066374699549832762525198497745669972246715635359406292657226176262583562650179189548904883463598336413078842715809065246815351166554356365467983509071850980447329550085397)],13734⟩,⟨#[(11, 107106062133856390109451),(11, 232204327024334566718702827),(11, 74033311938757840667627),(12, 21264355239817010651331037003),(13, 8637014355480375973636770893547),(12, 27246772717772876830969563680)],#[(1, 0),(11, 107106062133856390109451),(12, 574958731645924387811716219245019158683789485696574966),(13, 23317561544703344268476270351063545405446435999793626902436439625515597101499156277729),(13, 99033300610318252357859828931910685426518041825367959724755740549709799712018845220309500435747493539808633262380),(14, 19574691426416738359563546762917103411807000996233242357840598743174109962384380696986211804889611526493774846952359401937228442125869395076427976925207),(14, 7629950376975628783248246061766768528111673535422965588105781079368219524572674610346593284784720425238470207916843913741206390233197037515232075326092793293267904439696905762368055)],12188⟩⟩
private noncomputable def De55fa4808670Band4 : Band 8 := ⟨10,32,(-12),(-10),#[9,49],{19,29,39,59},(2, 226854910963712992251859054580335815338),⟨#[(11, 204701206608409624152790346),(11, 259734202952025987049698998)],#[(1, 0),(11, 204701206608409624152790346),(12, 1149640640474955973911748203953223647503984662903524352)],2944⟩,⟨#[(11, 158000937804129413722735829),(11, 203170403168459869296962581)],#[(1, 0),(11, 158000937804129413722735829),(12, 894059058733573358534582625553015823213455013625944298)],2069⟩⟩
private noncomputable def De55fa4808670Band5 : Band 8 := ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2266719824252788267511537664),(10, 1008028095454181026781013),(9, 2365803934652571975936),(8, 10736592597323939989),(9, 4140143405689456525760)],#[(1, 0),(13, 2266719824252788267511537664),(14, 85721085316418410749534699202741957223918691474496798950163285),(14, 35314737572323673418032895831789351046126556519500652626018924622668890973419279036981970005),(14, 12694728932864841621135089949275508913407089483706979244664099768916977065232210613996145272422922535042363634519984915690),(14, 5455315993119512701318248635700479176257216280775208183231618106755281429484308107167949661828166734049270797269812948223985557988045238240384309348010)],9381⟩,⟨#[(13, 2318105444245100475235344576),(10, 1134475842500935120039915),(9, 797830688387265867030),(6, 374958827),(10, 403024465085906015442453)],#[(1, 0),(13, 2318105444245100475235344576),(14, 96469181596104017676368567794183615036010336061718902961865899),(14, 33309738161379994236333792594212010409726021971660478220923766719953839565027597591158556097),(14, 10556277393429627031567181278815759337922128777940838529739047916205878646917613157476748688862673058790143981295304721900),(14, 4435549025609762068588979897074623936120590047706142112202266309578549110029875362386398760444232227283312734733728066515421580897031180945477692393473)],9660⟩⟩
private noncomputable def De55fa4808670Band6 : Band 8 := ⟨12,32,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-32)⟩,⟨#[],#[(1, 0)],(-1568)⟩⟩
private noncomputable def De55fa4808670Band7 : Band 8 := ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 152489156323018910167928586240),(11, 167669171520308206593289301),(10, 605053782078426133824000),(8, 14612492808721446346)],#[(1, 0),(14, 152489156323018910167928586240),(14, 111436017500507324836186729557644697569337675573064928265241685),(14, 51612766135751213271587717599659435564695487371919114889313673846907771548219889259733583445),(14, 18394419407457026041426335726175038553513351074230903104772552534432524632347723426215784023901176621671140039018900260639)],10090⟩,⟨#[(14, 155777635265196762183042416832),(11, 180671512817422545882973184),(10, 403172614935748822980117),(8, 13889312999507034325)],#[(1, 0),(14, 155777635265196762183042416832),(14, 120074878859620061904918601179157017640389382940942513790076096),(14, 48907492866618209358962379380793177712664891360761619951577273969280506639636806543073248981),(14, 17436208793805539041190347152969963945103258349280233620744733295119506141712353903421933637697454058191398104836043425706)],10378⟩⟩
private noncomputable def De55fa4808670Band8 : Band 8 := ⟨14,48,(-10),(-14),#[27],{13,41,55},(1, 18446744073575333887),⟨#[(13, 1901533928782550717902350193344)],#[(1, 0),(13, 1901533928782550717902350193344)],0⟩,⟨#[(14, 3714726936749886381603431616)],#[(1, 0),(14, 3714726936749886381603431616)],0⟩⟩
private noncomputable def De55fa4808670Band9 : Band 8 := ⟨15,64,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(10, 110873616027899756640),(10, 555125316347421151156790)],#[(1, 0),(10, 110873616027899756640),(11, 10739217252731185694220514163123641605126157546134)],566⟩,⟨#[(10, 295340118239647192469),(10, 440569641550349817359114)],#[(1, 0),(10, 295340118239647192469),(11, 8524830773757032667394043879354773790414942698655)],778⟩⟩
private noncomputable def De55fa4808670Band10 : Band 8 := ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(12, 1210106771664101509697280),(12, 1210106771664101521231616),(12, 1210106771664101521231616)],#[(1, 0),(12, 1210106771664101509697280),(13, 191655492988290273241545139909060569326835010610667008),(14, 497444662479822590829042071564956014857636836837469965207064042825614252563180835319040)],3840⟩,⟨#[(12, 68917588056459708202440675328),(13, 11991922279556474449773425852416),(13, 11991922279556474449773425852416)],#[(1, 0),(12, 68917588056459708202440675328),(14, 844198324869251599904351112572221991421291971980210657202012160),(14, 421692868999449271414940187640033438677362798112960045476970368168144662949513364401257709568)],5356⟩⟩
private noncomputable def De55fa4808670Band11 : Band 8 := ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 152469812329241393391369093120),(11, 128378235512054441465856),(10, 605053782078426133824000)],#[(1, 0),(14, 152469812329241393391369093120),(14, 48320119284364207078553067012914674871117804292507459289088),(14, 16312595774914297700918275431212300107368956544861071917640756889881241905257697188598940160)],10389⟩,⟨#[(14, 155796979258974278959601909952),(11, 140928149387858925082816),(10, 403172614935748822980117)],#[(1, 0),(14, 155796979258974278959601909952),(14, 49374604181681666290327453650458256087935526977817782616448),(14, 10869892238591380587738226830351897664871957990619528113480256986560930221334074725636424597)],10753⟩⟩
private noncomputable def De55fa4808670Band12 : Band 8 := ⟨18,48,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(12, 44571282023183813503131060480),(12, 44571282023183813503131060480)],#[(1, 0),(12, 44571282023183813503131060480),(13, 28249544141023243291258913908491017308064926115837972058624)],2256⟩,⟨#[(12, 4940801591496595091406635),(12, 2517635992620682976083755)],#[(1, 0),(12, 4940801591496595091406635),(13, 782854374427261697015680004939014569586738200856682070)],1531⟩⟩
private noncomputable def De55fa4808670Band13 : Band 8 := ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2034266014989771517536583680),(10, 677425990437371980800),(8, 9259401385785458816)],#[(1, 0),(13, 2034266014989771517536583680),(13, 5036652326414090837003217016132424259013590116192567296),(13, 1955376210533699252490889597356447737129133827433934954347069059763464318592564674688)],7301⟩,⟨#[(13, 2086256171687875633586553024),(10, 873614237404998937792),(9, 786292483768421034773)],#[(1, 0),(13, 2086256171687875633586553024),(13, 5165389250015390411700347840255933093374987850028073344),(13, 1302999942054017818288062077578213824139648072558043019608382839189087483944750375573)],7793⟩⟩
private noncomputable def De55fa4808670Band14 : Band 8 := ⟨20,64,(-5),(-3),#[],{19,39,59},(1, 0),⟨#[],#[(1, 0)],(-1600)⟩,⟨#[],#[(1, 0)],(-576)⟩⟩
private noncomputable def De55fa4808670Band15 : Band 8 := ⟨21,96,(-7),(-9),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(13, 11409551771660361537144380278293),(13, 11409551771660361537117197870613)],#[(1, 0),(13, 11409551771660361537144380278293),(14, 925638685941397890734764995178178869693033708721284214082751530)],1461⟩,⟨#[(12, 44569468191732533796783785899),(12, 44569468191732563147165972395)],#[(1, 0),(12, 44569468191732533796783785899),(13, 28249256763033292222493351318760276392119622987356259929942)],1867⟩⟩
private noncomputable def De55fa4808670Band16 : Band 8 := ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 369247412454255034368),(10, 705133229339159086519893)],#[(1, 0),(10, 369247412454255034368),(11, 13643299614084805824851880117213804622518610078293)],597⟩,⟨#[(10, 369391668861280300501),(10, 302649172776295497881301)],#[(1, 0),(10, 369391668861280300501),(11, 5852432879711333357252949407473209892751490024618)],725⟩⟩
private noncomputable def De55fa4808670Band17 : Band 8 := ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 167326604068627695161938453834),(12, 11841051925575134957321547)],#[(1, 0),(14, 167326604068627695161938453834),(14, 53028520318503306257662552849102955355212291072565295018645)],11349⟩,⟨#[(14, 174367591116216721554868633792),(12, 12644050272181189012312256)],#[(1, 0),(14, 174367591116216721554868633792),(14, 55260033626934246201196385544042367071030614524412450144640)],11691⟩⟩
private noncomputable def De55fa4808670Band18 : Band 8 := ⟨24,64,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-256)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def De55fa4808670Band19 : Band 8 := ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47269798952962094792960),(11, 154770841821671682162820352)],#[(1, 0),(11, 47269798952962094792960),(12, 383275932778590136489448032929613969645596303021311488)],1280⟩,⟨#[(11, 47269801964980117068235),(11, 191765873494776131761604288)],#[(1, 0),(11, 47269801964980117068235),(12, 474963700181754396688860549198953470152681095370422411)],1728⟩⟩
private noncomputable def De55fa4808670Band20 : Band 8 := ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 430424450598663749632),(10, 856322887952839458783957)],#[(1, 0),(10, 430424450598663749632),(11, 16568322152215323990186322431376351326119278062293)],725⟩,⟨#[(10, 443274510635509623530),(10, 151374414214425211284330)],#[(1, 0),(10, 443274510635509623530),(11, 2928715632809872776953460608572272035547545839188)],874⟩⟩
private noncomputable def De55fa4808670Band21 : Band 8 := ⟨27,144,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(12, 2722740236138610861541152),(12, 24145271596335981052392901632)],#[(1, 0),(12, 2722740236138610861541152),(13, 7651582943342998969520765583165886463654181861960195248928)],3072⟩,⟨#[(12, 15689591694664024483323707392),(12, 48501552030143213403937355424)],#[(1, 0),(12, 15689591694664024483323707392),(13, 20341564178977838385653717015254219806891063599769709184672)],2507⟩⟩
private noncomputable def De55fa4808670Band22 : Band 8 := ⟨28,96,(-12),(-14),#[27],{55},(1, 18446744073575333887),⟨#[(14, 121694458075367900564909872657920)],#[(1, 0),(14, 121694458075367900564909872657920)],0⟩,⟨#[(15, 475427007509640430773401045376)],#[(1, 0),(15, 475427007509640430773401045376)],0⟩⟩
private noncomputable def De55fa4808670Band23 : Band 8 := ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(13, 1918518898987817203482064203),(12, 46023556344070263809125431627)],#[(1, 0),(13, 1918518898987817203482064203),(14, 238985094164757121763013731013076594513096097859317078788775574)],7830⟩,⟨#[(13, 1969911196701484085473616064),(11, 167696788186193533120437525)],#[(1, 0),(13, 1969911196701484085473616064),(14, 111427643577456116954576406186951833623045083622499227382482389)],8000⟩⟩
private noncomputable def De55fa4808670Band24 : Band 8 := ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(12, 4535243380778414525644800),(12, 46023254407763265330295126347)],#[(1, 0),(12, 4535243380778414525644800),(13, 14585726460975168727315276016447159716263974745325206333771)],2379⟩,⟨#[(13, 1737757701301288154463903936),(11, 274077552177172854367608789)],#[(1, 0),(13, 1737757701301288154463903936),(14, 182132525066434435362384971676431908529698807428963059950061717)],7168⟩⟩
private noncomputable def De55fa4808670Band25 : Band 8 := ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(13, 13074039648528095774033643044864),(13, 13074039648525069355084050071552)],#[(1, 0),(13, 13074039648528095774033643044864),(14, 1060639725982742759148426456938899609960882804243175228068331520)],5280⟩,⟨#[(13, 154783021212978493959876896),(13, 154783058110612899794440480)],#[(1, 0),(13, 154783021212978493959876896),(14, 3138962089202595412121626430317967500247192379969618420288)],4384⟩⟩
private noncomputable def data : Array (Band 8) := #[De55fa4808670Band0,De55fa4808670Band1,De55fa4808670Band2,De55fa4808670Band3,De55fa4808670Band4,De55fa4808670Band5,De55fa4808670Band6,De55fa4808670Band7,De55fa4808670Band8,De55fa4808670Band9,De55fa4808670Band10,De55fa4808670Band11,De55fa4808670Band12,De55fa4808670Band13,De55fa4808670Band14,De55fa4808670Band15,De55fa4808670Band16,De55fa4808670Band17,De55fa4808670Band18,De55fa4808670Band19,De55fa4808670Band20,De55fa4808670Band21,De55fa4808670Band22,De55fa4808670Band23,De55fa4808670Band24,De55fa4808670Band25]
private noncomputable def bank (j : J) := data[j.val]?.getD De55fa4808670Band0

private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h13 : q 13 = (1,1)) (h19 : q 19 = (7,2)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h34 : q 34 = (3,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (7,6)) (h47 : q 47 = (0,7)) (h55 : q 55 = (1,0)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137607 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,13,19,23,29,34,35,39,41,47,55,59} : Finset I) := by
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
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137607:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h13]; exact Option.some.inj ((show seat pins 13 = some (1,1) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,2) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h34]; exact Option.some.inj ((show seat pins 34 = some (3,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.De55fa4808670

namespace TileEight.Pack.D36ccc230bfb7
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[124148,129268,130868,137748,131956,150380,105064,151556,142768,155300,101744,194880,98556,139200,172976,164288,98640,186688,106436,207872,166278,153632,92480,305472,144264,155296,164828,144554,105652,435904,119092,184826,149512,137424,132800,423360,124148,144324,147856,303104,124148,322048,124148,182348,204142,137492,124148,454720,105369,185352,147924,183784,124148,206650,153364,310208,152528,144516,124148,555072,124148,145700,199825,186050]
private noncomputable def cols : Array ℤ := #[0,54968,(-1608),(-26360),(-26360),(-1656),57322,0,0,0,(-66452),(-84500),(-84500),(-66452),(-26104),0,(-2028),(-66328),(-99700),(-113908),(-113908),(-99700),(-66328),424,(-25508),(-84500),(-113908),(-122100),(-122100),(-113908),(-84496),(-26176),0,(-84484),(-113908),(-122100),(-122100),(-113908),(-84424),(-25392),(-1144),(-66212),(-99556),(-113908),(-113908),(-99556),(-66212),0,0,(-25712),(-66208),(-84480),(-84480),(-66208),(-24992),63414,0,56624,0,(-25760),(-25760),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,some (1,1),none,none,none,none,none,some (7,2),none,none,none,some (6,0),none,none,none,none,none,some (7,7),none,none,none,none,some (4,0),some (7,0),none,none,none,some (1,7),none,some (7,6),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (1,0),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[],#[9],#[2,10],#[11],#[0,3,12],#[13],#[],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def D36ccc230bfb7Band0 : Band 8 := ⟨6,32,(-6),(-16),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(11, 123113716398424401355352),(13, 10231314601427909079885582173316),(12, 57574036009558808914146361344)],#[(1, 0),(11, 123113716398424401355352),(13, 25333426846075459833101630437996217918606373213425285138140),(14, 226255357948593898237380699082527410855414290276945382840262405807413696784960227395422258908)],2684⟩,⟨#[(11, 193519668093104254973616128),(13, 11667500353196068021064336146432),(13, 11667620051463184237972694237184)],#[(1, 0),(11, 193519668093104254973616128),(13, 36735307473255886556744583626231316905003249283579468742656),(14, 340714984915675675302805969037190931275469847727656427655252951454999427923865480311236001792)],5980⟩⟩
private noncomputable def D36ccc230bfb7Band1 : Band 8 := ⟨7,96,(-37),(-49),#[6,20,27,48,62],{13,34,41,55},(3, 4385564382089310485743089745592994470182579914566642359149),⟨#[(14, 259365073830723143468444353342),(13, 1044707689218840540505955656),(15, 1142100120800282355631553761617444864),(14, 259364713728299916990370087742),(13, 232198770664719599094845838)],#[(1, 0),(14, 259365073830723143468444353342),(15, 673332885424563104084920770671634629068962151160822769966260358),(16, 3941199619315081981824671574345961576726822299359564322681829340035214222104954524711508757609677015752838),(17, 5493168661241998403979585299802487431556340673271143744548246114641049426261406131172111848950995111906809198236197519977262344046098213427343532996),(17, 3650836785045605511530792294305714847348240390113966661204494049854325864660565452454681668739056936682846661911126701216655078557279506309976407917130890960298485463586384825608582482)],69873⟩,⟨#[(14, 211962199535338008224870760579072),(14, 13735073908598623735109592716),(16, 171919487814214070823183653832386674688),(14, 211962199535316029316903828324352),(14, 306186019465588505798399553121676)],#[(1, 0),(14, 211962199535338008224870760579072),(15, 1099883831484417706186736837282608035585480361093818351270961489548),(16, 4728481054667620455759501081843890010671496552147271876354623648762072197787492383865806075094855822091916),(17, 6720805049345282184747187006709833408658858777842047871894284450775948809441423327234692859444888071726507806382855145556687200944196904332001027724),(17, 4592005569828743697142785117655805550677458439720503458058612324714264418203698061490537051630933521119340662139979577249405413569745988111997674391469686693899150712286795724612457496)],73446⟩⟩
private noncomputable def D36ccc230bfb7Band2 : Band 8 := ⟨8,64,(-40),(-28),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(11, 18908082984683407409752),(13, 13569619523097322623247237578752),(13, 2802696317270607460434439558108),(13, 2188678048642085133731566834404)],#[(1, 0),(11, 18908082984683407409752),(13, 33596750651044809136554096533016559287494092232581106893400),(14, 210465026499559907221676585775339539844608000987267522955365963640528579536236771464485213748),(15, 20297466391651935734593737779627185052136836828110223836191104991297490203118869193222121046297120250030120433988979061715349023000)],11912⟩,⟨#[(12, 12926573208706745746540904448),(13, 77399606797634372010711928),(13, 3288447565744417039477891272752),(12, 4490405427651113804468980832)],#[(1, 0),(12, 12926573208706745746540904448),(14, 67096897264154503064171175555743618447514766271502837878430584),(14, 63534932083645019556387371397152413345508143743457035778955460629900591471430512069874887592),(15, 6032949153084398651102421635735910939230185687413157749061325823213439439457958178428750655894281732260361599404097652302273984520)],12964⟩⟩
private noncomputable def D36ccc230bfb7Band3 : Band 8 := ⟨9,96,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(11, 122817430768056157315516),(13, 232203493049646280823508472),(12, 37692626202287245208565563740),(13, 7977285737344750529669001547914),(14, 2314244461177630267573451605680614),(13, 6165447810204949013111246951966)],#[(1, 0),(11, 122817430768056157315516),(13, 1245374820879840418314283971799453704285558647848538036),(14, 62009299969104798335111888817364432040719429050868347777834165356686558626790181385727512848),(14, 52153550922205364265829364592287387917518559663370952853062905530833638022287477612590513008036155936565597172113889075610),(15, 1369931487392241245391448942568939815288259461111843016191379913422808965254581011066206694218316570559702899360275804559026247859994996902790242462395554175140736),(15, 66665577646353393200842639510628775986806633221287224481561639170517685297662664284824348255244156659527097897421820669685346654457638474138012193760969407608553965368765548757595202453217434014)],25566⟩,⟨#[(12, 12934980003169827962605862912),(12, 73517464226506463133582035928),(12, 10825531978478142709795160),(13, 4704899425598780808716422778468),(14, 2280652414631552755981688481062772),(12, 10404617605911341459765503)],#[(1, 0),(12, 12934980003169827962605862912),(13, 27393819295063935206599639850964396495854628756057605606360),(14, 142223707612928996916610109384607784966461921661242549490622808229146395891169216869226779952),(14, 64238797712941395242291374104503875485730250356049487339261535625319383955512580162020909102413228505546845250250827441044),(15, 1489878997799299618665087793721900267262003329330177083830661296286765890189342473798494397786484965002379121679748640801127361868134845449604684995126343141966600),(15, 60436672186487095963866246165342696291516074965503530723072912279257128195981209448791407778115015210615683741293051388208366713736377381788115013316529847024607052305529783300332752920866704391)],22991⟩⟩
private noncomputable def D36ccc230bfb7Band4 : Band 8 := ⟨10,64,(-12),(-10),#[9,49],{19,29,39,59},(2, 226854910963712992251859054580335815338),⟨#[(12, 49451091762270331014233803860),(12, 58583131999626386575792983596)],#[(1, 0),(12, 49451091762270331014233803860),(13, 34233807793834515391907165199030497333501376464266667760256)],5928⟩,⟨#[(12, 59432004579906702968578967760),(12, 50299967288741029113093342968)],#[(1, 0),(12, 59432004579906702968578967760),(13, 34772928864249289188961957378161789373950755839730588913608)],3832⟩⟩
private noncomputable def D36ccc230bfb7Band5 : Band 8 := ⟨11,160,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(14, 289076931075854482394658439768),(11, 231622631281289637479704444),(11, 85898697581241535574516880),(10, 406520622424088117678808),(11, 113710747991499158132835656)],#[(1, 0),(14, 289076931075854482394658439768),(15, 2521740379665733120107032477857939587068122057847286729644273306068),(15, 140208869552466521169877989796955950932781675782446235801500054578809078590797391400535736725802596),(15, 6619019596299052774578756092636650879406545726214277900565884408159895566384071424866333656313044411154799715203383941685731660092),(15, 351099099444978373354318940798064172393386845710255703972669965685185090698954262157642842177121830397397353241483777693413779385668374279393995019390503397365380)],19524⟩,⟨#[(14, 211991988730774994294321819942912),(12, 39701142806188081240516609372),(10, 803587054851190686392320),(7, 63546854583828592),(11, 188067989109489775159444032)],#[(1, 0),(14, 211991988730774994294321819942912),(15, 4476639566687564461476737864203739948908200223186703887866096125276),(15, 226985184418998831779930816664556014894531940007713586583849053490935089625713756960859239884391772),(15, 9510882971553564214012678992017375475711226620313316242087018303287220182921430529159402864673299977411086271266562170939657553356),(15, 522448350825653106933079917206435311571281219985956545053585385778600452103576647126628598439241733348426350955157084428612187827694415933040016378726318570604556)],19384⟩⟩
private noncomputable def D36ccc230bfb7Band6 : Band 8 := ⟨12,64,1,(-7),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-64)⟩,⟨#[],#[(1, 0)],(-3136)⟩⟩
private noncomputable def D36ccc230bfb7Band7 : Band 8 := ⟨13,192,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(15, 19451136059707154529257667560024),(11, 180217015777629609023784396),(11, 154845266101422160218367576),(10, 515310430706641677247272)],#[(1, 0),(15, 19451136059707154529257667560024),(15, 1962290324413455362973360855565744577292666533203038270384074917924),(15, 147953623380041311876828069729695533501627838561780171136408527236013284422226809364063150251183740),(15, 7182298780326508851820740684306451910533509598712357904909114236264499014428777787585853891706937102423362043267083907269929210276)],19992⟩,⟨#[(15, 27117082146558494462730875043971072),(12, 46588792618749900901960599256),(10, 869783258569858106507264),(9, 2883612922016721535320)],#[(1, 0),(15, 27117082146558494462730875043971072),(15, 5062495434512395045661094673862862096168417373977311887727878080216),(15, 254488413169208523048722687043358250783321362438935883676189371029601416527441663434774447390590680),(15, 11168100049959480236068059340224838873631763340774283505443500463961095855052072792577200379875873077568897772069429310699701143600)],20276⟩⟩
private noncomputable def D36ccc230bfb7Band8 : Band 8 := ⟨14,96,(-10),(-14),#[27],{13,41,55},(1, 18446744073575333887),⟨#[(14, 486785258127903479328821244601728)],#[(1, 0),(14, 486785258127903479328821244601728)],0⟩,⟨#[(15, 475427007509640430773401045376)],#[(1, 0),(15, 475427007509640430773401045376)],0⟩⟩
private noncomputable def D36ccc230bfb7Band9 : Band 8 := ⟨15,128,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(11, 90146729550532954333562072),(11, 98537802922022032280945936)],#[(1, 0),(11, 90146729550532954333562072),(12, 467093028128597652286406051904710377968615598537476584)],1892⟩,⟨#[(11, 16333486821930483751674632),(11, 53849168641586685751976960)],#[(1, 0),(11, 16333486821930483751674632),(12, 173677201329568173900577111714012928868502183068059400)],1132⟩⟩
private noncomputable def D36ccc230bfb7Band10 : Band 8 := ⟨16,128,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 154808913622574328291925008),(13, 154808923603776024264973328),(13, 154818074846161271773010960)],#[(1, 0),(13, 154808913622574328291925008),(14, 3139224380449932866525133992911591589648129181532467771424),(15, 1043089739716329316414576389757762857797858826553526837728195240755370396781378546267845841968)],7184⟩,⟨#[(14, 3083084725147395030869510761480192),(14, 3083084725147395030869510761480192),(14, 3083084725147395030869510761480192)],#[(1, 0),(14, 3083084725147395030869510761480192),(15, 32015836579224594490565466169391720658100877108032443031775686426624),(15, 1948076498417512677092412460848166302474724355464459300834921477646556435603358438703826404758257664)],10752⟩⟩
private noncomputable def D36ccc230bfb7Band11 : Band 8 := ⟨17,256,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(15, 19451136059688704829679522677336),(12, 16173335972349415608631896),(10, 369115493834489739494288)],#[(1, 0),(15, 19451136059688704829679522677336),(15, 789035906496172730560172910016983695353944250326894544186377392),(15, 20858516273744775778837823065687194201841969360799411145913105667916525674962697621179333904042048)],20552⟩,⟨#[(15, 27117082143989430247687840800964608),(12, 12938457288755262426618200064),(11, 101048067573652368919330816)],#[(1, 0),(15, 27117082143989430247687840800964608),(15, 2199230128252994119784384801219309655307881345288318343825310875648),(15, 133801462704246192572729876727251221393159745705261912018923974934188918331929534945358869050163200)],21552⟩⟩
private noncomputable def D36ccc230bfb7Band12 : Band 8 := ⟨18,96,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(13, 11409551771660361537144389374464),(13, 11409302128478611116219812549120)],#[(1, 0),(13, 11409551771660361537144389374464),(14, 925638685941397890734765000942595342180541473569812032918660096)],4512⟩,⟨#[(13, 540484152636472354861457148),(13, 232142098483701942195298044)],#[(1, 0),(13, 540484152636472354861457148),(14, 10961364497319576285497634836438293479451934787987876756984)],3228⟩⟩
private noncomputable def D36ccc230bfb7Band13 : Band 8 := ⟨19,288,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(14, 259364268571251064632529191512),(11, 82682925671434926334552),(10, 756409033477278579758052)],#[(1, 0),(14, 259364268571251064632529191512),(14, 82196236750352777363356798715382927393933500993090792654000),(14, 20397652174539639896334397925283646654904063963855445902175382315961468661015968225690388628)],15268⟩,⟨#[(14, 211962198720630920876150711386112),(12, 12932033334055937560135467008),(10, 1020736749180752125968580)],#[(1, 0),(14, 211962198720630920876150711386112),(14, 134267261150945160017747639744046101418646073101115210850107392),(15, 146880089011826100429187691122833123940531684444066349432380530093610643635965098739744668303622340)],16636⟩⟩
private noncomputable def D36ccc230bfb7Band14 : Band 8 := ⟨20,128,(-5),(-3),#[],{19,39,59},(1, 0),⟨#[],#[(1, 0)],(-3200)⟩,⟨#[],#[(1, 0)],(-1152)⟩⟩
private noncomputable def D36ccc230bfb7Band15 : Band 8 := ⟨21,192,(-7),(-9),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(14, 2953083179746761310423726302005622),(14, 2639971508471505005418831390443792)],#[(1, 0),(14, 2953083179746761310423726302005622),(15, 29040563763588922589851538017548928174448487090303065351463729042054)],2230⟩,⟨#[(14, 3339136062757129193326939907948544),(14, 3339136062757120542509951682084864)],#[(1, 0),(14, 3339136062757129193326939907948544),(15, 34674975959754072120312234749255899103152893556394465014926983036928)],5736⟩⟩
private noncomputable def D36ccc230bfb7Band16 : Band 8 := ⟨22,160,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(11, 47230597007930170196184),(11, 204965780958142344753653284)],#[(1, 0),(11, 47230597007930170196184),(12, 507522189239227410701418476715887942612880919346267900)],1572⟩,⟨#[(11, 47249052757243672682508),(11, 201337232611861880450188608)],#[(1, 0),(11, 47249052757243672682508),(12, 498540541812430593374208830415566680423565590118843724)],1344⟩⟩
private noncomputable def D36ccc230bfb7Band17 : Band 8 := ⟨23,352,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(15, 21813222372105084622436359096916),(12, 7745663745303257985634602128)],#[(1, 0),(15, 21813222372105084622436359096916),(15, 659106759688953618130205659963748751561777508907660238871906637540)],19428⟩,⟨#[(15, 27118983717211713822569878090940416),(13, 1655469308553516932091217838080)],#[(1, 0),(15, 27118983717211713822569878090940416),(15, 2199307265987137169506169398096838445485385610081583384994593636352)],23120⟩⟩
private noncomputable def D36ccc230bfb7Band18 : Band 8 := ⟨24,128,(-2),0,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],(-512)⟩,⟨#[],#[(1, 0)],0⟩⟩
private noncomputable def D36ccc230bfb7Band19 : Band 8 := ⟨25,320,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(12, 6047728731111466343547124),(12, 50297547665842875662425770780)],#[(1, 0),(12, 6047728731111466343547124),(13, 15940857468776159490490785845950657865310155598315506502672)],2844⟩,⟨#[(13, 1654476763041941614429724672000),(12, 74288493091058569792926519164)],#[(1, 0),(13, 1654476763041941614429724672000),(14, 452790276997745831419522932391304598901511434380363886563233660)],4632⟩⟩
private noncomputable def D36ccc230bfb7Band20 : Band 8 := ⟨26,192,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(11, 56668411318431986704692),(11, 185637729851254364192638464)],#[(1, 0),(11, 56668411318431986704692),(12, 459631706619024165506540778775362442110758611136726836)],1536⟩,⟨#[(11, 1870961616947213954973696),(11, 195884970547911941942158596)],#[(1, 0),(11, 1870961616947213954973696),(12, 489570570785096722215585442648610830685533231294465284)],1296⟩⟩
private noncomputable def D36ccc230bfb7Band21 : Band 8 := ⟨27,288,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(13, 348333287588471288086596792),(13, 8557337935313945465807529056824)],#[(1, 0),(13, 348333287588471288086596792),(14, 347126867460228755044927135383265114104248966966021410403395312)],6712⟩,⟨#[(13, 3803315774301034009516085084160),(13, 12964942447159627121035153247860)],#[(1, 0),(13, 3803315774301034009516085084160),(14, 680176007158493922459916687596686048692250410870722841246764660)],5236⟩⟩
private noncomputable def D36ccc230bfb7Band22 : Band 8 := ⟨28,192,(-12),(-14),#[27],{55},(1, 18446744073575333887),⟨#[(15, 31153781180226727460003805048892416)],#[(1, 0),(15, 31153781180226727460003805048892416)],0⟩,⟨#[(16, 60850942758580221297125876601600)],#[(1, 0),(16, 60850942758580221297125876601600)],0⟩⟩
private noncomputable def D36ccc230bfb7Band23 : Band 8 := ⟨29,448,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 244509743851412471352462748276),(13, 12350655807470289639155600331664)],#[(1, 0),(14, 244509743851412471352462748276),(15, 8208661983086866140205757927785691206371852618446408678759110688260)],15856⟩,⟨#[(14, 211947344625645279302455433887744),(12, 62763180047870442580128303632)],#[(1, 0),(14, 211947344625645279302455433887744),(15, 6438024957718402830520207186617947789357650047009054176390154291728)],16108⟩⟩
private noncomputable def D36ccc230bfb7Band24 : Band 8 := ⟨31,480,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(13, 580422547605689962830397460),(13, 13856135987295167107458575242736)],#[(1, 0),(13, 580422547605689962830397460),(14, 562072657420285724133920615488948596535027047631153868627318276)],5616⟩,⟨#[(14, 211917632213458671426971068137472),(13, 12885574077584486383726751388088)],#[(1, 0),(14, 211917632213458671426971068137472),(15, 9663235182597833636394095242137252671704548774899269451322322063800)],15052⟩⟩
private noncomputable def D36ccc230bfb7Band25 : Band 8 := ⟨32,256,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 3004487717857714389044602561626112),(14, 3004482920547133914052646727057408)],#[(1, 0),(14, 3004487717857714389044602561626112),(15, 31199646933726918369211230271814129835807250815959342639895363452928)],9480⟩,⟨#[(14, 19809876656534482263439352980),(14, 19809876656527937970230830228)],#[(1, 0),(14, 19809876656534482263439352980),(15, 51425698630812671486290353892560610046766346124224926159423784)],9364⟩⟩
private noncomputable def data : Array (Band 8) := #[D36ccc230bfb7Band0,D36ccc230bfb7Band1,D36ccc230bfb7Band2,D36ccc230bfb7Band3,D36ccc230bfb7Band4,D36ccc230bfb7Band5,D36ccc230bfb7Band6,D36ccc230bfb7Band7,D36ccc230bfb7Band8,D36ccc230bfb7Band9,D36ccc230bfb7Band10,D36ccc230bfb7Band11,D36ccc230bfb7Band12,D36ccc230bfb7Band13,D36ccc230bfb7Band14,D36ccc230bfb7Band15,D36ccc230bfb7Band16,D36ccc230bfb7Band17,D36ccc230bfb7Band18,D36ccc230bfb7Band19,D36ccc230bfb7Band20,D36ccc230bfb7Band21,D36ccc230bfb7Band22,D36ccc230bfb7Band23,D36ccc230bfb7Band24,D36ccc230bfb7Band25]
private noncomputable def bank (j : J) := data[j.val]?.getD D36ccc230bfb7Band0

private noncomputable def test := oneRow pins free more 16 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h13 : q 13 = (1,1)) (h19 : q 19 = (7,2)) (h23 : q 23 = (6,0)) (h29 : q 29 = (7,7)) (h34 : q 34 = (4,0)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (7,6)) (h47 : q 47 = (0,7)) (h55 : q 55 = (1,0)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137608 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,13,19,23,29,34,35,39,41,47,55,59} : Finset I) := by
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
        16 * (∑ d ∈ range (64+1), parityCharge 8 d) < 16 * (4*((137608:ℤ)+1)) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h13]; exact Option.some.inj ((show seat pins 13 = some (1,1) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,2) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h34]; exact Option.some.inj ((show seat pins 34 = some (4,0) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 16 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D36ccc230bfb7

namespace TileEight.Eight

theorem step (q : Layout) (h59 : q 59 = 0) (h29 : q 29 = 63) (h47 : q 47 = 7) (h35 : q 35 = 56) (h23 : q 23 = 48) (h11 : q 11 = 47) (h41 : q 41 = 62) (h13 : q 13 = 9) (h39 : q 39 = 15) (h55 : q 55 = 8) (h19 : q 19 = 58) (h34 : q 34 = 31 ∨ q 34 = 32) : objective q ≤ 550468 := by
  apply cap
  rcases h34 with h34_31 | h34_32
  · exact (Pack.De55fa4808670.cap (physical q) (placed h11) (placed h13) (placed h19) (placed h23) (placed h29) (placed h34_31) (placed h35) (placed h39) (placed h41) (placed h47) (placed h55) (placed h59)).trans (by decide)
  · exact (Pack.D36ccc230bfb7.cap (physical q) (placed h11) (placed h13) (placed h19) (placed h23) (placed h29) (placed h34_32) (placed h35) (placed h39) (placed h41) (placed h47) (placed h55) (placed h59)).trans (by decide)

end TileEight.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  exact TileEight.Eight.step
