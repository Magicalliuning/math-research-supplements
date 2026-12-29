import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1

/- Exact Delacorte certificates. Credit @Magicalliuning, AI-assisted.
The divisor variance calculation follows @thehalvo. Coordinate-accounting
precedents include Pavlovsky and @damred. All margins, group memberships,
tables and transitions below are checked inside Lean on the actual board. -/
/-! The integer squared-distance identity used to separate the divisor groups
in the Delacorte score. Each ordered-pair sum is twice the unordered one. -/
namespace BranchEightVariance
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


end BranchEightVariance

/-! A radial upper certificate for arbitrary Delacorte squares. Coordinates are doubled so
that the center is integral for both parities of the side length. The divisor decomposition
is the one used in @thehalvo's project notes. -/
namespace BranchEightLedger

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
  have h := BranchEightVariance.divisor_variance Finset.univ (fun i : Label n => i.val+1) x y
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

end BranchEightLedger

namespace BranchEightLedger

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

end BranchEightLedger

namespace BranchEightLedger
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
end BranchEightLedger

namespace BranchEightLedger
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
end BranchEightLedger

namespace BranchEightLedger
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
end BranchEightLedger

namespace BranchEightLedger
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
end BranchEightLedger

/- A maximization ledger indexed by the partial sum of one coordinate.
Only values of the potential on feasible partSumes are used. -/
namespace BranchEightLedger.Dual
open Finset

abbrev Matrix := Array (Array ℕ)
def get (t : Matrix) (i s : ℕ) := ((t[i]?.getD #[])[s]?).getD 0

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
  slot : Array ℕ
  X : Axis
  Y : Axis
namespace Band
variable [NeZero n] (b : Band n)
def count := b.free.size
def tile (j : ℕ) := b.free[j]?.getD 0
def index (i : Label n) := b.slot[i.val]?.getD b.count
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
end BranchEightLedger.Dual

namespace BranchEightLedger.Dual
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
end BranchEightLedger.Dual

namespace BranchEightLedger.Eight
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
set_option maxHeartbeats 4000000 in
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

end BranchEightLedger.Eight

namespace BranchEightLedger.Dual.Limit23
open Finset


private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 25
def ix (s : S) := 8*s.1.val + s.2.val
private def rows : Array ℤ := #[0,1280,1680,3392,1920,6576,2352,7328,4480,7905,(-5808),48720,(-6464),9050,12142,9773,(-6464),17460,(-4496),18364,13600,7476,(-8032),76368,5295,7692,9968,17825,(-4704),108976,(-3680),15804,6272,3296,8528,105840,0,4976,5936,22156,0,25225,0,14518,19551,3328,0,113680,2352,15538,5744,14944,0,20774,7508,22352,7328,5088,0,138768,0,5344,20530,16337]
private def cols : Array ℤ := #[0,45262,30902,24672,24672,30848,45310,0,45325,24673,14432,9920,9920,14432,24672,45728,30848,14432,6144,2560,2560,6144,14432,0,24672,9920,2560,512,512,2560,9920,24672,24672,9920,2560,512,512,2560,9920,24672,30848,14432,6144,2560,2560,6144,14432,30903,44844,24802,14432,9920,9920,14432,24707,45247,0,0,30902,24672,24672,30848,45310,0]
private def weights : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
private def rs : Array ℤ := #[98,74,58,50,50,58,74,98,74,50,34,26,26,34,50,74,58,34,18,10,10,18,34,58,50,26,10,2,2,10,26,50,50,26,10,2,2,10,26,50,58,34,18,10,10,18,34,58,74,50,34,26,26,34,50,74,98,74,58,50,50,58,74,98]
private def coeff : Array ℕ := #[0,64,32,42,32,48,20,54,32,42,24,50,20,48,24,32,32,48,18,54,24,36,20,44,16,40,24,36,24,56,16,60,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,none,none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (i : I) (s : S) : Bool := (i != 41 || !([1,6,8,48,55,62] : List ℕ).contains (ix s))
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[],#[1],#[2],#[3],#[4],#[],#[6],#[7],#[8],#[1,9],#[10],#[0,2,11],#[12],#[3,13],#[14],#[4,15],#[16],#[],#[18],#[6,19],#[2,20],#[7,21],#[22],#[],#[23],#[1,9,24],#[4],#[10],#[],#[],#[],#[12],#[6],#[1,3,13],#[],#[0,7,14],#[],#[4,15],#[2,8],#[16],#[],#[],#[],#[3,18],#[10],#[6,19],#[],#[0,2,11,20],#[4],#[1,7,21],#[12],#[22],#[],#[],#[],#[23],#[2,14],#[1,9,24]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Limit23Band0 : Band 8 := ⟨6,8,(-24),(-26),#[5,17,41,53],{59,29,47,35,23,11},#[4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4],⟨#[#[0,337,320,352,352,320,288,0],#[458,0,426,222,80,441,153,121],#[2386,2418,2095,0,48,2386,2369,2337],#[273,128,32,0,32,128,224,192]],#[#[0],#[0,337,320,352,352,320,288,0],#[458,795,778,810,810,778,778,761,793,793,761,729,441,409,121],#[2844,3181,3213,3196,3228,3228,3196,3196,3196,3211,3211,3179,3147,3179,3179,3162,3130,3098,3066,2778,2746,2458],#[3117,3454,3486,3469,3501,3501,3469,3469,3469,3484,3484,3452,3420,3452,3452,3435,3435,3403,3371,3403,3403,3386,3354,3322,3290,3258,2970,2938,2650]],3420⟩,⟨#[#[0,160,192,352,352,192,160,0],#[119,215,375,0,36,836,932,1092],#[199,231,0,487,647,314,1012,1172],#[0,160,256,416,512,672,877,973]],#[#[0],#[0,160,192,352,352,192,160,0],#[119,279,375,535,567,836,996,1092,1252,1284,1444,1444,1284,1252,1092],#[318,478,574,734,766,1035,1195,1291,1451,1547,1707,1848,2008,2168,2264,2424,2456,2616,2616,2456,2424,2264],#[318,478,638,734,894,1035,1195,1355,1451,1611,1707,1912,2072,2168,2328,2424,2584,2725,2885,3045,3141,3301,3397,3493,3589,3589,3429,3397,3237]],2296⟩⟩
private def Limit23Band1 : Band 8 := ⟨8,16,(-42),(-40),#[7,15,31,39,55,63],{47,23},#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5],⟨#[#[0,0,0,0,0,0,0,0],#[0,484,709,1381,1765,1861,1861,1861],#[627,615,627,384,0,628,629,629],#[3109,2812,1421,0,0,1710,3174,3174],#[4192,4192,1996,129,0,2249,4193,4193],#[296,284,296,232,0,297,298,298]],#[#[0],#[0,0,0,0,0,0,0,0],#[0,484,709,1381,1765,1861,1861,1861,1861,1861,1861,1861,1861,1861,1861],#[627,1111,1336,2008,2392,2488,2488,2488,2488,2488,2489,2490,2490,2490,2490,2490,2490,2490,2490,2490,2490,2490],#[3736,4220,4445,5117,5501,5597,5597,5597,5597,5597,5598,5662,5662,5662,5662,5662,5663,5664,5664,5664,5664,5664,5664,5664,5664,5664,5664,5664,5664],#[7928,8412,8637,9309,9693,9789,9789,9789,9789,9789,9790,9854,9854,9854,9854,9854,9855,9856,9856,9856,9856,9856,9856,9857,9857,9857,9857,9857,9857,9857,9857,9857,9857,9857,9857,9857],#[8224,8708,8933,9605,9989,10085,10085,10085,10085,10085,10086,10150,10150,10150,10150,10150,10151,10152,10152,10152,10152,10152,10153,10154,10154,10154,10154,10154,10154,10155,10155,10155,10155,10155,10155,10155,10155,10155,10155,10155,10155,10155,10155]],10152⟩,⟨#[#[0,0,0,0,0,0,0,0],#[1708,1708,1708,1666,1282,1282,351,0],#[810,704,810,0,202,810,810,810],#[3166,2895,1747,50,0,1747,3166,3166],#[4369,4369,2249,0,239,2543,4369,4369],#[608,502,608,128,0,608,608,608]],#[#[0],#[0,0,0,0,0,0,0,0],#[1708,1708,1708,1708,1708,1708,1708,1708,1708,1708,1666,1282,1282,351,0],#[2518,2518,2518,2518,2518,2518,2518,2518,2518,2518,2518,2518,2518,2518,2518,2518,2518,2476,2092,2092,1161,810],#[5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5684,5642,5258,5258,4327,3976],#[10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10053,10011,9627,9627,8696,8345],#[10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10661,10619,10235,10235,9304,8953]],10661⟩⟩
private def Limit23Band2 : Band 8 := ⟨9,24,(-35),(-49),#[8,17,26,44,53,62],{35},#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6],⟨#[#[0,590,590,448,448,590,590,0],#[296,155,155,155,296,488,0,0],#[0,570,343,428,110,570,762,762],#[992,574,589,0,0,937,1184,1122],#[2273,2131,1357,320,0,1321,2465,2453],#[1344,1536,1164,128,0,1001,1536,1567]],#[#[0],#[0,590,590,448,448,590,590,0],#[296,886,886,745,745,886,1078,1078,936,936,1078,1078,590,590,0],#[296,886,1456,1456,1315,1315,1456,1648,1648,1648,1507,1648,1840,1840,1840,1698,1840,1840,1840,1352,1352,762],#[1288,1878,2448,2448,2307,2307,2448,2640,2640,2640,2578,2640,2832,2832,2832,2832,2832,2832,3024,3024,3024,2962,3024,3024,3024,2962,2536,2474,1884],#[3561,4151,4721,4721,4580,4580,4721,4913,4913,4913,4901,4913,5105,5105,5105,5105,5105,5105,5297,5297,5297,5297,5297,5297,5489,5489,5489,5477,5489,5489,5489,5477,5415,4989,4927,4337],#[4905,5495,6065,6257,6257,6116,6116,6257,6449,6449,6449,6437,6449,6641,6641,6641,6641,6641,6641,6833,6833,6833,6833,6833,6833,7025,7025,7025,7013,7025,7025,7056,7056,7056,7044,7056,7056,7056,7044,6982,6556,6494,5904]],6617⟩,⟨#[#[0,626,626,448,448,626,626,0],#[0,0,178,0,0,0,0,0],#[726,786,480,288,0,35,288,172],#[1490,1134,938,0,0,992,992,992],#[3161,3161,1876,299,0,1608,2663,2663],#[1747,1440,1002,0,0,1056,1105,1070]],#[#[0],#[0,626,626,448,448,626,626,0],#[0,626,626,804,804,626,626,804,804,626,626,626,626,626,0],#[726,1352,1412,1530,1590,1590,1412,1530,1590,1590,1412,1412,1412,1412,1412,1106,914,914,914,914,798,172],#[2216,2842,2902,3020,3080,3080,2902,3020,3080,3080,2902,2902,2902,2902,2902,2596,2582,2404,2404,2404,2404,2404,2098,1906,1906,1906,1906,1790,1164],#[5377,6003,6063,6181,6241,6241,6241,6181,6241,6241,6241,6063,6063,6063,6063,6063,5757,5743,5565,5565,5565,5565,5565,5259,5067,5067,5067,5067,5067,4761,4569,4569,4569,4569,4453,3827],#[7124,7750,7810,7928,7988,7988,7988,7928,7988,7988,7988,7810,7810,7810,7810,7810,7504,7490,7312,7312,7312,7312,7312,7006,6814,6814,6814,6814,6814,6635,6329,6316,6316,6316,6200,6137,5831,5674,5674,5674,5639,5523,4897]],6790⟩⟩
private def Limit23Band3 : Band 8 := ⟨10,16,(-28),(-28),#[9,19,39,49],{59,29},#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[516,511,0,571,571,457,511,516],#[229,82,333,0,0,681,416,740],#[50,5,0,64,64,60,124,119],#[558,553,617,0,0,632,518,558]],#[#[0],#[516,511,0,571,571,457,511,516],#[745,740,849,844,800,1197,1192,1256,1252,1252,1311,1311,1197,1251,1256],#[795,790,899,894,850,1247,1242,1306,1302,1302,1361,1361,1316,1380,1376,1376,1435,1435,1430,1375,1380,1375],#[1353,1348,1457,1452,1516,1805,1800,1864,1860,1923,1919,1919,1978,1978,1934,1997,1993,1993,2052,2052,2047,2067,2067,2062,2007,2012,2007,1938,1933]],1934⟩,⟨#[#[453,511,0,507,507,0,512,453],#[632,146,682,0,0,736,402,741],#[9,0,14,5,55,68,60,118],#[613,211,618,0,0,672,212,558]],#[#[0],#[453,511,0,507,507,0,512,453],#[1085,1143,1135,1193,1139,1189,1247,1194,1252,1243,1248,1248,1189,1253,1194],#[1094,1152,1144,1202,1193,1207,1256,1248,1261,1253,1311,1315,1307,1365,1312,1370,1361,1366,1366,1313,1371,1312],#[1707,1765,1757,1815,1806,1820,1869,1861,1874,1866,1924,1928,1929,1978,1925,1983,1987,1988,2037,1984,2042,2033,2038,2038,1985,2043,1984,1929,1870]],1925⟩⟩
private def Limit23Band4 : Band 8 := ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5],⟨#[#[0,3808,3936,3936,3936,3936,3808,0],#[383,383,0,383,383,0,383,383],#[0,256,256,256,256,256,256,0],#[36,0,36,36,36,36,0,36],#[127,127,0,127,127,0,92,127]],#[#[0],#[0,3808,3936,3936,3936,3936,3808,0],#[383,4191,4319,4319,4319,4319,4319,4319,4319,4319,4319,4319,4319,4191,383],#[383,4191,4447,4575,4575,4575,4575,4575,4575,4575,4575,4575,4575,4575,4575,4575,4575,4575,4575,4447,4191,383],#[419,4227,4483,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4611,4483,4227,419],#[546,4354,4610,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4738,4610,4354,546]],4698⟩,⟨#[#[0,3808,3936,3936,3936,3936,3808,0],#[349,349,0,349,349,0,349,349],#[0,256,256,256,256,256,256,0],#[54,54,0,54,54,54,54,54],#[93,92,0,93,93,0,93,93]],#[#[0],#[0,3808,3936,3936,3936,3936,3808,0],#[349,4157,4285,4285,4285,4285,4285,4285,4285,4285,4285,4285,4285,4157,349],#[349,4157,4413,4541,4541,4541,4541,4541,4541,4541,4541,4541,4541,4541,4541,4541,4541,4541,4541,4413,4157,349],#[403,4211,4467,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4595,4467,4211,403],#[496,4304,4560,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4688,4560,4304,496]],4648⟩⟩
private def Limit23Band5 : Band 8 := ⟨12,16,(-3),(-5),#[],{59,47,35,23,11},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],(-144)⟩,⟨#[],#[#[0]],(-400)⟩⟩
private def Limit23Band6 : Band 8 := ⟨13,48,(-28),(-28),#[12,25,38,51],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[0,4000,4192,4192,4192,4192,4000,0],#[443,443,0,443,443,443,443,443],#[192,384,384,0,0,384,384,192],#[32,32,32,0,0,32,32,32]],#[#[0],#[0,4000,4192,4192,4192,4192,4000,0],#[443,4443,4635,4635,4635,4635,4635,4635,4635,4635,4635,4635,4635,4443,443],#[635,4635,4827,5019,5019,5019,5019,5019,5019,5019,5019,5019,5019,5019,5019,5019,5019,5019,5019,4827,4635,635],#[667,4667,4859,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,5051,4859,4667,667]],5051⟩,⟨#[#[0,4000,4192,4192,4192,4192,4000,0],#[477,477,0,477,477,0,409,477],#[192,192,192,0,0,192,192,192],#[68,68,14,36,36,68,0,68]],#[#[0],#[0,4000,4192,4192,4192,4192,4000,0],#[477,4477,4669,4669,4669,4669,4669,4669,4669,4669,4669,4669,4669,4477,477],#[669,4669,4861,4861,4861,4861,4861,4861,4861,4861,4861,4861,4861,4861,4861,4861,4861,4861,4861,4861,4669,669],#[737,4737,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4929,4737,737]],4929⟩⟩
private def Limit23Band7 : Band 8 := ⟨14,24,(-28),(-28),#[13,27,41,55],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4],⟨#[#[416,594,0,608,608,0,464,416],#[1074,1026,589,0,833,712,896,848],#[15,193,97,49,0,0,63,15],#[562,514,226,96,0,96,384,336]],#[#[0],#[416,594,0,608,608,0,464,416],#[1490,1668,1620,1682,1682,1634,1538,1490,1442,1504,1504,1456,1360,1312,1264],#[1505,1683,1861,1813,1875,1875,1827,1731,1683,1745,1745,1697,1649,1553,1505,1567,1567,1519,1471,1375,1327,1279],#[2067,2245,2423,2375,2437,2437,2389,2341,2245,2307,2307,2259,2211,2163,2067,2129,2129,2081,2033,1985,1889,1951,1951,1903,1855,1807,1711,1663,1615]],2067⟩,⟨#[#[470,484,0,663,663,55,579,470],#[1476,1488,938,0,1406,1135,1585,1599],#[3328,398,3313,737,577,3341,0,3520],#[275,289,193,96,0,96,384,398]],#[#[0],#[470,484,0,663,663,55,579,470],#[1946,1960,1972,2139,2151,2151,2055,2069,2083,2248,2262,2262,2164,2178,2069],#[5274,5288,5300,5467,5479,5479,5464,5466,5480,5576,5659,5671,5671,5575,5589,5603,5768,5782,5782,5684,5698,5589],#[5549,5563,5577,5742,5756,5768,5768,5753,5755,5851,5934,5948,5960,5960,5864,5960,6043,6057,6071,6071,5975,5987,6152,6166,6180,6180,6082,6096,5987]],5864⟩⟩
private def Limit23Band8 : Band 8 := ⟨15,32,(-14),(-14),#[14,44],{59,29},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[130,258,162,386,386,162,128,0],#[386,258,128,0,0,128,128,256]],#[#[0],#[130,258,162,386,386,162,128,0],#[516,644,548,772,772,644,514,386,514,514,642,642,418,384,256]],386⟩,⟨#[#[0,128,108,386,386,258,223,95],#[291,163,128,0,0,128,258,386]],#[#[0],#[0,128,108,386,386,258,223,95],#[291,419,399,677,677,549,514,386,514,644,772,772,644,609,481]],386⟩⟩
private def Limit23Band9 : Band 8 := ⟨16,32,(-28),(-14),#[15,31,63],{47},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[#[1861,1635,1507,867,483,355,128,0],#[1861,1634,1506,866,482,354,128,0],#[1861,1634,1506,687,482,354,128,0]],#[#[0],#[1861,1635,1507,867,483,355,128,0],#[3722,3496,3368,3141,3013,2373,1989,1861,1635,1507,867,483,355,128,0],#[5583,5357,5229,5002,4874,4647,4519,3879,3496,3368,3141,3013,2373,1989,1861,1635,1507,867,483,355,128,0]],1861⟩,⟨#[#[0,128,300,428,812,780,1580,1708],#[0,128,300,428,812,1452,1580,1752],#[0,128,300,428,812,1452,1580,1752]],#[#[0],#[0,128,300,428,812,780,1580,1708],#[0,128,300,428,812,1452,1580,1752,1880,2264,2392,3032,3160,3332,3460],#[0,128,300,428,812,1452,1580,1752,1880,2264,2904,3032,3204,3332,3716,3844,4484,4612,4784,4912,5084,5212]],1752⟩⟩
private def Limit23Band10 : Band 8 := ⟨17,64,(-21),(-21),#[16,33,50],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,4000,4192,4192,4192,4192,4000,0],#[0,928,928,832,832,928,928,0],#[0,384,384,384,384,384,384,0]],#[#[0],#[0,4000,4192,4192,4192,4192,4000,0],#[0,4000,4928,5120,5120,5120,5120,5120,5120,5120,5120,5120,4928,4000,0],#[0,4000,4928,5312,5504,5504,5504,5504,5504,5504,5504,5504,5504,5504,5504,5504,5504,5504,5312,4928,4000,0]],5440⟩,⟨#[#[0,4000,4192,4192,4192,4192,4000,0],#[0,928,928,832,928,928,928,0],#[0,384,384,384,384,384,384,0]],#[#[0],#[0,4000,4192,4192,4192,4192,4000,0],#[0,4000,4928,5120,5120,5120,5120,5120,5120,5120,5120,5120,4928,4000,0],#[0,4000,4928,5312,5504,5504,5504,5504,5504,5504,5504,5504,5504,5504,5504,5504,5504,5504,5312,4928,4000,0]],5440⟩⟩
private def Limit23Band11 : Band 8 := ⟨18,24,(-7),(-21),#[17,53],{35},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[490,298,192,0,0,192,576,1152],#[490,298,192,0,0,192,576,1152]],#[#[0],#[490,298,192,0,0,192,576,1152],#[980,788,682,490,490,682,1066,1642,1450,1344,1152,1152,1344,1728,2304]],466⟩,⟨#[#[1377,801,417,225,189,189,85,0],#[1377,801,417,225,140,36,36,0]],#[#[0],#[1377,801,417,225,189,189,85,0],#[2754,2178,1794,1602,1566,1566,1462,1377,801,417,225,225,189,85,0]],201⟩⟩
private def Limit23Band12 : Band 8 := ⟨19,72,(-21),(-21),#[18,37,56],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3],⟨#[#[0,3424,3424,3424,3424,3424,3424,0],#[0,640,640,352,352,640,640,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,3424,3424,3424,3424,3424,3424,0],#[0,3424,4064,4064,4064,4064,4064,4064,4064,4064,4064,4064,4064,3424,0],#[0,3424,4064,4064,4064,4064,4064,4064,4064,4064,4064,4064,4064,4064,4064,4064,4064,4064,4064,4064,3424,0]],3992⟩,⟨#[#[0,3424,3424,3424,3424,3424,3424,0],#[0,352,352,352,352,352,352,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,3424,3424,3424,3424,3424,3424,0],#[0,3424,3776,3776,3776,3776,3776,3776,3776,3776,3776,3776,3776,3424,0],#[0,3424,3776,3776,3776,3776,3776,3776,3776,3776,3776,3776,3776,3776,3776,3776,3776,3776,3776,3776,3424,0]],3704⟩⟩
private def Limit23Band13 : Band 8 := ⟨20,32,(-21),(-21),#[19,39],{59},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[1536,768,256,0,0,256,513,1025],#[1536,768,256,0,0,256,768,1025]],#[#[0],#[1536,768,256,0,0,256,513,1025],#[3072,2304,1792,1536,1536,1792,2304,2561,1793,1281,1025,1025,1281,1793,2050]],993⟩,⟨#[#[1536,768,256,0,0,256,512,1024],#[1536,768,256,0,0,256,768,1024]],#[#[0],#[1536,768,256,0,0,256,512,1024],#[3072,2304,1792,1536,1536,1792,2304,2560,1792,1280,1024,1024,1280,1792,2048]],992⟩⟩
private def Limit23Band14 : Band 8 := ⟨21,48,(-21),(-21),#[20,41,62],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3],⟨#[#[928,480,96,0,0,96,445,928],#[928,1055,384,0,0,190,544,928],#[1055,384,0,0,127,511,865,832]],#[#[0],#[928,480,96,0,0,96,445,928],#[1856,1983,1535,1151,1055,1118,1472,1856,1983,1312,928,928,1118,1472,1856],#[2911,3038,2590,2206,2110,2367,2721,2911,3038,2367,1983,1983,2367,2721,2911,2815,2144,1856,1983,2367,2721,2688]],1935⟩,⟨#[#[928,495,111,0,0,96,448,928],#[928,768,384,0,0,96,480,1202],#[928,817,384,0,0,384,1105,1201]],#[#[0],#[928,495,111,0,0,96,448,928],#[1856,1696,1312,928,928,1024,1408,2130,1697,1313,1202,1202,1298,1650,2130],#[2784,2673,2513,2129,1856,2240,2961,3058,2947,2514,2130,2130,2514,3235,3331,2947,2514,2403,2403,2755,3235,3331]],2082⟩⟩
private def Limit23Band15 : Band 8 := ⟨22,40,(-14),(-14),#[21,43],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,160,160,320,320,160,125,0],#[320,195,160,0,0,160,160,320]],#[#[0],#[0,160,160,320,320,160,125,0],#[320,480,480,640,640,515,480,320,480,480,640,640,480,445,320]],320⟩,⟨#[#[0,159,160,320,320,160,160,0],#[320,160,160,0,0,160,161,320]],#[#[0],#[0,159,160,320,320,160,160,0],#[320,479,480,640,640,480,480,320,480,481,640,640,480,480,320]],320⟩⟩
private def Limit23Band16 : Band 8 := ⟨23,88,(-14),(-14),#[22,45],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[4832,4480,4832,4960,4960,4832,4480,0],#[832,480,128,0,0,128,480,128]],#[#[0],#[4832,4480,4832,4960,4960,4832,4480,0],#[5664,5312,5664,5792,5792,5664,5312,4960,5312,5440,5440,5312,4960,4608,128]],4960⟩,⟨#[#[4832,4480,4832,4960,4960,4832,4480,0],#[1664,1312,960,832,832,960,1312,0]],#[#[0],#[4832,4480,4832,4960,4960,4832,4480,0],#[6496,6144,6496,6624,6624,6496,6144,5792,6144,6272,6272,6144,5792,4480,0]],5792⟩⟩
private def Limit23Band17 : Band 8 := ⟨24,32,0,2,#[],{47,23},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],0⟩,⟨#[],#[#[0]],(-128)⟩⟩
private def Limit23Band18 : Band 8 := ⟨25,80,(-14),(-14),#[24,49],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,320,640,433,433,625,320,0],#[640,320,15,207,207,0,320,640]],#[#[0],#[0,320,640,433,433,625,320,0],#[640,960,1280,1073,1073,1265,960,640,960,1280,1073,1073,1265,960,640]],640⟩,⟨#[#[0,320,626,434,434,626,320,0],#[626,306,0,192,192,0,306,626]],#[#[0],#[0,320,626,434,434,626,320,0],#[626,946,1252,1060,1060,1252,946,626,946,1252,1060,1060,1252,946,626]],626⟩⟩
private def Limit23Band19 : Band 8 := ⟨26,48,(-14),(-14),#[25,51],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,192,124,316,316,124,157,0],#[316,159,192,0,0,192,124,316]],#[#[0],#[0,192,124,316,316,124,157,0],#[316,508,440,632,632,508,508,316,508,508,632,632,440,473,316]],316⟩,⟨#[#[0,123,124,316,316,124,192,0],#[316,124,192,0,0,192,193,316]],#[#[0],#[0,123,124,316,316,124,192,0],#[316,439,440,632,632,508,508,316,508,509,632,632,440,508,316]],316⟩⟩
private def Limit23Band20 : Band 8 := ⟨27,72,(-14),(-14),#[26,53],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[762,516,804,1092,1380,576,288,0],#[1380,1092,288,0,288,576,864,618]],#[#[0],#[762,516,804,1092,1380,576,288,0],#[2142,1896,2184,2472,2760,2472,1668,1380,1668,1956,2244,1998,1194,906,618]],1380⟩,⟨#[#[0,288,576,1111,1399,1076,788,500],#[899,611,288,0,288,576,1111,1399]],#[#[0],#[0,288,576,1111,1399,1076,788,500],#[899,1187,1475,2010,2298,2010,1687,1399,1687,2222,2510,2798,2475,2187,1899]],1399⟩⟩
private def Limit23Band21 : Band 8 := ⟨28,48,(-14),(-14),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2],⟨#[#[1025,833,1025,833,0,1250,1442,1250],#[192,0,192,384,609,417,609,417]],#[#[0],#[1025,833,1025,833,0,1250,1442,1250],#[1217,1025,1217,1409,1634,1442,1634,1442,1634,1859,2051,1859,2051,1859,1667]],1442⟩,⟨#[#[1598,1406,1598,1406,0,1455,1263,1071],#[527,335,143,335,192,0,192,0]],#[#[0],#[1598,1406,1598,1406,0,1455,1263,1071],#[2125,1933,2125,1933,1790,1982,1790,1598,1790,1647,1455,1647,1455,1263,1071]],1598⟩⟩
private def Limit23Band22 : Band 8 := ⟨29,112,(-14),(-14),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2],⟨#[#[2784,3232,3680,4032,4032,3680,3232,0],#[1248,800,352,0,0,352,800,1248]],#[#[0],#[2784,3232,3680,4032,4032,3680,3232,0],#[4032,4480,4928,5280,5280,4928,4480,4032,4480,4928,5280,5280,4928,4480,1248]],4032⟩,⟨#[#[3392,3232,3680,4032,4032,3680,3232,0],#[1248,800,352,0,0,352,800,640]],#[#[0],#[3392,3232,3680,4032,4032,3680,3232,0],#[4640,4480,4928,5280,5280,4928,4480,4032,4480,4832,4832,4672,4320,3872,640]],4032⟩⟩
private def Limit23Band23 : Band 8 := ⟨31,120,(-14),(-14),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2],⟨#[#[2368,2848,3328,3808,3808,3328,2848,0],#[1440,960,480,0,0,480,960,1440]],#[#[0],#[2368,2848,3328,3808,3808,3328,2848,0],#[3808,4288,4768,5248,5248,4768,4288,3808,4288,4768,5248,5248,4768,4288,1440]],3808⟩,⟨#[#[2624,2848,3328,3808,3808,3328,2848,0],#[1440,960,480,0,0,480,960,1184]],#[#[0],#[2624,2848,3328,3808,3808,3328,2848,0],#[4064,4288,4768,5248,5248,4768,4288,3808,4288,4768,4992,4992,4512,4032,1184]],3808⟩⟩
private def Limit23Band24 : Band 8 := ⟨32,64,(-14),(-14),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1],⟨#[#[57,0,256,512,1280,1717,1973,1916],#[57,0,256,512,949,1717,1973,1916]],#[#[0],#[57,0,256,512,1280,1717,1973,1916],#[114,57,313,569,1337,1774,2030,1973,2229,2997,3434,3690,3946,3889,3832]],1973⟩,⟨#[#[2117,1861,1607,1351,766,510,256,0],#[2117,1861,1607,1022,766,510,256,0]],#[#[0],#[2117,1861,1607,1351,766,510,256,0],#[4234,3978,3724,3468,3214,2958,2373,2117,1863,1607,1351,766,512,256,0]],2117⟩⟩
private def data : Array (Band 8) := #[Limit23Band0,Limit23Band1,Limit23Band2,Limit23Band3,Limit23Band4,Limit23Band5,Limit23Band6,Limit23Band7,Limit23Band8,Limit23Band9,Limit23Band10,Limit23Band11,Limit23Band12,Limit23Band13,Limit23Band14,Limit23Band15,Limit23Band16,Limit23Band17,Limit23Band18,Limit23Band19,Limit23Band20,Limit23Band21,Limit23Band22,Limit23Band23,Limit23Band24]
private def bank (j : J) := data[j.val]?.getD Limit23Band0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ d : Fin (64+1), mass 8 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 65 : ℤ) := by
  apply all_fin; decide +kernel
private theorem wcheck (i : I) : W i = weight 8 i := (checkRec i).trans (sum_weight table i).symm
private theorem rcheck : ∀ s : S, R s = radius 8 s := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem trueData : ∀ j, (bank j).accurate pins 4 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem unique : Function.Injective (fun j => (bank j).d) := by
  unfold Function.Injective;decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem bounded : ∀ j, (bank j).d ≤ 64 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item0 : (bank 0).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item1 : (bank 1).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item2 : (bank 2).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item3 : (bank 3).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item4 : (bank 4).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item5 : (bank 5).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item6 : (bank 6).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item7 : (bank 7).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item8 : (bank 8).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item9 : (bank 9).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item10 : (bank 10).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item11 : (bank 11).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item12 : (bank 12).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item13 : (bank 13).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item14 : (bank 14).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item15 : (bank 15).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item16 : (bank 16).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item17 : (bank 17).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item18 : (bank 18).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item19 : (bank 19).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item20 : (bank 20).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item21 : (bank 21).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item22 : (bank 22).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item23 : (bank 23).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item24 : (bank 24).verify = true := by decide +kernel
private theorem checked (j : J) : (bank j).verify = true := by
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

private def test := oneRow pins free more 4 W R row col bank menu
private def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines0 : page 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines1 : page 1 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines2 : page 2 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines3 : page 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines4 : page 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines5 : page 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines6 : page 6 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines7 : page 7 = true := by decide +kernel
private theorem allRows (i : I) : test i = true := by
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem total :
    (∑ i, row i) + (∑ s, col s) +
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 4 * parityCharge 8 (bank j).d)) -
      4 * (∑ d ∈ range (64+1), parityCharge 8 d) < 4 * (4*((137611:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (2,7)) (m41 : ([1,6,8,48,55,62] : List ℕ).contains (ix (q 41)) = false) :
    siteScore q ≤ 137611 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e41 : i = 41
    · subst i; unfold more; rw [m41]; decide +kernel
    simp [more,e41]
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end BranchEightLedger.Dual.Limit23

namespace BranchEightLedger.Dual.Limit47
open Finset


private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 25
def ix (s : S) := 8*s.1.val + s.2.val
private def rows : Array ℤ := #[0,40960,53760,108544,61440,211786,75264,233802,138900,254447,(-185196),1559040,(-208236),288032,388539,306098,(-208236),523376,(-145260),589338,433482,239607,(-258412),2443776,168266,242167,326189,583094,(-154988),3487232,(-119148),513484,200010,103390,272202,3386880,0,166366,195402,712419,0,716242,0,464541,629113,105802,0,3637760,75264,502907,195402,473072,0,667082,240631,727173,233802,159744,0,4440576,0,171008,662475,510359]
private def cols : Array ℤ := #[0,1453920,989061,790198,790198,987830,1450499,0,1452243,791025,462518,317440,317440,462518,790198,1466165,987830,462518,196608,81920,81920,196608,462518,997916,790198,317440,81920,16384,16384,81920,317440,790198,790198,317440,81920,16384,16384,81920,317440,790198,987830,462518,196608,81920,81920,196608,462518,0,1440898,796648,462518,317440,317440,462518,791592,1454821,0,0,990902,790198,790198,989671,1453143,0]
private def weights : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
private def rs : Array ℤ := #[98,74,58,50,50,58,74,98,74,50,34,26,26,34,50,74,58,34,18,10,10,18,34,58,50,26,10,2,2,10,26,50,50,26,10,2,2,10,26,50,58,34,18,10,10,18,34,58,74,50,34,26,26,34,50,74,98,74,58,50,50,58,74,98]
private def coeff : Array ℕ := #[0,64,32,42,32,48,20,54,32,42,24,50,20,48,24,32,32,48,18,54,24,36,20,44,16,40,24,36,24,56,16,60,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,none,none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (i : I) (s : S) : Bool := (i != 41 || !([1,6,8,48,55,62] : List ℕ).contains (ix s))
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[],#[1],#[2],#[3],#[4],#[],#[6],#[7],#[8],#[1,9],#[10],#[0,2,11],#[12],#[3,13],#[14],#[4,15],#[16],#[],#[18],#[6,19],#[2,20],#[7,21],#[22],#[],#[23],#[1,9,24],#[4],#[10],#[],#[],#[],#[12],#[6],#[1,3,13],#[],#[0,7,14],#[],#[4,15],#[2,8],#[16],#[],#[],#[],#[3,18],#[10],#[6,19],#[],#[0,2,11,20],#[4],#[1,7,21],#[12],#[22],#[],#[],#[],#[23],#[2,14],#[1,9,24]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Limit47Band0 : Band 8 := ⟨6,256,(-18),(-26),#[5,17,41,53],{59,29,47,35,23,11},#[4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4],⟨#[#[0,5120,8192,9216,10240,8192,5120,0],#[11095,0,15191,13143,7726,12119,13143,10071],#[70926,76046,73998,0,850,75022,76046,79118],#[3072,1024,0,1024,2048,3072,6144,7168]],#[#[0],#[0,5120,8192,9216,10240,8192,5120,0],#[11095,16215,19287,20311,23383,24407,25431,23383,21335,22359,23383,21335,18263,15191,10071],#[82021,87141,92261,95333,96357,99429,100453,101477,99429,98405,99429,102501,103525,104549,102501,100453,101477,102501,100453,97381,94309,89189],#[85093,90213,95333,98405,99429,102501,103525,104549,102501,101477,102501,105573,106597,107621,108645,106597,105573,108645,109669,110693,111717,109669,107621,108645,109669,107621,104549,101477,96357]],101477⟩,⟨#[#[0,5120,8192,9216,9216,8192,5120,0],#[3925,0,12117,15189,7470,33070,26363,41262],#[90188,0,98380,101452,106572,111692,118860,127525],#[0,5120,8192,13312,18432,25600,34265,37337]],#[#[0],#[0,5120,8192,9216,9216,8192,5120,0],#[3925,9045,12117,17237,20309,33070,38190,41262,46382,49454,50478,50478,49454,46382,41262],#[94113,99233,102305,107425,110497,123258,128378,131450,136570,139642,144762,151930,160595,165715,168787,173907,176979,178003,178003,176979,173907,168787],#[94113,99233,104353,107425,112545,123258,128378,133498,136570,141690,148858,157523,162643,165715,170835,173907,179027,186195,194860,199980,203052,208172,211244,214316,215340,215340,214316,211244,206124]],169811⟩⟩
private def Limit47Band1 : Band 8 := ⟨8,512,(-42),(-40),#[7,15,31,39,55,63],{47,23},#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5],⟨#[#[0,0,0,0,0,0,0,0],#[0,17401,25396,46900,59188,62260,62260,62260],#[9370,7805,9370,0,4096,7476,14490,14490],#[89651,86705,47051,0,0,41984,94771,94771],#[130504,130504,65250,1608,0,59805,130504,130504],#[19456,17891,19456,10086,0,21504,24576,24576]],#[#[0],#[0,0,0,0,0,0,0,0],#[0,17401,25396,46900,59188,62260,62260,62260,62260,62260,62260,62260,62260,62260,62260],#[9370,26771,34766,56270,68558,71630,71630,71630,71630,71630,73678,76750,76750,76750,76750,76750,76750,76750,76750,76750,76750,76750],#[99021,116422,124417,145921,158209,161281,161281,161281,161281,161281,163329,166401,166401,166401,166401,166401,168449,171521,171521,171521,171521,171521,171521,171521,171521,171521,171521,171521,171521],#[229525,246926,254921,276425,288713,291785,291785,291785,291785,291785,293833,296905,296905,296905,296905,296905,298953,302025,302025,302025,302025,302025,302025,302025,302025,302025,302025,302025,302025,302025,302025,302025,302025,302025,302025,302025],#[248981,266382,274377,295881,308169,311241,311241,311241,311241,311241,313289,316361,316361,316361,316361,316361,318409,321481,321481,321481,321481,321481,323529,326601,326601,326601,326601,326601,326601,326601,326601,326601,326601,326601,326601,326601,326601,326601,326601,326601,326601,326601,326601]],321481⟩,⟨#[#[0,0,0,0,0,0,0,0],#[55603,55603,55603,55603,43315,55603,13249,0],#[24576,16906,24576,0,6961,24576,24576,24576],#[99324,93470,54892,1644,0,54892,99324,99324],#[128473,128473,72093,1437,0,65743,128473,128473],#[17615,9945,17615,4096,0,17615,17615,17615]],#[#[0],#[0,0,0,0,0,0,0,0],#[55603,55603,55603,55603,55603,55603,55603,55603,55603,55603,55603,55603,55603,13249,0],#[80179,80179,80179,80179,80179,80179,80179,80179,80179,80179,80179,80179,80179,80179,80179,80179,80179,80179,80179,80179,37825,24576],#[179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,179503,137149,123900],#[307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,307976,265622,252373],#[325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,325591,283237,269988]],325591⟩⟩
private def Limit47Band2 : Band 8 := ⟨9,768,(-35),(-49),#[8,17,26,44,53,62],{35},#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6],⟨#[#[0,18102,18102,18102,18102,18102,18102,0],#[20681,20681,20681,13359,18776,18776,0,4927],#[0,18102,9713,8886,18102,11421,18102,16197],#[30870,16881,21658,0,0,17822,30870,30870],#[75389,71947,38042,0,8192,40350,75389,71947],#[39808,39808,33664,0,0,19869,39808,39808]],#[#[0],#[0,18102,18102,18102,18102,18102,18102,0],#[20681,38783,38783,38783,38783,38783,38783,38783,38783,36878,36878,36878,23029,23029,4927],#[20681,38783,56885,56885,56885,56885,56885,56885,56885,56885,56885,56885,56885,56885,56885,54980,54980,54980,53075,41131,39226,21124],#[51551,69653,87755,87755,87755,87755,87755,87755,87755,87755,87755,87755,87755,87755,87755,87755,87755,87755,87755,87755,87755,87755,85850,85850,85850,83945,72001,70096,51994],#[126940,145042,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,163144,161239,161239,161239,159334,155892,145485,142043,123941],#[166748,184850,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,202952,201047,201047,201047,199142,195700,185293,181851,163749]],202184⟩,⟨#[#[0,24576,24576,18102,18102,24576,24576,0],#[13863,13863,20337,0,13863,13863,13863,13863],#[22144,22144,14296,9499,283,64,7822,0],#[44225,28558,28672,0,0,29903,29903,28225],#[90334,90334,55056,8192,0,44239,76012,76012],#[53731,41077,30720,0,0,33265,35346,34612]],#[#[0],#[0,24576,24576,18102,18102,24576,24576,0],#[13863,38439,38439,44913,44913,38439,38439,44913,44913,38439,38439,38439,38439,38439,13863],#[36007,60583,60583,67057,67057,67057,60583,67057,67057,67057,60583,60583,60583,60583,60583,52735,47938,46261,46261,46261,38439,13863],#[80232,104808,104808,111282,111282,111282,104808,111282,111282,111282,104808,104808,104808,104808,104808,96960,95282,90486,90486,90486,90486,88808,80960,76164,76164,76164,74486,66664,42088],#[170566,195142,195142,201616,201616,201616,201616,201616,201616,201616,201616,195142,195142,195142,195142,195142,187294,185616,180820,180820,180820,180820,179142,171294,166498,166498,166498,166498,164820,156972,152176,152176,152176,150498,142676,118100],#[224297,248873,248873,255347,255347,255347,255347,255347,255347,255347,255347,248873,248873,248873,248873,248873,241025,239347,234551,234551,234551,234551,232873,225025,220229,220229,220229,220229,218551,213754,205907,205907,205907,204229,201110,199432,191584,187522,187522,186788,185110,177288,152712]],219461⟩⟩
private def Limit47Band3 : Band 8 := ⟨10,512,(-28),(-28),#[9,19,39,49],{59,29},#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[16787,15557,0,18018,18018,9662,14172,16787],#[6755,324,13466,0,0,9620,12236,16745],#[1231,0,0,818,818,1231,3279,2048],#[13312,4096,14130,0,0,14130,2702,11471]],#[#[0],#[16787,15557,0,18018,18018,9662,14172,16787],#[23542,22312,30253,29023,24773,31484,31484,33532,32302,30254,34763,34763,26408,30917,33532],#[24773,23543,31484,30254,30253,32715,32715,34763,33533,33532,35994,35994,34763,36811,35581,35994,38042,38042,36811,34763,36811,35580],#[38085,36855,44796,43566,45614,46027,46027,48075,46845,48893,49306,49306,50124,50124,48893,50941,51354,51354,52172,52172,50941,52172,52172,50941,49513,50941,49710,48282,47051]],48893⟩,⟨#[#[12537,14172,0,13768,13768,0,14999,12537],#[18845,3763,20480,0,0,21710,12781,21297],#[414,414,0,0,1644,1231,1231,2875],#[18846,12692,18432,0,0,19663,13519,11471]],#[#[0],#[12537,14172,0,13768,13768,0,14999,12537],#[31382,33017,33017,34652,32613,34248,35882,33834,35479,35478,35065,36709,34247,36296,33834],#[31796,33431,33431,35066,35066,34662,36296,36296,35893,35893,37527,37123,37123,38757,36710,38354,38353,37940,39584,37527,39171,36709],#[50642,52277,52277,53912,53912,53508,55142,55142,54739,54739,56373,55969,55969,57603,55556,57200,57199,56786,58430,56373,58017,58016,57603,59247,57190,58834,56372,50642,48180]],55556⟩⟩
private def Limit47Band4 : Band 8 := ⟨11,1280,(-35),(-35),#[10,21,32,43,54],∅,#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5],⟨#[#[0,122550,126646,124598,124598,126646,122550,0],#[11461,11461,0,11461,11461,0,11461,11461],#[0,8192,8192,8192,8192,8192,8192,0],#[0,0,0,0,0,0,0,0],#[3269,3269,0,3269,3269,0,1875,3269]],#[#[0],#[0,122550,126646,124598,124598,126646,122550,0],#[11461,134011,138107,138107,136059,138107,138107,136059,138107,138107,136059,138107,138107,134011,11461],#[11461,134011,142203,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,142203,134011,11461],#[11461,134011,142203,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,146299,142203,134011,11461],#[14730,137280,145472,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,149568,145472,137280,14730]],148288⟩,⟨#[#[0,122550,124598,124598,124598,124598,122550,0],#[10894,10894,0,10894,10894,0,10894,10894],#[0,8192,8192,8192,8192,8192,8192,0],#[2221,0,990,2221,2221,2221,0,2221],#[2702,1875,0,2702,2702,0,2702,2702]],#[#[0],#[0,122550,124598,124598,124598,124598,122550,0],#[10894,133444,135492,135492,135492,135492,135492,135492,135492,135492,135492,135492,135492,133444,10894],#[10894,133444,141636,143684,143684,143684,143684,143684,143684,143684,143684,143684,143684,143684,143684,143684,143684,143684,143684,141636,133444,10894],#[13115,135665,143857,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,145905,143857,135665,13115],#[15817,138367,146559,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,148607,146559,138367,15817]],147327⟩⟩
private def Limit47Band5 : Band 8 := ⟨12,512,3,(-5),#[],{59,47,35,23,11},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],(-4608)⟩,⟨#[],#[#[0]],(-12800)⟩⟩
private def Limit47Band6 : Band 8 := ⟨13,1536,(-28),(-28),#[12,25,38,51],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[0,128694,134838,134838,134838,134838,128694,0],#[14533,14533,0,15557,15557,0,15557,15557],#[0,0,0,0,0,0,0,0],#[2221,2221,2221,1197,1197,2221,0,2221]],#[#[0],#[0,128694,134838,134838,134838,134838,128694,0],#[14533,143227,149371,149371,149371,150395,150395,150395,150395,150395,150395,150395,150395,144251,15557],#[14533,143227,149371,149371,149371,150395,150395,150395,150395,150395,150395,150395,150395,150395,150395,150395,150395,150395,150395,150395,144251,15557],#[16754,145448,151592,151592,151592,152616,152616,152616,152616,152616,152616,152616,152616,152616,152616,152616,152616,152616,152616,152616,152616,152616,152616,152616,152616,152616,152616,146472,17778]],152616⟩,⟨#[#[0,128694,134838,134838,134838,134838,128694,0],#[14990,14990,0,14990,14990,0,14990,14990],#[0,12288,12288,0,0,12288,12288,0],#[3245,0,2014,3245,3245,3245,3245,3245]],#[#[0],#[0,128694,134838,134838,134838,134838,128694,0],#[14990,143684,149828,149828,149828,149828,149828,149828,149828,149828,149828,149828,149828,143684,14990],#[14990,143684,155972,162116,162116,162116,162116,162116,162116,162116,162116,162116,162116,162116,162116,162116,162116,162116,162116,155972,143684,14990],#[18235,146929,159217,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,165361,159217,146929,18235]],165361⟩⟩
private def Limit47Band7 : Band 8 := ⟨14,768,(-28),(-28),#[13,27,41,55],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4],⟨#[#[14683,21157,0,19456,19456,0,15534,14683],#[31443,30592,21658,0,25819,13141,24969,24118],#[10164,9313,0,5391,4540,4540,3690,2839],#[16211,15360,6144,3072,0,3072,9737,8886]],#[#[0],#[14683,21157,0,19456,19456,0,15534,14683],#[46126,52600,51749,50899,50899,50048,46977,46126,45275,44425,44425,43574,40503,39652,38801],#[56290,62764,61913,61063,61063,60212,59361,56290,55439,55439,54589,53738,52887,49816,48965,48965,48115,47264,46413,43342,42491,41640],#[72501,78975,78124,77274,77274,76423,75572,74721,71650,71650,70800,69949,69098,68247,65176,65176,64326,63475,62624,61773,58702,58702,57852,57001,56150,55299,52228,51377,50526]],65176⟩,⟨#[#[15914,13386,0,20687,20687,1231,18442,15914],#[42721,40193,28672,0,37948,31537,45249,42721],#[108064,105536,88841,20233,15113,85976,0,114821],#[13989,11461,3072,0,3072,12288,16517,13989]],#[#[0],#[15914,13386,0,20687,20687,1231,18442,15914],#[58635,56107,53579,63408,63408,60880,61163,58635,58635,65936,65936,63408,63691,61163,58635],#[166699,164171,161643,171472,171472,168944,169227,173456,170928,174000,178229,178229,175701,175984,173456,173456,180757,180757,178229,178512,175984,173456],#[180688,178160,175632,185461,185461,182933,183216,187445,184917,187989,192218,192218,189690,189973,187445,190517,194746,194746,192218,192501,189973,193045,197274,197274,194746,195029,192501,189973,187445]],187445⟩⟩
private def Limit47Band8 : Band 8 := ⟨15,1024,(-14),(-14),#[14,44],{59,29},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[2645,6741,4496,11664,11664,4496,4096,0],#[11664,7568,4096,0,0,4096,4923,9019]],#[#[0],#[2645,6741,4496,11664,11664,4496,4096,0],#[14309,18405,16160,23328,23328,19232,15760,11664,15760,16587,20683,20683,13515,13115,9019]],11664⟩,⟨#[#[0,4096,1424,11664,11664,2654,6173,2077],#[9587,5491,4096,0,0,4096,7568,11664]],#[#[0],#[0,4096,1424,11664,11664,2654,6173,2077],#[9587,13683,11011,21251,21251,17155,15760,11664,15760,19232,23328,23328,14318,17837,13741]],11664⟩⟩
private def Limit47Band9 : Band 8 := ⟨16,1024,(-28),(-14),#[15,31,63],{47},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[#[64101,54578,50482,30002,17714,13618,4096,0],#[64101,54579,50483,30003,17715,13619,4096,0],#[64101,54579,50483,30003,17715,9677,4096,0]],#[#[0],#[64101,54578,50482,30002,17714,13618,4096,0],#[128202,118680,114584,105061,100965,80485,68197,64101,54579,50483,30003,17715,13619,4096,0],#[192303,182781,178685,169163,165067,155544,151448,130968,118680,114584,105062,100966,80486,68198,64102,54579,50483,30003,17715,13619,4096,0]],64102⟩,⟨#[#[0,4096,10546,14642,26930,11777,51506,55602],#[0,4096,10547,14643,26931,47411,51507,57957],#[0,4096,10546,14642,26930,47410,51506,57957]],#[#[0],#[0,4096,10546,14642,26930,11777,51506,55602],#[0,4096,10547,14643,26931,47411,51507,57957,62053,74341,78437,98917,103013,109463,113559],#[0,4096,10547,14643,26931,47411,51507,57957,62053,74341,94821,98917,105368,109464,121751,125847,146327,150423,156874,160970,167420,171516]],57957⟩⟩
private def Limit47Band10 : Band 8 := ⟨17,2048,(-21),(-21),#[16,33,50],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,128694,134838,134838,134838,134838,128694,0],#[0,30390,30390,28012,28012,30390,30390,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,128694,134838,134838,134838,134838,128694,0],#[0,128694,159084,165228,165228,165228,165228,165228,165228,165228,165228,165228,159084,128694,0],#[0,128694,159084,165228,165228,165228,165228,165228,165228,165228,165228,165228,165228,165228,165228,165228,165228,165228,165228,159084,128694,0]],163180⟩,⟨#[#[0,128694,134838,134838,134838,134838,128694,0],#[0,30390,30390,28012,28012,30390,30390,0],#[0,12288,12288,0,0,12288,12288,0]],#[#[0],#[0,128694,134838,134838,134838,134838,128694,0],#[0,128694,159084,165228,165228,165228,165228,165228,165228,165228,165228,165228,159084,128694,0],#[0,128694,159084,171372,177516,177516,177516,177516,177516,177516,177516,177516,177516,177516,177516,177516,177516,177516,171372,159084,128694,0]],175468⟩⟩
private def Limit47Band11 : Band 8 := ⟨18,768,(-7),(-21),#[17,53],{35},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[20085,12288,6144,0,0,6144,18432,36864],#[20085,13941,6144,0,0,6144,18432,36864]],#[#[0],#[20085,12288,6144,0,0,6144,18432,36864],#[40170,34026,26229,20085,20085,26229,38517,56949,50805,43008,36864,36864,43008,55296,73728]],19317⟩,⟨#[#[52400,33968,21680,14576,8432,8432,8432,0],#[52400,33968,21680,13248,7104,7104,7104,0]],#[#[0],#[52400,33968,21680,14576,8432,8432,8432,0],#[104800,86368,74080,66976,60832,60832,60832,52400,33968,21680,15536,15536,15536,8432,0]],14768⟩⟩
private def Limit47Band12 : Band 8 := ⟨19,2304,(-21),(-21),#[18,37,56],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3],⟨#[#[0,110262,110262,110262,110262,110262,110262,0],#[0,11958,11958,3436,3436,11958,11958,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,110262,110262,110262,110262,110262,110262,0],#[0,110262,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,110262,0],#[0,110262,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,110262,0]],119916⟩,⟨#[#[0,110262,110262,110262,110262,110262,110262,0],#[0,11958,11958,3436,11958,11958,11958,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,110262,110262,110262,110262,110262,110262,0],#[0,110262,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,110262,0],#[0,110262,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,122220,110262,0]],119916⟩⟩
private def Limit47Band13 : Band 8 := ⟨20,1024,(-21),(-21),#[19,39],{59},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[49152,24576,8192,0,0,8192,11270,37320],#[49152,24576,8192,0,0,8192,24576,37320]],#[#[0],#[49152,24576,8192,0,0,8192,11270,37320],#[98304,73728,57344,49152,49152,57344,73728,86472,61896,45512,37320,37320,45512,61896,74640]],36296⟩,⟨#[#[49152,24576,8192,0,0,8192,16384,32768],#[49152,24576,8192,0,0,8192,24576,32768]],#[#[0],#[49152,24576,8192,0,0,8192,16384,32768],#[98304,73728,57344,49152,49152,57344,73728,81920,57344,40960,32768,32768,40960,57344,65536]],31744⟩⟩
private def Limit47Band14 : Band 8 := ⟨21,1536,(-21),(-21),#[20,41,62],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3],⟨#[#[30720,15360,3072,0,0,4016,13966,30720],#[33428,30356,12288,0,0,6724,19012,30720],#[33428,15360,2330,0,0,12288,26704,30720]],#[#[0],#[30720,15360,3072,0,0,4016,13966,30720],#[64148,61076,45716,33428,33428,37444,49732,64148,61076,43008,30720,30720,37444,49732,61440],#[97576,94504,79144,66856,66856,76436,90852,97576,94504,76436,64148,64148,76436,90852,94868,91796,73728,61440,64148,76436,88144,92160]],62612⟩,⟨#[#[30720,14533,1841,0,0,3072,15360,30720],#[30720,23628,12288,0,0,3072,15360,35916],#[30720,23628,12288,0,0,10974,32844,35916]],#[#[0],#[30720,14533,1841,0,0,3072,15360,30720],#[61440,54348,43008,30720,30720,33792,46080,66636,54348,43008,35916,35916,38988,51276,66636],#[92160,85068,77976,66636,61440,72414,94284,97356,90264,78924,66636,66636,78924,99480,102552,90264,78924,71832,71832,84120,99480,102552]],65100⟩⟩
private def Limit47Band15 : Band 8 := ⟨22,1280,(-14),(-14),#[21,43],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,5120,5120,10240,10240,5120,3726,0],#[10240,6514,5120,0,0,5120,5120,10240]],#[#[0],#[0,5120,5120,10240,10240,5120,3726,0],#[10240,15360,15360,20480,20480,16754,15360,10240,15360,15360,20480,20480,15360,13966,10240]],10240⟩,⟨#[#[0,4293,5120,10240,10240,5120,5120,0],#[10240,5120,5120,0,0,5120,5947,10240]],#[#[0],#[0,4293,5120,10240,10240,5120,5120,0],#[10240,14533,15360,20480,20480,15360,15360,10240,15360,16187,20480,20480,15360,15360,10240]],10240⟩⟩
private def Limit47Band16 : Band 8 := ⟨23,2816,(-14),(-14),#[22,45],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[155318,144054,155318,159414,159414,155318,144054,0],#[26624,15360,4096,0,0,4096,15360,4096]],#[#[0],#[155318,144054,155318,159414,159414,155318,144054,0],#[181942,170678,181942,186038,186038,181942,170678,159414,170678,174774,174774,170678,159414,148150,4096]],159414⟩,⟨#[#[155318,144054,155318,159414,159414,155318,144054,0],#[53942,42678,31414,27318,27318,31414,42678,0]],#[#[0],#[155318,144054,155318,159414,159414,155318,144054,0],#[209260,197996,209260,213356,213356,209260,197996,186732,197996,202092,202092,197996,186732,144054,0]],186732⟩⟩
private def Limit47Band17 : Band 8 := ⟨24,1024,0,2,#[],{47,23},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],0⟩,⟨#[],#[#[0]],(-4096)⟩⟩
private def Limit47Band18 : Band 8 := ⟨25,2560,(-14),(-14),#[24,49],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,10240,20480,14336,14336,20480,10240,0],#[20480,10240,0,6144,6144,0,10240,20480]],#[#[0],#[0,10240,20480,14336,14336,20480,10240,0],#[20480,30720,40960,34816,34816,40960,30720,20480,30720,40960,34816,34816,40960,30720,20480]],20480⟩,⟨#[#[0,10240,20480,14336,14336,20480,10240,0],#[20480,10240,0,6144,6144,0,10240,20480]],#[#[0],#[0,10240,20480,14336,14336,20480,10240,0],#[20480,30720,40960,34816,34816,40960,30720,20480,30720,40960,34816,34816,40960,30720,20480]],20480⟩⟩
private def Limit47Band19 : Band 8 := ⟨26,1536,(-14),(-14),#[25,51],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[1024,7168,6144,12288,12288,6144,4750,0],#[12288,7538,6144,0,0,6144,5120,11264]],#[#[0],#[1024,7168,6144,12288,12288,6144,4750,0],#[13312,19456,18432,24576,24576,19826,18432,12288,18432,18432,23552,23552,17408,16014,11264]],12288⟩,⟨#[#[0,5317,6144,12288,12288,6144,6144,0],#[12288,6144,6144,0,0,6144,6971,12288]],#[#[0],#[0,5317,6144,12288,12288,6144,6144,0],#[12288,17605,18432,24576,24576,18432,18432,12288,18432,19259,24576,24576,18432,18432,12288]],12288⟩⟩
private def Limit47Band20 : Band 8 := ⟨27,2304,(-14),(-14),#[26,53],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[19273,10924,20140,36864,27648,18432,9216,0],#[36864,27648,18432,9216,0,9216,25940,17591]],#[#[0],#[19273,10924,20140,36864,27648,18432,9216,0],#[56137,47788,57004,73728,64512,55296,46080,36864,46080,62804,54455,45239,36023,26807,17591]],36864⟩,⟨#[#[0,9216,18432,35517,44733,33895,24679,15463],#[29270,20054,9216,0,9216,18432,35517,44733]],#[#[0],#[0,9216,18432,35517,44733,33895,24679,15463],#[29270,38486,47702,64787,74003,64787,53949,44733,53949,71034,80250,89466,78628,69412,60196]],44733⟩⟩
private def Limit47Band21 : Band 8 := ⟨28,1536,(-14),(-14),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2],⟨#[#[31963,25819,31963,25819,0,36643,42787,36643],#[6144,0,6144,12288,16968,10824,16968,10824]],#[#[0],#[31963,25819,31963,25819,0,36643,42787,36643],#[38107,31963,38107,44251,48931,44251,48931,42787,48931,55075,59755,53611,59755,53611,47467]],42787⟩,⟨#[#[44092,37948,44092,37948,0,42457,36313,30169],#[13923,7779,1635,7779,6144,0,6144,0]],#[#[0],#[44092,37948,44092,37948,0,42457,36313,30169],#[58015,51871,58015,51871,50236,56380,50236,44092,50236,48601,42457,48601,42457,36313,30169]],44092⟩⟩
private def Limit47Band22 : Band 8 := ⟨29,3584,(-14),(-14),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2],⟨#[#[89782,104118,118454,132790,132790,118454,104118,0],#[43008,28672,14336,0,0,14336,28672,43008]],#[#[0],#[89782,104118,118454,132790,132790,118454,104118,0],#[132790,147126,161462,175798,175798,161462,147126,132790,147126,161462,175798,175798,161462,147126,43008]],132790⟩,⟨#[#[109932,104118,116406,132790,132790,118454,104118,0],#[43008,28672,14336,0,0,14336,28672,22858]],#[#[0],#[109932,104118,116406,132790,132790,118454,104118,0],#[152940,147126,159414,175798,175798,161462,147126,132790,147126,161462,161462,155648,141312,126976,22858]],132790⟩⟩
private def Limit47Band23 : Band 8 := ⟨31,3840,(-14),(-14),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2],⟨#[#[76470,91830,107190,122550,122550,107190,91830,0],#[46080,30720,15360,0,0,15360,30720,46080]],#[#[0],#[76470,91830,107190,122550,122550,107190,91830,0],#[122550,137910,153270,168630,168630,153270,137910,122550,137910,153270,168630,168630,153270,137910,46080]],122550⟩,⟨#[#[85356,91830,107190,122550,122550,107190,91830,0],#[46080,30720,15360,0,0,15360,30720,37194]],#[#[0],#[85356,91830,107190,122550,122550,107190,91830,0],#[131436,137910,153270,168630,168630,153270,137910,122550,137910,153270,159744,159744,144384,129024,37194]],122550⟩⟩
private def Limit47Band24 : Band 8 := ⟨32,2048,(-14),(-14),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1],⟨#[#[0,999,9191,17383,25575,47949,56141,57140],#[0,999,9191,17383,39757,47949,56141,57140]],#[#[0],#[0,999,9191,17383,25575,47949,56141,57140],#[0,999,9191,17383,39757,47949,56141,57140,65332,87706,95898,104090,112282,113281,114280]],57140⟩,⟨#[#[68043,59851,51838,43646,24397,16205,8192,0],#[68043,59851,51838,32589,24397,16205,8192,0]],#[#[0],#[68043,59851,51838,43646,24397,16205,8192,0],#[136086,127894,119881,111689,103676,95484,76235,68043,60030,51838,43646,24397,16384,8192,0]],68043⟩⟩
private def data : Array (Band 8) := #[Limit47Band0,Limit47Band1,Limit47Band2,Limit47Band3,Limit47Band4,Limit47Band5,Limit47Band6,Limit47Band7,Limit47Band8,Limit47Band9,Limit47Band10,Limit47Band11,Limit47Band12,Limit47Band13,Limit47Band14,Limit47Band15,Limit47Band16,Limit47Band17,Limit47Band18,Limit47Band19,Limit47Band20,Limit47Band21,Limit47Band22,Limit47Band23,Limit47Band24]
private def bank (j : J) := data[j.val]?.getD Limit47Band0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ d : Fin (64+1), mass 8 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 65 : ℤ) := by
  apply all_fin; decide +kernel
private theorem wcheck (i : I) : W i = weight 8 i := (checkRec i).trans (sum_weight table i).symm
private theorem rcheck : ∀ s : S, R s = radius 8 s := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem trueData : ∀ j, (bank j).accurate pins 128 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem unique : Function.Injective (fun j => (bank j).d) := by
  unfold Function.Injective;decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem bounded : ∀ j, (bank j).d ≤ 64 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item0 : (bank 0).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item1 : (bank 1).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item2 : (bank 2).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item3 : (bank 3).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item4 : (bank 4).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item5 : (bank 5).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item6 : (bank 6).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item7 : (bank 7).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item8 : (bank 8).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item9 : (bank 9).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item10 : (bank 10).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item11 : (bank 11).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item12 : (bank 12).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item13 : (bank 13).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item14 : (bank 14).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item15 : (bank 15).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item16 : (bank 16).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item17 : (bank 17).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item18 : (bank 18).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item19 : (bank 19).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item20 : (bank 20).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item21 : (bank 21).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item22 : (bank 22).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item23 : (bank 23).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item24 : (bank 24).verify = true := by decide +kernel
private theorem checked (j : J) : (bank j).verify = true := by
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

private def test := oneRow pins free more 128 W R row col bank menu
private def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines0 : page 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines1 : page 1 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines2 : page 2 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines3 : page 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines4 : page 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines5 : page 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines6 : page 6 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines7 : page 7 = true := by decide +kernel
private theorem allRows (i : I) : test i = true := by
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

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem total :
    (∑ i, row i) + (∑ s, col s) +
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 128 * parityCharge 8 (bank j).d)) -
      128 * (∑ d ∈ range (64+1), parityCharge 8 d) < 128 * (4*((137614:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (5,7)) (m41 : ([1,6,8,48,55,62] : List ℕ).contains (ix (q 41)) = false) :
    siteScore q ≤ 137614 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e41 : i = 41
    · subst i; unfold more; rw [m41]; decide +kernel
    simp [more,e41]
  apply account q 128 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end BranchEightLedger.Dual.Limit47

namespace BranchEightLedger.Eight
open Finset
theorem region (q : Layout) (a : q 59=0) (b : q 29=63) (c : q 47=7) (d : q 35=56)
    (e : q 23=57) (f : q 11=23 ∨ q 11=47) (h : 550468 < objective q) :
    q 41 ∈ ({1,6,8,48,55,62} : Finset (Fin 64)) := by
  by_contra bad
  have excl : ([1,6,8,48,55,62] : List ℕ).contains (q 41).val = false := by
    have g : ∀ i : Fin 64, i ∉ ({1,6,8,48,55,62} : Finset (Fin 64)) →
        ([1,6,8,48,55,62] : List ℕ).contains i.val = false := by decide +kernel
    exact g _ bad
  rw [← indexed] at excl
  apply h.not_ge
  apply cap
  rcases f with f|f
  · exact (Dual.Limit23.cap (physical q) (placed a) (placed b) (placed c) (placed d)
      (placed e) (placed f) excl).trans (by decide)
  · exact (Dual.Limit47.cap (physical q) (placed a) (placed b) (placed c) (placed d)
      (placed e) (placed f) excl).trans (by decide)
end BranchEightLedger.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  exact BranchEightLedger.Eight.region
