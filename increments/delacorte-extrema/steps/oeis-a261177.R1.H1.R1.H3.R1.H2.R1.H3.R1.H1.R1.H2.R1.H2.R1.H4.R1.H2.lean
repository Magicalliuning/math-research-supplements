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

namespace BranchEightLedger.Dual.Side23at1
open Finset


private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
def ix (s : S) := 8*s.1.val + s.2.val
private def rows : Array ℤ := #[90700,93260,94060,97484,94540,104319,81618,105064,99652,106637,78994,97440,77682,102836,114623,109819,77682,124988,81618,127332,114472,105544,74546,152736,101023,105961,110749,123495,81375,217952,83423,122645,103583,97028,106349,211680,90700,100561,102783,134568,90700,161024,90700,119336,129490,95601,90700,227360,81617,122069,102271,120205,90700,132594,105352,132593,105183,101051,90700,277536,90700,101563,130642,121879]
private def cols : Array ℤ := #[0,0,(-28959),(-41311),(-41311),(-29023),(-256),0,(-310),(-41302),(-61663),(-70860),(-70860),(-61663),(-41311),283,(-28918),(-61663),(-78412),(-85580),(-85580),(-78412),(-61663),0,(-41311),(-70860),(-85580),(-89676),(-89676),(-85580),(-70860),(-41311),(-41311),(-70860),(-85580),(-89676),(-89676),(-85580),(-70860),(-41311),(-28959),(-61663),(-78412),(-85580),(-85580),(-78412),(-61663),(-28808),(-227),(-40881),(-61663),(-70860),(-70860),(-61663),(-40735),366,0,0,(-28703),(-41247),(-41311),(-28818),0,0]
private def weights : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
private def rs : Array ℤ := #[98,74,58,50,50,58,74,98,74,50,34,26,26,34,50,74,58,34,18,10,10,18,34,58,50,26,10,2,2,10,26,50,50,26,10,2,2,10,26,50,58,34,18,10,10,18,34,58,74,50,34,26,26,34,50,74,98,74,58,50,50,58,74,98]
private def coeff : Array ℕ := #[0,64,32,42,32,48,20,54,32,42,24,50,20,48,24,32,32,48,18,54,24,36,20,44,16,40,24,36,24,56,16,60,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (0,1),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Side23at1Band0 : Band 8 := ⟨6,16,(-24),(-24),#[5,17,53],{59,29,47,35,23,11,41},#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,64,128,192,192,128,64,0],#[1864,1160,1096,0,584,520,456,392],#[1472,1152,704,384,192,128,64,0]],#[#[0],#[0,64,128,192,192,128,64,0],#[1864,1928,1992,2056,2056,1992,1928,1864,1160,1096,648,584,520,456,392],#[3336,3400,3464,3528,3528,3464,3400,3336,3016,2568,2248,2056,1992,1928,1864,1544,1096,776,584,520,456,392]],1992⟩,⟨#[#[0,192,256,192,192,256,192,0],#[863,0,1119,226,290,1183,211,1439],#[0,64,64,0,64,128,320,384]],#[#[0],#[0,192,256,192,192,256,192,0],#[863,1055,1119,1311,1375,1311,1375,1439,1631,1695,1631,1631,1695,1631,1439],#[863,1055,1119,1311,1375,1439,1439,1439,1631,1695,1759,1759,1695,1759,1951,2015,2079,2015,2015,2079,2015,1823]],1695⟩⟩
private def Side23at1Band1 : Band 8 := ⟨7,48,(-63),(-61),#[6,13,20,27,34,48,55,62],{41},#[8,8,8,8,8,8,0,8,8,8,8,8,8,1,8,8,8,8,8,8,2,8,8,8,8,8,8,3,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,6,8,8,8,8,8,8,7,8],⟨#[#[0,6893,6893,6893,6893,6893,6893,0],#[0,1335,1335,3200,3968,3968,3968,3968],#[0,1335,1641,2409,2409,2409,2409,2409],#[2182,2182,1734,384,0,1339,2182,2182],#[888,888,0,888,888,0,466,888],#[0,6894,6894,6894,6894,6894,6894,0],#[6662,6662,3590,384,0,3388,6662,6662],#[590,1637,1317,0,0,1637,1637,1637]],#[#[0],#[0,6893,6893,6893,6893,6893,6893,0],#[0,6893,8228,8228,10093,10861,10861,10861,10861,10861,10861,10861,10861,10861,3968],#[0,6893,8228,9563,10093,11428,12196,12502,13270,13270,13270,13270,13270,13270,13270,13270,13270,13270,13270,13270,13270,6377],#[2182,9075,10410,11745,12275,13610,14378,14684,15452,15452,15452,15452,15452,15452,15452,15452,15452,15452,15452,15452,15452,15452,15452,15452,15452,15452,15452,15452,8559],#[3070,9963,11298,12633,13163,14498,15266,15572,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,16340,9447],#[3070,9964,16857,18192,19527,20057,21392,22160,22466,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,23234,16341,9447],#[9732,16626,23519,24854,26189,26719,28054,28822,29128,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,29896,23003,16109],#[10322,17216,24109,25444,26779,27826,28644,29691,30459,30765,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,31533,24640,17746]],31485⟩,⟨#[#[0,6894,6894,6894,6894,6894,6894,0],#[0,914,914,2240,2496,2496,2496,2496],#[677,823,823,823,823,107,0,823],#[3881,1674,3648,896,0,2419,3634,3881],#[475,466,0,475,475,0,475,475],#[0,6894,6894,6894,6894,6894,6894,0],#[8206,0,5037,1005,877,4576,8206,8206],#[3167,0,3167,863,520,2491,3167,3167]],#[#[0],#[0,6894,6894,6894,6894,6894,6894,0],#[0,6894,7808,7808,9134,9390,9390,9390,9390,9390,9390,9390,9390,9390,2496],#[677,7571,8485,8631,9811,10067,10213,10213,10213,10213,10213,10213,10213,10213,10213,10213,10213,10213,10213,10213,10213,3319],#[4558,11452,12366,12512,13692,13948,14094,14094,14094,14094,14094,14094,14094,14094,14094,14094,14094,14094,14094,14094,14094,14094,14094,14094,14094,14094,14094,14094,7200],#[5033,11927,12841,12987,14167,14423,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,14569,7675],#[5033,11927,18821,19735,19881,21061,21317,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,21463,14569,7675],#[13239,20133,27027,27941,28087,29267,29523,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,29669,22775,15881],#[16406,23300,30194,31108,31254,32434,32690,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,32836,25942,19048]],32788⟩⟩
private def Side23at1Band2 : Band 8 := ⟨8,32,(-42),(-40),#[7,15,31,39,55,63],{47,23},#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5],⟨#[#[119,119,0,119,119,0,119,119],#[0,1043,1494,2843,3611,3803,3803,3803],#[706,706,654,0,152,706,706,706],#[5611,6063,2927,0,0,3328,5898,6063],#[128,128,0,0,0,0,128,128],#[1473,1473,1473,768,0,1473,1473,1473]],#[#[0],#[119,119,0,119,119,0,119,119],#[119,1162,1613,2962,3730,3922,3922,3922,3922,3922,3922,3922,3922,3922,3922],#[825,1868,2319,3668,4436,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628,4628],#[6436,7479,7931,9279,10047,10499,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691,10691],#[6564,7607,8059,9407,10175,10627,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819,10819],#[8037,9080,9532,10880,11648,12100,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292,12292]],12292⟩,⟨#[#[128,120,0,128,128,0,128,128],#[3548,3548,3548,3548,2844,2844,631,0],#[1760,0,1760,224,684,1760,1760,1708],#[6267,0,3948,341,341,3634,6510,6510],#[128,0,0,0,0,0,128,128],#[1759,0,1759,876,684,1759,1759,1759]],#[#[0],#[128,120,0,128,128,0,128,128],#[3676,3676,3676,3676,3676,3676,3676,3676,3676,3676,3676,2972,2972,759,128],#[5436,5436,5436,5436,5436,5436,5436,5436,5436,5436,5436,5436,5436,5436,5436,5436,5436,5384,4732,4680,2467,1836],#[11703,11703,11703,11703,11703,11703,11946,11946,11946,11946,11946,11946,11946,11946,11946,11946,11946,11946,11946,11946,11946,11946,11946,11946,11894,11242,11190,8977,8346],#[11831,11831,11831,11831,11831,11831,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12074,12022,11370,11318,9105,8474],#[13590,13590,13590,13590,13590,13590,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13833,13781,13129,13077,10864,10233]],13833⟩⟩
private def Side23at1Band3 : Band 8 := ⟨9,48,(-35),(-49),#[8,17,26,44,53,62],{35},#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6],⟨#[#[0,1134,1134,859,859,1134,1134,0],#[859,584,584,584,0,1129,334,538],#[465,850,550,576,0,850,1121,952],#[1624,1350,1350,0,0,1833,1844,1944],#[4155,4155,2660,384,0,2857,4749,4475],#[0,768,768,493,493,817,1088,1362]],#[#[0],#[0,1134,1134,859,859,1134,1134,0],#[859,1993,1993,1718,1718,1993,2263,2263,1988,1988,2263,2263,1672,1672,538],#[1324,2458,2843,2843,2569,2569,2843,3114,3114,2945,2843,3114,3384,3384,3215,3113,3384,3384,3215,2793,2624,1490],#[2948,4082,4467,4467,4193,4193,4467,4738,4738,4787,4787,4738,5008,5008,5058,5058,5008,5217,5228,5328,5328,5217,5228,5328,5328,5159,4737,4568,3434],#[7103,8237,8622,8622,8622,8348,8622,8893,9216,9216,8942,8942,9216,9487,9487,9536,9536,9487,9757,9757,9807,9807,9757,9966,9977,10077,10077,9966,9977,10077,10077,9908,9634,9317,9043,7909],#[7103,8237,9005,9390,9390,9390,9390,9439,9710,9984,9984,9984,9710,10033,10304,10578,10578,10304,10304,10578,10849,10849,10898,10898,10849,11119,11119,11169,11169,11119,11328,11339,11439,11439,11328,11339,11439,11439,11270,10996,10679,10405,9271]],10256⟩,⟨#[#[0,1134,1134,860,860,1134,1134,0],#[0,0,182,0,0,182,182,182],#[1152,1460,1278,653,141,0,1278,811],#[2527,0,2294,502,502,2345,2345,2080],#[4959,0,3693,1005,429,3168,4777,4777],#[384,384,384,0,0,0,202,202]],#[#[0],#[0,1134,1134,860,860,1134,1134,0],#[0,1134,1134,1316,1316,1134,1316,1316,1316,1316,1316,1316,1316,1316,182],#[1152,2286,2594,2594,2776,2776,2594,2776,2776,2776,2776,2776,2776,2776,2776,2594,2594,2594,2594,2594,2127,993],#[3679,4813,5121,5121,5303,5303,5121,5303,5303,5303,5303,5303,5303,5303,5303,5121,5121,5121,5121,5121,5121,4939,4939,4939,4939,4939,4674,4207,3073],#[8638,9772,10080,10080,10262,10262,10080,10262,10262,10262,10262,10262,10262,10262,10262,10080,10080,10080,10080,10080,10080,10080,9898,9898,9898,9898,9898,9898,9716,9716,9716,9716,9716,9451,8984,7850],#[9022,10156,10464,10464,10646,10646,10646,10646,10646,10646,10646,10646,10646,10646,10646,10646,10646,10464,10464,10464,10464,10464,10464,10464,10282,10282,10282,10282,10282,10282,10100,10100,10100,10100,10100,9918,9918,9918,9918,9918,9653,9186,8052]],10234⟩⟩
private def Side23at1Band4 : Band 8 := ⟨10,32,(-28),(-28),#[9,19,39,49],{59,29},#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[1015,1143,0,1185,1185,1185,722,1015],#[699,191,1151,0,0,1321,516,1362],#[0,0,0,42,42,83,83,211],#[983,896,1024,0,0,1065,475,842]],#[#[0],#[1015,1143,0,1185,1185,1185,722,1015],#[1714,1842,2166,2294,1884,2336,2464,2377,2506,2506,2547,2547,2547,2084,2377],#[1714,1842,2166,2294,2294,2336,2464,2464,2506,2506,2547,2548,2548,2675,2589,2717,2717,2758,2758,2758,2460,2588],#[2697,2825,3149,3277,3277,3319,3447,3447,3489,3489,3530,3531,3571,3658,3572,3700,3700,3741,3741,3782,3782,3782,3823,3823,3823,3600,3653,3302,3430]],3572⟩,⟨#[#[689,722,0,859,859,0,731,689],#[787,308,1280,0,64,1396,828,1532],#[357,0,33,311,375,462,512,545],#[993,258,1075,0,0,1139,266,906]],#[#[0],#[689,722,0,859,859,0,731,689],#[1476,1509,1969,2002,1646,2139,2139,2221,2255,2255,2391,2391,2085,2263,2221],#[1833,1866,2326,2359,2003,2496,2496,2578,2612,2612,2748,2748,2684,2733,2767,2853,2903,2936,2936,2775,2808,2766],#[2826,2859,3319,3352,3401,3489,3489,3571,3605,3653,3741,3741,3823,3823,3760,3887,3896,3929,3978,4011,4011,4042,4075,4075,3914,3947,3905,3714,3672]],3760⟩⟩
private def Side23at1Band5 : Band 8 := ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5],⟨#[#[0,7662,7918,7918,7918,7918,7662,0],#[887,887,0,887,887,887,887,887],#[128,384,384,0,0,384,384,128],#[41,41,0,41,41,41,41,41],#[375,375,0,375,375,0,375,375]],#[#[0],#[0,7662,7918,7918,7918,7918,7662,0],#[887,8549,8805,8805,8805,8805,8805,8805,8805,8805,8805,8805,8805,8549,887],#[1015,8677,8933,9189,9189,9189,9189,9189,9189,9189,9189,9189,9189,9189,9189,9189,9189,9189,9189,8933,8677,1015],#[1056,8718,8974,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,9230,8974,8718,1056],#[1431,9093,9349,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9605,9349,9093,1431]],9525⟩,⟨#[#[0,7661,7917,7917,7917,7917,7661,0],#[539,539,64,539,539,0,539,539],#[128,128,128,0,0,128,128,128],#[430,0,430,430,430,430,0,430],#[384,375,0,384,384,0,384,384]],#[#[0],#[0,7661,7917,7917,7917,7917,7661,0],#[539,8200,8456,8456,8456,8456,8456,8456,8456,8456,8456,8456,8456,8200,539],#[667,8328,8584,8584,8584,8584,8584,8584,8584,8584,8584,8584,8584,8584,8584,8584,8584,8584,8584,8584,8328,667],#[1097,8758,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,9014,8758,1097],#[1481,9142,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9398,9142,1481]],9318⟩⟩
private def Side23at1Band6 : Band 8 := ⟨12,32,(-3),(-5),#[],{59,47,35,23,11},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],(-288)⟩,⟨#[],#[#[0]],(-800)⟩⟩
private def Side23at1Band7 : Band 8 := ⟨13,96,(-28),(-28),#[12,25,38,51],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[0,8046,8430,8430,8430,8430,8046,0],#[1042,1033,0,1042,1042,1042,1042,1042],#[0,384,384,128,128,384,384,0],#[384,0,343,320,320,384,0,384]],#[#[0],#[0,8046,8430,8430,8430,8430,8046,0],#[1042,9088,9472,9472,9472,9472,9472,9472,9472,9472,9472,9472,9472,9088,1042],#[1042,9088,9472,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9472,9088,1042],#[1426,9472,9856,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,10240,9856,9472,1426]],10240⟩,⟨#[#[0,8045,8429,8429,8429,8429,8045,0],#[786,676,64,786,786,0,685,786],#[0,384,384,128,128,384,384,0],#[64,64,64,0,0,64,64,64]],#[#[0],#[0,8045,8429,8429,8429,8429,8045,0],#[786,8831,9215,9215,9215,9215,9215,9215,9215,9215,9215,9215,9215,8831,786],#[786,8831,9215,9599,9599,9599,9599,9599,9599,9599,9599,9599,9599,9599,9599,9599,9599,9599,9599,9215,8831,786],#[850,8895,9279,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9663,9279,8895,850]],9663⟩⟩
private def Side23at1Band8 : Band 8 := ⟨14,48,(-28),(-26),#[13,27,55],{41},#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3],⟨#[#[4480,3657,2591,1984,1216,0,448,256],#[4224,4032,3264,1728,960,384,192,0],#[4224,4032,2688,1728,960,384,192,0]],#[#[0],#[4480,3657,2591,1984,1216,0,448,256],#[8704,8512,7744,6921,6016,5248,4672,4480,4288,3520,1984,1216,640,448,256],#[12928,12736,12544,11776,10953,10048,9280,8704,8512,8320,7552,6208,5248,4672,4480,4288,3520,1984,1216,640,448,256]],4480⟩,⟨#[#[2892,2316,1466,1548,1356,0,588,396],#[2496,1920,1728,1152,960,384,192,0],#[2496,1920,1728,1152,960,384,192,0]],#[#[0],#[2892,2316,1466,1548,1356,0,588,396],#[5388,4812,4620,4044,3852,3276,3084,2892,2316,2124,1548,1356,780,588,396],#[7884,7308,7116,6540,6348,5772,5580,5388,4812,4620,4044,3852,3276,3084,2892,2316,2124,1548,1356,780,588,396]],3084⟩⟩
private def Side23at1Band9 : Band 8 := ⟨15,64,(-14),(-14),#[14,44],{59,29},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[576,832,471,1088,1088,512,256,0],#[1088,832,256,0,0,256,256,512]],#[#[0],#[576,832,471,1088,1088,512,256,0],#[1664,1920,1664,2176,2176,1920,1344,1088,1344,1344,1600,1600,1024,768,512]],1088⟩,⟨#[#[128,403,384,1024,1088,512,256,0],#[1088,832,256,0,64,320,685,941]],#[#[0],#[128,403,384,1024,1088,512,256,0],#[1216,1491,1472,2112,2176,1920,1344,1088,1344,1709,1965,2029,1453,1197,941]],1088⟩⟩
private def Side23at1Band10 : Band 8 := ⟨16,64,(-28),(-14),#[15,31,63],{47},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[#[4060,3438,3182,1902,1134,878,256,0],#[4060,3438,3182,1902,1134,878,256,0],#[4060,3438,3182,1902,1134,878,256,0]],#[#[0],#[4060,3438,3182,1902,1134,878,256,0],#[8120,7498,7242,6620,6364,5084,4316,4060,3438,3182,1902,1134,878,256,0],#[12180,11558,11302,10680,10424,9802,9546,8266,7498,7242,6620,6364,5084,4316,4060,3438,3182,1902,1134,878,256,0]],4060⟩,⟨#[#[0,256,621,877,1645,1441,3181,3547],#[0,256,622,878,1646,2926,3182,3548],#[0,256,622,878,1646,2926,3182,3548]],#[#[0],#[0,256,621,877,1645,1441,3181,3547],#[0,256,622,878,1646,2926,3182,3548,3804,4571,4827,6107,6473,6729,7095],#[0,256,622,878,1646,2926,3182,3548,3804,4572,5852,6108,6474,6730,7497,7753,9033,9399,9655,10021,10277,10643]],3548⟩⟩
private def Side23at1Band11 : Band 8 := ⟨17,128,(-21),(-21),#[16,33,50],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,8045,8429,8429,8429,8429,8045,0],#[0,1902,1902,1883,1883,1902,1902,0],#[0,640,640,640,640,640,640,0]],#[#[0],#[0,8045,8429,8429,8429,8429,8045,0],#[0,8045,9947,10331,10331,10331,10331,10331,10331,10331,10331,10331,9947,8045,0],#[0,8045,9947,10587,10971,10971,10971,10971,10971,10971,10971,10971,10971,10971,10971,10971,10971,10971,10587,9947,8045,0]],10843⟩,⟨#[#[0,8046,8430,8430,8430,8430,8046,0],#[0,1902,1902,1884,1884,1902,1902,0],#[0,640,640,640,640,640,640,0]],#[#[0],#[0,8046,8430,8430,8430,8430,8046,0],#[0,8046,9948,10332,10332,10332,10332,10332,10332,10332,10332,10332,9948,8046,0],#[0,8046,9948,10588,10972,10972,10972,10972,10972,10972,10972,10972,10972,10972,10972,10972,10972,10972,10588,9948,8046,0]],10844⟩⟩
private def Side23at1Band12 : Band 8 := ⟨18,48,(-7),(-21),#[17,53],{35},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[716,619,235,0,0,384,1152,2304],#[716,481,97,0,0,384,1152,2304]],#[#[0],#[716,619,235,0,0,384,1152,2304],#[1432,1335,1100,716,716,1100,1868,3020,2923,2539,2304,2304,2688,3456,4608]],668⟩,⟨#[#[2304,1152,384,0,0,384,768,1319],#[2304,1152,384,0,0,384,935,1319]],#[#[0],#[2304,1152,384,0,0,384,768,1319],#[4608,3456,2688,2304,2304,2688,3239,3623,2471,1703,1319,1319,1703,2254,2638]],1271⟩⟩
private def Side23at1Band13 : Band 8 := ⟨19,144,(-21),(-21),#[18,37,56],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3],⟨#[#[0,6893,6893,6893,6893,6893,6893,0],#[0,750,750,750,750,750,750,0],#[128,128,0,128,128,0,0,128]],#[#[0],#[0,6893,6893,6893,6893,6893,6893,0],#[0,6893,7643,7643,7643,7643,7643,7643,7643,7643,7643,7643,7643,6893,0],#[128,7021,7771,7771,7771,7771,7771,7771,7771,7771,7771,7771,7771,7771,7771,7771,7771,7771,7771,7771,7021,128]],7627⟩,⟨#[#[0,6894,6894,6894,6894,6894,6894,0],#[0,1152,1152,1152,750,1152,1152,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,6894,6894,6894,6894,6894,6894,0],#[0,6894,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,6894,0],#[0,6894,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,6894,0]],7902⟩⟩
private def Side23at1Band14 : Band 8 := ⟨20,64,(-21),(-21),#[19,39],{59},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[3072,1536,512,0,0,512,1129,2153],#[3072,1536,512,0,0,512,1536,2153]],#[#[0],#[3072,1536,512,0,0,512,1129,2153],#[6144,4608,3584,3072,3072,3584,4608,5225,3689,2665,2153,2153,2665,3689,4306]],2089⟩,⟨#[#[3072,1536,512,0,0,512,1024,2048],#[3072,1536,512,0,0,512,1536,2048]],#[#[0],#[3072,1536,512,0,0,512,1024,2048],#[6144,4608,3584,3072,3072,3584,4608,5120,3584,2560,2048,2048,2560,3584,4096]],1984⟩⟩
private def Side23at1Band15 : Band 8 := ⟨21,96,(-21),(-19),#[20,62],{41},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2],⟨#[#[4608,2304,768,0,0,41,809,1943],#[4608,2304,768,0,0,768,1902,1943]],#[#[0],#[4608,2304,768,0,0,41,809,1943],#[9216,6912,5376,4608,4608,5376,6510,6551,4247,2711,1943,1943,2711,3845,3886]],1847⟩,⟨#[#[2304,768,0,0,64,832,1600,2007],#[2304,768,0,0,407,1175,1943,2007]],#[#[0],#[2304,768,0,0,64,832,1600,2007],#[4608,3072,2304,2304,2711,3479,4247,4311,2775,2007,2007,2775,3543,3950,4014]],1911⟩⟩
private def Side23at1Band16 : Band 8 := ⟨22,80,(-14),(-14),#[21,43],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[101,421,421,741,741,320,0,37],#[704,741,320,0,0,320,320,640]],#[#[0],#[101,421,421,741,741,320,0,37],#[805,1125,1162,1445,1482,1482,1061,741,1061,1061,1381,1381,960,640,677]],741⟩,⟨#[#[0,311,320,640,704,384,320,0],#[704,384,320,0,64,384,393,704]],#[#[0],#[0,311,320,640,704,384,320,0],#[704,1015,1024,1344,1408,1088,1024,704,1024,1088,1344,1408,1088,1024,704]],704⟩⟩
private def Side23at1Band17 : Band 8 := ⟨23,176,(-14),(-14),#[22,45],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[9710,9006,9710,9966,9966,9710,9006,0],#[0,2670,1966,1710,1710,1966,2670,1966]],#[#[0],#[9710,9006,9710,9966,9966,9710,9006,0],#[9710,12380,11676,12380,12636,12636,12380,11676,12380,12636,12636,12380,11676,10972,1966]],11676⟩,⟨#[#[0,8813,9709,9965,9965,9709,9005,0],#[0,2670,1966,1710,1710,1966,2670,0]],#[#[0],#[0,8813,9709,9965,9965,9709,9005,0],#[0,8813,11483,12379,12635,12635,12379,11675,12379,12635,12635,12379,11675,9005,0]],11675⟩⟩
private def Side23at1Band18 : Band 8 := ⟨24,64,0,2,#[],{47,23},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],0⟩,⟨#[],#[#[0]],(-256)⟩⟩
private def Side23at1Band19 : Band 8 := ⟨25,160,(-14),(-14),#[24,49],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[64,704,1344,1088,1088,1344,640,0],#[1344,640,0,256,256,0,640,1280]],#[#[0],#[64,704,1344,1088,1088,1344,640,0],#[1408,2048,2688,2432,2432,2688,1984,1344,1984,2624,2368,2368,2624,1920,1280]],1344⟩,⟨#[#[64,704,1344,1024,1088,1344,640,0],#[1344,640,0,256,320,0,640,1280]],#[#[0],#[64,704,1344,1024,1088,1344,640,0],#[1408,2048,2688,2368,2432,2688,1984,1344,1984,2624,2304,2368,2624,1920,1280]],1344⟩⟩
private def Side23at1Band20 : Band 8 := ⟨26,96,(-14),(-14),#[25,51],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[64,448,338,722,722,338,18,0],#[722,704,384,0,0,384,274,658]],#[#[0],#[64,448,338,722,722,338,18,0],#[786,1170,1152,1444,1444,1426,1106,722,1106,1106,1380,1380,996,676,658]],722⟩,⟨#[#[0,384,274,658,722,338,384,0],#[722,338,384,0,64,448,338,722]],#[#[0],#[0,384,274,658,722,338,384,0],#[722,1106,996,1380,1444,1060,1106,722,1106,1170,1380,1444,1060,1106,722]],722⟩⟩
private def Side23at1Band21 : Band 8 := ⟨27,144,(-14),(-14),#[26,53],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[692,1268,1844,2586,3162,1584,576,0],#[3162,2154,576,0,576,1152,1894,2470]],#[#[0],#[692,1268,1844,2586,3162,1584,576,0],#[3854,4430,5006,5748,6324,5316,3738,3162,3738,4480,5056,5632,4054,3046,2470]],3162⟩,⟨#[#[0,576,1152,2494,3070,2494,766,190],#[2880,1152,576,0,576,1152,2494,3070]],#[#[0],#[0,576,1152,2494,3070,2494,766,190],#[2880,3456,4032,5374,5950,5374,3646,3070,3646,4988,5564,6140,5564,3836,3260]],3070⟩⟩
private def Side23at1Band22 : Band 8 := ⟨28,96,(-14),(-14),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2],⟨#[#[18,0,384,1536,2688,4142,3758,3986],#[156,384,0,384,1536,2990,4142,4124]],#[#[0],#[18,0,384,1536,2688,4142,3758,3986],#[174,402,540,1692,2844,4298,4526,4142,4526,5678,7132,8284,8266,8128,8110]],4142⟩,⟨#[#[384,0,384,1536,2688,3072,2671,2287],#[785,384,0,384,768,1920,3072,2688]],#[#[0],#[384,0,384,1536,2688,3072,2671,2287],#[1169,785,1169,2321,3473,3857,3456,3072,3456,4608,5760,6144,5760,5359,4975]],3072⟩⟩
private def Side23at1Band23 : Band 8 := ⟨29,224,(-14),(-14),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2],⟨#[#[5614,6510,7406,7936,7936,7406,6510,0],#[1060,1426,530,0,0,530,1426,2322]],#[#[0],#[5614,6510,7406,7936,7936,7406,6510,0],#[6674,7570,8466,8996,9362,9362,8832,7936,8832,9728,10258,10258,9728,8832,2322]],7936⟩,⟨#[#[6876,6510,7406,7936,7936,7406,6510,0],#[2322,1426,530,0,0,530,1426,1060]],#[#[0],#[6876,6510,7406,7936,7936,7406,6510,0],#[9198,8832,9728,10258,10258,9728,8832,7936,8832,9362,9362,8996,8466,7570,1060]],7936⟩⟩
private def Side23at1Band24 : Band 8 := ⟨31,240,(-14),(-14),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2],⟨#[#[4782,5742,6702,7488,7488,6702,5742,0],#[2148,1746,786,0,0,786,1746,2706]],#[#[0],#[4782,5742,6702,7488,7488,6702,5742,0],#[6930,7890,8850,9636,9636,9234,8448,7488,8448,9408,10194,10194,9408,8448,2706]],7488⟩,⟨#[#[5340,5742,6702,7488,7488,6702,5742,0],#[2706,1746,786,0,0,786,1746,2148]],#[#[0],#[5340,5742,6702,7488,7488,6702,5742,0],#[8046,8448,9408,10194,10194,9408,8448,7488,8448,9234,9636,9636,8850,7890,2148]],7488⟩⟩
private def Side23at1Band25 : Band 8 := ⟨32,128,(-14),(-14),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1],⟨#[#[0,352,596,1108,1724,3260,3452,3804],#[0,352,544,1056,2592,3208,3452,3804]],#[#[0],#[0,352,596,1108,1724,3260,3452,3804],#[0,352,704,1108,2592,3260,3612,3804,4316,5852,6468,6712,7064,7256,7608]],3804⟩,⟨#[#[4017,3505,3103,2591,1426,914,512,0],#[4017,3505,3103,1938,1426,914,512,0]],#[#[0],#[4017,3505,3103,2591,1426,914,512,0],#[8034,7522,7120,6608,6206,5694,4529,4017,3615,3103,2591,1426,1024,512,0]],4017⟩⟩
private def data : Array (Band 8) := #[Side23at1Band0,Side23at1Band1,Side23at1Band2,Side23at1Band3,Side23at1Band4,Side23at1Band5,Side23at1Band6,Side23at1Band7,Side23at1Band8,Side23at1Band9,Side23at1Band10,Side23at1Band11,Side23at1Band12,Side23at1Band13,Side23at1Band14,Side23at1Band15,Side23at1Band16,Side23at1Band17,Side23at1Band18,Side23at1Band19,Side23at1Band20,Side23at1Band21,Side23at1Band22,Side23at1Band23,Side23at1Band24,Side23at1Band25]
private def bank (j : J) := data[j.val]?.getD Side23at1Band0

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
private theorem trueData : ∀ j, (bank j).accurate pins 8 := by decide +kernel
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item25 : (bank 25).verify = true := by decide +kernel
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
  · exact item25

private def test := oneRow pins free more 8 W R row col bank menu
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
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 8 * parityCharge 8 (bank j).d)) -
      8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137611:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (2,7)) (h41 : q 41 = (0,1))  :
    siteScore q ≤ 137611 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (0,1) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end BranchEightLedger.Dual.Side23at1

namespace BranchEightLedger.Dual.Side23at6
open Finset


private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
def ix (s : S) := 8*s.1.val + s.2.val
private def rows : Array ℤ := #[91459,94019,94819,98243,95299,104419,82339,105795,100368,107523,79715,97440,78403,103267,115432,110024,78403,122239,82339,128392,114624,106339,75267,152736,101827,106819,111789,123747,82115,217952,84163,122113,104067,97731,106659,211680,91459,100899,103523,136609,91459,161024,91459,120008,130617,96323,91459,227360,82339,122792,103651,120963,91459,131153,106083,133982,105795,101827,91459,277536,91459,102339,129404,123440]
private def cols : Array ℤ := #[0,(-904),(-29672),(-42051),(-42051),(-29699),0,0,(-1253),(-42051),(-62403),(-71619),(-71619),(-62403),(-42051),(-229),(-29699),(-62403),(-79171),(-86339),(-86339),(-79171),(-62403),0,(-42051),(-71619),(-86339),(-90435),(-90435),(-86339),(-71619),(-42051),(-42051),(-71619),(-86339),(-90435),(-90435),(-86339),(-71619),(-42051),(-29699),(-62403),(-79171),(-86339),(-86339),(-79171),(-62403),(-29437),(-1152),(-41475),(-62403),(-71619),(-71619),(-62403),(-41475),(-128),0,0,(-29539),(-42051),(-42051),(-29565),0,0]
private def weights : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
private def rs : Array ℤ := #[98,74,58,50,50,58,74,98,74,50,34,26,26,34,50,74,58,34,18,10,10,18,34,58,50,26,10,2,2,10,26,50,50,26,10,2,2,10,26,50,58,34,18,10,10,18,34,58,74,50,34,26,26,34,50,74,98,74,58,50,50,58,74,98]
private def coeff : Array ℕ := #[0,64,32,42,32,48,20,54,32,42,24,50,20,48,24,32,32,48,18,54,24,36,20,44,16,40,24,36,24,56,16,60,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Side23at6Band0 : Band 8 := ⟨6,16,(-24),(-14),#[5,17,53],{59,29,47,35,23,11,41},#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,512,640,832,832,640,448,0],#[2438,1990,1542,1222,1030,838,0,454],#[1984,1792,1344,896,576,384,192,0]],#[#[0],#[0,512,640,832,832,640,448,0],#[2438,2950,3078,3270,3270,3078,2886,2438,1990,1670,1478,1286,1094,902,454],#[4422,4934,5062,5254,5254,5062,4870,4678,4230,3782,3462,3270,3078,2886,2694,2246,1798,1478,1286,1094,902,454]],3206⟩,⟨#[#[0,320,512,832,832,512,320,0],#[705,0,1363,567,1875,2707,3027,3731],#[0,192,512,832,1280,1856,2304,2880]],#[#[0],#[0,320,512,832,832,512,320,0],#[705,1025,1363,1683,1875,2707,3027,3731,4051,4243,4563,4563,4243,4051,3731],#[705,1025,1363,1683,1985,2707,3027,3731,4051,4243,4563,5011,5587,6035,6611,6931,7123,7443,7443,7123,6931,6611]],3987⟩⟩
private def Side23at6Band1 : Band 8 := ⟨7,48,(-63),(-51),#[6,13,20,27,34,48,55,62],{41},#[8,8,8,8,8,8,0,8,8,8,8,8,8,1,8,8,8,8,8,8,2,8,8,8,8,8,8,3,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,6,8,8,8,8,8,8,7,8],⟨#[#[0,6912,6912,6912,6912,6912,6912,0],#[0,1544,1544,3456,4416,4416,4416,4416],#[0,1544,1544,2120,2120,2120,2120,2120],#[1763,1763,1344,192,0,1056,1763,1763],#[896,896,0,896,896,0,896,896],#[0,6912,6912,6912,6912,6912,6912,0],#[6243,6243,3008,192,0,2976,6243,6243],#[1002,1503,1218,1218,0,1503,1503,1503]],#[#[0],#[0,6912,6912,6912,6912,6912,6912,0],#[0,6912,8456,8456,10368,11328,11328,11328,11328,11328,11328,11328,11328,11328,4416],#[0,6912,8456,10000,10368,11912,12872,12872,13448,13448,13448,13448,13448,13448,13448,13448,13448,13448,13448,13448,13448,6536],#[1763,8675,10219,11763,12131,13675,14635,14635,15211,15211,15211,15211,15211,15211,15211,15211,15211,15211,15211,15211,15211,15211,15211,15211,15211,15211,15211,15211,8299],#[2659,9571,11115,12659,13027,14571,15531,15531,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,16107,9195],#[2659,9571,16483,18027,19571,19939,21483,22443,22443,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,23019,16107,9195],#[8902,15814,22726,24270,25814,26182,27726,28686,28686,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,29262,22350,15438],#[9904,16816,23728,25272,26816,27317,28728,29688,30189,30264,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,30765,23853,16941]],30717⟩,⟨#[#[0,6912,6912,6912,6912,6912,6912,0],#[2752,2752,2085,2752,2560,768,768,0],#[1411,19,0,736,1352,1411,1403,1403],#[3648,3555,2307,0,960,3648,3648,3648],#[896,896,0,896,896,0,896,896],#[0,6912,6912,6912,6912,6912,6912,0],#[7493,7493,3813,0,418,4642,7493,7493],#[2453,2069,1952,0,1952,2336,2453,2069]],#[#[0],#[0,6912,6912,6912,6912,6912,6912,0],#[2752,9664,9664,9664,9664,9664,9664,9664,9664,9664,9472,7680,7680,6912,0],#[4163,11075,11075,11075,11075,11075,11075,11075,11075,11075,11075,11075,11075,11075,11075,11067,11067,10875,9083,9083,8315,1403],#[7811,14723,14723,14723,14723,14723,14723,14723,14723,14723,14723,14723,14723,14723,14723,14723,14723,14723,14723,14723,14723,14723,14715,14715,14523,12731,12731,11963,5051],#[8707,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15619,15611,15611,15419,13627,13627,12859,5947],#[8707,15619,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22531,22523,22523,22331,20539,20539,19771,12859,5947],#[16200,23112,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30024,30016,30016,29824,28032,28032,27264,20352,13440],#[18653,25565,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32477,32469,32469,32277,31893,30485,30101,29333,22421,15509]],32429⟩⟩
private def Side23at6Band2 : Band 8 := ⟨8,32,(-42),(-40),#[7,15,31,39,55,63],{47,23},#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5],⟨#[#[128,128,0,128,128,128,128,128],#[0,1467,1915,2747,3515,3707,3707,3707],#[1573,1573,1472,768,0,1472,1573,1573],#[5693,5693,2522,0,0,3258,5693,5693],#[128,128,0,0,0,128,128,128],#[699,699,699,0,256,699,699,699]],#[#[0],#[128,128,0,128,128,128,128,128],#[128,1595,2043,2875,3643,3835,3835,3835,3835,3835,3835,3835,3835,3835,3835],#[1701,3168,3616,4448,5216,5408,5408,5408,5408,5408,5408,5408,5408,5408,5408,5408,5408,5408,5408,5408,5408,5408],#[7394,8861,9309,10141,10909,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101,11101],#[7522,8989,9437,10269,11037,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229,11229],#[8221,9688,10136,10968,11736,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928,11928]],11928⟩,⟨#[#[128,128,0,128,128,0,128,128],#[4032,4032,4032,4000,3232,1755,864,0],#[1568,1568,1568,0,485,1568,1280,1568],#[5640,5419,3461,101,0,3461,5640,5640],#[128,128,0,0,0,0,128,128],#[1083,1083,1083,256,0,1083,827,1083]],#[#[0],#[128,128,0,128,128,0,128,128],#[4160,4160,4160,4160,4160,4160,4160,4160,4160,4160,4128,3360,1883,992,128],#[5728,5728,5728,5728,5728,5728,5728,5728,5728,5728,5728,5728,5728,5728,5728,5728,5728,5696,4928,3451,2560,1696],#[11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11368,11336,10568,9091,8200,7336],#[11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11496,11464,10696,9219,8328,7464],#[12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12579,12547,11779,10302,9411,8547]],12579⟩⟩
private def Side23at6Band3 : Band 8 := ⟨9,48,(-35),(-49),#[8,17,26,44,53,62],{35},#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6],⟨#[#[0,1152,1139,883,883,1139,1152,0],#[1190,1018,1004,991,799,1562,410,0],#[376,761,370,576,0,748,1133,1185],#[1749,1699,1536,0,0,1723,2173,2123],#[4501,4303,2214,256,0,2874,4925,4727],#[846,1614,1416,0,1218,1602,1654,2038]],#[#[0],#[0,1152,1139,883,883,1139,1152,0],#[1190,2342,2329,2157,2143,2329,2714,2701,2445,2445,2701,2714,1562,1152,0],#[1566,2718,3103,3090,2918,2905,3090,3475,3527,3514,3342,3462,3847,3899,3886,3630,3834,3886,3899,2747,2337,1185],#[3315,4467,4852,4839,4789,4654,4839,5224,5276,5263,5213,5211,5596,5648,5700,5687,5637,5635,6020,6072,6059,6009,6007,6059,6072,6022,4870,4460,3308],#[7816,8968,9353,9340,9290,9155,9340,9725,9777,9764,9714,9712,10097,10149,10201,10188,10138,10136,10521,10573,10625,10612,10562,10560,10945,10997,10984,10934,10932,10984,10997,10947,10749,9597,9187,8035],#[8662,9814,10582,10967,10954,10904,10769,10955,11339,11391,11378,11328,11327,11711,11763,11815,11802,11752,11751,12135,12187,12239,12226,12176,12175,12559,12611,12663,12650,12600,12599,12983,13035,13022,12972,12970,13022,13035,12985,12787,11635,11225,10073]],11704⟩,⟨#[#[0,1152,1139,883,896,1139,1152,0],#[924,911,1180,924,0,768,210,967],#[816,1001,789,576,0,602,788,397],#[2064,1733,1824,0,0,1850,1090,1744],#[4842,5119,3135,282,0,3136,4084,4919],#[2576,2192,1808,1808,0,2363,2376,2256]],#[#[0],#[0,1152,1139,883,896,1139,1152,0],#[924,2076,2063,2332,2319,2063,2076,2319,2332,2106,1907,1920,2106,2119,967],#[1740,2892,3077,3148,3333,3320,3108,3135,3320,3333,3121,2908,2922,3107,3120,2908,2695,2708,2894,2907,2516,1364],#[3804,4956,5141,5212,5397,5384,5172,5199,5384,5397,5185,5157,5064,5171,5184,5064,5077,4865,4958,4971,4851,4864,4652,4744,4757,4638,4651,4260,3108],#[8646,9798,10075,10260,10331,10516,10503,10291,10318,10503,10516,10316,10303,10183,10290,10303,10316,10196,10076,10077,10090,10103,9983,9996,9863,9877,9890,9770,9783,9571,9663,9676,9557,9570,9179,8027],#[11222,12374,12651,12836,12907,13092,13079,12867,12894,13079,13092,12892,12879,12759,12866,12879,12892,12772,12679,12653,12666,12679,12692,12572,12452,12453,12466,12479,12359,12372,12252,12253,12266,12146,12159,12039,12039,12052,11933,11946,11826,11435,10283]],12405⟩⟩
private def Side23at6Band4 : Band 8 := ⟨10,32,(-28),(-28),#[9,19,39,49],{59,29},#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[1179,1152,0,1152,1152,1152,576,1179],#[347,320,448,0,0,1211,256,1211],#[0,128,0,27,27,27,27,0],#[1056,928,955,0,0,955,352,923]],#[#[0],#[1179,1152,0,1152,1152,1152,576,1179],#[1526,1499,1627,1600,1499,2390,2363,2390,2363,2363,2363,2363,2390,1787,2390],#[1526,1654,1627,1755,1728,2390,2518,2491,2518,2491,2491,2491,2491,2518,2390,2518,2417,2417,2417,2417,2417,2390],#[2582,2710,2683,2811,2784,3446,3574,3547,3574,3547,3547,3547,3547,3574,3446,3574,3473,3473,3473,3473,3473,3446,3441,3372,3372,3372,3345,3340,3313]],3446⟩,⟨#[#[576,576,0,550,550,0,576,576],#[1211,166,1312,0,0,1339,379,1211],#[128,128,0,0,102,27,27,128],#[1184,251,1056,0,0,1083,251,923]],#[#[0],#[576,576,0,550,550,0,576,576],#[1787,1787,1888,1888,1761,1915,1915,1787,1889,1889,1761,1915,1915,1787,1787],#[1915,1915,2016,2016,2016,2043,2043,2043,2017,2017,2017,2043,2043,2043,1916,2017,2017,1942,2043,2043,1915,1915],#[3099,3099,3200,3200,3200,3227,3227,3227,3201,3201,3201,3227,3227,3227,3100,3201,3201,3126,3227,3227,3100,3100,3025,3126,3126,2998,2998,2838,2838]],3100⟩⟩
private def Side23at6Band5 : Band 8 := ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5],⟨#[#[0,7680,7936,7936,7936,7936,7680,0],#[896,896,0,896,896,896,896,896],#[0,384,384,384,384,384,384,0],#[576,0,576,576,576,576,0,576],#[384,384,0,384,384,0,384,384]],#[#[0],#[0,7680,7936,7936,7936,7936,7680,0],#[896,8576,8832,8832,8832,8832,8832,8832,8832,8832,8832,8832,8832,8576,896],#[896,8576,8960,9216,9216,9216,9216,9216,9216,9216,9216,9216,9216,9216,9216,9216,9216,9216,9216,8960,8576,896],#[1472,9152,9536,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9792,9536,9152,1472],#[1856,9536,9920,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,10176,9920,9536,1856]],10096⟩,⟨#[#[0,7680,7936,7936,7936,7936,7680,0],#[320,320,0,320,320,0,320,320],#[0,384,384,384,384,384,384,0],#[27,27,0,27,27,27,27,27],#[384,384,0,384,384,0,384,384]],#[#[0],#[0,7680,7936,7936,7936,7936,7680,0],#[320,8000,8256,8256,8256,8256,8256,8256,8256,8256,8256,8256,8256,8000,320],#[320,8000,8384,8640,8640,8640,8640,8640,8640,8640,8640,8640,8640,8640,8640,8640,8640,8640,8640,8384,8000,320],#[347,8027,8411,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8667,8411,8027,347],#[731,8411,8795,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,9051,8795,8411,731]],8971⟩⟩
private def Side23at6Band6 : Band 8 := ⟨12,32,(-3),(-5),#[],{59,47,35,23,11},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],(-288)⟩,⟨#[],#[#[0]],(-800)⟩⟩
private def Side23at6Band7 : Band 8 := ⟨13,96,(-28),(-28),#[12,25,38,51],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[0,8064,8448,8448,8448,8448,8064,0],#[960,960,0,1024,1024,1024,1024,1024],#[0,384,384,128,128,384,384,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,8064,8448,8448,8448,8448,8064,0],#[960,9024,9408,9408,9408,9472,9472,9472,9472,9472,9472,9472,9472,9088,1024],#[960,9024,9408,9792,9792,9792,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9472,9088,1024],#[960,9024,9408,9792,9792,9792,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9856,9472,9088,1024]],9856⟩,⟨#[#[0,8064,8448,8448,8448,8448,8064,0],#[576,576,0,640,640,0,512,640],#[0,384,384,128,128,384,384,0],#[512,128,485,512,512,512,0,512]],#[#[0],#[0,8064,8448,8448,8448,8448,8064,0],#[576,8640,9024,9024,9024,9088,9088,9088,9088,9088,9088,9088,9088,8704,640],#[576,8640,9024,9408,9408,9408,9472,9472,9472,9472,9472,9472,9472,9472,9472,9472,9472,9472,9472,9088,8704,640],#[1088,9152,9536,9920,9920,9920,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9600,9216,1152]],9984⟩⟩
private def Side23at6Band8 : Band 8 := ⟨14,48,(-28),(-16),#[13,27,55],{41},#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3],⟨#[#[4672,3896,3136,2176,1216,0,448,256],#[4416,4224,3264,1920,960,384,192,0],#[4416,4224,2880,1920,960,384,192,0]],#[#[0],#[4672,3896,3136,2176,1216,0,448,256],#[9088,8896,8120,7360,6400,5440,4864,4672,4480,3520,2176,1216,640,448,256],#[13504,13312,13120,12344,11584,10624,9664,9088,8896,8704,7744,6400,5440,4864,4672,4480,3520,2176,1216,640,448,256]],4672⟩,⟨#[#[0,192,384,960,1152,1728,2176,2752],#[0,192,384,960,1152,1984,2176,2752],#[0,192,384,960,1152,1728,2176,2752]],#[#[0],#[0,192,384,960,1152,1728,2176,2752],#[0,192,384,960,1152,1984,2176,2752,2944,3136,3712,4160,4736,4928,5504],#[0,192,384,960,1152,1984,2176,2752,2944,3136,3712,4160,4736,4928,5504,5696,5888,6464,6912,7488,7680,8256]],2944⟩⟩
private def Side23at6Band9 : Band 8 := ⟨15,64,(-14),(-14),#[14,44],{59,29},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[507,763,443,1019,1019,443,187,0],#[1019,832,256,0,0,256,256,512]],#[#[0],#[507,763,443,1019,1019,443,187,0],#[1526,1782,1595,2038,2038,1851,1275,1019,1275,1275,1531,1531,955,699,512]],1019⟩,⟨#[#[128,384,411,1019,1019,437,256,0],#[1019,763,256,0,0,256,635,891]],#[#[0],#[128,384,411,1019,1019,437,256,0],#[1147,1403,1430,2038,2038,1782,1275,1019,1275,1654,1910,1910,1328,1147,891]],1019⟩⟩
private def Side23at6Band10 : Band 8 := ⟨16,64,(-28),(-14),#[15,31,63],{47},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[#[3840,3072,2816,2048,1280,1024,256,0],#[3840,3072,2816,2048,1280,1024,256,0],#[3840,3072,2816,2048,1280,1024,256,0]],#[#[0],#[3840,3072,2816,2048,1280,1024,256,0],#[7680,6912,6656,5888,5632,4864,4096,3840,3072,2816,2048,1280,1024,256,0],#[11520,10752,10496,9728,9472,8704,8448,7680,6912,6656,5888,5632,4864,4096,3840,3072,2816,2048,1280,1024,256,0]],3840⟩,⟨#[#[0,256,864,1120,1888,3168,3424,4032],#[0,256,864,1120,1888,3168,3424,4032],#[0,256,864,1120,1888,3168,3424,4032]],#[#[0],#[0,256,864,1120,1888,3168,3424,4032],#[0,256,864,1120,1888,3168,3424,4032,4288,5056,6336,6592,7200,7456,8064],#[0,256,864,1120,1888,3168,3424,4032,4288,5056,6336,6592,7200,7456,8224,9504,9760,10368,10624,11232,11488,12096]],4032⟩⟩
private def Side23at6Band11 : Band 8 := ⟨17,128,(-21),(-21),#[16,33,50],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,8064,8448,8448,8448,8448,8064,0],#[0,1920,1920,1920,1920,1920,1920,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,8064,8448,8448,8448,8448,8064,0],#[0,8064,9984,10368,10368,10368,10368,10368,10368,10368,10368,10368,9984,8064,0],#[0,8064,9984,10368,10368,10368,10368,10368,10368,10368,10368,10368,10368,10368,10368,10368,10368,10368,10368,9984,8064,0]],10240⟩,⟨#[#[0,8064,8448,8448,8448,8448,8064,0],#[0,1920,1920,1920,1920,1920,1920,0],#[0,640,640,0,0,640,640,0]],#[#[0],#[0,8064,8448,8448,8448,8448,8064,0],#[0,8064,9984,10368,10368,10368,10368,10368,10368,10368,10368,10368,9984,8064,0],#[0,8064,9984,10624,11008,11008,11008,11008,11008,11008,11008,11008,11008,11008,11008,11008,11008,11008,10624,9984,8064,0]],10880⟩⟩
private def Side23at6Band12 : Band 8 := ⟨18,48,(-7),(-21),#[17,53],{35},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,0,102,102,486,1254,2022,3174],#[0,768,768,870,870,1254,2022,3174]],#[#[0],#[0,0,102,102,486,1254,2022,3174],#[0,768,768,870,870,1254,2022,3174,3942,3942,4044,4044,4428,5196,6348]],822⟩,⟨#[#[4335,3183,2415,1894,1510,1510,768,0],#[4195,3183,2415,1647,905,521,521,0]],#[#[0],#[4335,3183,2415,1894,1510,1510,768,0],#[8530,7518,6750,6089,5705,5705,4963,4335,3183,2415,2031,2031,1510,768,0]],1983⟩⟩
private def Side23at6Band13 : Band 8 := ⟨19,144,(-21),(-21),#[18,37,56],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3],⟨#[#[0,6912,6912,6912,6912,6912,6912,0],#[0,1152,1152,1152,1152,1152,1152,0],#[128,128,128,128,128,0,128,128]],#[#[0],#[0,6912,6912,6912,6912,6912,6912,0],#[0,6912,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,6912,0],#[128,7040,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,7040,128]],8048⟩,⟨#[#[0,6912,6912,6912,6912,6912,6912,0],#[0,1152,1152,1152,1152,1152,1152,0],#[128,128,0,128,128,0,128,128]],#[#[0],#[0,6912,6912,6912,6912,6912,6912,0],#[0,6912,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,8064,6912,0],#[128,7040,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,8192,7040,128]],8048⟩⟩
private def Side23at6Band14 : Band 8 := ⟨20,64,(-21),(-21),#[19,39],{59},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[3072,1536,512,0,0,512,1024,2048],#[3072,1536,512,0,0,512,1536,2048]],#[#[0],#[3072,1536,512,0,0,512,1024,2048],#[6144,4608,3584,3072,3072,3584,4608,5120,3584,2560,2048,2048,2560,3584,4096]],1984⟩,⟨#[#[3072,1536,512,0,0,512,1024,2048],#[3072,1536,512,0,0,512,1536,2048]],#[#[0],#[3072,1536,512,0,0,512,1024,2048],#[6144,4608,3584,3072,3072,3584,4608,5120,3584,2560,2048,2048,2560,3584,4096]],1984⟩⟩
private def Side23at6Band15 : Band 8 := ⟨21,96,(-21),(-9),#[20,62],{41},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2],⟨#[#[4608,2112,768,0,0,192,960,2355],#[4608,2304,768,0,0,732,2163,2355]],#[#[0],#[4608,2112,768,0,0,192,960,2355],#[9216,6912,5376,4608,4608,5340,6771,6963,4659,3123,2355,2355,3123,4518,4710]],2259⟩,⟨#[#[2296,2152,1384,616,0,0,768,2304],#[2296,1680,912,144,0,0,768,2304]],#[#[0],#[2296,2152,1384,616,0,0,768,2304],#[4592,4448,3832,3064,2296,2296,3064,4600,4456,3688,2920,2304,2304,3072,4608]],2200⟩⟩
private def Side23at6Band16 : Band 8 := ⟨22,80,(-14),(-14),#[21,43],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[256,576,576,896,896,320,0,256],#[640,896,320,0,0,320,320,640]],#[#[0],#[256,576,576,896,896,320,0,256],#[896,1216,1472,1536,1792,1792,1216,896,1216,1216,1536,1536,960,640,896]],896⟩,⟨#[#[0,320,320,640,640,320,320,0],#[640,320,320,0,0,320,320,640]],#[#[0],#[0,320,320,640,640,320,320,0],#[640,960,960,1280,1280,960,960,640,960,960,1280,1280,960,960,640]],640⟩⟩
private def Side23at6Band17 : Band 8 := ⟨23,176,(-14),(-14),#[22,45],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[9728,9024,9728,9984,9984,9728,9024,0],#[0,2688,1984,1728,1728,1984,2688,1984]],#[#[0],#[9728,9024,9728,9984,9984,9728,9024,0],#[9728,12416,11712,12416,12672,12672,12416,11712,12416,12672,12672,12416,11712,11008,1984]],11712⟩,⟨#[#[0,8832,9728,9984,9984,9728,9024,0],#[0,2688,1984,1728,1728,1984,2688,0]],#[#[0],#[0,8832,9728,9984,9984,9728,9024,0],#[0,8832,11520,12416,12672,12672,12416,11712,12416,12672,12672,12416,11712,9024,0]],11712⟩⟩
private def Side23at6Band18 : Band 8 := ⟨24,64,0,2,#[],{47,23},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],0⟩,⟨#[],#[#[0]],(-256)⟩⟩
private def Side23at6Band19 : Band 8 := ⟨25,160,(-14),(-14),#[24,49],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,640,1280,1024,1024,1280,640,0],#[1280,640,0,256,256,0,640,1280]],#[#[0],#[0,640,1280,1024,1024,1280,640,0],#[1280,1920,2560,2304,2304,2560,1920,1280,1920,2560,2304,2304,2560,1920,1280]],1280⟩,⟨#[#[0,640,1280,1024,1024,1280,640,0],#[1280,640,0,256,256,0,640,1280]],#[#[0],#[0,640,1280,1024,1024,1280,640,0],#[1280,1920,2560,2304,2304,2560,1920,1280,1920,2560,2304,2304,2560,1920,1280]],1280⟩⟩
private def Side23at6Band20 : Band 8 := ⟨26,96,(-14),(-14),#[25,51],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[192,576,384,768,768,384,0,128],#[640,768,384,0,0,384,192,576]],#[#[0],#[192,576,384,768,768,384,0,128],#[832,1216,1344,1408,1536,1536,1152,768,1152,1152,1344,1344,960,576,704]],768⟩,⟨#[#[64,320,256,640,640,256,384,0],#[640,192,384,0,0,384,320,576]],#[#[0],#[64,320,256,640,640,256,384,0],#[704,960,896,1280,1280,1024,1024,640,1024,1024,1216,1216,832,960,576]],640⟩⟩
private def Side23at6Band21 : Band 8 := ⟨27,144,(-14),(-14),#[26,53],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[948,1524,2100,2676,3252,1723,576,0],#[3252,2105,576,0,576,1152,1728,2304]],#[#[0],#[948,1524,2100,2676,3252,1723,576,0],#[4200,4776,5352,5928,6504,5357,3828,3252,3828,4404,4980,5556,4027,2880,2304]],3252⟩,⟨#[#[0,576,1152,2101,2677,1365,789,213],#[2464,1888,576,0,576,1152,2101,2677]],#[#[0],#[0,576,1152,2101,2677,1365,789,213],#[2464,3040,3616,4565,5141,4565,3253,2677,3253,4202,4778,5354,4042,3466,2890]],2677⟩⟩
private def Side23at6Band22 : Band 8 := ⟨28,96,(-14),(-14),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2],⟨#[#[0,256,640,1792,2944,4571,4187,4443],#[128,384,0,384,1536,3163,4315,4571]],#[#[0],#[0,256,640,1792,2944,4571,4187,4443],#[128,384,768,1920,3072,4699,4955,4571,4955,6107,7734,8886,9142,8758,9014]],4571⟩,⟨#[#[3776,3392,3776,3165,2013,861,384,0],#[3776,3299,2147,995,384,0,384,0]],#[#[0],#[3776,3392,3776,3165,2013,861,384,0],#[7552,7168,7552,7075,6464,5312,4160,3776,4160,3776,3165,2013,861,384,0]],3776⟩⟩
private def Side23at6Band23 : Band 8 := ⟨29,224,(-14),(-14),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2],⟨#[#[5632,6528,7424,7936,7936,7424,6528,0],#[1024,1408,512,0,0,512,1408,2304]],#[#[0],#[5632,6528,7424,7936,7936,7424,6528,0],#[6656,7552,8448,8960,9344,9344,8832,7936,8832,9728,10240,10240,9728,8832,2304]],7936⟩,⟨#[#[0,6528,7424,7936,7936,7424,6528,0],#[2304,1408,512,0,0,512,1408,1024]],#[#[0],#[0,6528,7424,7936,7936,7424,6528,0],#[2304,8832,9728,10240,10240,9728,8832,7936,8832,9344,9344,8960,8448,7552,1024]],7936⟩⟩
private def Side23at6Band24 : Band 8 := ⟨31,240,(-14),(-14),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2],⟨#[#[4800,5760,6720,7488,7488,6720,5760,0],#[2112,1728,768,0,0,768,1728,2688]],#[#[0],#[4800,5760,6720,7488,7488,6720,5760,0],#[6912,7872,8832,9600,9600,9216,8448,7488,8448,9408,10176,10176,9408,8448,2688]],7488⟩,⟨#[#[0,5760,6528,7488,7488,6720,5760,0],#[2688,1728,768,0,0,960,1728,2112]],#[#[0],#[0,5760,6528,7488,7488,6720,5760,0],#[2688,8448,9216,10176,10176,9408,8448,7488,8448,9216,9600,9600,8832,7872,2112]],7488⟩⟩
private def Side23at6Band25 : Band 8 := ⟨32,128,(-14),(-14),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1],⟨#[#[0,480,611,1123,2659,3165,3195,3707],#[0,512,542,1048,1560,3096,3227,3707]],#[#[0],#[0,480,611,1123,2659,3165,3195,3707],#[0,512,992,1123,2659,3171,3677,3707,4219,5755,6261,6392,6872,6934,7414]],3707⟩,⟨#[#[5056,4163,3651,3139,1885,1373,512,0],#[5056,4195,3683,2429,1917,1405,512,0]],#[#[0],#[5056,4163,3651,3139,1885,1373,512,0],#[10112,9251,8739,8195,7334,6822,5568,5056,4544,3683,3139,1917,1405,512,0]],5056⟩⟩
private def data : Array (Band 8) := #[Side23at6Band0,Side23at6Band1,Side23at6Band2,Side23at6Band3,Side23at6Band4,Side23at6Band5,Side23at6Band6,Side23at6Band7,Side23at6Band8,Side23at6Band9,Side23at6Band10,Side23at6Band11,Side23at6Band12,Side23at6Band13,Side23at6Band14,Side23at6Band15,Side23at6Band16,Side23at6Band17,Side23at6Band18,Side23at6Band19,Side23at6Band20,Side23at6Band21,Side23at6Band22,Side23at6Band23,Side23at6Band24,Side23at6Band25]
private def bank (j : J) := data[j.val]?.getD Side23at6Band0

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
private theorem trueData : ∀ j, (bank j).accurate pins 8 := by decide +kernel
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item25 : (bank 25).verify = true := by decide +kernel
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
  · exact item25

private def test := oneRow pins free more 8 W R row col bank menu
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
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 8 * parityCharge 8 (bank j).d)) -
      8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137609:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (2,7)) (h41 : q 41 = (0,6))  :
    siteScore q ≤ 137609 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (0,6) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end BranchEightLedger.Dual.Side23at6

namespace BranchEightLedger.Dual.Side23at55
open Finset


private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
def ix (s : S) := 8*s.1.val + s.2.val
private def rows : Array ℤ := #[(-61568),(-59008),(-58208),(-54784),(-57728),(-48864),(-70944),(-47104),(-53120),(-45618),(-73568),97440,(-74880),(-48487),(-37550),(-43015),(-74880),(-29885),(-70944),(-24768),(-37831),(-46546),(-78016),152736,(-51200),(-46386),(-41920),(-28497),(-65408),217952,(-64192),(-30748),(-48960),(-55552),(-45904),211680,(-61568),(-52384),(-49504),(-18062),(-61568),161024,(-61568),(-32878),(-22421),(-56960),(-61568),227360,(-70944),(-30343),(-50272),(-32256),(-61568),(-21023),(-46560),(-17810),(-47104),(-51200),(-61568),277536,(-61568),(-50688),(-22624),(-29802)]
private def cols : Array ℤ := #[0,152619,123456,111104,111104,123456,152306,0,151851,111168,90624,81408,81408,90624,111104,152491,123456,90624,73856,66688,66688,73856,90624,0,111104,81408,66688,62592,62592,66688,81408,111104,111104,81408,66688,62592,62592,66688,81408,111104,123456,90624,73856,66688,66688,73856,90624,124025,153131,111438,90624,81408,81408,90624,111374,0,0,0,123584,111104,111104,123584,152434,0]
private def weights : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
private def rs : Array ℤ := #[98,74,58,50,50,58,74,98,74,50,34,26,26,34,50,74,58,34,18,10,10,18,34,58,50,26,10,2,2,10,26,50,50,26,10,2,2,10,26,50,58,34,18,10,10,18,34,58,74,50,34,26,26,34,50,74,98,74,58,50,50,58,74,98]
private def coeff : Array ℕ := #[0,64,32,42,32,48,20,54,32,42,24,50,20,48,24,32,32,48,18,54,24,36,20,44,16,40,24,36,24,56,16,60,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,7),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Side23at55Band0 : Band 8 := ⟨6,16,(-12),(-12),#[5,17,53],{59,29,47,35,23,11,41},#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,576,896,960,960,896,960,0],#[420,0,356,420,43,548,420,1060],#[0,64,0,0,64,128,320,640]],#[#[0],#[0,576,896,960,960,896,960,0],#[420,996,1316,1380,1380,1316,1380,1444,1636,1956,2020,2020,1956,2020,1060],#[420,996,1316,1380,1444,1444,1380,1444,1636,1956,2020,2084,2084,2020,2084,2276,2596,2660,2660,2596,2660,1700]],1380⟩,⟨#[#[0,320,640,960,960,640,384,0],#[0,320,640,960,1280,2311,3015,3719],#[0,320,640,1088,1664,2368,3072,3719]],#[#[0],#[0,320,640,960,960,640,384,0],#[0,320,640,960,1280,2311,3015,3719,4039,4359,4679,4679,4359,4103,3719],#[0,320,640,1088,1664,2368,3072,3719,4039,4359,4807,5383,6087,6791,7438,7758,8078,8398,8398,8078,7822,7438]],3783⟩⟩
private def Side23at55Band1 : Band 8 := ⟨7,48,(-51),(-49),#[6,13,20,27,34,48,55,62],{41},#[8,8,8,8,8,8,0,8,8,8,8,8,8,1,8,8,8,8,8,8,2,8,8,8,8,8,8,3,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,6,8,8,8,8,8,8,7,8],⟨#[#[0,7040,7040,7040,7040,7040,7040,0],#[2454,2468,2383,2383,2191,399,399,0],#[711,185,0,576,576,711,626,455],#[2524,2524,946,0,533,2524,2524,2524],#[704,704,0,704,704,0,433,704],#[0,7040,7040,7040,7040,7040,7040,0],#[6699,6699,2688,0,854,4381,6699,6699],#[2631,2610,2226,0,569,2610,2631,2247]],#[#[0],#[0,7040,7040,7040,7040,7040,7040,0],#[2454,9494,9508,9508,9508,9508,9508,9508,9423,9423,9231,7439,7439,7040,0],#[3165,10205,10219,10219,10219,10219,10219,10219,10219,10219,10219,10219,10219,10134,10134,10049,9878,9686,8065,7894,7495,455],#[5689,12729,12743,12743,12743,12743,12743,12743,12743,12743,12743,12743,12743,12743,12743,12743,12743,12743,12743,12743,12658,12658,12573,12402,12210,10589,10418,10019,2979],#[6393,13433,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13447,13362,13362,13277,13106,12914,11293,11122,10723,3683],#[6393,13433,20473,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20487,20402,20402,20317,20146,19954,18333,18162,17763,10723,3683],#[13092,20132,27172,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27186,27101,27101,27016,26845,26653,25032,24861,24462,17422,10382],#[15723,22763,29803,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29817,29732,29732,29647,29476,29284,28900,27492,27108,26709,19669,12629]],29769⟩,⟨#[#[0,7040,7040,7040,7040,7040,7040,0],#[3385,3385,2247,2887,2311,519,519,0],#[2311,2141,2069,2311,2311,1735,1102,0],#[3286,3286,2432,0,576,2887,3286,2788],#[497,433,0,497,497,0,497,497],#[0,7040,7040,7040,7040,7040,7040,0],#[6542,6542,3463,192,0,3712,6542,6158],#[1678,1678,1600,0,1216,1600,1678,910]],#[#[0],#[0,7040,7040,7040,7040,7040,7040,0],#[3385,10425,10425,10425,10425,10425,10425,10425,9927,9927,9351,7559,7559,7040,0],#[5696,12736,12736,12736,12736,12736,12736,12736,12736,12736,12736,12736,12238,12238,11662,11086,10453,9351,8775,8142,7040,0],#[8982,16022,16022,16022,16022,16022,16022,16022,16022,16022,16022,16022,16022,16022,16022,16022,16022,16022,15524,15524,15026,14450,13874,13241,12139,11563,10930,9828,2788],#[9479,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16519,16021,16021,15523,14947,14371,13738,12636,12060,11427,10325,3285],#[9479,16519,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23559,23061,23061,22563,21987,21411,20778,19676,19100,18467,17365,10325,3285],#[16021,23061,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,30101,29717,29603,29219,28721,28145,27569,26936,25834,25258,24625,23523,16483,9443],#[17699,24739,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31779,31395,31281,30897,30399,29823,29247,28614,27846,26936,26303,25535,24433,17393,10353]],31731⟩⟩
private def Side23at55Band2 : Band 8 := ⟨8,32,(-42),(-40),#[7,15,31,39,55,63],{47,23},#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5],⟨#[#[0,0,0,0,0,0,0,0],#[0,925,1693,3037,3805,4253,4253,4253],#[1344,1344,1344,768,0,1344,434,1344],#[576,1152,1024,896,896,896,0,1152],#[256,256,128,0,0,128,256,256],#[910,910,782,206,391,782,0,910]],#[#[0],#[0,0,0,0,0,0,0,0],#[0,925,1693,3037,3805,4253,4253,4253,4253,4253,4253,4253,4253,4253,4253],#[1344,2269,3037,4381,5149,5597,5597,5597,5597,5597,5597,5597,5597,5597,5597,5597,5597,5597,5597,5597,5597,5597],#[1920,2845,3613,4957,5725,6301,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749,6749],#[2176,3101,3869,5213,5981,6557,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005,7005],#[3086,4011,4779,6123,6891,7467,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915,7915]],7915⟩,⟨#[#[0,0,0,0,0,0,0,0],#[3612,3612,3612,3548,2780,1308,1123,0],#[1600,1074,1600,0,512,1600,1600,1543],#[0,0,0,0,0,0,384,384],#[185,185,114,57,57,57,185,0],#[1088,562,1088,256,0,1088,1088,1031]],#[#[0],#[0,0,0,0,0,0,0,0],#[3612,3612,3612,3612,3612,3612,3612,3612,3612,3612,3548,2780,1308,1123,0],#[5212,5212,5212,5212,5212,5212,5212,5212,5212,5212,5212,5212,5212,5212,5212,5212,5155,5091,4323,2851,2666,1543],#[5212,5212,5212,5212,5212,5212,5596,5596,5596,5596,5596,5596,5596,5596,5596,5596,5596,5596,5596,5596,5596,5596,5596,5539,5475,4707,3235,3050,1927],#[5397,5397,5397,5397,5397,5397,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5781,5724,5660,5475,4707,3235,3050,1927],#[6485,6485,6485,6485,6485,6485,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6869,6812,6755,6691,6506,5738,4266,4081,2958]],6869⟩⟩
private def Side23at55Band3 : Band 8 := ⟨9,48,(-35),(-49),#[8,17,26,44,53,62],{35},#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6],⟨#[#[0,1472,1472,1216,1216,1472,1472,0],#[1586,1586,1586,1209,1586,1728,256,0],#[235,413,0,413,953,1536,1679,1643],#[1799,1799,1344,0,0,1415,790,1942],#[3861,3861,2304,0,476,2787,3861,3605],#[953,917,0,569,569,953,953,953]],#[#[0],#[0,1472,1472,1216,1216,1472,1472,0],#[1586,3058,3058,3058,3058,3058,3200,3200,3058,3058,3200,3200,1728,1472,0],#[1821,3293,3471,3471,3471,4011,4594,4737,4737,4737,4737,4737,4879,4879,4843,4737,4879,4879,4843,3371,3115,1643],#[3620,5092,5270,5270,5270,5810,6393,6536,6536,6536,6536,6536,6678,6678,6679,6679,6679,6679,6679,6821,6821,6785,6679,6821,6821,6785,5313,5057,3585],#[7481,8953,9131,9131,9131,9671,10254,10397,10397,10397,10397,10397,10539,10539,10540,10540,10540,10540,10540,10682,10682,10682,10646,10682,10682,10682,10682,10646,10540,10682,10682,10646,10390,8918,8662,7190],#[8434,9906,10084,10084,10084,10624,11207,11350,11350,11350,11350,11350,11492,11492,11493,11493,11493,11493,11493,11635,11635,11635,11599,11635,11635,11635,11635,11635,11635,11635,11635,11635,11635,11635,11635,11635,11635,11635,11599,11343,9871,9615,8143]],11445⟩,⟨#[#[0,1280,1280,1216,1216,1280,1280,0],#[1088,228,1152,0,64,633,100,633],#[1152,1252,918,733,463,335,733,0],#[2375,1607,1856,0,0,1856,1856,1671],#[5468,5468,3143,263,0,2880,4949,4949],#[2119,1785,1600,1216,0,1600,1600,64]],#[#[0],#[0,1280,1280,1216,1216,1280,1280,0],#[1088,2368,2368,2432,2432,2368,2368,2432,2432,1913,1913,1913,1913,1913,633],#[2240,3520,3620,3620,3684,3684,3620,3620,3684,3684,3350,3165,3165,3165,3165,2831,2646,2646,2646,2646,1913,633],#[4615,5895,5995,5995,6059,6059,5995,5995,6059,6059,5725,5540,5540,5540,5540,5540,5355,5021,5021,5021,5021,4836,4502,4502,4502,4502,4317,3584,2304],#[10083,11363,11463,11463,11527,11527,11527,11463,11527,11527,11527,11193,11008,11008,11008,11008,11008,10823,10489,10489,10489,10489,10489,10304,9970,9970,9970,9970,9785,9451,9451,9451,9451,9266,8533,7253],#[12202,13482,13582,13582,13646,13646,13646,13582,13646,13646,13646,13312,13127,13127,13127,13127,13127,12942,12608,12608,12608,12608,12608,12423,12089,12089,12089,12089,12089,11904,11570,11570,11570,11570,11385,11051,11051,11051,11051,10866,10133,8853,7317]],12041⟩⟩
private def Side23at55Band4 : Band 8 := ⟨10,32,(-28),(-28),#[9,19,39,49],{59,29},#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[960,960,0,960,960,960,690,960],#[448,85,448,0,0,903,14,903],#[5845,5973,2752,0,0,2951,5845,5845],#[903,775,775,0,0,775,647,775]],#[#[0],#[960,960,0,960,960,960,690,960],#[1408,1408,1408,1408,1408,1863,1863,1863,1863,1863,1863,1863,1863,1593,1863],#[7253,7381,7381,7381,7381,7708,7836,7836,7836,7836,7836,7836,7836,7836,7708,7836,7708,7708,7708,7708,7708,7708],#[8156,8284,8284,8284,8284,8611,8739,8739,8739,8739,8739,8739,8739,8739,8611,8739,8611,8611,8611,8611,8611,8611,8611,8483,8483,8483,8483,8483,8483]],8611⟩,⟨#[#[754,690,0,754,754,0,754,754],#[1216,43,1344,0,0,1344,654,1216],#[6030,5966,3392,0,0,3392,5902,6030],#[1344,320,1216,0,0,1216,384,775]],#[#[0],#[754,690,0,754,754,0,754,754],#[1970,1906,2098,2034,1970,2098,2098,1970,2098,2098,1970,2098,2098,1970,1970],#[8000,7936,8128,8064,8000,8128,8128,8064,8128,8128,8064,8128,8128,8128,8000,8128,8128,8000,8128,8128,8000,8000],#[9344,9280,9472,9408,9344,9472,9472,9408,9472,9472,9408,9472,9472,9472,9344,9472,9472,9344,9472,9472,9344,9344,9216,9344,9344,9216,9216,8775,8775]],9344⟩⟩
private def Side23at55Band5 : Band 8 := ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5],⟨#[#[0,7808,8064,8064,8064,8064,7808,0],#[704,704,0,704,704,0,704,704],#[0,256,256,256,256,256,256,0],#[334,0,334,334,334,334,0,334],#[192,192,0,192,192,0,0,192]],#[#[0],#[0,7808,8064,8064,8064,8064,7808,0],#[704,8512,8768,8768,8768,8768,8768,8768,8768,8768,8768,8768,8768,8512,704],#[704,8512,8768,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,9024,8768,8512,704],#[1038,8846,9102,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9358,9102,8846,1038],#[1230,9038,9294,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9550,9294,9038,1230]],9470⟩,⟨#[#[0,7808,8064,8064,8064,8064,7808,0],#[498,498,0,498,498,0,498,498],#[0,512,512,256,256,512,512,0],#[0,0,0,0,0,0,0,0],#[64,0,0,64,64,0,64,64]],#[#[0],#[0,7808,8064,8064,8064,8064,7808,0],#[498,8306,8562,8562,8562,8562,8562,8562,8562,8562,8562,8562,8562,8306,498],#[498,8306,8818,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,8818,8306,498],#[498,8306,8818,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,9074,8818,8306,498],#[562,8370,8882,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,9138,8882,8370,562]],9058⟩⟩
private def Side23at55Band6 : Band 8 := ⟨12,32,(-3),(-5),#[],{59,47,35,23,11},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],(-288)⟩,⟨#[],#[#[0]],(-800)⟩⟩
private def Side23at55Band7 : Band 8 := ⟨13,96,(-28),(-28),#[12,25,38,51],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[0,8192,8576,8576,8576,8576,8192,0],#[960,960,0,960,960,0,960,960],#[0,384,384,0,0,384,384,0],#[64,64,64,0,0,64,50,64]],#[#[0],#[0,8192,8576,8576,8576,8576,8192,0],#[960,9152,9536,9536,9536,9536,9536,9536,9536,9536,9536,9536,9536,9152,960],#[960,9152,9536,9920,9920,9920,9920,9920,9920,9920,9920,9920,9920,9920,9920,9920,9920,9920,9920,9536,9152,960],#[1024,9216,9600,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9984,9600,9216,1024]],9984⟩,⟨#[#[0,8192,8576,8576,8576,8576,8192,0],#[754,754,0,754,754,0,754,754],#[0,384,384,0,0,384,384,0],#[384,0,384,320,320,384,0,384]],#[#[0],#[0,8192,8576,8576,8576,8576,8192,0],#[754,8946,9330,9330,9330,9330,9330,9330,9330,9330,9330,9330,9330,8946,754],#[754,8946,9330,9714,9714,9714,9714,9714,9714,9714,9714,9714,9714,9714,9714,9714,9714,9714,9714,9330,8946,754],#[1138,9330,9714,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,10098,9714,9330,1138]],10098⟩⟩
private def Side23at55Band8 : Band 8 := ⟨14,48,(-16),(-14),#[13,27,55],{41},#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3],⟨#[#[682,874,0,1216,1408,1984,2673,3136],#[0,192,341,533,1152,2112,2261,2453],#[0,192,341,533,725,1301,2261,2453]],#[#[0],#[682,874,0,1216,1408,1984,2673,3136],#[682,874,1066,1216,1834,2794,2986,3136,3328,3520,4096,4785,5248,5397,5589],#[682,874,1066,1258,1834,2794,2986,3178,3328,3520,4096,5055,5248,5440,5589,5781,6357,7046,7509,7701,7850,8042]],3328⟩,⟨#[#[0,192,384,960,1536,2112,3193,3385],#[0,192,384,960,1536,2617,3193,3385],#[0,192,121,313,889,1849,3193,3385]],#[#[0],#[0,192,384,960,1536,2112,3193,3385],#[0,192,384,960,1536,2617,3193,3385,3577,4153,4729,5810,6386,6578,6770],#[0,192,384,960,1536,2617,3193,3385,3577,4153,4729,5810,6386,6578,6770,7346,7922,9003,9579,9771,9963,10155]],3385⟩⟩
private def Side23at55Band9 : Band 8 := ⟨15,64,(-14),(-14),#[14,44],{59,29},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[270,526,398,846,846,398,256,0],#[846,590,256,0,0,256,320,576]],#[#[0],#[270,526,398,846,846,398,256,0],#[1116,1372,1244,1692,1692,1436,1102,846,1102,1166,1422,1422,974,832,576]],846⟩,⟨#[#[0,256,271,847,847,271,320,0],#[783,527,256,0,0,256,591,847]],#[#[0],#[0,256,271,847,847,271,320,0],#[783,1039,1054,1630,1630,1374,1103,847,1103,1438,1694,1694,1118,1167,847]],847⟩⟩
private def Side23at55Band10 : Band 8 := ⟨16,64,(-28),(-14),#[15,31,63],{47},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[#[4380,3854,3342,2062,1294,782,256,0],#[4380,3854,3342,2062,1294,782,256,0],#[4380,3854,3342,2062,1294,782,256,0]],#[#[0],#[4380,3854,3342,2062,1294,782,256,0],#[8760,8234,7722,7196,6684,5404,4636,4380,3854,3342,2062,1294,782,256,0],#[13140,12614,12102,11576,11064,10538,10026,8760,8234,7722,7196,6684,5404,4636,4380,3854,3342,2062,1294,782,256,0]],4380⟩,⟨#[#[0,256,655,911,1679,2959,2809,3613],#[0,256,654,910,1678,2958,3214,3612],#[0,256,654,910,1678,2958,3214,3612]],#[#[0],#[0,256,655,911,1679,2959,2809,3613],#[0,256,655,911,1679,2959,3215,3613,3869,4637,5917,6173,6571,6827,7225],#[0,256,655,911,1679,2959,3215,3613,3869,4637,5917,6173,6571,6827,7595,8875,9131,9529,9785,10183,10439,10837]],3613⟩⟩
private def Side23at55Band11 : Band 8 := ⟨17,128,(-21),(-21),#[16,33,50],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,8192,8576,8576,8576,8576,8192,0],#[0,2048,2048,2048,2048,2048,2048,0],#[0,768,768,768,768,768,768,0]],#[#[0],#[0,8192,8576,8576,8576,8576,8192,0],#[0,8192,10240,10624,10624,10624,10624,10624,10624,10624,10624,10624,10240,8192,0],#[0,8192,10240,11008,11392,11392,11392,11392,11392,11392,11392,11392,11392,11392,11392,11392,11392,11392,11008,10240,8192,0]],11264⟩,⟨#[#[0,8192,8576,8576,8576,8576,8192,0],#[0,2048,2048,2048,2048,2048,2048,0],#[0,768,768,768,768,768,768,0]],#[#[0],#[0,8192,8576,8576,8576,8576,8192,0],#[0,8192,10240,10624,10624,10624,10624,10624,10624,10624,10624,10624,10240,8192,0],#[0,8192,10240,11008,11392,11392,11392,11392,11392,11392,11392,11392,11392,11392,11392,11392,11392,11392,11008,10240,8192,0]],11264⟩⟩
private def Side23at55Band12 : Band 8 := ⟨18,48,(-7),(-21),#[17,53],{35},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[1280,512,128,0,0,384,1152,2304],#[1280,1152,384,0,0,384,1152,2304]],#[#[0],#[1280,512,128,0,0,384,1152,2304],#[2560,2432,1664,1280,1280,1664,2432,3584,3456,2688,2304,2304,2688,3456,4608]],1232⟩,⟨#[#[4423,3271,2503,1735,1351,1351,768,0],#[4423,3271,2503,1735,1152,768,768,0]],#[#[0],#[4423,3271,2503,1735,1351,1351,768,0],#[8846,7694,6926,6158,5774,5774,5191,4423,3271,2503,2119,2119,1536,768,0]],2071⟩⟩
private def Side23at55Band13 : Band 8 := ⟨19,144,(-21),(-21),#[18,37,56],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3],⟨#[#[0,7040,7040,7040,7040,7040,7040,0],#[0,1280,1280,1280,1280,1280,1280,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,7040,7040,7040,7040,7040,7040,0],#[0,7040,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,7040,0],#[0,7040,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,7040,0]],8176⟩,⟨#[#[0,7040,7040,7040,7040,7040,7040,0],#[0,1280,1280,1280,1280,1280,1280,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,7040,7040,7040,7040,7040,7040,0],#[0,7040,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,7040,0],#[0,7040,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,8320,7040,0]],8176⟩⟩
private def Side23at55Band14 : Band 8 := ⟨20,64,(-21),(-21),#[19,39],{59},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[3072,1536,512,0,0,512,1337,2361],#[3072,1536,512,0,0,512,1536,2361]],#[#[0],#[3072,1536,512,0,0,512,1337,2361],#[6144,4608,3584,3072,3072,3584,4608,5433,3897,2873,2361,2361,2873,3897,4722]],2297⟩,⟨#[#[3072,1536,512,0,0,512,1024,2048],#[3072,1536,512,0,0,512,1536,2048]],#[#[0],#[3072,1536,512,0,0,512,1024,2048],#[6144,4608,3584,3072,3072,3584,4608,5120,3584,2560,2048,2048,2560,3584,4096]],1984⟩⟩
private def Side23at55Band15 : Band 8 := ⟨21,96,(-9),(-7),#[20,62],{41},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2],⟨#[#[2105,1536,768,0,0,57,825,2361],#[2048,2105,1337,569,0,0,768,2304]],#[#[0],#[2105,1536,768,0,0,57,825,2361],#[4153,4210,3641,2873,2105,2105,2873,4409,4466,3698,2930,2361,2361,3129,4665]],2009⟩,⟨#[#[2240,1202,434,0,0,768,2304,4608],#[2240,1806,768,0,0,768,2304,4608]],#[#[0],#[2240,1202,434,0,0,768,2304,4608],#[4480,4046,3008,2240,2240,3008,4544,6848,6414,5376,4608,4608,5376,6912,9216]],2144⟩⟩
private def Side23at55Band16 : Band 8 := ⟨22,80,(-14),(-14),#[21,43],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,320,320,640,640,320,50,0],#[640,590,320,0,0,320,320,640]],#[#[0],#[0,320,320,640,640,320,50,0],#[640,960,960,1280,1280,1230,960,640,960,960,1280,1280,960,690,640]],640⟩,⟨#[#[0,256,320,640,640,320,320,0],#[640,320,320,0,0,320,384,640]],#[#[0],#[0,256,320,640,640,320,320,0],#[640,896,960,1280,1280,960,960,640,960,1024,1280,1280,960,960,640]],640⟩⟩
private def Side23at55Band17 : Band 8 := ⟨23,176,(-14),(-14),#[22,45],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[9856,9152,9856,10112,10112,9856,9152,0],#[3520,2816,2112,1856,1856,2112,2816,0]],#[#[0],#[9856,9152,9856,10112,10112,9856,9152,0],#[13376,12672,13376,13632,13632,13376,12672,11968,12672,12928,12928,12672,11968,9152,0]],11968⟩,⟨#[#[9856,9152,9856,10112,10112,9856,9152,0],#[3520,2816,2112,1856,1856,2112,2816,0]],#[#[0],#[9856,9152,9856,10112,10112,9856,9152,0],#[13376,12672,13376,13632,13632,13376,12672,11968,12672,12928,12928,12672,11968,9152,0]],11968⟩⟩
private def Side23at55Band18 : Band 8 := ⟨24,64,0,2,#[],{47,23},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],0⟩,⟨#[],#[#[0]],(-256)⟩⟩
private def Side23at55Band19 : Band 8 := ⟨25,160,(-14),(-14),#[24,49],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,640,1280,896,896,1280,640,0],#[1280,640,0,384,384,0,640,1280]],#[#[0],#[0,640,1280,896,896,1280,640,0],#[1280,1920,2560,2176,2176,2560,1920,1280,1920,2560,2176,2176,2560,1920,1280]],1280⟩,⟨#[#[0,640,1280,896,896,1280,640,0],#[1280,640,0,384,384,0,640,1280]],#[#[0],#[0,640,1280,896,896,1280,640,0],#[1280,1920,2560,2176,2176,2560,1920,1280,1920,2560,2176,2176,2560,1920,1280]],1280⟩⟩
private def Side23at55Band20 : Band 8 := ⟨26,96,(-14),(-14),#[25,51],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,384,384,768,768,384,114,0],#[768,640,384,0,0,384,384,768]],#[#[0],#[0,384,384,768,768,384,114,0],#[768,1152,1152,1536,1536,1408,1152,768,1152,1152,1536,1536,1152,882,768]],768⟩,⟨#[#[0,320,384,768,768,384,384,0],#[768,384,384,0,0,384,448,768]],#[#[0],#[0,320,384,768,768,384,384,0],#[768,1088,1152,1536,1536,1152,1152,768,1152,1216,1536,1536,1152,1152,768]],768⟩⟩
private def Side23at55Band21 : Band 8 := ⟨27,144,(-14),(-14),#[26,53],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[1536,2112,2688,3420,2880,1152,576,0],#[3420,2844,1116,540,0,576,1308,1884]],#[#[0],#[1536,2112,2688,3420,2880,1152,576,0],#[4956,5532,6108,6840,6300,5724,3996,3420,3996,4728,5304,4764,3036,2460,1884]],3420⟩,⟨#[#[0,576,1152,2041,2311,1735,1159,583],#[1728,1152,576,0,270,846,1735,2311]],#[#[0],#[0,576,1152,2041,2311,1735,1159,583],#[1728,2304,2880,3769,4039,3463,2887,2311,2887,3776,4352,4622,4046,3470,2894]],2311⟩⟩
private def Side23at55Band22 : Band 8 := ⟨28,96,(-14),(-14),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2],⟨#[#[2966,3350,3734,2688,1536,384,0,384],#[3350,3734,2582,1430,384,0,384,768]],#[#[0],#[2966,3350,3734,2688,1536,384,0,384],#[6316,6700,7084,7468,6422,5270,4118,3734,4118,4502,3456,2304,1152,768,1152]],3734⟩,⟨#[#[3456,3072,3456,3072,1920,768,384,0],#[3456,3072,1920,768,384,0,384,0]],#[#[0],#[3456,3072,3456,3072,1920,768,384,0],#[6912,6528,6912,6528,6144,4992,3840,3456,3840,3456,3072,1920,768,384,0]],3456⟩⟩
private def Side23at55Band23 : Band 8 := ⟨29,224,(-14),(-14),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2],⟨#[#[0,896,1408,2304,2304,1792,896,0],#[2304,1408,512,0,0,896,1408,2304]],#[#[0],#[0,896,1408,2304,2304,1792,896,0],#[2304,3200,3712,4608,4608,4096,3200,2304,3200,3712,4608,4608,4096,3200,2304]],2304⟩,⟨#[#[7168,6656,7552,8064,8064,7424,6656,0],#[2304,1408,640,0,0,512,1408,896]],#[#[0],#[7168,6656,7552,8064,8064,7424,6656,0],#[9472,8960,9856,10368,10368,9728,8960,8064,8960,9472,9472,8960,8320,7552,896]],8064⟩⟩
private def Side23at55Band24 : Band 8 := ⟨31,240,(-14),(-14),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2],⟨#[#[0,960,1920,2688,2688,1920,960,0],#[2688,1728,768,0,0,768,1728,2688]],#[#[0],#[0,960,1920,2688,2688,1920,960,0],#[2688,3648,4608,5376,5376,4608,3648,2688,3648,4608,5376,5376,4608,3648,2688]],2688⟩,⟨#[#[5632,5888,6848,7616,7616,6848,5888,0],#[2688,1728,768,0,0,768,1728,1984]],#[#[0],#[5632,5888,6848,7616,7616,6848,5888,0],#[8320,8576,9536,10304,10304,9536,8576,7616,8576,9344,9600,9600,8832,7872,1984]],7616⟩⟩
private def Side23at55Band25 : Band 8 := ⟨32,128,(-14),(-14),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1],⟨#[#[0,512,747,1259,2795,3378,3741,4253],#[0,512,875,1387,1970,3506,3741,4253]],#[#[0],#[0,512,747,1259,2795,3378,3741,4253],#[0,512,1024,1387,2795,3506,4018,4253,4765,6301,6884,7247,7759,7994,8506]],4253⟩,⟨#[#[4196,3684,3250,2738,1458,946,512,0],#[4196,3684,3250,1970,1458,946,512,0]],#[#[0],#[4196,3684,3250,2738,1458,946,512,0],#[8392,7880,7446,6934,6500,5988,4708,4196,3762,3250,2738,1458,1024,512,0]],4196⟩⟩
private def data : Array (Band 8) := #[Side23at55Band0,Side23at55Band1,Side23at55Band2,Side23at55Band3,Side23at55Band4,Side23at55Band5,Side23at55Band6,Side23at55Band7,Side23at55Band8,Side23at55Band9,Side23at55Band10,Side23at55Band11,Side23at55Band12,Side23at55Band13,Side23at55Band14,Side23at55Band15,Side23at55Band16,Side23at55Band17,Side23at55Band18,Side23at55Band19,Side23at55Band20,Side23at55Band21,Side23at55Band22,Side23at55Band23,Side23at55Band24,Side23at55Band25]
private def bank (j : J) := data[j.val]?.getD Side23at55Band0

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
private theorem trueData : ∀ j, (bank j).accurate pins 8 := by decide +kernel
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item25 : (bank 25).verify = true := by decide +kernel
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
  · exact item25

private def test := oneRow pins free more 8 W R row col bank menu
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
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 8 * parityCharge 8 (bank j).d)) -
      8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137613:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (2,7)) (h41 : q 41 = (6,7))  :
    siteScore q ≤ 137613 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end BranchEightLedger.Dual.Side23at55

namespace BranchEightLedger.Dual.Side47at1
open Finset


private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
def ix (s : S) := 8*s.1.val + s.2.val
private def rows : Array ℤ := #[181237,186357,187957,194805,188917,208565,162997,210421,198788,213602,157986,194880,155125,206247,229319,218611,155125,249500,162997,254584,228776,211985,148853,305472,202229,212067,219837,246655,162037,435904,175861,243022,206435,194037,212149,423360,181237,201909,204085,262895,181237,322048,181237,239139,258428,190965,181237,454720,162997,243508,204085,240227,181237,265068,211509,264436,210421,201461,181237,555072,181237,202613,256240,243673]
private def cols : Array ℤ := #[0,0,(-57717),(-82421),(-82421),(-57717),(-227),0,(-402),(-82421),(-123381),(-141557),(-141557),(-123381),(-82421),494,(-57717),(-123381),(-156661),(-170997),(-170997),(-156661),(-123381),(-57362),(-82421),(-141557),(-170997),(-179189),(-179189),(-170997),(-141557),(-82421),(-82421),(-141557),(-170997),(-179189),(-179189),(-170997),(-141557),(-82421),(-57717),(-123381),(-156661),(-170997),(-170997),(-156661),(-123381),0,(-69),(-81543),(-123381),(-141557),(-141557),(-123381),(-81543),827,0,0,(-57216),(-82421),(-82421),(-57490),0,0]
private def weights : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
private def rs : Array ℤ := #[98,74,58,50,50,58,74,98,74,50,34,26,26,34,50,74,58,34,18,10,10,18,34,58,50,26,10,2,2,10,26,50,50,26,10,2,2,10,26,50,58,34,18,10,10,18,34,58,74,50,34,26,26,34,50,74,98,74,58,50,50,58,74,98]
private def coeff : Array ℕ := #[0,64,32,42,32,48,20,54,32,42,24,50,20,48,24,32,32,48,18,54,24,36,20,44,16,40,24,36,24,56,16,60,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (0,1),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Side47at1Band0 : Band 8 := ⟨6,32,(-18),(-24),#[5,17,53],{59,29,47,35,23,11,41},#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,512,384,256,256,384,384,0],#[3156,878,2571,494,494,2289,0,2443],#[885,684,300,172,44,172,300,0]],#[#[0],#[0,512,384,256,256,384,384,0],#[3156,3668,3540,3412,3412,3540,3540,3156,2955,2827,2699,2699,2827,2827,2443],#[4041,4553,4425,4297,4297,4425,4425,4224,3840,3712,3712,3840,3840,3712,3511,3127,2999,2999,3127,3127,2827,2443]],3712⟩,⟨#[#[0,384,384,256,256,384,384,0],#[1806,1565,1934,0,0,1934,2062,2446],#[0,0,128,0,0,128,512,640]],#[#[0],#[0,384,384,256,256,384,384,0],#[1806,2190,2190,2318,2318,2190,2318,2446,2830,2830,2702,2702,2830,2830,2446],#[1806,2190,2190,2318,2318,2446,2446,2702,2830,2830,2958,2958,2830,2958,3342,3470,3470,3342,3342,3470,3470,3086]],2830⟩⟩
private def Side47at1Band1 : Band 8 := ⟨7,96,(-63),(-61),#[6,13,20,27,34,48,55,62],{41},#[8,8,8,8,8,8,0,8,8,8,8,8,8,1,8,8,8,8,8,8,2,8,8,8,8,8,8,3,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,6,8,8,8,8,8,8,7,8],⟨#[#[0,13824,13824,13824,13824,13824,13824,0],#[0,2764,3265,6030,7182,7182,7537,7537],#[0,2765,3266,4546,4546,4257,4414,4546],#[5434,5789,5149,384,0,3324,5789,5789],#[1536,1536,0,1536,1536,0,1536,1536],#[0,13824,13824,13824,13824,13824,13824,0],#[13678,14062,7790,516,0,6773,14062,14062],#[2333,3869,3869,0,0,3485,3869,3869]],#[#[0],#[0,13824,13824,13824,13824,13824,13824,0],#[0,13824,16588,17089,19854,21006,21006,21361,21361,21361,21361,21361,21361,21361,7537],#[0,13824,16589,19353,19854,22619,23771,24400,25552,25552,25907,25907,25907,25907,25907,25907,25907,25907,25907,25907,25907,12083],#[5434,19258,22023,24787,25288,28053,29205,29834,30986,31341,31341,31696,31696,31696,31696,31696,31696,31696,31696,31696,31696,31696,31696,31696,31696,31696,31696,31696,17872],#[6970,20794,23559,26323,26824,29589,30741,31370,32522,32877,32877,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,33232,19408],#[6970,20794,34618,37383,40147,40648,43413,44565,45194,46346,46701,46701,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,47056,33232,19408],#[20648,34472,48296,51061,53825,54326,57091,58243,58872,60024,60408,60763,60763,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,61118,47294,33470],#[22981,36805,50629,53394,56158,57694,59424,60960,62112,62741,63893,64277,64632,64632,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,64987,51163,37339]],64891⟩,⟨#[#[0,13824,13824,13824,13824,13824,13824,0],#[0,1598,1598,5182,5566,4286,5760,5760],#[1419,1536,1613,1730,1730,351,0,1730],#[6539,2158,6539,1152,0,3357,6411,6539],#[1536,1536,0,1536,1536,0,1536,1536],#[0,13824,13824,13824,13824,13824,13824,0],#[15901,0,11183,2962,1810,8495,15901,15901],#[6301,0,6301,5533,713,4710,6301,6301]],#[#[0],#[0,13824,13824,13824,13824,13824,13824,0],#[0,13824,15422,15422,19006,19390,19390,19584,19584,19584,19584,19584,19584,19584,5760],#[1419,15243,16841,16958,20425,20809,20926,21003,21120,21197,21314,21314,21314,21314,21314,21314,21314,21314,21314,21314,21314,7490],#[7958,21782,23380,23497,26964,27348,27465,27542,27659,27736,27853,27853,27853,27853,27853,27853,27853,27853,27853,27853,27853,27853,27853,27853,27853,27853,27853,27853,14029],#[9494,23318,24916,25033,28500,28884,29001,29078,29195,29272,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,29389,15565],#[9494,23318,37142,38740,38857,42324,42708,42825,42902,43019,43096,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,43213,29389,15565],#[25395,39219,53043,54641,54758,58225,58609,58726,58803,58920,58997,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,59114,45290,31466],#[31696,45520,59344,60942,61059,64526,64910,65027,65104,65221,65298,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,65415,51591,37767]],65319⟩⟩
private def Side47at1Band2 : Band 8 := ⟨8,64,(-42),(-40),#[7,15,31,39,55,63],{47,23},#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5],⟨#[#[0,0,0,0,0,0,0,0],#[0,2267,3280,5968,7504,7888,7888,7888],#[2662,2662,2611,534,0,2611,2662,2662],#[10781,12317,6752,67,0,12010,12266,12317],#[62,307,51,0,0,11,307,307],#[2128,2128,2077,0,512,2077,2128,2128]],#[#[0],#[0,0,0,0,0,0,0,0],#[0,2267,3280,5968,7504,7888,7888,7888,7888,7888,7888,7888,7888,7888,7888],#[2662,4929,5942,8630,10166,10550,10550,10550,10550,10550,10550,10550,10550,10550,10550,10550,10550,10550,10550,10550,10550,10550],#[13443,15710,17246,19411,20947,22483,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867,22867],#[13505,15772,17308,19473,21009,22545,22929,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174,23174],#[15633,17900,19436,21601,23137,24673,25057,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302,25302]],25302⟩,⟨#[#[0,0,0,0,0,0,0,0],#[7504,7504,7504,7504,5968,3053,1389,0],#[3603,0,3603,256,1397,3603,3603,3577],#[13091,0,8131,1439,1452,8131,13872,13872],#[256,0,0,0,0,0,256,256],#[3486,0,3486,1792,1280,3486,3486,3460]],#[#[0],#[0,0,0,0,0,0,0,0],#[7504,7504,7504,7504,7504,7504,7504,7504,7504,7504,7504,5968,3053,1389,0],#[11107,11107,11107,11107,11107,11107,11107,11107,11107,11107,11107,11107,11107,11107,11107,11107,11107,11081,9545,6630,4966,3577],#[24198,24198,24198,24198,24198,24198,24979,24979,24979,24979,24979,24979,24979,24979,24979,24979,24979,24979,24979,24979,24979,24979,24979,24979,24953,23417,20502,18838,17449],#[24454,24454,24454,24454,24454,24454,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25209,23673,20758,19094,17705],#[27940,27940,27940,27940,27940,27940,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28721,28695,28669,27133,24218,22554,21165]],28721⟩⟩
private def Side47at1Band3 : Band 8 := ⟨9,96,(-35),(-49),#[8,17,26,44,53,62],{35},#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6],⟨#[#[0,2801,2801,2033,2520,2801,2801,0],#[1050,768,768,768,768,1050,0,0],#[2136,2831,1949,0,1152,2831,3482,3341],#[3895,3613,3613,0,0,3438,4158,4546],#[7468,7468,5405,0,1280,6144,8401,8119],#[0,2077,2077,2077,2077,2077,2728,3010]],#[#[0],#[0,2801,2801,2033,2520,2801,2801,0],#[1050,3851,3851,3569,3570,3851,3851,3851,3569,3570,3851,3851,2801,2801,0],#[3186,5987,6682,6682,6400,6401,6682,7333,7333,7192,7052,7333,7333,7333,7192,7052,7333,7333,7192,6283,6142,3341],#[7081,9882,10577,10577,10295,10296,10577,11228,11228,11228,11228,11228,11228,11491,11879,11879,11738,11598,11879,11879,11879,11738,11598,11879,11879,11738,10829,10688,7887],#[14549,17350,18045,18045,18045,17764,18045,18696,18978,18978,18696,18697,18978,19629,19629,19629,19629,19629,19629,19892,20280,20280,20139,19999,20280,20280,20280,20139,19999,20280,20280,20139,19857,19089,18807,16006],#[14549,17350,19427,20122,20122,20122,20122,20122,20773,21055,21055,21055,21055,21424,21706,21988,21988,21706,21707,22357,22639,22639,22639,22639,22639,22639,23008,23290,23290,23149,23009,23290,23290,23290,23149,23009,23290,23290,23149,22867,22099,21817,19016]],21611⟩,⟨#[#[0,2304,2304,2033,2304,2304,2304,0],#[0,270,541,270,270,541,541,541],#[2850,3121,2664,1378,226,0,2664,2038],#[5021,0,4564,823,823,4564,4564,4491],#[9757,0,7599,2066,914,6447,9300,9300],#[4491,4491,4491,0,3723,3723,4034,4034]],#[#[0],#[0,2304,2304,2033,2304,2304,2304,0],#[0,2304,2574,2845,2845,2574,2845,2845,2845,2845,2845,2845,2845,2845,541],#[2850,5154,5425,5695,5966,5966,5695,5966,5966,5966,5966,5966,5966,5966,5966,5509,5509,5509,5509,5509,4883,2579],#[7871,10175,10446,10716,10987,10987,10716,10987,10987,10987,10987,10987,10987,10987,10987,10530,10530,10530,10530,10530,10530,10457,10073,10073,10073,10073,10000,9374,7070],#[17628,19932,20203,20473,20744,20744,20473,20744,20744,20744,20744,20744,20744,20744,20744,20287,20287,20287,20287,20287,20287,20287,19830,19830,19830,19830,19830,19830,19757,19373,19373,19373,19373,19300,18674,16370],#[22119,24423,24694,24964,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,25235,24778,24778,24778,24778,24778,24778,24778,24321,24321,24321,24321,24321,24321,24248,23864,23864,23864,23864,23791,23407,23407,23407,23407,23334,22708,20404]],24225⟩⟩
private def Side47at1Band4 : Band 8 := ⟨10,64,(-28),(-28),#[9,19,39,49],{59,29},#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[1926,2048,0,1926,1926,0,1171,1926],#[1394,574,2589,0,0,2048,435,2656],#[6055,5866,5799,5799,5866,0,5799,6055],#[2212,2334,2334,0,0,2334,1456,1985]],#[#[0],#[1926,2048,0,1926,1926,0,1171,1926],#[3320,3442,4515,4637,3320,4515,4515,4582,4704,4515,4582,4582,3974,3827,4582],#[9375,9497,10570,10692,10503,10570,10570,10637,10759,10570,10692,10637,10570,10570,10637,10759,10570,10637,10637,10029,10381,10637],#[11587,11709,12782,12904,13026,13026,12904,12904,13026,13093,13093,13026,13026,13093,12904,13026,13093,13093,12971,12971,13093,12904,12971,12971,12622,12715,12971,12366,12622]],12904⟩,⟨#[#[1293,1171,0,1293,1293,0,1171,1293],#[1790,320,2443,0,0,2718,1445,2840],#[122,0,256,134,122,256,512,390],#[2340,420,2462,0,0,2462,420,1985]],#[#[0],#[1293,1171,0,1293,1293,0,1171,1293],#[3083,2961,3736,3614,3083,4011,3889,4133,4011,4011,4133,4133,4011,4011,4133],#[3205,3083,3858,3736,3992,4133,4011,4267,4248,4389,4267,4523,4401,4645,4523,4523,4645,4645,4523,4523,4645,4523],#[5545,5423,6198,6076,6332,6473,6454,6607,6588,6729,6710,6863,6741,6985,6863,7107,6985,6985,7107,7107,6985,7107,7107,6985,6985,7107,6985,6630,6508]],6863⟩⟩
private def Side47at1Band5 : Band 8 := ⟨11,160,(-35),(-35),#[10,21,32,43,54],∅,#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5],⟨#[#[0,15360,15635,15635,15635,15635,15360,0],#[1298,1298,1298,1298,1298,0,1298,1298],#[0,786,786,786,786,786,786,0],#[0,0,0,0,0,0,0,0],#[512,512,0,512,512,0,0,512]],#[#[0],#[0,15360,15635,15635,15635,15635,15360,0],#[1298,16658,16933,16933,16933,16933,16933,16933,16933,16933,16933,16933,16933,16658,1298],#[1298,16658,17444,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17444,16658,1298],#[1298,16658,17444,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17719,17444,16658,1298],#[1810,17170,17956,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,18231,17956,17170,1810]],18071⟩,⟨#[#[0,15360,15872,15635,15635,15872,15360,0],#[658,421,0,658,658,0,421,658],#[0,1024,1024,787,787,1024,1024,0],#[640,0,640,640,640,640,0,640],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,15360,15872,15635,15635,15872,15360,0],#[658,16018,16530,16293,16293,16530,16530,16293,16530,16530,16293,16293,16530,16018,658],#[658,16018,17042,17554,17554,17317,17554,17554,17554,17554,17554,17554,17554,17554,17554,17554,17317,17554,17554,17042,16018,658],#[1298,16658,17682,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,17682,16658,1298],#[1298,16658,17682,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,18194,17682,16658,1298]],18034⟩⟩
private def Side47at1Band6 : Band 8 := ⟨12,64,3,(-5),#[],{59,47,35,23,11},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],(-576)⟩,⟨#[],#[#[0]],(-1600)⟩⟩
private def Side47at1Band7 : Band 8 := ⟨13,192,(-28),(-28),#[12,25,38,51],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[0,16128,16896,16896,16896,16896,16128,0],#[2048,2048,0,2048,2048,0,2048,2048],#[1536,1536,1536,0,0,1536,1536,1536],#[768,0,768,640,640,768,0,768]],#[#[0],#[0,16128,16896,16896,16896,16896,16128,0],#[2048,18176,18944,18944,18944,18944,18944,18944,18944,18944,18944,18944,18944,18176,2048],#[3584,19712,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,20480,19712,3584],#[4352,20480,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,21248,20480,4352]],21248⟩,⟨#[#[0,16128,16896,16896,16896,16896,16128,0],#[1170,1170,0,1170,1170,0,1170,1170],#[1536,1536,1536,0,0,1536,1536,1536],#[128,128,128,0,0,128,128,128]],#[#[0],#[0,16128,16896,16896,16896,16896,16128,0],#[1170,17298,18066,18066,18066,18066,18066,18066,18066,18066,18066,18066,18066,17298,1170],#[2706,18834,19602,19602,19602,19602,19602,19602,19602,19602,19602,19602,19602,19602,19602,19602,19602,19602,19602,19602,18834,2706],#[2834,18962,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,19730,18962,2834]],19730⟩⟩
private def Side47at1Band8 : Band 8 := ⟨14,96,(-28),(-26),#[13,27,55],{41},#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3],⟨#[#[7889,6466,3917,3584,2432,0,816,351],#[7537,7073,5921,4001,2081,929,464,0],#[7537,7073,5153,3233,2081,929,464,0]],#[#[0],#[7889,6466,3917,3584,2432,0,816,351],#[15426,14962,13810,12387,10657,9505,8353,7889,7424,6272,4352,2432,1280,816,351],#[22963,22499,22035,20883,19460,17730,16578,15426,14962,14497,13345,11425,9505,8353,7889,7424,6272,4352,2432,1280,816,351]],7969⟩,⟨#[#[5760,4608,3456,2304,1920,768,384,0],#[5760,4608,4224,3072,1920,768,384,0],#[5760,4608,3456,2304,1152,768,384,0]],#[#[0],#[5760,4608,3456,2304,1920,768,384,0],#[11520,10368,9984,8832,7680,6528,6144,5760,4608,4224,3072,1920,768,384,0],#[17280,16128,15744,14592,13440,12288,11904,11520,10368,9984,8832,7680,6528,6144,5760,4608,4224,3072,1920,768,384,0]],6144⟩⟩
private def Side47at1Band9 : Band 8 := ⟨15,128,(-14),(-14),#[14,44],{59,29},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[878,1390,1006,1902,1902,1006,512,0],#[1902,1390,512,0,0,512,512,1024]],#[#[0],#[878,1390,1006,1902,1902,1006,512,0],#[2780,3292,2908,3804,3804,3292,2414,1902,2414,2414,2926,2926,2030,1536,1024]],1902⟩,⟨#[#[0,512,505,1902,1902,1024,512,0],#[1902,1390,512,0,0,512,1390,1902]],#[#[0],#[0,512,505,1902,1902,1024,512,0],#[1902,2414,2407,3804,3804,3292,2414,1902,2414,3292,3804,3804,2926,2414,1902]],1902⟩⟩
private def Side47at1Band10 : Band 8 := ⟨16,128,(-28),(-14),#[15,31,63],{47},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[#[8389,7010,6498,3938,2402,1890,512,0],#[8389,7011,6499,3939,2403,1891,512,0],#[8389,7011,6499,3939,2403,1891,512,0]],#[#[0],#[8389,7010,6498,3938,2402,1890,512,0],#[16778,15400,14888,13509,12997,10437,8901,8389,7011,6499,3939,2403,1891,512,0],#[25167,23789,23277,21899,21387,20008,19496,16936,15400,14888,13510,12998,10438,8902,8390,7011,6499,3939,2403,1891,512,0]],8390⟩,⟨#[#[0,629,1390,2019,3555,6115,6744,7505],#[0,629,1389,2018,3554,6114,6743,7504],#[0,512,1389,2018,3554,6114,6743,7504]],#[#[0],#[0,629,1390,2019,3555,6115,6744,7505],#[0,629,1390,2019,3555,6115,6744,7505,8134,9669,12229,12858,13619,14248,15009],#[0,629,1390,2019,3555,6115,6744,7505,8134,9669,12229,12858,13619,14248,15783,18343,18972,19733,20362,21123,21752,22513]],7622⟩⟩
private def Side47at1Band11 : Band 8 := ⟨17,256,(-21),(-21),#[16,33,50],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,16128,16896,16896,16896,16896,16128,0],#[0,3840,3840,3584,3584,3840,3840,0],#[0,1536,1536,1536,1536,1536,1536,0]],#[#[0],#[0,16128,16896,16896,16896,16896,16128,0],#[0,16128,19968,20736,20736,20736,20736,20736,20736,20736,20736,20736,19968,16128,0],#[0,16128,19968,21504,22272,22272,22272,22272,22272,22272,22272,22272,22272,22272,22272,22272,22272,22272,21504,19968,16128,0]],22016⟩,⟨#[#[0,16128,16896,16896,16896,16896,16128,0],#[0,3840,3840,3584,3584,3840,3840,0],#[0,1536,1536,1536,1536,1536,1536,0]],#[#[0],#[0,16128,16896,16896,16896,16896,16128,0],#[0,16128,19968,20736,20736,20736,20736,20736,20736,20736,20736,20736,19968,16128,0],#[0,16128,19968,21504,22272,22272,22272,22272,22272,22272,22272,22272,22272,22272,22272,22272,22272,22272,21504,19968,16128,0]],22016⟩⟩
private def Side47at1Band12 : Band 8 := ⟨18,96,(-7),(-21),#[17,53],{35},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[3072,1536,768,0,0,768,2304,4608],#[3072,2304,768,0,0,768,2304,4608]],#[#[0],#[3072,1536,768,0,0,768,2304,4608],#[6144,5376,3840,3072,3072,3840,5376,7680,6912,5376,4608,4608,5376,6912,9216]],2976⟩,⟨#[#[4608,2304,768,0,0,768,1536,3072],#[4608,2304,768,0,0,768,2304,3072]],#[#[0],#[4608,2304,768,0,0,768,1536,3072],#[9216,6912,5376,4608,4608,5376,6912,7680,5376,3840,3072,3072,3840,5376,6144]],2976⟩⟩
private def Side47at1Band13 : Band 8 := ⟨19,288,(-21),(-21),#[18,37,56],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3],⟨#[#[0,13824,13824,13824,13824,13824,13824,0],#[0,1536,1536,512,512,1536,1536,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,13824,13824,13824,13824,13824,13824,0],#[0,13824,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,13824,0],#[0,13824,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,13824,0]],15072⟩,⟨#[#[0,13824,13824,13824,13824,13824,13824,0],#[0,1536,1536,1536,512,1536,1536,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,13824,13824,13824,13824,13824,13824,0],#[0,13824,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,13824,0],#[0,13824,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,15360,13824,0]],15072⟩⟩
private def Side47at1Band14 : Band 8 := ⟨20,128,(-21),(-21),#[19,39],{59},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[6144,3072,1024,0,0,1024,2333,4381],#[6144,3072,1024,0,0,1024,3072,4381]],#[#[0],#[6144,3072,1024,0,0,1024,2333,4381],#[12288,9216,7168,6144,6144,7168,9216,10525,7453,5405,4381,4381,5405,7453,8762]],4253⟩,⟨#[#[6144,3072,1024,0,0,1024,2150,4198],#[6144,3072,1024,0,0,1024,3072,4198]],#[#[0],#[6144,3072,1024,0,0,1024,2150,4198],#[12288,9216,7168,6144,6144,7168,9216,10342,7270,5222,4198,4198,5222,7270,8396]],4070⟩⟩
private def Side47at1Band15 : Band 8 := ⟨21,192,(-21),(-19),#[20,62],{41},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2],⟨#[#[9216,4608,1536,0,0,545,2081,4169],#[9216,4608,1536,0,0,1379,3624,4169]],#[#[0],#[9216,4608,1536,0,0,545,2081,4169],#[18432,13824,10752,9216,9216,10595,12840,13385,8777,5705,4169,4169,5705,7793,8338]],3977⟩,⟨#[#[4608,1536,0,0,0,1536,3072,4169],#[4608,1536,0,0,1097,2633,4169,4169]],#[#[0],#[4608,1536,0,0,0,1536,3072,4169],#[9216,6144,4608,4608,5705,7241,8777,8777,5705,4169,4169,5705,7241,8338,8338]],3977⟩⟩
private def Side47at1Band16 : Band 8 := ⟨22,160,(-14),(-14),#[21,43],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[238,878,640,1280,1280,640,0,238],#[1042,1280,640,0,0,640,402,1042]],#[#[0],#[238,878,640,1280,1280,640,0,238],#[1280,1920,2158,2322,2560,2560,1920,1280,1920,1920,2322,2322,1682,1042,1280]],1280⟩,⟨#[#[0,640,402,1042,1042,402,640,0],#[1042,402,640,0,0,640,402,1042]],#[#[0],#[0,640,402,1042,1042,402,640,0],#[1042,1682,1444,2084,2084,1682,1682,1042,1682,1682,2084,2084,1444,1682,1042]],1042⟩⟩
private def Side47at1Band17 : Band 8 := ⟨23,352,(-14),(-14),#[22,45],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[19456,17664,19456,19968,19968,19456,18048,0],#[0,5376,3968,3456,3456,3968,5376,3968]],#[#[0],#[19456,17664,19456,19968,19968,19456,18048,0],#[19456,24832,23424,24832,25344,25344,24832,23424,24832,25344,25344,24832,23424,22016,3968]],23424⟩,⟨#[#[0,17664,19456,19968,19968,19456,18048,0],#[0,5376,3968,3456,3456,3968,5376,0]],#[#[0],#[0,17664,19456,19968,19968,19456,18048,0],#[0,17664,23040,24832,25344,25344,24832,23424,24832,25344,25344,24832,23424,18048,0]],23424⟩⟩
private def Side47at1Band18 : Band 8 := ⟨24,128,0,2,#[],{47,23},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],0⟩,⟨#[],#[#[0]],(-512)⟩⟩
private def Side47at1Band19 : Band 8 := ⟨25,320,(-14),(-14),#[24,49],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,1280,2560,1792,1792,2560,1280,0],#[2560,1280,0,768,768,0,1280,2560]],#[#[0],#[0,1280,2560,1792,1792,2560,1280,0],#[2560,3840,5120,4352,4352,5120,3840,2560,3840,5120,4352,4352,5120,3840,2560]],2560⟩,⟨#[#[0,1280,2560,1792,1792,2560,1280,0],#[2560,1280,0,768,768,0,1280,2560]],#[#[0],#[0,1280,2560,1792,1792,2560,1280,0],#[2560,3840,5120,4352,4352,5120,3840,2560,3840,5120,4352,4352,5120,3840,2560]],2560⟩⟩
private def Side47at1Band20 : Band 8 := ⟨26,192,(-14),(-14),#[25,51],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[110,878,768,1536,1536,768,0,110],#[1426,1536,768,0,0,768,658,1426]],#[#[0],#[110,878,768,1536,1536,768,0,110],#[1536,2304,2414,2962,3072,3072,2304,1536,2304,2304,2962,2962,2194,1426,1536]],1536⟩,⟨#[#[0,768,658,1426,1426,658,768,0],#[1426,658,768,0,0,768,530,1426]],#[#[0],#[0,768,658,1426,1426,658,768,0],#[1426,2194,2084,2852,2852,2194,2194,1426,2194,2194,2852,2852,2084,2194,1426]],1426⟩⟩
private def Side47at1Band21 : Band 8 := ⟨27,288,(-14),(-14),#[26,53],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[1529,2681,3833,7289,6137,2952,1152,0],#[7289,5489,2304,1152,0,1152,4608,5760]],#[#[0],#[1529,2681,3833,7289,6137,2952,1152,0],#[8818,9970,11122,14578,13426,11626,8441,7289,8441,11897,13049,11897,8712,6912,5760]],7289⟩,⟨#[#[0,1152,2304,5065,6217,5065,1609,457],#[5760,2304,1152,0,1152,2304,5065,6217]],#[#[0],#[0,1152,2304,5065,6217,5065,1609,457],#[5760,6912,8064,10825,11977,10825,7369,6217,7369,10130,11282,12434,11282,7826,6674]],6217⟩⟩
private def Side47at1Band22 : Band 8 := ⟨28,192,(-14),(-14),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2],⟨#[#[0,139,907,3211,5515,7183,6415,6682],#[501,768,0,768,2436,4740,7044,7183]],#[#[0],#[0,139,907,3211,5515,7183,6415,6682],#[501,768,1408,3712,6016,7684,7951,7183,7951,10255,12559,14227,14366,13726,13865]],7183⟩,⟨#[#[768,0,768,3072,5376,7680,6400,5632],#[2048,768,0,768,3072,5376,7680,6912]],#[#[0],#[768,0,768,3072,5376,7680,6400,5632],#[2816,2048,2816,5120,7424,9728,8448,7680,8448,10752,13056,15360,14592,13312,12544]],7680⟩⟩
private def Side47at1Band23 : Band 8 := ⟨29,448,(-14),(-14),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2],⟨#[#[11264,13056,14592,16384,16384,14592,13056,0],#[2560,3328,1792,0,0,1792,3328,5120]],#[#[0],#[11264,13056,14592,16384,16384,14592,13056,0],#[13824,15616,17152,18944,19712,19712,18176,16384,18176,19712,21504,21504,19712,18176,5120]],16384⟩,⟨#[#[0,13056,14592,16384,16384,14848,13056,0],#[5120,3328,1536,0,0,1792,3328,2560]],#[#[0],#[0,13056,14592,16384,16384,14848,13056,0],#[5120,18176,19712,21504,21504,19968,18176,16384,18176,19712,19712,18944,17408,15616,2560]],16384⟩⟩
private def Side47at1Band24 : Band 8 := ⟨31,480,(-14),(-14),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2],⟨#[#[0,1920,3840,5760,5760,3840,1920,0],#[5760,3840,1920,0,0,1792,3840,5760]],#[#[0],#[0,1920,3840,5760,5760,3840,1920,0],#[5760,7680,9600,11520,11520,9600,7680,5760,7680,9600,11520,11520,9600,7680,5760]],5760⟩,⟨#[#[0,11520,13440,15360,15360,13440,11520,0],#[5760,3840,1920,0,0,1792,3840,4608]],#[#[0],#[0,11520,13440,15360,15360,13440,11520,0],#[5760,17280,19200,21120,21120,19200,17280,15360,17280,19200,19968,19968,18048,16128,4608]],15360⟩⟩
private def Side47at1Band25 : Band 8 := ⟨32,256,(-14),(-14),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1],⟨#[#[0,998,2022,3046,5116,6140,7164,8163],#[0,999,2023,3047,4071,6141,7165,8163]],#[#[0],#[0,998,2022,3046,5116,6140,7164,8163],#[0,999,2023,3047,5116,6141,7165,8163,9187,11257,12281,13305,14329,15328,16326]],8163⟩,⟨#[#[8324,7300,6525,5501,2824,1800,1024,0],#[8324,7300,6524,3847,2823,1799,1024,0]],#[#[0],#[8324,7300,6525,5501,2824,1800,1024,0],#[16648,15624,14849,13825,13049,12025,9348,8324,7549,6525,5501,2824,2048,1024,0]],8324⟩⟩
private def data : Array (Band 8) := #[Side47at1Band0,Side47at1Band1,Side47at1Band2,Side47at1Band3,Side47at1Band4,Side47at1Band5,Side47at1Band6,Side47at1Band7,Side47at1Band8,Side47at1Band9,Side47at1Band10,Side47at1Band11,Side47at1Band12,Side47at1Band13,Side47at1Band14,Side47at1Band15,Side47at1Band16,Side47at1Band17,Side47at1Band18,Side47at1Band19,Side47at1Band20,Side47at1Band21,Side47at1Band22,Side47at1Band23,Side47at1Band24,Side47at1Band25]
private def bank (j : J) := data[j.val]?.getD Side47at1Band0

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
private theorem trueData : ∀ j, (bank j).accurate pins 16 := by decide +kernel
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item25 : (bank 25).verify = true := by decide +kernel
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
  · exact item25

private def test := oneRow pins free more 16 W R row col bank menu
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
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 16 * parityCharge 8 (bank j).d)) -
      16 * (∑ d ∈ range (64+1), parityCharge 8 d) < 16 * (4*((137615:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (5,7)) (h41 : q 41 = (0,1))  :
    siteScore q ≤ 137615 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (0,1) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 16 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end BranchEightLedger.Dual.Side47at1

namespace BranchEightLedger.Dual.Side47at55
open Finset


private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
def ix (s : S) := 8*s.1.val + s.2.val
private def rows : Array ℤ := #[(-61606),(-59046),(-58246),(-54822),(-57766),(-49005),(-70930),(-47117),(-53004),(-45594),(-73554),97440,(-74867),(-48249),(-37677),(-42548),(-74867),(-31610),(-70931),(-24909),(-38361),(-46522),(-78003),152736,(-51213),(-46362),(-43136),(-28370),(-71539),217952,(-69299),(-30426),(-48973),(-55513),(-45882),211680,(-61606),(-51577),(-49517),(-23155),(-61606),161024,(-61606),(-32992),(-22361),(-56946),(-61606),227360,(-70931),(-30669),(-50079),(-32269),(-61606),(-22138),(-46573),(-18693),(-47117),(-51622),(-61606),277536,(-61606),(-50918),(-22547),(-29364)]
private def cols : Array ℤ := #[0,152602,123469,111117,111117,123469,152192,0,152128,111309,90637,81446,81446,90637,111117,152589,123469,90637,73894,66726,66726,73894,90637,124122,111117,81446,66726,62630,62630,66726,81446,111117,111117,81446,66726,62630,62630,66726,81446,111117,123469,90637,73894,66726,66726,73894,90637,0,152947,111552,90637,81446,81446,90637,111296,0,0,0,123725,111117,111117,123725,152448,0]
private def weights : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
private def rs : Array ℤ := #[98,74,58,50,50,58,74,98,74,50,34,26,26,34,50,74,58,34,18,10,10,18,34,58,50,26,10,2,2,10,26,50,50,26,10,2,2,10,26,50,58,34,18,10,10,18,34,58,74,50,34,26,26,34,50,74,98,74,58,50,50,58,74,98]
private def coeff : Array ℕ := #[0,64,32,42,32,48,20,54,32,42,24,50,20,48,24,32,32,48,18,54,24,36,20,44,16,40,24,36,24,56,16,60,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,7),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Side47at55Band0 : Band 8 := ⟨6,16,(-6),(-12),#[5,17,53],{59,29,47,35,23,11,41},#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,576,896,1088,1088,896,576,0],#[0,192,384,576,896,1216,1664,2240],#[0,192,384,576,896,1216,1664,2240]],#[#[0],#[0,576,896,1088,1088,896,576,0],#[0,576,896,1088,1280,1472,1792,2240,2816,3136,3328,3328,3136,2816,2240],#[0,576,896,1088,1280,1472,1792,2240,2816,3136,3328,3520,3712,4032,4480,5056,5376,5568,5568,5376,5056,4480]],1216⟩,⟨#[#[0,448,768,1088,1088,768,512,0],#[0,320,768,1216,921,2496,3200,3904],#[0,320,768,1216,1792,2496,3200,3904]],#[#[0],#[0,448,768,1088,1088,768,512,0],#[0,448,768,1216,1664,2496,3200,3904,4352,4672,4992,4992,4672,4416,3904],#[0,448,768,1216,1792,2496,3200,3904,4352,4672,5120,5696,6400,7104,7808,8256,8576,8896,8896,8576,8320,7808]],4096⟩⟩
private def Side47at55Band1 : Band 8 := ⟨7,48,(-51),(-49),#[6,13,20,27,34,48,55,62],{41},#[8,8,8,8,8,8,0,8,8,8,8,8,8,1,8,8,8,8,8,8,2,8,8,8,8,8,8,3,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,6,8,8,8,8,8,8,7,8],⟨#[#[0,7014,7014,7014,7014,7014,7014,0],#[2496,2496,1472,2496,2304,512,512,0],#[1229,0,461,1037,1037,1229,1037,1037],#[2828,2828,1472,0,576,2675,2828,2828],#[576,576,0,576,576,0,397,576],#[0,7014,7014,7014,7014,7014,7014,0],#[6835,6835,2957,0,435,4160,6835,6835],#[2214,1856,1472,1472,0,2137,2214,1830]],#[#[0],#[0,7014,7014,7014,7014,7014,7014,0],#[2496,9510,9510,9510,9510,9510,9510,9510,9510,9510,9318,7526,7526,7014,0],#[3725,10739,10739,10739,10739,10739,10739,10739,10739,10739,10739,10739,10739,10739,10739,10547,10547,10355,8563,8563,8051,1037],#[6553,13567,13567,13567,13567,13567,13567,13567,13567,13567,13567,13567,13567,13567,13567,13567,13567,13567,13567,13567,13567,13567,13375,13375,13183,11391,11391,10879,3865],#[7129,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,14143,13951,13951,13759,11967,11967,11455,4441],#[7129,14143,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,21157,20965,20965,20773,18981,18981,18469,11455,4441],#[13964,20978,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27992,27800,27800,27608,25816,25816,25304,18290,11276],#[16178,23192,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30206,30014,30014,29822,29438,28030,27646,27134,20120,13106]],30158⟩,⟨#[#[0,7014,7014,7014,7014,7014,7014,0],#[3661,3661,2637,3277,2701,960,960,0],#[2316,2009,1881,2316,2316,1740,1356,0],#[2445,2445,1562,26,0,1920,2445,2061],#[589,397,0,589,589,0,589,589],#[0,7015,7015,7015,7015,7015,7015,0],#[7116,7116,3673,0,576,4160,7116,6758],#[1651,1651,1472,0,0,1472,1651,499]],#[#[0],#[0,7014,7014,7014,7014,7014,7014,0],#[3661,10675,10675,10675,10675,10675,10675,10675,10291,10291,9715,7974,7974,7014,0],#[5977,12991,12991,12991,12991,12991,12991,12991,12991,12991,12991,12991,12607,12607,12031,11647,11071,9715,9330,8370,7014,0],#[8422,15436,15436,15436,15436,15436,15436,15436,15436,15436,15436,15436,15436,15436,15436,15436,15436,15436,15052,15052,14668,14092,13708,13132,11776,11391,10431,9075,2061],#[9011,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,16025,15641,15641,15257,14681,14297,13721,12365,11980,11020,9664,2650],#[9011,16026,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,23040,22656,22656,22272,21696,21312,20736,19380,18995,18035,16679,9665,2650],#[16127,23142,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,30156,29798,29772,29414,29030,28454,28070,27494,26138,25753,24793,23437,16423,9408],#[17778,24793,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31807,31449,31423,31065,30681,30105,29721,29145,27993,27404,26444,25292,23936,16922,9907]],31759⟩⟩
private def Side47at55Band2 : Band 8 := ⟨8,32,(-42),(-40),#[7,15,31,39,55,63],{47,23},#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5],⟨#[#[0,0,0,0,0,0,0,0],#[0,909,1626,2970,3738,3930,3930,3930],#[1306,1306,1267,550,0,1306,845,1306],#[5645,6016,3034,5978,0,5978,5299,6016],#[77,77,39,0,0,39,77,77],#[794,794,756,0,628,756,333,794]],#[#[0],#[0,0,0,0,0,0,0,0],#[0,909,1626,2970,3738,3930,3930,3930,3930,3930,3930,3930,3930,3930,3930],#[1306,2215,2932,4276,5044,5236,5236,5236,5236,5236,5236,5236,5236,5236,5236,5236,5236,5236,5236,5236,5236,5236],#[6951,7860,8577,9921,10689,11060,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252,11252],#[7028,7937,8654,9998,10766,11137,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329,11329],#[7822,8731,9448,10792,11560,11931,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123,12123]],12123⟩,⟨#[#[0,0,0,0,0,0,0,0],#[3315,3315,3289,3315,2547,947,947,0],#[1510,1100,1510,0,550,1510,1510,1382],#[0,0,0,0,0,0,410,410],#[128,128,128,0,0,0,128,0],#[960,589,960,256,0,960,960,832]],#[#[0],#[0,0,0,0,0,0,0,0],#[3315,3315,3315,3315,3315,3315,3315,3315,3315,3315,3315,2547,947,947,0],#[4825,4825,4825,4825,4825,4825,4825,4825,4825,4825,4825,4825,4825,4825,4825,4825,4825,4697,3929,2457,2329,1382],#[4825,4825,4825,4825,4825,4825,5235,5235,5235,5235,5235,5235,5235,5235,5235,5235,5235,5235,5235,5235,5235,5235,5235,5235,5107,4339,2867,2739,1792],#[4953,4953,4953,4953,4953,4953,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5363,5235,5107,4339,2867,2739,1792],#[5913,5913,5913,5913,5913,5913,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6323,6195,6067,5939,5171,3699,3571,2624]],6323⟩⟩
private def Side47at55Band3 : Band 8 := ⟨9,48,(-35),(-49),#[8,17,26,44,53,62],{35},#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6],⟨#[#[0,1254,1229,1088,1088,1229,1254,0],#[3008,2419,3175,2419,2112,2138,883,0],#[0,819,435,985,1561,2163,2304,2163],#[1741,1600,1523,0,0,1523,1024,1728],#[4365,4224,2675,0,256,2419,3661,3520],#[1831,1805,1664,0,1524,1818,1959,1818]],#[#[0],#[0,1254,1229,1088,1088,1229,1254,0],#[3008,4262,4237,4429,4404,4263,4263,4404,4429,3673,3367,3392,2138,1254,0],#[3008,4262,5081,5056,5248,5823,6425,6566,6592,6733,6708,6567,6567,6708,6733,6592,5836,5696,5555,4301,3417,2163],#[4749,6003,6822,6797,6989,7564,8166,8307,8333,8474,8449,8308,8308,8449,8474,8333,8461,8436,8295,8295,8436,8461,8320,7564,7424,7283,6029,5145,3891],#[9114,10368,11187,11162,11354,11929,12531,12672,12698,12839,12814,12673,12673,12814,12839,12698,12826,12801,12660,12660,12801,12826,12685,12544,11956,11956,12097,12122,11981,11840,11085,10944,10803,9549,8665,7411],#[10945,12199,13018,12993,13185,13760,14362,14503,14529,14670,14645,14619,14504,14645,14670,14798,14773,14632,14632,14773,14798,14657,14785,14760,14619,14619,14760,14785,14644,14503,14362,13915,14056,14081,13940,13799,13658,12903,12762,12621,11367,10483,9229]],14584⟩,⟨#[#[0,1396,1370,1088,1114,1370,1396,0],#[999,333,1280,0,679,704,346,794],#[1728,1728,1472,576,0,755,1267,461],#[2214,1600,1728,0,0,1728,1754,1498],#[4570,4595,3123,384,0,2752,4109,4109],#[1613,1382,1126,742,742,1126,1152,0]],#[#[0],#[0,1396,1370,1088,1114,1370,1396,0],#[999,2395,2369,2676,2650,2369,2395,2650,2676,2164,2075,2100,2164,2190,794],#[2727,4123,4123,4404,4404,4378,4123,4378,4404,4404,4148,3828,3892,3918,3943,3662,3342,3367,3431,3457,2651,1255],#[4941,6337,6337,6618,6618,6592,6337,6592,6618,6618,6362,6132,6106,6132,6158,6158,5902,5646,5646,5672,5697,5441,5160,5159,5185,5211,4955,4149,2753],#[9511,10907,10932,11188,11213,11213,11187,11162,11188,11213,11213,10957,10727,10702,10728,10753,10753,10497,10241,10242,10267,10292,10267,10011,9755,9781,9806,9806,9550,9269,9294,9320,9320,9064,8258,6862],#[11124,12520,12545,12801,12826,12826,12800,12775,12801,12826,12826,12595,12340,12315,12341,12366,12366,12135,11879,11855,11880,11905,11905,11649,11393,11394,11419,11444,11419,11163,10907,10933,10958,10958,10702,10421,10446,10472,10472,10216,9410,8258,6862]],11346⟩⟩
private def Side47at55Band4 : Band 8 := ⟨10,32,(-28),(-28),#[9,19,39,49],{59,29},#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[832,832,0,832,832,0,653,832],#[448,128,947,128,128,819,0,819],#[5978,6106,5978,0,5978,3034,5978,5978],#[1344,1216,1216,0,0,1216,1037,1088]],#[#[0],#[832,832,0,832,832,0,653,832],#[1280,1280,1779,1779,1280,1779,1779,1651,1651,1779,1651,1651,1651,1472,1651],#[7258,7386,7757,7885,7885,7757,7885,7885,7757,7757,7885,7757,7757,7757,7629,7757,7757,7629,7629,7629,7629,7629],#[8602,8730,9101,9229,9229,9101,9229,9229,9101,9101,9229,9101,9101,9101,8973,9101,9101,8973,8973,8973,8973,8973,8845,8845,8845,8845,8845,8717,8717]],8973⟩,⟨#[#[845,653,0,845,845,0,845,845],#[973,0,1344,128,128,1344,781,1216],#[5875,5875,3264,0,0,3264,5875,6003],#[1216,64,1088,0,0,1088,256,1088]],#[#[0],#[845,653,0,845,845,0,845,845],#[1818,1626,2189,1997,1818,2189,2189,2061,2189,2189,2061,2189,2189,2061,2061],#[7693,7693,8064,8064,7872,8064,8064,8064,8064,8192,8064,8064,8192,8192,8064,8192,8192,8064,8192,8192,8064,8064],#[8909,8909,9280,9280,9152,9280,9280,9280,9280,9408,9280,9280,9408,9408,9280,9408,9408,9280,9408,9408,9280,9280,9280,9280,9280,9280,9280,9152,9152]],9280⟩⟩
private def Side47at55Band5 : Band 8 := ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5],⟨#[#[0,7782,8038,8038,8038,8038,7782,0],#[576,576,0,576,576,0,576,576],#[0,256,256,256,256,256,256,0],#[64,64,64,64,64,64,0,64],#[64,64,0,64,64,0,0,64]],#[#[0],#[0,7782,8038,8038,8038,8038,7782,0],#[576,8358,8614,8614,8614,8614,8614,8614,8614,8614,8614,8614,8614,8358,576],#[576,8358,8614,8870,8870,8870,8870,8870,8870,8870,8870,8870,8870,8870,8870,8870,8870,8870,8870,8614,8358,576],#[640,8422,8678,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8934,8678,8422,640],#[704,8486,8742,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8998,8742,8486,704]],8918⟩,⟨#[#[0,7782,8038,8038,8038,8038,7782,0],#[589,589,0,589,589,0,589,589],#[0,512,512,256,256,512,512,0],#[371,0,371,371,371,371,64,371],#[192,0,0,192,192,0,192,192]],#[#[0],#[0,7782,8038,8038,8038,8038,7782,0],#[589,8371,8627,8627,8627,8627,8627,8627,8627,8627,8627,8627,8627,8371,589],#[589,8371,8883,9139,9139,9139,9139,9139,9139,9139,9139,9139,9139,9139,9139,9139,9139,9139,9139,8883,8371,589],#[960,8742,9254,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9510,9254,8742,960],#[1152,8934,9446,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9702,9446,8934,1152]],9622⟩⟩
private def Side47at55Band6 : Band 8 := ⟨12,32,3,(-5),#[],{59,47,35,23,11},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],(-288)⟩,⟨#[],#[#[0]],(-800)⟩⟩
private def Side47at55Band7 : Band 8 := ⟨13,96,(-28),(-28),#[12,25,38,51],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[0,8166,8550,8550,8550,8550,8166,0],#[832,832,0,832,832,0,832,832],#[0,384,384,0,0,384,384,0],#[384,0,384,320,320,384,0,384]],#[#[0],#[0,8166,8550,8550,8550,8550,8166,0],#[832,8998,9382,9382,9382,9382,9382,9382,9382,9382,9382,9382,9382,8998,832],#[832,8998,9382,9766,9766,9766,9766,9766,9766,9766,9766,9766,9766,9766,9766,9766,9766,9766,9766,9382,8998,832],#[1216,9382,9766,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,10150,9766,9382,1216]],10150⟩,⟨#[#[0,8167,8551,8551,8551,8551,8167,0],#[845,845,0,845,845,0,845,845],#[0,384,384,0,0,384,384,0],#[64,13,64,0,0,64,64,64]],#[#[0],#[0,8167,8551,8551,8551,8551,8167,0],#[845,9012,9396,9396,9396,9396,9396,9396,9396,9396,9396,9396,9396,9012,845],#[845,9012,9396,9780,9780,9780,9780,9780,9780,9780,9780,9780,9780,9780,9780,9780,9780,9780,9780,9396,9012,845],#[909,9076,9460,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9844,9460,9076,909]],9844⟩⟩
private def Side47at55Band8 : Band 8 := ⟨14,48,(-16),(-14),#[13,27,55],{41},#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3],⟨#[#[0,192,384,576,768,1344,1997,2496],#[0,192,384,576,1152,2112,2304,2496],#[0,192,384,576,768,1344,2304,2496]],#[#[0],#[0,192,384,576,768,1344,1997,2496],#[0,192,384,576,1152,2112,2304,2496,2688,2880,3456,4109,4608,4800,4992],#[0,192,384,576,1152,2112,2304,2496,2688,2880,3456,4416,4608,4800,4992,5184,5760,6413,6912,7104,7296,7488]],2688⟩,⟨#[#[0,192,384,960,1536,2060,3084,3660],#[0,192,384,960,1920,3264,3840,3930],#[0,192,384,960,1536,2496,3840,4032]],#[#[0],#[0,192,384,960,1536,2060,3084,3660],#[0,192,384,960,1920,3264,3840,4032,4224,4800,5376,6348,6924,7500,7590],#[0,192,384,960,1920,3264,3840,4032,4224,4800,5760,7104,7680,7872,8064,8640,9216,10188,10764,11340,11532,11622]],4032⟩⟩
private def Side47at55Band9 : Band 8 := ⟨15,64,(-14),(-14),#[14,44],{59,29},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[243,499,512,960,960,512,256,0],#[960,704,256,0,0,256,461,717]],#[#[0],#[243,499,512,960,960,512,256,0],#[1203,1459,1472,1920,1920,1664,1216,960,1216,1421,1677,1677,1229,973,717]],960⟩,⟨#[#[0,269,269,960,960,269,525,0],#[691,435,256,0,0,256,691,947]],#[#[0],#[0,269,269,960,960,269,525,0],#[691,960,960,1651,1651,1395,1216,960,1216,1651,1907,1907,1216,1472,947]],960⟩⟩
private def Side47at55Band10 : Band 8 := ⟨16,64,(-28),(-14),#[15,31,63],{47},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[#[4186,3520,3226,1946,1178,922,256,0],#[4186,3520,3264,1946,1216,922,256,0],#[4186,3520,3226,1946,1178,922,256,0]],#[#[0],#[4186,3520,3226,1946,1178,922,256,0],#[8372,7706,7450,6784,6490,5210,4442,4186,3520,3264,1946,1216,922,256,0],#[12558,11892,11636,10970,10676,10010,9716,8436,7706,7450,6784,6490,5210,4442,4186,3520,3264,1946,1216,922,256,0]],4186⟩,⟨#[#[0,295,692,986,1754,3034,2919,3316],#[0,295,691,986,1754,3034,3328,3725],#[0,256,691,986,1754,3034,3328,3725]],#[#[0],#[0,295,692,986,1754,3034,2919,3316],#[0,295,692,987,1754,3034,3329,3726,4020,4788,6068,6362,6759,6644,7041],#[0,295,692,987,1754,3034,3329,3726,4021,4788,6068,6363,6760,7054,7822,9102,9396,9793,10087,10484,10369,10766]],3765⟩⟩
private def Side47at55Band11 : Band 8 := ⟨17,128,(-21),(-21),#[16,33,50],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,8167,8551,8551,8551,8551,8167,0],#[0,2022,2022,2022,1997,2022,2022,0],#[666,666,666,0,0,666,666,666]],#[#[0],#[0,8167,8551,8551,8551,8551,8167,0],#[0,8167,10189,10573,10573,10573,10573,10573,10573,10573,10573,10573,10189,8167,0],#[666,8833,10855,11239,11239,11239,11239,11239,11239,11239,11239,11239,11239,11239,11239,11239,11239,11239,11239,10855,8833,666]],11111⟩,⟨#[#[0,8166,8550,8550,8550,8550,8166,0],#[0,2023,2023,1997,1997,2023,2023,0],#[665,665,665,0,0,665,665,563]],#[#[0],#[0,8166,8550,8550,8550,8550,8166,0],#[0,8166,10189,10573,10573,10573,10573,10573,10573,10573,10573,10573,10189,8166,0],#[665,8831,10854,11238,11238,11238,11238,11238,11238,11238,11238,11238,11238,11238,11238,11238,11238,11238,11136,10752,8729,563]],11110⟩⟩
private def Side47at55Band12 : Band 8 := ⟨18,48,(-7),(-21),#[17,53],{35},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[1536,768,384,0,0,384,653,2304],#[1536,1152,384,0,0,384,1152,2304]],#[#[0],#[1536,768,384,0,0,384,653,2304],#[3072,2688,1920,1536,1536,1920,2688,3840,3456,2688,2304,2304,2688,3456,4608]],1488⟩,⟨#[#[4621,3469,2701,1933,1549,1549,768,0],#[4621,3469,2701,1920,1152,768,768,0]],#[#[0],#[4621,3469,2701,1933,1549,1549,768,0],#[9242,8090,7322,6554,6170,6170,5389,4621,3469,2701,2317,2317,1549,768,0]],2269⟩⟩
private def Side47at55Band13 : Band 8 := ⟨19,144,(-21),(-21),#[18,37,56],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3],⟨#[#[0,7015,7015,7015,7015,7015,7015,0],#[0,870,870,870,461,870,870,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,7015,7015,7015,7015,7015,7015,0],#[0,7015,7885,7885,7885,7885,7885,7885,7885,7885,7885,7885,7885,7015,0],#[0,7015,7885,7885,7885,7885,7885,7885,7885,7885,7885,7885,7885,7885,7885,7885,7885,7885,7885,7885,7015,0]],7741⟩,⟨#[#[0,7014,7014,7014,7014,7014,7014,0],#[0,870,870,870,461,870,870,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,7014,7014,7014,7014,7014,7014,0],#[0,7014,7884,7884,7884,7884,7884,7884,7884,7884,7884,7884,7884,7014,0],#[0,7014,7884,7884,7884,7884,7884,7884,7884,7884,7884,7884,7884,7884,7884,7884,7884,7884,7884,7884,7014,0]],7740⟩⟩
private def Side47at55Band14 : Band 8 := ⟨20,64,(-21),(-21),#[19,39],{59},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[3072,1536,512,0,0,512,1421,2445],#[3072,1536,512,0,0,512,1536,2445]],#[#[0],#[3072,1536,512,0,0,512,1421,2445],#[6144,4608,3584,3072,3072,3584,4608,5517,3981,2957,2445,2445,2957,3981,4890]],2381⟩,⟨#[#[3072,1536,512,0,0,512,1024,2048],#[3072,1536,512,0,0,512,1536,2048]],#[#[0],#[3072,1536,512,0,0,512,1024,2048],#[6144,4608,3584,3072,3072,3584,4608,5120,3584,2560,2048,2048,2560,3584,4096]],1984⟩⟩
private def Side47at55Band15 : Band 8 := ⟨21,96,(-9),(-7),#[20,62],{41},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2],⟨#[#[2099,2048,768,0,0,0,768,2304],#[2099,2099,819,51,0,0,768,2240]],#[#[0],#[2099,2048,768,0,0,0,768,2304],#[4198,4198,4147,2867,2099,2099,2867,4403,4403,3123,2355,2304,2304,3072,4544]],2003⟩,⟨#[#[2291,1395,627,0,0,768,2304,4608],#[2291,1664,768,0,0,768,2304,4608]],#[#[0],#[2291,1395,627,0,0,768,2304,4608],#[4582,3955,3059,2291,2291,3059,4595,6899,6272,5376,4608,4608,5376,6912,9216]],2195⟩⟩
private def Side47at55Band16 : Band 8 := ⟨22,80,(-14),(-14),#[21,43],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,320,320,640,640,320,141,0],#[640,499,320,0,0,320,320,640]],#[#[0],#[0,320,320,640,640,320,141,0],#[640,960,960,1280,1280,1139,960,640,960,960,1280,1280,960,781,640]],640⟩,⟨#[#[0,128,320,640,640,320,320,0],#[640,320,320,0,0,320,512,640]],#[#[0],#[0,128,320,640,640,320,320,0],#[640,768,960,1280,1280,960,960,640,960,1152,1280,1280,960,960,640]],640⟩⟩
private def Side47at55Band17 : Band 8 := ⟨23,176,(-14),(-14),#[22,45],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[9830,9126,9830,10086,10086,9830,9126,0],#[0,2790,2086,1830,1830,2086,2790,2086]],#[#[0],#[9830,9126,9830,10086,10086,9830,9126,0],#[9830,12620,11916,12620,12876,12876,12620,11916,12620,12876,12876,12620,11916,11212,2086]],11916⟩,⟨#[#[0,9127,9831,10087,10087,9831,9127,0],#[0,2790,2086,1830,1830,2086,2790,0]],#[#[0],#[0,9127,9831,10087,10087,9831,9127,0],#[0,9127,11917,12621,12877,12877,12621,11917,12621,12877,12877,12621,11917,9127,0]],11917⟩⟩
private def Side47at55Band18 : Band 8 := ⟨24,64,0,2,#[],{47,23},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],0⟩,⟨#[],#[#[0]],(-256)⟩⟩
private def Side47at55Band19 : Band 8 := ⟨25,160,(-14),(-14),#[24,49],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,640,1280,896,896,1280,640,0],#[1280,640,0,384,384,0,640,1280]],#[#[0],#[0,640,1280,896,896,1280,640,0],#[1280,1920,2560,2176,2176,2560,1920,1280,1920,2560,2176,2176,2560,1920,1280]],1280⟩,⟨#[#[0,640,1280,896,896,1280,640,0],#[1280,640,0,384,384,0,640,1280]],#[#[0],#[0,640,1280,896,896,1280,640,0],#[1280,1920,2560,2176,2176,2560,1920,1280,1920,2560,2176,2176,2560,1920,1280]],1280⟩⟩
private def Side47at55Band20 : Band 8 := ⟨26,96,(-14),(-14),#[25,51],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,384,384,768,768,384,205,0],#[768,563,384,0,0,384,384,768]],#[#[0],#[0,384,384,768,768,384,205,0],#[768,1152,1152,1536,1536,1331,1152,768,1152,1152,1536,1536,1152,973,768]],768⟩,⟨#[#[0,192,384,768,768,384,384,0],#[768,384,384,0,0,384,525,768]],#[#[0],#[0,192,384,768,768,384,384,0],#[768,960,1152,1536,1536,1152,1152,768,1152,1293,1536,1536,1152,1152,768]],768⟩⟩
private def Side47at55Band21 : Band 8 := ⟨27,144,(-14),(-14),#[26,53],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[2419,2304,2880,3456,2880,1152,576,0],#[3456,2880,1152,576,0,576,1152,1037]],#[#[0],#[2419,2304,2880,3456,2880,1152,576,0],#[5875,5760,6336,6912,6336,5760,4032,3456,4032,4608,4493,3917,2189,1613,1037]],3456⟩,⟨#[#[0,576,1152,2880,3456,1869,1293,717],#[2739,2163,576,0,576,1152,2880,3456]],#[#[0],#[0,576,1152,2880,3456,1869,1293,717],#[2739,3315,3891,5619,6195,5619,4032,3456,4032,5760,6336,6912,5325,4749,4173]],3456⟩⟩
private def Side47at55Band22 : Band 8 := ⟨28,96,(-14),(-14),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2],⟨#[#[2841,2931,3315,2688,1536,384,0,89],#[3226,3315,2163,1011,384,0,384,474]],#[#[0],#[2841,2931,3315,2688,1536,384,0,89],#[6067,6157,6541,6630,6003,4851,3699,3315,3699,3789,3162,2010,858,474,563]],3315⟩,⟨#[#[4006,3622,4006,2854,1920,768,384,0],#[4006,3622,2470,1536,384,0,384,0]],#[#[0],#[4006,3622,4006,2854,1920,768,384,0],#[8012,7628,8012,7628,6476,5542,4390,4006,4390,4006,2854,1920,768,384,0]],4006⟩⟩
private def Side47at55Band23 : Band 8 := ⟨29,224,(-14),(-14),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2],⟨#[#[5734,6630,7526,8422,8422,7526,6630,0],#[1306,1792,896,0,0,896,1792,2688]],#[#[0],#[5734,6630,7526,8422,8422,7526,6630,0],#[7040,7936,8832,9728,10214,10214,9318,8422,9318,10214,11110,11110,10214,9318,2688]],8422⟩,⟨#[#[7117,6631,7399,8423,8423,7527,6631,0],#[2688,1792,896,0,0,896,1792,1306]],#[#[0],#[7117,6631,7399,8423,8423,7527,6631,0],#[9805,9319,10087,11111,11111,10215,9319,8423,9319,10215,10215,9729,8833,7937,1306]],8423⟩⟩
private def Side47at55Band24 : Band 8 := ⟨31,240,(-14),(-14),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2],⟨#[#[4902,5862,6822,7782,7782,6822,5862,0],#[2880,1920,960,0,0,960,1920,2880]],#[#[0],#[4902,5862,6822,7782,7782,6822,5862,0],#[7782,8742,9702,10662,10662,9702,8742,7782,8742,9702,10662,10662,9702,8742,2880]],7782⟩,⟨#[#[5581,5863,6823,7783,7783,6823,5863,0],#[2880,1920,794,0,0,960,1920,2202]],#[#[0],#[5581,5863,6823,7783,7783,6823,5863,0],#[8461,8743,9703,10663,10663,9703,8743,7783,8743,9703,9985,9985,9025,8065,2202]],7783⟩⟩
private def Side47at55Band25 : Band 8 := ⟨32,128,(-14),(-14),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1],⟨#[#[0,512,794,1306,2586,3098,3418,3930],#[0,512,832,1344,1485,3136,3418,3930]],#[#[0],#[0,512,794,1306,2586,3098,3418,3930],#[0,512,1024,1344,2586,3136,3648,3930,4442,5722,6234,6554,7066,7348,7860]],3930⟩,⟨#[#[4058,3546,3200,2688,1370,858,512,0],#[4058,3546,3200,1882,1370,858,512,0]],#[#[0],#[4058,3546,3200,2688,1370,858,512,0],#[8116,7604,7258,6746,6400,5888,4570,4058,3712,3200,2688,1370,1024,512,0]],4058⟩⟩
private def data : Array (Band 8) := #[Side47at55Band0,Side47at55Band1,Side47at55Band2,Side47at55Band3,Side47at55Band4,Side47at55Band5,Side47at55Band6,Side47at55Band7,Side47at55Band8,Side47at55Band9,Side47at55Band10,Side47at55Band11,Side47at55Band12,Side47at55Band13,Side47at55Band14,Side47at55Band15,Side47at55Band16,Side47at55Band17,Side47at55Band18,Side47at55Band19,Side47at55Band20,Side47at55Band21,Side47at55Band22,Side47at55Band23,Side47at55Band24,Side47at55Band25]
private def bank (j : J) := data[j.val]?.getD Side47at55Band0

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
private theorem trueData : ∀ j, (bank j).accurate pins 8 := by decide +kernel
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item25 : (bank 25).verify = true := by decide +kernel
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
  · exact item25

private def test := oneRow pins free more 8 W R row col bank menu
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
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 8 * parityCharge 8 (bank j).d)) -
      8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137614:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (5,7)) (h41 : q 41 = (6,7))  :
    siteScore q ≤ 137614 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end BranchEightLedger.Dual.Side47at55

namespace BranchEightLedger.Dual.Side47at654Off
open Finset


private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
def ix (s : S) := 8*s.1.val + s.2.val
private def rows : Array ℤ := #[22880,23520,23720,24576,23840,26142,20632,26544,24972,26942,20006,24360,19648,25966,28906,27610,19648,30848,20632,32184,28844,26740,18864,38184,25520,26750,27858,30946,21920,54488,22320,30762,26046,24528,26870,52920,22880,25368,25752,34192,22880,40256,22880,30134,32696,24128,22880,56840,20632,30687,25752,30240,22880,32982,26616,33562,26544,25424,22880,69384,22880,25648,32942,30902]
private def cols : Array ℤ := #[0,(-306),(-7456),(-10544),(-10544),(-7456),0,0,(-306),(-10544),(-15664),(-17920),(-17920),(-15664),(-10544),(-84),(-7456),(-15664),(-19808),(-21600),(-21600),(-19808),(-15664),(-7382),(-10544),(-17920),(-21600),(-22624),(-22624),(-21600),(-17920),(-10544),(-10544),(-17920),(-21600),(-22624),(-22624),(-21600),(-17920),(-10544),(-7456),(-15664),(-19808),(-21600),(-21600),(-19808),(-15664),0,(-284),(-10434),(-15664),(-17920),(-17920),(-15664),(-10434),(-62),0,0,(-7408),(-10544),(-10544),(-7408),0,0]
private def weights : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
private def rs : Array ℤ := #[98,74,58,50,50,58,74,98,74,50,34,26,26,34,50,74,58,34,18,10,10,18,34,58,50,26,10,2,2,10,26,50,50,26,10,2,2,10,26,50,58,34,18,10,10,18,34,58,74,50,34,26,26,34,50,74,98,74,58,50,50,58,74,98]
private def coeff : Array ℕ := #[0,64,32,42,32,48,20,54,32,42,24,50,20,48,24,32,32,48,18,54,24,36,20,44,16,40,24,36,24,56,16,60,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (i : I) (s : S) : Bool := (i != 53 || !([1] : List ℕ).contains (ix s))
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Side47at654OffBand0 : Band 8 := ⟨6,4,(-18),(-14),#[5,17,53],{59,29,47,35,23,11,41},#[3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,144,192,202,202,192,144,0],#[380,178,326,0,0,284,284,294],#[160,144,64,16,0,16,64,74]],#[#[0],#[0,144,192,202,202,192,144,0],#[380,524,572,582,582,572,528,518,486,486,496,496,486,438,294],#[540,684,732,742,742,732,716,678,662,646,656,656,646,630,592,560,560,570,570,560,512,368]],646⟩,⟨#[#[0,74,122,202,202,122,74,0],#[0,48,122,202,10,458,324,778],#[22,70,0,224,336,480,656,800]],#[#[0],#[0,74,122,202,202,122,74,0],#[0,74,122,202,276,458,532,778,852,900,980,980,900,852,778],#[22,96,144,224,336,480,656,800,874,922,1002,1114,1258,1434,1578,1652,1700,1780,1780,1700,1652,1578]],858⟩⟩
private def Side47at654OffBand1 : Band 8 := ⟨7,12,(-63),(-51),#[6,13,20,27,34,48,55,62],{41},#[8,8,8,8,8,8,0,8,8,8,8,8,8,1,8,8,8,8,8,8,2,8,8,8,8,8,8,3,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,6,8,8,8,8,8,8,7,8],⟨#[#[0,1712,1712,1712,1712,1712,1712,0],#[0,254,254,782,926,926,960,960],#[0,332,414,558,558,558,558,558],#[558,558,544,170,0,226,558,558],#[192,192,0,192,192,0,82,192],#[0,1712,1712,1712,1712,1712,1712,0],#[1652,1652,1030,138,0,732,1652,1652],#[336,432,358,0,0,358,454,454]],#[#[0],#[0,1712,1712,1712,1712,1712,1712,0],#[0,1712,1966,1966,2494,2638,2638,2672,2672,2672,2672,2672,2672,2672,960],#[0,1712,2044,2298,2494,2826,2970,3052,3196,3196,3230,3230,3230,3230,3230,3230,3230,3230,3230,3230,3230,1518],#[558,2270,2602,2856,3052,3384,3528,3610,3754,3754,3788,3788,3788,3788,3788,3788,3788,3788,3788,3788,3788,3788,3788,3788,3788,3788,3788,3788,2076],#[750,2462,2794,3048,3244,3576,3720,3802,3946,3946,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,3980,2268],#[750,2462,4174,4506,4760,4956,5288,5432,5514,5658,5658,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,5692,3980,2268],#[2402,4114,5826,6158,6412,6608,6940,7084,7166,7310,7310,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,7344,5632,3920],#[2738,4450,6162,6494,6748,6944,7276,7420,7516,7646,7742,7742,7776,7776,7776,7776,7776,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,7798,6086,4374]],7786⟩,⟨#[#[0,1712,1712,1712,1712,1712,1712,0],#[748,748,506,748,700,204,204,0],#[196,38,0,0,196,196,196,162],#[912,912,558,0,320,912,912,912],#[82,82,0,82,82,0,82,82],#[0,1712,1712,1712,1712,1712,1712,0],#[1664,1664,992,0,48,1056,1664,1664],#[724,628,532,0,96,708,724,688]],#[#[0],#[0,1712,1712,1712,1712,1712,1712,0],#[748,2460,2460,2460,2460,2460,2460,2460,2460,2460,2412,1916,1916,1712,0],#[944,2656,2656,2656,2656,2656,2656,2656,2656,2656,2656,2656,2656,2656,2656,2656,2622,2574,2112,2078,1874,162],#[1856,3568,3568,3568,3568,3568,3568,3568,3568,3568,3568,3568,3568,3568,3568,3568,3568,3568,3568,3568,3568,3568,3568,3534,3486,3024,2990,2786,1074],#[1938,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3650,3616,3568,3106,3072,2868,1156],#[1938,3650,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5362,5328,5280,4818,4784,4580,2868,1156],#[3602,5314,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,7026,6992,6944,6482,6448,6244,4532,2820],#[4326,6038,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7750,7716,7680,7632,7172,7136,6932,5220,3508]],7738⟩⟩
private def Side47at654OffBand2 : Band 8 := ⟨8,8,(-42),(-40),#[7,15,31,39,55,63],{47,23},#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5],⟨#[#[0,0,0,0,0,0,0,0],#[0,284,396,732,924,972,972,972],#[242,182,242,12,0,216,242,242],#[1370,1417,800,0,16,679,1417,1417],#[32,32,0,6,0,6,32,32],#[230,170,230,0,64,204,230,230]],#[#[0],#[0,0,0,0,0,0,0,0],#[0,284,396,732,924,972,972,972,972,972,972,972,972,972,972],#[242,526,638,974,1166,1214,1214,1214,1214,1214,1214,1214,1214,1214,1214,1214,1214,1214,1214,1214,1214,1214],#[1612,1896,2008,2344,2536,2584,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631,2631],#[1644,1928,2040,2376,2568,2616,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663,2663],#[1874,2158,2270,2606,2798,2846,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893,2893]],2893⟩,⟨#[#[0,0,0,0,0,0,0,0],#[924,924,924,924,732,348,348,0],#[384,384,384,0,128,384,234,384],#[1358,1432,859,27,0,859,1432,1432],#[146,146,0,114,114,114,146,146],#[256,256,256,64,0,256,106,256]],#[#[0],#[0,0,0,0,0,0,0,0],#[924,924,924,924,924,924,924,924,924,924,924,732,348,348,0],#[1308,1308,1308,1308,1308,1308,1308,1308,1308,1308,1308,1308,1308,1308,1308,1308,1308,1308,1116,732,732,384],#[2666,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2740,2548,2164,2164,1816],#[2812,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2886,2694,2310,2310,1962],#[3068,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,3142,2950,2566,2566,2218]],3142⟩⟩
private def Side47at654OffBand3 : Band 8 := ⟨9,12,(-35),(-49),#[8,17,26,44,53,62],{35},#[6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,5,6],⟨#[#[0,372,372,372,372,372,372,0],#[418,418,418,418,418,364,10,0],#[0,372,228,68,212,426,460,414],#[458,458,422,0,0,422,546,520],#[812,908,686,0,160,658,996,996],#[8,104,96,0,0,96,138,192]],#[#[0],#[0,372,372,372,372,372,372,0],#[418,790,790,790,790,790,790,790,790,790,790,736,382,372,0],#[418,790,1162,1162,1162,1162,1216,1250,1250,1250,1250,1250,1250,1250,1250,1250,1250,1204,1150,832,786,414],#[876,1248,1620,1620,1620,1620,1674,1708,1708,1708,1708,1708,1762,1796,1796,1796,1796,1796,1796,1796,1796,1796,1796,1770,1724,1670,1352,1306,934],#[1688,2060,2432,2528,2528,2528,2528,2582,2616,2616,2616,2616,2670,2704,2704,2704,2704,2704,2758,2792,2792,2792,2792,2792,2792,2792,2792,2792,2792,2792,2766,2720,2666,2348,2302,1930],#[1696,2068,2440,2536,2632,2632,2632,2632,2686,2720,2720,2720,2720,2774,2808,2808,2808,2808,2808,2862,2896,2896,2896,2896,2896,2950,2984,2984,2984,2984,2984,2984,2984,2984,2984,2984,2984,2958,2912,2858,2540,2494,2122]],2796⟩,⟨#[#[0,384,384,372,372,384,384,0],#[152,44,336,0,288,288,288,300],#[228,228,192,192,48,0,192,118],#[484,484,448,0,0,448,226,410],#[1414,0,1318,454,294,1022,1330,1378],#[210,114,0,18,114,174,174,138]],#[#[0],#[0,384,384,372,372,384,384,0],#[152,536,536,720,720,708,708,720,720,684,672,672,684,684,300],#[380,764,764,948,948,948,936,948,948,948,912,912,912,912,912,876,876,864,876,876,802,418],#[864,1248,1248,1432,1432,1432,1432,1432,1432,1432,1432,1396,1396,1396,1396,1396,1360,1360,1360,1360,1360,1324,1312,1324,1324,1286,1286,1212,828],#[2278,2662,2662,2846,2846,2846,2846,2846,2846,2846,2846,2810,2810,2810,2810,2810,2810,2810,2774,2774,2774,2774,2774,2738,2738,2738,2738,2738,2702,2690,2702,2702,2664,2664,2590,2206],#[2488,2872,2872,3056,3056,3056,3056,3056,3056,3056,3056,3020,3020,3020,3020,3020,3020,3020,2984,2984,2984,2984,2984,2984,2948,2948,2948,2948,2948,2912,2912,2912,2912,2912,2876,2876,2876,2876,2840,2838,2802,2728,2344]],2936⟩⟩
private def Side47at654OffBand4 : Band 8 := ⟨10,8,(-28),(-28),#[9,19,39,49],{59,29},#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[261,256,0,261,261,0,146,261],#[40,115,294,0,0,211,158,273],#[21,48,27,21,5,0,26,21],#[289,268,262,0,0,262,158,241]],#[#[0],#[261,256,0,261,261,0,146,261],#[301,376,555,550,376,555,555,534,529,555,534,534,472,419,534],#[322,397,576,603,598,577,603,603,582,577,603,582,582,576,555,582,576,560,555,534,560,555],#[611,686,865,892,887,866,892,892,871,866,892,871,871,865,844,871,865,849,844,823,849,844,823,817,801,822,817,801,796]],844⟩,⟨#[#[141,146,0,141,146,0,146,146],#[174,82,320,0,0,320,5,293],#[27,27,0,0,27,0,0,32],#[315,69,288,0,0,288,69,241]],#[#[0],#[141,146,0,141,146,0,146,146],#[315,320,461,466,320,461,466,434,466,466,434,466,466,439,439],#[342,347,488,493,493,488,493,493,493,493,498,493,493,498,466,498,498,466,498,498,471,471],#[657,662,803,808,808,803,808,808,808,808,813,808,808,813,781,813,813,786,813,813,786,786,759,786,786,759,759,712,712]],781⟩⟩
private def Side47at654OffBand5 : Band 8 := ⟨11,20,(-35),(-35),#[10,21,32,43,54],∅,#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5],⟨#[#[0,1904,1938,1938,1938,1938,1904,0],#[162,162,0,162,162,0,162,162],#[0,98,98,98,98,98,98,0],#[0,0,0,0,0,0,0,0],#[64,64,0,64,64,0,64,64]],#[#[0],#[0,1904,1938,1938,1938,1938,1904,0],#[162,2066,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2100,2066,162],#[162,2066,2164,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2164,2066,162],#[162,2066,2164,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2198,2164,2066,162],#[226,2130,2228,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2262,2228,2130,226]],2242⟩,⟨#[#[0,1904,1968,1938,1938,1968,1904,0],#[82,52,0,82,82,0,52,82],#[0,128,128,98,98,128,128,0],#[80,0,80,80,80,80,0,80],#[64,64,0,64,64,0,64,64]],#[#[0],#[0,1904,1968,1938,1938,1968,1904,0],#[82,1986,2050,2020,2020,2050,2050,2020,2050,2050,2020,2020,2050,1986,82],#[82,1986,2114,2178,2178,2148,2178,2178,2178,2178,2178,2178,2178,2178,2178,2178,2148,2178,2178,2114,1986,82],#[162,2066,2194,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2258,2194,2066,162],#[226,2130,2258,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2322,2258,2130,226]],2302⟩⟩
private def Side47at654OffBand6 : Band 8 := ⟨12,8,3,(-5),#[],{59,47,35,23,11},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],(-72)⟩,⟨#[],#[#[0]],(-200)⟩⟩
private def Side47at654OffBand7 : Band 8 := ⟨13,24,(-28),(-28),#[12,25,38,51],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[0,2000,2096,2096,2096,2096,2000,0],#[256,256,0,256,256,0,242,256],#[192,192,192,0,0,192,192,192],#[16,16,16,0,0,16,2,16]],#[#[0],#[0,2000,2096,2096,2096,2096,2000,0],#[256,2256,2352,2352,2352,2352,2352,2352,2352,2352,2352,2352,2352,2256,256],#[448,2448,2544,2544,2544,2544,2544,2544,2544,2544,2544,2544,2544,2544,2544,2544,2544,2544,2544,2544,2448,448],#[464,2464,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2560,2464,464]],2560⟩,⟨#[#[0,2000,2096,2096,2096,2096,2000,0],#[146,146,0,146,146,0,146,146],#[192,192,192,0,0,192,192,192],#[112,0,112,96,96,112,16,112]],#[#[0],#[0,2000,2096,2096,2096,2096,2000,0],#[146,2146,2242,2242,2242,2242,2242,2242,2242,2242,2242,2242,2242,2146,146],#[338,2338,2434,2434,2434,2434,2434,2434,2434,2434,2434,2434,2434,2434,2434,2434,2434,2434,2434,2434,2338,338],#[450,2450,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2546,2450,450]],2546⟩⟩
private def Side47at654OffBand8 : Band 8 := ⟨14,12,(-28),(-16),#[13,27,55],{41},#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3],⟨#[#[1072,928,672,448,304,0,112,64],#[1008,960,816,384,240,96,48,0],#[1008,960,624,384,240,96,48,0]],#[#[0],#[1072,928,672,448,304,0,112,64],#[2080,2032,1888,1744,1488,1264,1120,1072,1024,880,448,304,160,112,64],#[3088,3040,2992,2848,2704,2448,2224,2080,2032,1984,1840,1504,1264,1120,1072,1024,880,448,304,160,112,64]],1072⟩,⟨#[#[0,48,96,206,254,398,592,748],#[0,48,96,206,350,590,638,748],#[0,48,96,206,254,398,638,748]],#[#[0],#[0,48,96,206,254,398,592,748],#[0,48,96,206,350,590,638,748,796,844,988,1182,1338,1386,1496],#[0,48,96,206,350,590,638,748,796,844,988,1228,1338,1386,1496,1544,1626,1820,1976,2086,2134,2244]],796⟩⟩
private def Side47at654OffBand9 : Band 8 := ⟨15,16,(-14),(-14),#[14,44],{59,29},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[110,174,126,238,238,128,64,0],#[238,174,64,0,0,64,64,128]],#[#[0],#[110,174,126,238,238,128,64,0],#[348,412,364,476,476,412,302,238,302,302,366,366,256,192,128]],238⟩,⟨#[#[0,64,78,238,238,78,64,0],#[238,174,64,0,0,64,174,238]],#[#[0],#[0,64,78,238,238,78,64,0],#[238,302,316,476,476,412,302,238,302,412,476,476,316,302,238]],238⟩⟩
private def Side47at654OffBand10 : Band 8 := ⟨16,16,(-28),(-14),#[15,31,63],{47},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[#[1020,862,798,478,286,222,64,0],#[1020,862,798,478,286,222,64,0],#[1020,862,798,478,286,222,64,0]],#[#[0],#[1020,862,798,478,286,222,64,0],#[2040,1882,1818,1660,1596,1276,1084,1020,862,798,478,286,222,64,0],#[3060,2902,2838,2680,2616,2458,2394,2074,1882,1818,1660,1596,1276,1084,1020,862,798,478,286,222,64,0]],1020⟩,⟨#[#[0,64,174,238,430,750,640,924],#[0,64,174,238,430,750,814,924],#[0,64,174,238,430,750,814,924]],#[#[0],#[0,64,174,238,430,750,640,924],#[0,64,174,238,430,750,814,924,988,1180,1500,1564,1674,1738,1848],#[0,64,174,238,430,750,814,924,988,1180,1500,1564,1674,1738,1930,2250,2314,2424,2488,2598,2662,2772]],924⟩⟩
private def Side47at654OffBand11 : Band 8 := ⟨17,32,(-21),(-21),#[16,33,50],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,2000,2096,2096,2096,2096,2000,0],#[0,464,464,416,416,464,464,0],#[0,192,192,192,192,192,192,0]],#[#[0],#[0,2000,2096,2096,2096,2096,2000,0],#[0,2000,2464,2560,2560,2560,2560,2560,2560,2560,2560,2560,2464,2000,0],#[0,2000,2464,2656,2752,2752,2752,2752,2752,2752,2752,2752,2752,2752,2752,2752,2752,2752,2656,2464,2000,0]],2720⟩,⟨#[#[0,2000,2096,2096,2096,2096,2000,0],#[0,464,464,416,416,464,464,0],#[0,192,192,192,192,192,192,0]],#[#[0],#[0,2000,2096,2096,2096,2096,2000,0],#[0,2000,2464,2560,2560,2560,2560,2560,2560,2560,2560,2560,2464,2000,0],#[0,2000,2464,2656,2752,2752,2752,2752,2752,2752,2752,2752,2752,2752,2752,2752,2752,2752,2656,2464,2000,0]],2720⟩⟩
private def Side47at654OffBand12 : Band 8 := ⟨18,12,(-7),(-21),#[17,53],{35},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[120,96,0,0,0,96,288,576],#[120,120,24,0,0,96,288,576]],#[#[0],#[120,96,0,0,0,96,288,576],#[240,240,216,120,120,216,408,696,696,600,576,576,672,864,1152]],108⟩,⟨#[#[1000,712,520,424,328,232,192,0],#[1000,712,520,328,232,192,96,0]],#[#[0],#[1000,712,520,424,328,232,192,0],#[2000,1712,1520,1424,1328,1232,1192,1000,712,520,424,384,288,192,0]],412⟩⟩
private def Side47at654OffBand13 : Band 8 := ⟨19,36,(-21),(-21),#[18,37,56],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3],⟨#[#[0,1712,1712,1712,1712,1712,1712,0],#[0,176,176,176,176,176,176,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,1712,1712,1712,1712,1712,1712,0],#[0,1712,1888,1888,1888,1888,1888,1888,1888,1888,1888,1888,1888,1712,0],#[0,1712,1888,1888,1888,1888,1888,1888,1888,1888,1888,1888,1888,1888,1888,1888,1888,1888,1888,1888,1712,0]],1852⟩,⟨#[#[0,1712,1712,1712,1712,1712,1712,0],#[0,320,320,176,176,320,320,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,1712,1712,1712,1712,1712,1712,0],#[0,1712,2032,2032,2032,2032,2032,2032,2032,2032,2032,2032,2032,1712,0],#[0,1712,2032,2032,2032,2032,2032,2032,2032,2032,2032,2032,2032,2032,2032,2032,2032,2032,2032,2032,1712,0]],1996⟩⟩
private def Side47at654OffBand14 : Band 8 := ⟨20,16,(-21),(-21),#[19,39],{59},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[768,384,128,0,0,103,231,487],#[768,384,128,0,0,128,384,487]],#[#[0],#[768,384,128,0,0,103,231,487],#[1536,1152,896,768,768,896,1152,1255,871,615,487,487,615,871,974]],471⟩,⟨#[#[768,384,128,0,0,128,256,467],#[768,384,128,0,0,128,339,467]],#[#[0],#[768,384,128,0,0,128,256,467],#[1536,1152,896,768,768,896,1107,1235,851,595,467,467,595,806,934]],451⟩⟩
private def Side47at654OffBand15 : Band 8 := ⟨21,24,(-21),(-9),#[20,62],{41},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2],⟨#[#[1152,576,192,0,0,48,240,546],#[1152,576,192,0,0,192,498,546]],#[#[0],#[1152,576,192,0,0,48,240,546],#[2304,1728,1344,1152,1152,1344,1650,1698,1122,738,546,546,738,1044,1092]],522⟩,⟨#[#[546,354,196,196,0,0,196,580],#[542,350,350,192,0,0,192,576]],#[#[0],#[546,354,196,196,0,0,196,580],#[1088,896,896,738,546,546,738,1122,930,930,772,580,580,772,1156]],522⟩⟩
private def Side47at654OffBand16 : Band 8 := ⟨22,20,(-14),(-14),#[21,43],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[30,110,80,160,160,80,0,30],#[130,160,80,0,0,80,50,130]],#[#[0],#[30,110,80,160,160,80,0,30],#[160,240,270,290,320,320,240,160,240,240,290,290,210,130,160]],160⟩,⟨#[#[0,80,50,130,130,50,80,0],#[130,50,80,0,0,80,50,130]],#[#[0],#[0,80,50,130,130,50,80,0],#[130,210,180,260,260,210,210,130,210,210,260,260,180,210,130]],130⟩⟩
private def Side47at654OffBand17 : Band 8 := ⟨23,44,(-14),(-14),#[22,45],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[2416,2240,2416,2480,2480,2416,2240,0],#[0,656,480,416,416,480,656,480]],#[#[0],#[2416,2240,2416,2480,2480,2416,2240,0],#[2416,3072,2896,3072,3136,3136,3072,2896,3072,3136,3136,3072,2896,2720,480]],2896⟩,⟨#[#[0,2240,2416,2480,2480,2416,2240,0],#[0,656,480,416,416,480,656,0]],#[#[0],#[0,2240,2416,2480,2480,2416,2240,0],#[0,2240,2896,3072,3136,3136,3072,2896,3072,3136,3136,3072,2896,2240,0]],2896⟩⟩
private def Side47at654OffBand18 : Band 8 := ⟨24,16,0,2,#[],{47,23},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],0⟩,⟨#[],#[#[0]],(-64)⟩⟩
private def Side47at654OffBand19 : Band 8 := ⟨25,40,(-14),(-14),#[24,49],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,160,320,224,224,320,160,0],#[320,160,0,96,96,0,160,320]],#[#[0],#[0,160,320,224,224,320,160,0],#[320,480,640,544,544,640,480,320,480,640,544,544,640,480,320]],320⟩,⟨#[#[0,160,320,224,224,320,160,0],#[320,160,0,96,96,0,160,320]],#[#[0],#[0,160,320,224,224,320,160,0],#[320,480,640,544,544,640,480,320,480,640,544,544,640,480,320]],320⟩⟩
private def Side47at654OffBand20 : Band 8 := ⟨26,24,(-14),(-14),#[25,51],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,96,96,192,192,96,0,0],#[192,192,96,0,0,96,96,192]],#[#[0],#[0,96,96,192,192,96,0,0],#[192,288,288,384,384,384,288,192,288,288,384,384,288,192,192]],192⟩,⟨#[#[0,96,96,192,192,96,96,0],#[192,96,96,0,0,96,80,192]],#[#[0],#[0,96,96,192,192,96,96,0],#[192,288,288,384,384,288,288,192,288,288,384,384,288,288,192]],192⟩⟩
private def Side47at654OffBand21 : Band 8 := ⟨27,36,(-14),(-14),#[26,53],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2],⟨#[#[462,342,486,864,720,288,144,0],#[864,720,288,144,0,144,522,402]],#[#[0],#[462,342,486,864,720,288,144,0],#[1326,1206,1350,1728,1584,1440,1008,864,1008,1386,1266,1122,690,546,402]],864⟩,⟨#[#[0,144,288,480,624,480,180,36],#[588,288,144,0,144,288,480,624]],#[#[0],#[0,144,288,480,624,480,180,36],#[588,732,876,1068,1212,1068,768,624,768,960,1104,1248,1104,804,660]],624⟩⟩
private def Side47at654OffBand22 : Band 8 := ⟨28,24,(-14),(-14),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2],⟨#[#[0,0,96,384,698,986,890,960],#[26,96,0,96,384,672,986,986]],#[#[0],#[0,0,96,384,698,986,890,960],#[26,96,122,410,724,1012,1082,986,1082,1370,1684,1972,1972,1946,1946]],986⟩,⟨#[#[970,874,970,874,410,122,26,0],#[970,944,480,192,96,0,96,0]],#[#[0],#[970,874,970,874,410,122,26,0],#[1940,1914,1940,1914,1818,1354,1066,970,1066,970,874,410,122,96,0]],970⟩⟩
private def Side47at654OffBand23 : Band 8 := ⟨29,56,(-14),(-14),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2],⟨#[#[0,224,416,624,624,416,224,304],#[320,400,176,0,0,176,400,624]],#[#[0],#[0,224,416,624,624,416,224,304],#[320,544,736,944,1024,1024,816,624,848,1040,1248,1248,1040,848,928]],624⟩,⟨#[#[0,1616,1792,2016,2016,1840,1616,0],#[624,400,176,0,0,224,400,320]],#[#[0],#[0,1616,1792,2016,2016,1840,1616,0],#[624,2240,2416,2640,2640,2464,2240,2016,2240,2416,2416,2336,2160,1936,320]],2016⟩⟩
private def Side47at654OffBand24 : Band 8 := ⟨31,60,(-14),(-14),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2],⟨#[#[0,240,384,624,624,384,240,128],#[496,384,240,0,0,240,384,624]],#[#[0],#[0,240,384,624,624,384,240,128],#[496,736,880,1120,1120,1008,864,624,864,1008,1248,1248,1008,864,752]],624⟩,⟨#[#[0,1424,1568,1808,1808,1568,1424,0],#[624,384,240,0,0,240,384,496]],#[#[0],#[0,1424,1568,1808,1808,1568,1424,0],#[624,2048,2192,2432,2432,2192,2048,1808,2048,2192,2304,2304,2064,1920,496]],1808⟩⟩
private def Side47at654OffBand25 : Band 8 := ⟨32,32,(-14),(-14),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1],⟨#[#[0,128,256,384,588,716,844,972],#[0,128,256,384,512,716,844,972]],#[#[0],#[0,128,256,384,588,716,844,972],#[0,128,256,384,588,716,844,972,1100,1304,1432,1560,1688,1816,1944]],972⟩,⟨#[#[1140,986,858,730,410,282,128,0],#[1140,986,858,538,410,282,128,0]],#[#[0],#[1140,986,858,730,410,282,128,0],#[2280,2126,1998,1870,1716,1588,1268,1140,1012,858,730,410,282,128,0]],1140⟩⟩
private def data : Array (Band 8) := #[Side47at654OffBand0,Side47at654OffBand1,Side47at654OffBand2,Side47at654OffBand3,Side47at654OffBand4,Side47at654OffBand5,Side47at654OffBand6,Side47at654OffBand7,Side47at654OffBand8,Side47at654OffBand9,Side47at654OffBand10,Side47at654OffBand11,Side47at654OffBand12,Side47at654OffBand13,Side47at654OffBand14,Side47at654OffBand15,Side47at654OffBand16,Side47at654OffBand17,Side47at654OffBand18,Side47at654OffBand19,Side47at654OffBand20,Side47at654OffBand21,Side47at654OffBand22,Side47at654OffBand23,Side47at654OffBand24,Side47at654OffBand25]
private def bank (j : J) := data[j.val]?.getD Side47at654OffBand0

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
private theorem trueData : ∀ j, (bank j).accurate pins 2 := by decide +kernel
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item25 : (bank 25).verify = true := by decide +kernel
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
  · exact item25

private def test := oneRow pins free more 2 W R row col bank menu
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
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 2 * parityCharge 8 (bank j).d)) -
      2 * (∑ d ∈ range (64+1), parityCharge 8 d) < 2 * (4*((137615:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (5,7)) (h41 : q 41 = (0,6)) (m53 : ([1] : List ℕ).contains (ix (q 53)) = false) :
    siteScore q ≤ 137615 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (0,6) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e53 : i = 53
    · subst i; unfold more; rw [m53]; decide +kernel
    simp [more,e53]
  apply account q 2 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end BranchEightLedger.Dual.Side47at654Off

namespace BranchEightLedger.Dual.Side47at654On
open Finset


private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
def ix (s : S) := 8*s.1.val + s.2.val
private def rows : Array ℤ := #[365361,375601,378801,392497,380721,416689,327857,423217,398507,427825,317873,389760,312113,419968,460453,436724,312113,440582,327857,512171,456326,426929,299569,610944,406833,427825,271470,499243,350513,871808,354865,489205,415793,389425,426673,846720,365361,403633,413617,541794,365361,644096,365361,480177,522094,383793,365361,909440,327857,488753,413105,482609,365361,601472,424369,525271,423217,407345,365361,1110144,365361,408881,523247,486643]
private def cols : Array ℤ := #[0,0,(-117809),(-167217),(-167217),(-117809),0,0,(-3511),(-167217),(-249137),(-286001),(-286001),(-249137),(-167217),512,(-117809),(-249137),(-316209),(-344881),(-344881),(-316209),(-249137),(-114286),(-167217),(-286001),(-344881),(-361265),(-361265),(-344881),(-286001),(-167217),(-167217),(-286001),(-344881),(-361265),(-361265),(-344881),(-286001),(-167217),(-117809),(-248625),(-316209),(-344881),(-344881),(-316209),(-249137),0,(-4023),(-164913),(-249137),(-286001),(-286001),(-249137),(-164779),0,0,0,(-117041),(-167217),(-167217),(-117041),0,0]
private def weights : Array ℤ := #[64,96,106,128,112,158,118,160,148,168,114,210,112,174,186,192,112,218,118,224,196,166,108,258,152,168,184,230,120,278,124,224,156,144,166,270,64,150,154,256,64,272,64,198,228,140,64,290,118,208,154,200,64,254,162,262,160,152,64,354,64,156,238,224]
private def rs : Array ℤ := #[98,74,58,50,50,58,74,98,74,50,34,26,26,34,50,74,58,34,18,10,10,18,34,58,50,26,10,2,2,10,26,50,50,26,10,2,2,10,26,50,58,34,18,10,10,18,34,58,74,50,34,26,26,34,50,74,98,74,58,50,50,58,74,98]
private def coeff : Array ℕ := #[0,64,32,42,32,48,20,54,32,42,24,50,20,48,24,32,32,48,18,54,24,36,20,44,16,40,24,36,24,56,16,60,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,1),none,none,none,none,none,some (0,0),none,none,none,none]
private def emptySeats : Array Bool := #[false,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Side47at654OnBand0 : Band 8 := ⟨6,64,(-18),(-12),#[5,17],{59,29,47,35,23,11,41,53},#[2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,2560,3584,3328,3328,3072,2304,0],#[8302,0,6254,5230,5230,4974,4974,4718]],#[#[0],#[0,2560,3584,3328,3328,3072,2304,0],#[8302,10862,11886,11630,11630,11374,10606,9326,8558,8302,8302,8046,7790,7022,4718]],8302⟩,⟨#[#[0,768,2048,3328,3328,2048,4352,0],#[8314,8570,9338,0,3072,10362,11642,12922]],#[#[0],#[0,768,2048,3328,3328,2048,4352,0],#[8314,9082,10362,11642,11898,12666,12666,12922,13690,14970,16250,16250,15994,17274,12922]],12666⟩⟩
private def Side47at654OnBand1 : Band 8 := ⟨7,192,(-63),(-51),#[6,13,20,27,34,48,55,62],{41},#[8,8,8,8,8,8,0,8,8,8,8,8,8,1,8,8,8,8,8,8,2,8,8,8,8,8,8,3,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,6,8,8,8,8,8,8,7,8],⟨#[#[0,28160,28160,28160,28160,28160,28160,0],#[0,2865,4401,9826,12337,9984,13873,13873],#[0,5425,6193,8497,8497,8497,8363,8497],#[7888,9424,7437,768,0,6425,9424,9424],#[3072,3072,0,3072,3072,0,3072,3072],#[0,28160,28160,28160,28160,28160,28160,0],#[26270,27806,11324,0,975,11800,27806,27806],#[1414,6022,4925,0,0,3901,5437,6022]],#[#[0],#[0,28160,28160,28160,28160,28160,28160,0],#[0,28160,31025,32561,37986,40497,40497,42033,42033,42033,42033,42033,42033,42033,13873],#[0,28160,33585,36450,37986,43411,45922,46690,48994,48994,50530,50530,50530,50530,50530,50530,50530,50530,50530,50530,50530,22370],#[7888,36048,41473,44338,45874,51299,53810,55346,56882,58418,58418,59954,59954,59954,59954,59954,59954,59954,59954,59954,59954,59954,59954,59954,59954,59954,59954,59954,31794],#[10960,39120,44545,47410,48946,54371,56882,58418,59954,61490,61490,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,63026,34866],#[10960,39120,67280,72705,75570,77106,82531,85042,86578,88114,89650,89650,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,91186,63026,34866],#[37230,65390,93550,98975,101840,103376,108801,111312,112848,114384,115920,117456,117456,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,118992,90832,62672],#[38644,66804,94964,100389,104997,107862,110215,114823,117334,118870,120406,121942,123478,123478,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,125014,96854,68694]],124822⟩,⟨#[#[0,28160,28160,28160,28160,28160,28160,0],#[8704,8704,5376,8704,7936,0,1792,256],#[7546,0,634,4474,7546,7546,6778,6778],#[10630,0,9679,1158,1926,10630,10630,10630],#[3072,3072,0,3072,3072,0,3072,3072],#[0,28160,28160,28160,28160,28160,28160,0],#[28806,8838,25844,0,2487,18871,28806,28806],#[15238,0,12276,6132,6132,13812,15238,12166]],#[#[0],#[0,28160,28160,28160,28160,28160,28160,0],#[8704,36864,36864,36864,36864,36864,36864,36864,36864,36864,36096,29952,29952,28416,256],#[16250,44410,44410,44410,44410,44410,44410,44410,44410,44410,44410,44410,44410,44410,44410,43642,43642,42874,36730,36730,35194,7034],#[26880,55040,55040,55040,55040,55040,55040,55040,55040,55040,55040,55040,55040,55040,55040,55040,55040,55040,55040,55040,55040,55040,54272,54272,53504,47360,47360,45824,17664],#[29952,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,58112,57344,57344,56576,50432,50432,48896,20736],#[29952,58112,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,86272,85504,85504,84736,78592,78592,77056,48896,20736],#[58758,86918,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,115078,114310,114310,113542,107398,107398,105862,77702,49542],#[73996,102156,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,130316,129548,129548,128780,125708,122636,121100,118028,89868,61708]],130124⟩⟩
private def Side47at654OnBand2 : Band 8 := ⟨8,128,(-42),(-40),#[7,15,31,39,55,63],{47,23},#[6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,5],⟨#[#[0,0,0,0,0,0,0,0],#[0,5852,9570,13288,16360,17213,17213,17213],#[2170,2170,1341,0,1024,244,2170,2170],#[19017,22735,10557,0,0,10057,22735,22735],#[512,1024,512,0,0,512,1024,1024],#[4901,4901,4389,3048,0,2975,4901,4901]],#[#[0],#[0,0,0,0,0,0,0,0],#[0,5852,9570,13288,16360,17213,17213,17213,17213,17213,17213,17213,17213,17213,17213],#[2170,8022,11740,15458,18530,19383,19383,19383,19383,19383,19383,19383,19383,19383,19383,19383,19383,19383,19383,19383,19383,19383],#[21187,27039,30757,34475,38193,41265,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118,42118],#[21699,27551,31269,34987,38705,41777,42630,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142,43142],#[26600,32452,36170,39888,43606,46678,47531,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043,48043]],48043⟩,⟨#[#[0,0,0,0,0,0,0,0],#[16043,16043,16043,16043,12971,6827,3280,0],#[6144,171,6144,0,2048,6144,6144,6144],#[26246,0,17798,3718,3718,17286,26246,26758],#[12166,0,4242,11654,11654,12166,12166,12166],#[5973,0,5973,2901,1877,5973,5973,5973]],#[#[0],#[0,0,0,0,0,0,0,0],#[16043,16043,16043,16043,16043,16043,16043,16043,16043,16043,16043,12971,6827,3280,0],#[22187,22187,22187,22187,22187,22187,22187,22187,22187,22187,22187,22187,22187,22187,22187,22187,22187,22187,19115,12971,9424,6144],#[48433,48433,48433,48433,48433,48433,48433,48945,48945,48945,48945,48945,48945,48945,48945,48945,48945,48945,48945,48945,48945,48945,48945,48945,48945,45873,39729,36182,32902],#[60599,60599,60599,60599,60599,60599,60599,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,61111,58039,51895,48348,45068],#[66572,66572,66572,66572,66572,66572,66572,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,67084,64012,57868,54321,51041]],67084⟩⟩
private def Side47at654OnBand3 : Band 8 := ⟨9,192,(-35),(-47),#[8,17,26,44,62],{35,53},#[5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5],⟨#[#[0,5827,5510,5510,5510,5510,5827,0],#[0,5827,5827,5510,5510,2499,1365,2816],#[0,34243,57600,84163,100791,95683,112445,112128],#[4730,4413,4413,0,0,4413,7363,7046],#[0,1536,1219,1219,1219,2243,4169,4169]],#[#[0],#[0,5827,5510,5510,5510,5510,5827,0],#[0,5827,11654,11654,11337,11337,11337,11654,11654,11337,11337,8326,8326,8643,2816],#[0,34243,57600,84163,100791,106618,112445,118272,124099,124099,123782,123782,123782,124099,124099,123782,123782,123465,120771,121088,120771,114944],#[4730,38973,62330,88893,105521,111348,117175,123002,128829,128829,128512,128512,128512,128829,131462,131462,131145,131145,131145,131462,131462,131145,131145,130828,130511,128451,128134,127817,121990],#[4730,38973,62330,88893,105521,111348,117175,123002,128829,130365,130365,130048,130048,131072,132998,132998,132998,132681,132681,133705,135631,135631,135631,135314,135314,135631,135631,135631,135314,135314,134997,134680,132620,132303,131986,126159]],132489⟩,⟨#[#[0,6144,5827,5985,5510,5827,6144,0],#[0,6144,16579,31037,37181,43325,48750,51773],#[0,15494,38083,58368,68803,72643,72960,66816],#[8923,0,8765,829,670,8606,5351,6046],#[1852,1852,1536,0,0,1536,1852,1694]],#[#[0],#[0,6144,5827,5985,5510,5827,6144,0],#[0,6144,16579,31037,37181,43325,49469,54894,57917,57600,57758,57283,57600,57917,51773],#[0,15494,38083,58368,68803,74947,89405,99840,105984,112128,118272,123697,127537,130560,130877,130560,130718,130243,130560,130877,124733,118589],#[8923,24417,47006,67291,77726,83870,98328,108763,114907,121051,127195,132620,136460,139483,139800,139483,139642,139325,139483,139800,139325,139642,138849,139166,139483,136606,136923,130779,124635],#[10775,26269,48858,69143,79578,85722,100180,110615,116759,122903,129047,134472,138312,141335,141652,141652,141494,141494,141335,141652,141652,141494,141494,141336,141336,141652,141494,141494,141336,141019,141335,141177,138775,138617,132473,126329]],141144⟩⟩
private def Side47at654OnBand4 : Band 8 := ⟨10,128,(-28),(-28),#[9,19,39,49],{59,29},#[4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[4608,4096,3827,4608,4608,0,4096,4608],#[1670,1158,2682,317,317,2682,0,3462],#[0,0,0,0,0,0,512,0],#[5376,4864,5376,0,0,5376,2560,4608]],#[#[0],#[4608,4096,3827,4608,4608,0,4096,4608],#[6278,5766,7290,6778,6509,7290,7290,8070,7558,7290,8070,8070,7290,7558,8070],#[6278,6278,7290,7290,7290,7290,7290,8070,8070,8070,8070,8070,8070,8582,8070,8070,8582,8582,8070,8070,8582,8070],#[11654,11654,12666,12666,12666,12666,12666,13446,13446,13446,13446,13446,13446,13958,13446,13958,13958,13958,13958,13958,13958,13958,13958,13446,13446,13958,13446,13190,12678]],13446⟩,⟨#[#[3584,4096,0,3584,3584,0,4096,3584],#[4364,0,5376,256,256,5376,2048,5376],#[512,0,0,0,0,512,0,512],#[4608,1280,4608,0,0,4608,1280,4608]],#[#[0],#[3584,4096,0,3584,3584,0,4096,3584],#[7948,8460,8960,9472,7948,8960,9472,8960,9472,8960,8960,9472,8960,9472,8960],#[8460,8972,9472,9984,9472,9472,9984,9472,9984,9472,9984,9984,9472,9984,9472,9984,9984,9472,9984,9472,9984,9472],#[13068,13580,14080,14592,14080,14592,14592,14080,14592,14080,14592,14592,14592,14592,14080,14592,14592,14592,14592,14080,14592,14592,14592,14592,14080,14592,14080,14592,14080]],14080⟩⟩
private def Side47at654OnBand5 : Band 8 := ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,#[5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5],⟨#[#[0,31232,31744,31744,31744,31744,31232,0],#[2048,2048,2048,2048,2048,0,2048,2048],#[1024,1536,1536,0,0,1536,1536,1024],#[0,0,0,0,0,0,0,0],#[1024,1024,0,1024,1024,0,1024,1024]],#[#[0],#[0,31232,31744,31744,31744,31744,31232,0],#[2048,33280,33792,33792,33792,33792,33792,33792,33792,33792,33792,33792,33792,33280,2048],#[3072,34304,34816,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,34816,34304,3072],#[3072,34304,34816,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,34816,34304,3072],#[4096,35328,35840,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,35840,35328,4096]],36032⟩,⟨#[#[0,31232,32256,31744,31744,32256,31232,0],#[768,256,0,768,768,0,256,768],#[1024,1536,1536,0,0,1536,1536,1024],#[1792,0,1792,1792,1792,1792,0,1792],#[1024,1024,0,1024,1024,0,1024,1024]],#[#[0],#[0,31232,32256,31744,31744,32256,31232,0],#[768,32000,33024,32512,32512,33024,33024,32512,33024,33024,32512,32512,33024,32000,768],#[1792,33024,34048,34560,34560,34048,34560,34560,34560,34560,34560,34560,34560,34560,34560,34560,34048,34560,34560,34048,33024,1792],#[3584,34816,35840,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,36352,35840,34816,3584],#[4608,35840,36864,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,37376,36864,35840,4608]],37056⟩⟩
private def Side47at654OnBand6 : Band 8 := ⟨12,128,3,(-5),#[],{59,47,35,23,11},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],(-1152)⟩,⟨#[],#[#[0]],(-3200)⟩⟩
private def Side47at654OnBand7 : Band 8 := ⟨13,384,(-28),(-28),#[12,25,38,51],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[#[0,32768,34304,34304,34304,34304,32768,0],#[3328,2560,3328,3328,3328,0,3328,3328],#[0,1536,1536,0,0,1536,1536,0],#[768,0,768,512,512,768,768,768]],#[#[0],#[0,32768,34304,34304,34304,34304,32768,0],#[3328,36096,37632,37632,37632,37632,37632,37632,37632,37632,37632,37632,37632,36096,3328],#[3328,36096,37632,39168,39168,39168,39168,39168,39168,39168,39168,39168,39168,39168,39168,39168,39168,39168,39168,37632,36096,3328],#[4096,36864,38400,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,39936,38400,36864,4096]],39936⟩,⟨#[#[0,32768,34304,34304,34304,34304,32768,0],#[1024,1024,0,1024,1024,0,1024,1024],#[0,1536,1536,0,0,1536,1536,0],#[1792,0,1792,1536,1536,1792,0,1792]],#[#[0],#[0,32768,34304,34304,34304,34304,32768,0],#[1024,33792,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,35328,33792,1024],#[1024,33792,35328,36864,36864,36864,36864,36864,36864,36864,36864,36864,36864,36864,36864,36864,36864,36864,36864,35328,33792,1024],#[2816,35584,37120,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,38656,37120,35584,2816]],38656⟩⟩
private def Side47at654OnBand8 : Band 8 := ⟨14,192,(-28),(-16),#[13,27,55],{41},#[3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3],⟨#[#[14641,14080,6912,6351,3840,1329,768,0],#[14641,14080,11569,7680,3840,1329,768,0],#[14848,14080,10191,6351,3840,1536,768,0]],#[#[0],#[14641,14080,6912,6351,3840,1329,768,0],#[29282,28721,28160,25649,21760,17920,15409,14848,14080,11569,7680,3840,1536,768,0],#[44130,43569,43008,42240,39729,35840,32000,29696,28928,28160,25649,21760,17920,15616,14848,14080,11569,7680,3840,1536,768,0]],14848⟩,⟨#[#[768,0,768,3072,3840,6144,6912,9216],#[768,0,768,3072,3840,6144,6912,9216],#[768,0,768,3072,3840,6144,6912,9216]],#[#[0],#[768,0,768,3072,3840,6144,6912,9216],#[1536,768,1536,3840,4608,6912,7680,9984,9216,9984,12288,13056,15360,16128,18432],#[2304,1536,2304,4608,5376,7680,8448,10752,9984,10752,13056,13824,16128,16896,19200,18432,19200,21504,22272,24576,25344,27648]],9984⟩⟩
private def Side47at654OnBand9 : Band 8 := ⟨15,256,(-14),(-14),#[14,44],{59,29},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[2316,3340,1926,4364,4364,1926,902,0],#[4364,3462,1024,0,0,1024,1024,2048]],#[#[0],#[2316,3340,1926,4364,4364,1926,902,0],#[6680,7704,6802,8728,8728,7826,5388,4364,5388,5388,6412,6412,3974,2950,2048]],4364⟩,⟨#[#[646,1158,1804,4364,4523,3499,1024,0],#[4523,2048,1024,0,159,1183,3365,3877]],#[#[0],#[646,1158,1804,4364,4523,3499,1024,0],#[5169,5681,6327,8887,9046,8022,5547,4523,5547,7729,8241,8400,7376,4901,3877]],4523⟩⟩
private def Side47at654OnBand10 : Band 8 := ⟨16,256,(-28),(-14),#[15,31,63],{47},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[#[17981,14909,11825,8363,5291,4181,1109,0],#[17981,14909,13799,8679,5607,4181,1109,0],#[17981,14909,13483,8363,5291,4181,1109,0]],#[#[0],#[17981,14909,11825,8363,5291,4181,1109,0],#[35962,32890,31780,28708,25624,22162,19090,17981,14909,13799,8679,5607,4181,1109,0],#[53943,50871,49761,46689,45263,42191,39107,35962,32890,31780,28708,27282,22162,19090,17981,14909,13799,8679,5607,4181,1109,0]],18066⟩,⟨#[#[0,1024,3413,4437,7509,12629,13653,16043],#[0,1024,3413,4437,7509,12629,13653,16043],#[0,1024,3414,4438,7510,12630,13654,16043]],#[#[0],#[0,1024,3413,4437,7509,12629,13653,16043],#[0,1024,3413,4437,7509,12629,13653,16043,17067,20138,25258,26282,28672,29696,32086],#[0,1024,3414,4438,7510,12630,13654,16043,17067,20139,25259,26283,28673,29697,32768,37888,38912,41302,42326,44716,45740,48129]],16043⟩⟩
private def Side47at654OnBand11 : Band 8 := ⟨17,512,(-21),(-21),#[16,33,50],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[#[0,32768,34304,34304,34304,34304,32768,0],#[0,8192,8192,8192,8192,8192,8192,0],#[0,512,512,512,512,512,512,512]],#[#[0],#[0,32768,34304,34304,34304,34304,32768,0],#[0,32768,40960,42496,42496,42496,42496,42496,42496,42496,42496,42496,40960,32768,0],#[0,32768,40960,42496,43008,43008,43008,43008,43008,43008,43008,43008,43008,43008,43008,43008,43008,43008,43008,41472,33280,512]],42496⟩,⟨#[#[0,32768,34304,34304,34304,34304,32768,0],#[0,8192,8192,8192,8192,8192,8192,0],#[0,3072,3072,512,512,3072,3072,0]],#[#[0],#[0,32768,34304,34304,34304,34304,32768,0],#[0,32768,40960,42496,42496,42496,42496,42496,42496,42496,42496,42496,40960,32768,0],#[0,32768,40960,44032,45568,45568,45568,45568,45568,45568,45568,45568,45568,45568,45568,45568,45568,45568,44032,40960,32768,0]],45056⟩⟩
private def Side47at654OnBand12 : Band 8 := ⟨18,192,(-7),(-19),#[17],{35,53},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[#[9216,4608,1536,0,0,1536,4608,9216]],#[#[0],#[9216,4608,1536,0,0,1536,4608,9216]],(-192)⟩,⟨#[#[64512,50688,38400,27648,18432,10752,4608,0]],#[#[0],#[64512,50688,38400,27648,18432,10752,4608,0]],(-4800)⟩⟩
private def Side47at654OnBand13 : Band 8 := ⟨19,576,(-21),(-21),#[18,37,56],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3],⟨#[#[0,28160,28160,28160,28160,28160,28160,0],#[0,5120,5120,5120,3584,5120,5120,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,28160,28160,28160,28160,28160,28160,0],#[0,28160,33280,33280,33280,33280,33280,33280,33280,33280,33280,33280,33280,28160,0],#[0,28160,33280,33280,33280,33280,33280,33280,33280,33280,33280,33280,33280,33280,33280,33280,33280,33280,33280,33280,28160,0]],32704⟩,⟨#[#[0,28160,28160,28160,28160,28160,28160,0],#[0,3584,3584,3584,3584,3584,3584,0],#[0,0,0,0,0,0,0,0]],#[#[0],#[0,28160,28160,28160,28160,28160,28160,0],#[0,28160,31744,31744,31744,31744,31744,31744,31744,31744,31744,31744,31744,28160,0],#[0,28160,31744,31744,31744,31744,31744,31744,31744,31744,31744,31744,31744,31744,31744,31744,31744,31744,31744,31744,28160,0]],31168⟩⟩
private def Side47at654OnBand14 : Band 8 := ⟨20,256,(-21),(-21),#[19,39],{59},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[12288,6144,2048,0,0,2048,5632,9728],#[12288,6144,2048,0,0,2048,6144,9728]],#[#[0],#[12288,6144,2048,0,0,2048,5632,9728],#[24576,18432,14336,12288,12288,14336,18432,22016,15872,11776,9728,9728,11776,15872,19456]],9472⟩,⟨#[#[12288,6144,2048,0,0,2048,4096,7753],#[12288,6144,2048,0,0,2048,5705,7753]],#[#[0],#[12288,6144,2048,0,0,2048,4096,7753],#[24576,18432,14336,12288,12288,14336,17993,20041,13897,9801,7753,7753,9801,13458,15506]],7497⟩⟩
private def Side47at654OnBand15 : Band 8 := ⟨21,384,(-21),(-9),#[20,62],{41},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2],⟨#[#[18432,9216,3072,0,0,768,3840,8448],#[18432,9216,3072,0,0,3072,7680,8448]],#[#[0],#[18432,9216,3072,0,0,768,3840,8448],#[36864,27648,21504,18432,18432,21504,26112,26880,17664,11520,8448,8448,11520,16128,16896]],8064⟩,⟨#[#[8448,9984,6912,3072,0,0,3072,9216],#[9984,6144,3072,0,0,1536,4608,9691]],#[#[0],#[8448,9984,6912,3072,0,0,3072,9216],#[18432,19968,16896,13056,9984,9984,13056,19200,19675,16603,12763,9691,10752,13824,18907]],9600⟩⟩
private def Side47at654OnBand16 : Band 8 := ⟨22,320,(-14),(-14),#[21,43],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[1024,2304,1792,3072,3072,1280,0,1024],#[2048,3072,1280,0,0,1280,768,2048]],#[#[0],#[1024,2304,1792,3072,3072,1280,0,1024],#[3072,4352,5376,5120,6144,6144,4352,3072,4352,4352,5120,5120,3328,2048,3072]],3072⟩,⟨#[#[0,1280,768,2048,2048,768,1280,0],#[2048,768,1280,0,0,1280,768,2048]],#[#[0],#[0,1280,768,2048,2048,768,1280,0],#[2048,3328,2816,4096,4096,3328,3328,2048,3328,3328,4096,4096,2816,3328,2048]],2048⟩⟩
private def Side47at654OnBand17 : Band 8 := ⟨23,704,(-14),(-14),#[22,45],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[39424,36608,39424,40448,40448,39424,36608,0],#[0,11264,8448,7424,7424,8448,11264,8448]],#[#[0],#[39424,36608,39424,40448,40448,39424,36608,0],#[39424,50688,47872,50688,51712,51712,50688,47872,50688,51712,51712,50688,47872,45056,8448]],47872⟩,⟨#[#[0,35840,39424,40448,40448,39424,35840,0],#[0,11264,8448,7424,7424,8448,11264,0]],#[#[0],#[0,35840,39424,40448,40448,39424,35840,0],#[0,35840,47104,50688,51712,51712,50688,47872,50688,51712,51712,50688,47104,35840,0]],47872⟩⟩
private def Side47at654OnBand18 : Band 8 := ⟨24,256,0,2,#[],{47,23},#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],⟨#[],#[#[0]],0⟩,⟨#[],#[#[0]],(-1024)⟩⟩
private def Side47at654OnBand19 : Band 8 := ⟨25,640,(-14),(-14),#[24,49],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[0,2560,5120,3584,3584,5120,2560,0],#[5120,2560,0,1536,1536,0,2560,5120]],#[#[0],#[0,2560,5120,3584,3584,5120,2560,0],#[5120,7680,10240,8704,8704,10240,7680,5120,7680,10240,8704,8704,10240,7680,5120]],5120⟩,⟨#[#[0,2560,5120,3584,3584,5120,2560,0],#[5120,2560,0,1536,1536,0,2560,5120]],#[#[0],#[0,2560,5120,3584,3584,5120,2560,0],#[5120,7680,10240,8704,8704,10240,7680,5120,7680,10240,8704,8704,10240,7680,5120]],5120⟩⟩
private def Side47at654OnBand20 : Band 8 := ⟨26,384,(-14),(-14),#[25,51],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[#[1536,3072,2304,3840,3840,1536,0,1536],#[2304,3840,1536,0,0,1536,768,2304]],#[#[0],#[1536,3072,2304,3840,3840,1536,0,1536],#[3840,5376,6912,6144,7680,7680,5376,3840,5376,5376,6144,6144,3840,2304,3840]],3840⟩,⟨#[#[0,1536,768,2304,2304,768,1536,0],#[2304,768,1536,0,0,1536,768,2304]],#[#[0],#[0,1536,768,2304,2304,768,1536,0],#[2304,3840,3072,4608,4608,3840,3840,2304,3840,3840,4608,4608,3072,3840,2304]],2304⟩⟩
private def Side47at654OnBand21 : Band 8 := ⟨27,576,(-14),(-12),#[26],{53},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[#[112896,82944,57600,36864,20736,9216,2304,0]],#[#[0],#[112896,82944,57600,36864,20736,9216,2304,0]],0⟩,⟨#[#[82944,57600,36864,20736,9216,2304,0,2304]],#[#[0],#[82944,57600,36864,20736,9216,2304,0,2304]],0⟩⟩
private def Side47at654OnBand22 : Band 8 := ⟨28,384,(-14),(-14),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2],⟨#[#[0,1536,3072,7680,12288,13824,15360,16896],#[0,1536,3072,4608,6144,10752,15360,16896]],#[#[0],#[0,1536,3072,7680,12288,13824,15360,16896],#[0,1536,3072,7680,12288,13824,15360,16896,18432,23040,27648,29184,30720,32256,33792]],16896⟩,⟨#[#[12471,10935,12471,9216,7680,6144,1536,0],#[12471,7863,6327,4791,1536,0,1536,0]],#[#[0],#[12471,10935,12471,9216,7680,6144,1536,0],#[24942,23406,24942,21687,20151,18615,14007,12471,14007,12471,9216,7680,6144,1536,0]],12471⟩⟩
private def Side47at654OnBand23 : Band 8 := ⟨29,896,(-14),(-14),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2],⟨#[#[0,3584,6656,8704,8704,6656,3584,5632],#[3072,5120,2048,0,0,2048,5120,8704]],#[#[0],#[0,3584,6656,8704,8704,6656,3584,5632],#[3072,6656,9728,11776,13824,13824,11776,8704,12288,15360,17408,17408,15360,12288,14336]],8704⟩,⟨#[#[0,26624,28160,31744,31744,28160,26624,0],#[8704,5120,3584,0,0,3584,5120,3072]],#[#[0],#[0,26624,28160,31744,31744,28160,26624,0],#[8704,35328,36864,40448,40448,36864,35328,31744,35328,36864,36864,34816,31744,29696,3072]],31744⟩⟩
private def Side47at654OnBand24 : Band 8 := ⟨31,960,(-14),(-14),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2],⟨#[#[0,3840,7680,10752,10752,7680,3840,2816],#[7936,6912,3072,0,0,3072,6912,10752]],#[#[0],#[0,3840,7680,10752,10752,7680,3840,2816],#[7936,11776,15616,18688,18688,17664,14592,10752,14592,18432,21504,21504,18432,14592,13568]],10752⟩,⟨#[#[0,23552,27392,30464,30464,27392,23552,0],#[7936,6912,3072,0,0,3072,6912,7936]],#[#[0],#[0,23552,27392,30464,30464,27392,23552,0],#[7936,31488,35328,38400,38400,37376,34304,30464,34304,37376,38400,38400,35328,31488,7936]],30464⟩⟩
private def Side47at654OnBand25 : Band 8 := ⟨32,512,(-14),(-14),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1],⟨#[#[0,1450,3498,5546,7594,13714,15762,17213],#[0,1451,3499,5547,11667,13715,15763,17213]],#[#[0],#[0,1450,3498,5546,7594,13714,15762,17213],#[0,1451,3499,5547,11667,13715,15763,17213,19261,25381,27429,29477,31525,32976,34426]],17213⟩,⟨#[#[20066,16689,14641,12593,7473,5425,2048,0],#[20066,16689,14641,9521,7473,5425,2048,0]],#[#[0],#[20066,16689,14641,12593,7473,5425,2048,0],#[40132,36755,34707,32659,29282,27234,22114,20066,18018,14641,12593,7473,5425,2048,0]],20066⟩⟩
private def data : Array (Band 8) := #[Side47at654OnBand0,Side47at654OnBand1,Side47at654OnBand2,Side47at654OnBand3,Side47at654OnBand4,Side47at654OnBand5,Side47at654OnBand6,Side47at654OnBand7,Side47at654OnBand8,Side47at654OnBand9,Side47at654OnBand10,Side47at654OnBand11,Side47at654OnBand12,Side47at654OnBand13,Side47at654OnBand14,Side47at654OnBand15,Side47at654OnBand16,Side47at654OnBand17,Side47at654OnBand18,Side47at654OnBand19,Side47at654OnBand20,Side47at654OnBand21,Side47at654OnBand22,Side47at654OnBand23,Side47at654OnBand24,Side47at654OnBand25]
private def bank (j : J) := data[j.val]?.getD Side47at654OnBand0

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
private theorem trueData : ∀ j, (bank j).accurate pins 32 := by decide +kernel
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item25 : (bank 25).verify = true := by decide +kernel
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
  · exact item25

private def test := oneRow pins free more 32 W R row col bank menu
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
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 32 * parityCharge 8 (bank j).d)) -
      32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137614:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h59 : q 59 = (0,0)) (h29 : q 29 = (7,7)) (h47 : q 47 = (0,7)) (h35 : q 35 = (7,0)) (h23 : q 23 = (7,1)) (h11 : q 11 = (5,7)) (h41 : q 41 = (0,6)) (h53 : q 53 = (0,1))  :
    siteScore q ≤ 137614 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,29,47,35,23,11,41,53} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,1) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end BranchEightLedger.Dual.Side47at654On

namespace BranchEightLedger.Eight

theorem edge (q : Layout) (a : q 59=0) (b : q 29=63) (c : q 47=7) (d : q 35=56)
    (e : q 23=57) (f : q 11=23 ∨ q 11=47) (g : q 41=1 ∨ q 41=6 ∨ q 41=55) :
    objective q ≤ 550468 := by
  apply cap
  rcases f with f|f <;> rcases g with g|g|g
  · exact (Dual.Side23at1.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)
  · exact (Dual.Side23at6.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)
  · exact (Dual.Side23at55.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)
  · exact (Dual.Side47at1.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)
  · by_cases h : q 53 = 1
    · exact (Dual.Side47at654On.cap _ (placed a) (placed b) (placed c) (placed d) (placed e)
        (placed f) (placed g) (placed h)).trans (by decide)
    have k : ([1] : List ℕ).contains (q 53).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → ([1] : List ℕ).contains i.val = false) _ h
    rw [← indexed] at k
    exact (Dual.Side47at654Off.cap _ (placed a) (placed b) (placed c) (placed d) (placed e)
      (placed f) (placed g) k).trans (by decide)
  · exact (Dual.Side47at55.cap _ (placed a) (placed b) (placed c) (placed d) (placed e) (placed f)
      (placed g)).trans (by decide)

end BranchEightLedger.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  exact BranchEightLedger.Eight.edge
