import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1

/- Exact Delacorte certificates. Credit @Magicalliuning, AI-assisted.
The divisor variance calculation follows @thehalvo. Coordinate-accounting
precedents include Pavlovsky and @damred. All margins, group memberships,
tables and transitions below are checked inside Lean on the actual board. -/
/-! The integer squared-distance identity used to separate the divisor groups
in the Delacorte score. Each ordered-pair sum is twice the unordered one. -/
namespace NineVariance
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


end NineVariance

/-! A radial upper certificate for arbitrary Delacorte squares. Coordinates are doubled so
that the center is integral for both parities of the side length. The divisor decomposition
is the one used in @thehalvo's project notes. -/
namespace NinePriceLedger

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
  have h := NineVariance.divisor_variance Finset.univ (fun i : Label n => i.val+1) x y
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

end NinePriceLedger

namespace NinePriceLedger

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

end NinePriceLedger

namespace NinePriceLedger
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
end NinePriceLedger

namespace NinePriceLedger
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
end NinePriceLedger

namespace NinePriceLedger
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
end NinePriceLedger

namespace NinePriceLedger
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
end NinePriceLedger

/- A maximization ledger indexed by the partial sum of one coordinate.
Only values of the potential on feasible prefix sums are used. -/
namespace NinePriceLedger.Pack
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
end NinePriceLedger.Pack

namespace NinePriceLedger.Pack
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
end NinePriceLedger.Pack

namespace NinePriceLedger.Pack.Frame9_8_63
open Finset


private abbrev I := Label 9
private abbrev S := Cell 9
private abbrev J := Fin 30
def ix (s : S) := 9*s.1.val + s.2.val
private def rows : Array ℤ := #[250310,255430,257286,262406,258886,273926,259206,273926,270086,279430,228038,300563,229958,276550,288326,287827,222854,309082,229702,314393,285062,278342,225030,327897,269126,280262,289862,308365,215430,324684,219078,298765,288070,276358,296966,308480,228806,282502,289606,312000,250310,326156,250310,295840,314073,255345,250310,328346,259206,307206,264390,299827,250310,326578,274822,323673,270534,249670,250310,459776,250310,252486,312537,298765,276678,329036,250310,295942,266097,332428,250310,441344,250310,265542,316377,302496,276678,332524,250310,320800,289670]
private def cols : Array ℤ := #[0,(-80288),(-131955),(-158694),(-166790),(-158694),(-131891),(-80096),0,(-80096),(-149446),(-189158),(-209606),(-215654),(-209606),(-189158),(-149446),(-79904),(-131891),(-189158),(-221190),(-235686),(-239942),(-235686),(-221190),(-189158),(-131827),(-158694),(-209606),(-235686),(-245126),(-247718),(-245126),(-235686),(-209606),(-158502),(-166726),(-215654),(-239942),(-247718),(-250310),(-247718),(-239942),(-215654),(-166598),(-158694),(-209606),(-235686),(-245126),(-247718),(-245126),(-235686),(-209606),(-158502),(-131827),(-189158),(-221190),(-235686),(-239942),(-235686),(-221190),(-189158),(-131763),0,(-149318),(-189158),(-209606),(-215654),(-209606),(-189158),(-149318),(-79968),64,(-80160),(-131827),(-158694),(-166662),(-158694),(-131763),(-79968),0]
private def weights : Array ℤ := #[81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
private def rs : Array ℤ := #[128,100,80,68,64,68,80,100,128,100,72,52,40,36,40,52,72,100,80,52,32,20,16,20,32,52,80,68,40,20,8,4,8,20,40,68,64,36,16,4,0,4,16,36,64,68,40,20,8,4,8,20,40,68,80,52,32,20,16,20,32,52,80,100,72,52,40,36,40,52,72,100,128,100,80,68,64,68,80,100,128]
private def coeff : Array ℕ := #[0,81,40,54,40,64,26,66,40,54,32,70,24,72,30,40,40,64,24,72,32,36,30,66,24,60,36,54,24,56,16,60,32,40,32,48,24,72,36,48,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none,none,none,none,none,none,none,none,some (0,8),none,none,none,none,none,none,none,some (7,0),none]
private def emptySeats : Array Bool := #[false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[6],#[7],#[8],#[9],#[10],#[0,11],#[12],#[1,13],#[14],#[2,15],#[16],#[3,17],#[18],#[4,19],#[20],#[5,21],#[0,22],#[6,23],#[24],#[1,7,25],#[26],#[8,27],#[2,28],#[9,29],#[],#[3,10],#[],#[0,11],#[4],#[12],#[],#[1,5,13],#[],#[14],#[6],#[2,15],#[],#[7,16],#[0],#[3,17],#[8],#[18],#[],#[],#[],#[20],#[10],#[5,21],#[2],#[0,11,22],#[],#[6,23],#[12],#[3,24],#[],#[],#[],#[26],#[4,14],#[8,27],#[0],#[2,15,28],#[],#[],#[16]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Frame9_8_63Band0 : Band 9 := ⟨11,80,(-56),(-56),#[10,21,32,43,54,65,76],∅,#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7],⟨#[(14, 4807238103934682636753050818052224),(10, 831948446729008732373120),(10, 155347558692892110167212032),(11, 620029945427231442962585958355),(11, 280607798763180826537099392),(13, 137490955760609868381121669481060986),(11, 203198744302909311561629824)],#[(1, 0),(14, 4807238103934682636753050818052224),(15, 817883060375434921340812904327614028633431165026294178390472005735416064),(15, 301709777930620523923278072255981415517295850932904044648577817700114823992155406611797320404253757981715333376),(15, 6654094257749130342996605568600842209040581208407690015267968995514725019055919249922710302055093925425096534754666156213849198663815623915422189779),(15, 8844808378443877035981709018381057259211153255534865599205825800251598228714446882813269626503018000844286847169719516134859636872298457798286052758969700824156731561121053371934542163),(15, 49142998890541000347983013236331962490988172947875108485716392753225602245012726654999710991388971866494482954747854716147590285773912641447347456981859032505103053481575391722957461786062870910190743018759499102334395341),(15, 65322249922134291593482251113794740969004216722725435565627101211388112527314495856048782809818888882485687858394975424241160146833953765263343753099323392641153275579186085710635825742769797173047749073586622220071934282438210201582060666172724201891734605)],29069⟩,⟨#[(14, 4827521751553936068250697876897920),(10, 831948446729008732372992),(10, 680685505049954108375232),(11, 620140259908274655574231222227),(11, 290283929993550188724879488),(13, 140087421141210604297199174962600698),(11, 212874875533278673749409920)],#[(1, 0),(14, 4827521751553936068250697876897920),(15, 821334038864335845962942822844644784729898921287167606330771035041824896),(15, 1091740198349572510965291630588537337112967638250312329503109905707775381832652896783235126341791203618455872),(15, 6254504345957469609956819571579161757703161745944967693240745230896966233571133117190474840933988644588895791431114566316005877109627355749375641875),(15, 8313662281104514466602769806583986202895767542368126076842602012822162081026420047411532577298434680807553609428331529224339480717545314507362352161833817932222516671222072958719199635),(15, 49143009663956863773183950341408886564303653466330760213698762009121872233906470051320053113585010497532331253724270014195362158661236640982930787908489980542611615490318278264714575374021200328996574509752752610476467341),(15, 65322264242460280828016866032797258795102889850636503647295787427854530315198063657188339843473807413223240237693170521114326737642020310042188063220981066696346383988290669425307177040165661657532953780661066214506568744752575722456246550423650158281925901)],29453⟩⟩
private def Frame9_8_63Band1 : Band 9 := ⟨12,32,(-48),(-32),#[11,23,35,47],{59,71},#[4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(11, 247658578948613574294357843155),(13, 125536376693864373191123424224168314),(15, 34301271046510596682135831061244306857850),(15, 24015889905788723014018164010505762097222)],#[(1, 0),(11, 247658578948613574294357843155),(13, 2875442123740732303390893098395100589213494110522814715391825260109),(16, 1292168907931856718176248170219493656985850464267345226696778693323177961099830051946584763889401412945211366556681317831),(16, 681944898591445030309148704698980837463115002159311854244188197138598938496111438302491015886637620348178656627983409379414101314642460729769717017371504113165)],51296⟩,⟨#[(11, 247728243305887523880235238483),(13, 317082831863257556986765515059),(15, 18383789391077100943617300713609556813516),(15, 20137094629208806188198273059897944658989)],#[(1, 0),(11, 247728243305887523880235238483),(13, 329147521023806254516340881223533813952681827511598631098257145222),(16, 576460223699241637010244007025926812692815126754482204368540622330946107377480067364698159761058330619321214144044041298),(16, 399277231021289041844931839215881829133983519963831494752069474727518271410926386636844133696401129559294759253756129793781233537932931854189119232875776759935)],48716⟩⟩
private def Frame9_8_63Band2 : Band 9 := ⟨13,96,(-48),(-48),#[12,25,38,51,64,77],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6],⟨#[(14, 4665247618310814144894498997534848),(10, 813343546415688682899800864),(11, 495446875118839323327452415424),(11, 402217327134704122072241052947),(11, 193522615379509408250200192),(14, 46759487161421793620263878003522233133)],#[(1, 0),(14, 4665247618310814144894498997534848),(14, 18142413357438071291702009769306512394398962098793435975141774733083552),(15, 5337106633974069426988948674927861698107963394616969500007853750540359065113836659759063495647891296120382425440),(15, 11149506678403620941718158367357662357624823931468164903846247733179289948676380577830754595333421695864500753511388866271030256104942837935145324147),(15, 14820236419340403170045186479335742020314434292934735293142513993585878802383272832772865199038930982716539372900774145724318398440514827265351303916601323772038838349606222061033328371),(15, 69369437588992007098131122279808706665112811910709517844570828982280898404312636946176642238852001693083680083377984981924722159773053427483926964660790396260462201637721362465273761055733477043215701003631752040435167776)],29344⟩,⟨#[(14, 4685531265930067576392146056380544),(10, 890639167220251719272989344),(12, 238381458880479668421873896262656),(12, 164794581418005135659000137779232),(11, 222551004456678577060839552),(14, 42839063749573306223615655472924631098)],#[(1, 0),(14, 4685531265930067576392146056380544),(14, 19868060581574553707006016775266832837105677952204457662417239912481568),(15, 8794271407110443377491932261577558152398452336215543170080055291114654799357518768235868421837853130123948068640),(15, 18183026905433716611705508754110675527443792918418797692188919554333131420172111289406736247315837375689569187892011012339914053226829356425008912192),(15, 24169388414770290012127320571199863324963542690218298471803838476095705213780389098109813019428033362704196598433616182205905931766263930967421714621007940092714727626162037735280351168),(15, 77632147610761999510736413855074931985623814163530499086286403827262243427199467872398392610540947498512027461855958053040353215006969589277300739474144805721222298861050889461270705756751938651698007898266143201947367418)],31034⟩⟩
private def Frame9_8_63Band3 : Band 9 := ⟨14,48,(-40),(-40),#[13,27,41,55,69],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5],⟨#[(11, 232222411014721510365462656),(11, 618024175434825208068493305804),(13, 164753683545238863551693181227589562),(13, 111909449421933039716715666385884557),(14, 82053642456293151606991525899130551738)],#[(1, 0),(11, 232222411014721510365462656),(12, 12534509135928931451063340244455428352765771453855590021646412),(14, 1416458158550690548315379840795370596200078247648990250696169189564192240274238467285118908619399113058310),(15, 48810174484280879970319320024237655261615762669549953346103960638191848294525449961566696902235846764019881223824495494601933804138186980780778569107),(16, 143431741223007129378396245700707163682001707631661695573950240875861333464134606775702889966556712047924696061871033861671497662324650595686195541015901444325045960532286086809844086623343548922701)],32813⟩,⟨#[(11, 212870148557360485710430336),(10, 596114334328150635857478253),(13, 164753683545241224734899431679156154),(13, 125541130383631757334280182555433133),(14, 78398042371283193123190501903919135418)],#[(1, 0),(11, 212870148557360485710430336),(11, 47308966891403362043996146389214076976578669456562023149),(14, 1206048200802356003837042913478636751965429587146038663990212660778452656818093693359442614632560431063719),(15, 46215910073971205739299078703733102587163014193662039216965825987734281564621758231656130890214383888946538600231233151191574237128944154124399295316),(15, 124082779545847986514773452317496144769193150563893336256461230904199207464603277805673128994185711607189003930518803242611059273438147427040307694400598803881366597553819731984806016526)],31374⟩⟩
private def Frame9_8_63Band4 : Band 9 := ⟨15,64,(-40),(-40),#[14,29,44,74],{59},#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4],⟨#[(10, 464378851964935717058118144),(15, 24748332462535917190717694958442349660474),(12, 206421562093994233788350514334381),(12, 165859216348401315606888678348973)],#[(1, 0),(10, 464378851964935717058118144),(15, 33574666345493526065896583730167641324103004919272934958979063650499048573754),(15, 50746526594513143822473412853580861769212188470658604265054583464823036127629367414501888744040081934054583408103),(15, 73987722956520921569973657195133511169213595458510233134864983237172055122684368682900955290059704901508545448271151736838121517706852800358278373012)],23828⟩,⟨#[(9, 1209518421289987360194944),(15, 24663259274578034816330334123399699040570),(12, 206434811921050997104798181022317),(12, 165860086775065225150068005722221)],#[(1, 0),(9, 1209518421289987360194944),(15, 33235421356225925077485452632901376833694167278107763523032116987420825422522),(15, 50295592657348890993334373299784904282932348583042931518664716140356248112122036559135497768285618508958599976231),(15, 73388328942992680591312864080074414749991198223273737893881069312454015356315119504631733602655424861256882765961851511461865698682234748179011214740)],23636⟩⟩
private def Frame9_8_63Band5 : Band 9 := ⟨16,64,(-26),(-40),#[15,31,47,63],{79},#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(12, 4956597913254543276861554688),(13, 107487200222431447679298370315223040),(13, 107485172476636731156238675814121472),(13, 107487202698613794139083562834460672)],#[(1, 0),(12, 4956597913254543276861554688),(13, 2180161155477563334612136924255298823839297990826123236832756891648),(14, 1483643665674223228597732433148412038239913501923121624280155299722233290577919710705333421825529558859776),(15, 49627975620889989590343953163148543446658306874580246646225579766943851650192119440619302381305600919529376624006123866957879787878541280052053540864)],8602⟩,⟨#[(12, 10896291525948573722203074752),(12, 4952578602606976306856017075),(12, 4954783563881999494694517939),(12, 4954179484743901146643643571)],#[(1, 0),(12, 10896291525948573722203074752),(13, 28280226697533624358646772014633482452999148916799190995881331),(14, 4810936959123239441534667016874025674636941448617464226405291535497383664964921699795920961831066150),(14, 24979812859464692591919725756907438661192358277724507042296391060130287589058919278121320704241872003456091472968675128598507671463641)],5607⟩⟩
private def Frame9_8_63Band6 : Band 9 := ⟨17,128,(-32),(-32),#[16,33,50,67],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(15, 669828558544096317755833316399906944),(10, 831801377180058223575168),(13, 10934531101816718458546119245952),(10, 618970020219714389462352384)],#[(1, 0),(15, 669828558544096317755833316399906944),(15, 890354872428422051146491680215966827102160467802094981089369363102826752),(15, 1183491062129283149124884478901554022425604252860776683544058499770480788158822526719918212112875983181185408),(15, 1599957166024041314401245278558023833247316837777193704544432886885109492397000417604566320683356935735924382602977607099163397660647815721280078720)],23616⟩,⟨#[(15, 672424786203944171262893579831345280),(10, 1134328268501021145104512),(13, 11093238885777198483652727537792),(10, 387460725763301796273979904)],#[(1, 0),(15, 672424786203944171262893579831345280),(15, 893805850930178872453524969404455821997867755581739745484094856272806144),(15, 1188078339337900794763003237015417584365958103768001257961115079578760451472093491260739743554966613867364736),(15, 1000569249847019742804023151966625686368934121144534049873334385646690550520598992463380519953096082953384241922903882582417315956048100132923638656)],24000⟩⟩
private def Frame9_8_63Band7 : Band 9 := ⟨18,48,(-32),(-16),#[17,35,53],{71},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(10, 519363262467855160142640685),(13, 135926531050020486496477254272417792),(14, 45497641441539154621120324216589034170)],#[(1, 0),(10, 519363262467855160142640685),(13, 2933479607002754682587943343891880265186367921173057954811414422061),(15, 37324191530784411729496003536654463093174149869770478729614359344812139796919789435261749171607966926120152179943)],16020⟩,⟨#[(11, 132517672594074864407980802540),(14, 37519537240790325965830735051052982522),(14, 46162275743137577889709951863485276922)],#[(1, 0),(11, 132517672594074864407980802540),(14, 206363954887388164135685174513184474364582005800312740709635396233765606),(15, 38855471111661089859632168458184082199115025805525843301582717310744026047298182415802890439028074956966562776544)],17824⟩⟩
private def Frame9_8_63Band8 : Band 9 := ⟨19,144,(-32),(-32),#[18,37,56,75],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4],⟨#[(14, 4665251332357624039801616844456064),(8, 3551052277934385529024),(12, 50765216043100177499209072768),(10, 643549937569277176950641044)],#[(1, 0),(14, 4665251332357624039801616844456064),(14, 5200849086090422667607741966271397202374843342991647070480158405165376),(15, 451988984604469340406416655969106320331005940571694578695919175175070267603387879396233479761640861045891269056),(15, 2261617325122729958400925074379693762528875304270726954641642331692705161343747190375789234394486382547547123008719735257364900519634383027068076884)],18516⟩,⟨#[(14, 4685532503945683172523901145055360),(7, 4611967510585016384),(12, 52003458387645456523870077056),(9, 1906830725738767549933523)],#[(1, 0),(14, 4685532503945683172523901145055360),(14, 1749870581119038657183207560607288415719481004727031705177612439519424),(15, 151370947012178162884647671912513198489486120390571291185132708054005257203123775997119155357029053472786350400),(15, 1459309560552831091600385381785231832503656582704677487091984069718095557588153970924142529690286333061822559219382075754212581344009690203386643219)],18451⟩⟩
private def Frame9_8_63Band9 : Band 9 := ⟨20,64,(-18),(-32),#[19,39],{59,79},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 89792385483549279214597885056237),(15, 233660077014678812480779200885709312)],#[(1, 0),(12, 89792385483549279214597885056237),(15, 2002209405982772442565785388762806255266997081813021962767419368162077368045)],25261⟩,⟨#[(15, 229956444752698256373236535498454253741),(16, 11085208860313897420793123414624934394068992)],#[(1, 0),(15, 229956444752698256373236535498454253741),(16, 3792133446130773793490098150858571093336131517584689800235583717207923790959165613)],32749⟩⟩
private def Frame9_8_63Band10 : Band 9 := ⟨21,96,(-24),(-24),#[20,41,62],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(12, 202855050279896608016643545107072),(12, 202855050280855838708476441791104),(12, 247007057559642325102324987649197)],#[(1, 0),(12, 202855050279896608016643545107072),(13, 2106454758466248522462983366202219136104473187473409743274714862848),(14, 1153115689602333519653270768260513051162766605787631123978705293881077422696133765434693900302895526142381)],6253⟩,⟨#[(12, 192711368993529274222404876110336),(12, 192711368994340912947249587161536),(12, 246986380092423636492411231276141)],#[(1, 0),(12, 192711368993529274222404876110336),(13, 2001129609723870250514135331600342631142306133141919003593817461696),(14, 1117272665029125769233625403933127975233545912790770543104775690067574686238619526875026659982724908671021)],5997⟩⟩
private def Frame9_8_63Band11 : Band 9 := ⟨22,80,(-24),(-24),#[21,43,65],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(10, 929513503927215311880585984),(10, 929210977036316561424122624),(11, 535031966190102422212299589312)],#[(1, 0),(10, 929513503927215311880585984),(11, 147197429051912956355383261021599401644280833560674567680),(12, 1623674986223412773951090789158117741873926132893139685865881205878167165780905221806099648)],2624⟩,⟨#[(10, 851990988026359300726981440),(10, 774544103848263161559581504),(11, 475581811195267486438367823360)],#[(1, 0),(10, 851990988026359300726981440),(11, 128795508477893664991080343824335856214184237771502257792),(12, 1432648461122668896758742346127493101268181865890922873736057477832941774795925804257381504)],2368⟩⟩
private def Frame9_8_63Band12 : Band 9 := ⟨23,176,(-24),(-24),#[22,45,68],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(15, 651654305086987988521478700690047104),(13, 17590715668123379038675308904576),(12, 76769717068985736974571143296)],#[(1, 0),(15, 651654305086987988521478700690047104),(15, 866207290782413612738385859314333756804241455758332836000588013093519616),(15, 1151386981263181869646799497158051759356026276487281161356835074807198133237365951333350562756731081420964224)],27904⟩,⟨#[(15, 654250532746873620960437105655283840),(13, 17749191338326493054928834003072),(12, 78005942963042830660725899392)],#[(1, 0),(15, 654250532746873620960437105655283840),(15, 869658374586820181621470628762787897557868836940130265002440129834385664),(15, 1155974258476071098233978664581754959058575904583217801049997815515195325628707552442255863826833032295219584)],28097⟩⟩
private def Frame9_8_63Band13 : Band 9 := ⟨24,64,(-24),(-8),#[23,47],{71},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 4161063404743617564864542513565696),(13, 25962752020645619980874840979960883)],#[(1, 0),(13, 4161063404743617564864542513565696),(14, 40039733523793936887386049596018232760929804022859673828306430859207731)],1280⟩,⟨#[(14, 54734773999065611804610865984236634938),(14, 50445618257457102571424189855668633600)],#[(1, 0),(14, 54734773999065611804610865984236634938),(15, 35790249749338591800046372536676906505606607496885804246011228695469988676410)],6445⟩⟩
private def Frame9_8_63Band14 : Band 9 := ⟨25,160,(-24),(-24),#[24,49,74],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3],⟨#[(12, 59432610075870251229189767296),(11, 435870996556519262970298762624),(11, 396256963920392785356461180160)],#[(1, 0),(12, 59432610075870251229189767296),(13, 579442599045649197010442513611644044768823632840318260785607345664),(13, 22433731193356914941828218024147511877817654185036145855705824169254302636366962992027870161799936)],5120⟩,⟨#[(12, 60670852420415530255998255232),(11, 376469212761568360972022449536),(11, 396256963920392781671379633408)],#[(1, 0),(12, 60670852420415530255998255232),(13, 500451953718915071284179738888010271035542122636289092748534351360),(13, 20831610554068976442271142990553241355456906563581474757262502569780912267382635831806166698560256)],5184⟩⟩
private def Frame9_8_63Band15 : Band 9 := ⟨26,96,(-24),(-24),#[25,51,77],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3],⟨#[(12, 177512559708556847845441312000192),(11, 535017410446579215904076400320),(12, 272371826154137487498131790683501)],#[(1, 0),(12, 177512559708556847845441312000192),(12, 24913474873867159311155763716597031748657818102263445235830656),(13, 61792538998763861589066341220834093147314321013108249445143172204336925062879366058008467062504685)],5677⟩,⟨#[(11, 475615631373994796775713736384),(11, 475615631373994796775713736384),(12, 205407679859871799516637623224864)],#[(1, 0),(11, 475615631373994796775713736384),(12, 19288112698381687330615524518915916904781487445313014237105536),(13, 47264580561530625635070677553713496380345963214137965339069397296750842101337940131467500355327904)],4320⟩⟩
private def Frame9_8_63Band16 : Band 9 := ⟨27,144,(-24),(-24),#[26,53,80],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[(10, 774166019309952359979156096),(11, 321131424365574454432730737677),(10, 1006657418637022237834150720)],#[(1, 0),(10, 774166019309952359979156096),(11, 160715129834046530328865090559755839817555214686249053837),(12, 1248119795805324775443385242130812423597531169982150907760089134603397917656227076240628173)],2125⟩,⟨#[(11, 277337254440000295963787265024),(11, 301324307231445421881786395725),(11, 277385611472784881130776167424)],#[(1, 0),(11, 277337254440000295963787265024),(12, 11735258355908818135096495248841455986340536695170872569813069),(12, 1375473401502055989224154766094085165371740021850553581742650663252672622835399833226370125)],2701⟩⟩
private def Frame9_8_63Band17 : Band 9 := ⟨28,96,(-16),(-16),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(11, 53247083657444067403169920),(11, 445832556142994261357894174240)],#[(1, 0),(11, 53247083657444067403169920),(12, 9041773545338215415187866895772430241505951577546318195459744)],1568⟩,⟨#[(11, 33808421431426246155757774893),(11, 356642816527078176740668212288)],#[(1, 0),(11, 33808421431426246155757774893),(12, 7917946954944632756366547409104499963925320785734510955123821)],1197⟩⟩
private def Frame9_8_63Band18 : Band 9 := ⟨29,224,(-16),(-16),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(15, 27308456988406146960926603327838898618368),(14, 52507426661428073183744672588925763584)],#[(1, 0),(15, 27308456988406146960926603327838898618368),(15, 54166068324317951012095294101741156155319543702445878164175924923196376088576)],28864⟩,⟨#[(15, 804831683814811551312262229793964160),(14, 2981678866753964338786649028690048)],#[(1, 0),(15, 804831683814811551312262229793964160),(15, 1069818812983613125486003762645190833876426861369093685709745216244678912)],29248⟩⟩
private def Frame9_8_63Band19 : Band 9 := ⟨30,64,(-16),(-16),#[29],{59},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(15, 10385861454717265090388536969936896)],#[(1, 0),(15, 10385861454717265090388536969936896)],0⟩,⟨#[(15, 10385861454717265090388536969936896)],#[(1, 0),(15, 10385861454717265090388536969936896)],0⟩⟩
private def Frame9_8_63Band20 : Band 9 := ⟨31,240,(-16),(-16),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(15, 25266666727487101773060455293463117692928),(14, 2677422914374007852926872466751616)],#[(1, 0),(15, 25266666727487101773060455293463117692928),(15, 33585709475499583459825083474006727806285759144191346002124160496230383747200)],26496⟩,⟨#[(15, 739926071551613431183055422597628032),(14, 2697706561993261284424519525597312)],#[(1, 0),(15, 739926071551613431183055422597628032),(15, 983542876347225083982927625592280577849721340683731255348991934702027008)],26752⟩⟩
private def Frame9_8_63Band21 : Band 9 := ⟨32,128,(-16),(-16),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 1267983426725335097928393217203),(13, 1267983426725794465090385007795)],#[(1, 0),(13, 1267983426725335097928393217203),(14, 842608922346932414475787059604857845771424610267705308672128608614)],5299⟩,⟨#[(12, 242411321339278907765071774351360),(12, 242411319738396771121775682912256)],#[(1, 0),(12, 242411321339278907765071774351360),(13, 2517088803879630143548000278628442082093922666925625005985388822528)],3059⟩⟩
private def Frame9_8_63Band22 : Band 9 := ⟨33,160,(-16),(-16),#[32,65],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 12385448712381783269388058752),(12, 294154365815591403520622246498048)],#[(1, 0),(12, 12385448712381783269388058752),(13, 1527246803374142252165056362112256460900347612017769097628278067072)],3840⟩,⟨#[(12, 12385448712381774471147028480),(12, 304298047102106293253049934155520)],#[(1, 0),(12, 12385448712381774471147028480),(13, 1579909377745331391061769855982805461929839106597053473050040733440)],3840⟩⟩
private def Frame9_8_63Band23 : Band 9 := ⟨34,128,(-16),(-16),#[33,67],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(11, 77446828777069656625119232),(11, 316990021327966190512555164672)],#[(1, 0),(11, 77446828777069656625119232),(12, 6430106856574842814387995211602337083301192156233604064609280)],1024⟩,⟨#[(11, 77446828773691956904591360),(11, 316970678514855734145480131584)],#[(1, 0),(11, 77446828773691956904591360),(12, 6430106856574838532644917093722693908443283753704999387923456)],1024⟩⟩
private def Frame9_8_63Band24 : Band 9 := ⟨35,192,(-16),(-16),#[34,69],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 14862537052274992254882939008),(12, 197786921643442022802402430945856)],#[(1, 0),(12, 14862537052274992254882939008),(13, 1026958776168866753603619860300337023657183015339880496200316095168)],2624⟩,⟨#[(12, 14862538454425783785797713920),(12, 304295568803438429629086462643968)],#[(1, 0),(12, 14862538454425783785797713920),(13, 1579915807067262695581121148558103993788168973648159811278448103168)],3840⟩⟩
private def Frame9_8_63Band25 : Band 9 := ⟨36,96,(-16),0,#[35],{71},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(15, 15578792182075897635582805454905344)],#[(1, 0),(15, 15578792182075897635582805454905344)],0⟩,⟨#[(15, 32667870509161942900056008928511735627776)],#[(1, 0),(15, 32667870509161942900056008928511735627776)],0⟩⟩
private def Frame9_8_63Band26 : Band 9 := ⟨37,288,(-16),(-16),#[36,73],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2],⟨#[(14, 69789094472650007325605659999081594880),(12, 223138694499853090527873400834816)],#[(1, 0),(14, 69789094472650007325605659999081594880),(15, 28722804553082095098813574780984593477548249418495314971169350492217726208768)],16256⟩,⟨#[(14, 82084473717308098403399906228524023808),(13, 138908044952227404268995420298412032)],#[(1, 0),(14, 82084473717308098403399906228524023808),(15, 40030846630287044467322522038922541230436908624268032191791254600686883569664)],20352⟩⟩
private def Frame9_8_63Band27 : Band 9 := ⟨38,144,(-16),(-16),#[37,75],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2],⟨#[(11, 87127682381803188074709120),(11, 316980349923708361638686098560)],#[(1, 0),(11, 87127682381803188074709120),(12, 6430204984185801308910339863544573158394967547416295498843392)],1152⟩,⟨#[(11, 87127682381803188074446976),(11, 316999692736822195705481397376)],#[(1, 0),(11, 87127682381803188074446976),(12, 6430204984197493322008987086890202637056697811573542958662912)],1152⟩⟩
private def Frame9_8_63Band28 : Band 9 := ⟨39,192,(-16),(-16),#[38,77],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2],⟨#[(13, 1901940269548825374563167633536),(13, 90874385916776638499630665863008768)],#[(1, 0),(13, 1901940269548825374563167633536),(14, 120789197281011397462815227470235561294119254466461832861155550438625920)],4608⟩,⟨#[(13, 1901940269555742833213473554432),(13, 124628435864621623156802469998106624)],#[(1, 0),(13, 1901940269555742833213473554432),(14, 165653286821865202658582573977431062323810013223004177926301499239962624)],6144⟩⟩
private def Frame9_8_63Band29 : Band 9 := ⟨40,128,(-2),(-16),#[39],{79},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(15, 33348419664845540427764643134934351872512)],#[(1, 0),(15, 33348419664845540427764643134934351872512)],0⟩,⟨#[(16, 2658618256417542255285627632641671168)],#[(1, 0),(16, 2658618256417542255285627632641671168)],0⟩⟩
private def data : Array (Band 9) := #[Frame9_8_63Band0,Frame9_8_63Band1,Frame9_8_63Band2,Frame9_8_63Band3,Frame9_8_63Band4,Frame9_8_63Band5,Frame9_8_63Band6,Frame9_8_63Band7,Frame9_8_63Band8,Frame9_8_63Band9,Frame9_8_63Band10,Frame9_8_63Band11,Frame9_8_63Band12,Frame9_8_63Band13,Frame9_8_63Band14,Frame9_8_63Band15,Frame9_8_63Band16,Frame9_8_63Band17,Frame9_8_63Band18,Frame9_8_63Band19,Frame9_8_63Band20,Frame9_8_63Band21,Frame9_8_63Band22,Frame9_8_63Band23,Frame9_8_63Band24,Frame9_8_63Band25,Frame9_8_63Band26,Frame9_8_63Band27,Frame9_8_63Band28,Frame9_8_63Band29]
private def bank (j : J) := data[j.val]?.getD Frame9_8_63Band0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ d : Fin (81+1), mass 9 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 82 : ℤ) := by
  apply all_fin; decide +kernel
private theorem wcheck (i : I) : W i = weight 9 i := (checkRec i).trans (sum_weight table i).symm
private theorem rcheck : ∀ s : S, R s = radius 9 s := by decide +kernel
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
private theorem bounded : ∀ j, (bank j).d ≤ 81 := by decide +kernel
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item26 : (bank 26).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item27 : (bank 27).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item28 : (bank 28).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item29 : (bank 29).verify = true := by decide +kernel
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
  · exact item26
  · exact item27
  · exact item28
  · exact item29

private def test := oneRow pins free more 8 W R row col bank menu
private def page (a : Fin 9) :=
  (List.finRange 9).all (fun u => test (finProdFinEquiv (a,u)))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines8 : page 8 = true := by decide +kernel
private theorem allRows (i : I) : test i = true := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=9) (n:=9)).surjective i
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
    · exact lines8
  exact List.all_eq_true.mp t b (List.mem_finRange b)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem total :
    (∑ i, row i) + (∑ s, col s) +
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 8 * parityCharge 9 (bank j).d)) -
      8 * (∑ d ∈ range (81+1), parityCharge 9 d) < 8 * (4*((298856:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 9 ≃ Cell 9) (h59 : q 59 = (0,0)) (h71 : q 71 = (0,8)) (h79 : q 79 = (7,0))  :
    siteScore q ≤ 298856 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,71,79} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h71]; exact Option.some.inj ((show seat pins 71 = some (0,8) by decide +kernel).symm.trans eq)
    · rw [h79]; exact Option.some.inj ((show seat pins 79 = some (7,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end NinePriceLedger.Pack.Frame9_8_63

namespace NinePriceLedger.Pack.Frame9_8_71
open Finset


private abbrev I := Label 9
private abbrev S := Cell 9
private abbrev J := Fin 30
def ix (s : S) := 9*s.1.val + s.2.val
private def rows : Array ℤ := #[125142,127702,128630,131190,129430,136950,129590,136950,135030,139734,113874,150330,114826,138130,144004,144522,111274,154424,114854,156800,142298,138988,112532,161508,134410,140256,144470,154664,107498,162368,109322,151312,144008,138142,148598,156766,121592,141206,143914,159982,125142,163092,125142,147986,156826,127520,125142,163574,129590,153418,132042,150224,125142,163856,137770,161550,135114,124716,125142,229888,125142,126188,155950,151578,138218,164497,125142,147318,132895,166174,125142,220672,125142,130604,157978,151442,138134,166225,125142,160400,144566]
private def cols : Array ℤ := #[0,(-39986),(-66038),(-79304),(-83256),(-79304),(-65942),(-39888),0,(-39454),(-74774),(-94598),(-104790),(-107814),(-104790),(-94598),(-74774),(-39888),(-65992),(-94598),(-110582),(-117830),(-119958),(-117830),(-110582),(-94598),(-65940),(-79304),(-104790),(-117830),(-122550),(-123846),(-122550),(-117830),(-104790),(-79206),(-83306),(-107814),(-119958),(-123846),(-125142),(-123846),(-119958),(-107814),(-83208),(-79304),(-104790),(-117830),(-122550),(-123846),(-122550),(-117830),(-104790),(-79206),(-65992),(-94598),(-110582),(-117830),(-119958),(-117830),(-110582),(-94598),(-65940),(-39888),(-74774),(-94598),(-104790),(-107814),(-104790),(-94598),(-74774),0,864,(-39986),(-65942),(-79304),(-83256),(-79304),(-65664),(-39792),0]
private def weights : Array ℤ := #[81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
private def rs : Array ℤ := #[128,100,80,68,64,68,80,100,128,100,72,52,40,36,40,52,72,100,80,52,32,20,16,20,32,52,80,68,40,20,8,4,8,20,40,68,64,36,16,4,0,4,16,36,64,68,40,20,8,4,8,20,40,68,80,52,32,20,16,20,32,52,80,100,72,52,40,36,40,52,72,100,128,100,80,68,64,68,80,100,128]
private def coeff : Array ℕ := #[0,81,40,54,40,64,26,66,40,54,32,70,24,72,30,40,40,64,24,72,32,36,30,66,24,60,36,54,24,56,16,60,32,40,32,48,24,72,36,48,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none,none,none,none,none,none,none,none,some (0,8),none,none,none,none,none,none,none,some (7,8),none]
private def emptySeats : Array Bool := #[false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[6],#[7],#[8],#[9],#[10],#[0,11],#[12],#[1,13],#[14],#[2,15],#[16],#[3,17],#[18],#[4,19],#[20],#[5,21],#[0,22],#[6,23],#[24],#[1,7,25],#[26],#[8,27],#[2,28],#[9,29],#[],#[3,10],#[],#[0,11],#[4],#[12],#[],#[1,5,13],#[],#[14],#[6],#[2,15],#[],#[7,16],#[0],#[3,17],#[8],#[18],#[],#[],#[],#[20],#[10],#[5,21],#[2],#[0,11,22],#[],#[6,23],#[12],#[3,24],#[],#[],#[],#[26],#[4,14],#[8,27],#[0],#[2,15,28],#[],#[],#[16]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Frame9_8_71Band0 : Band 9 := ⟨11,40,(-56),(-56),#[10,21,32,43,54,65,76],∅,#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7],⟨#[(13, 18932996623038460976356709351424),(9, 4398907716535370102908),(9, 59827234606160671321100),(10, 1086053386517024409393680258),(9, 4417395063529357949952),(12, 260407318024583880398001243253974),(10, 945396283000267618418688)],#[(1, 0),(13, 18932996623038460976356709351424),(14, 12582343619151297914777381992468177956477785222029281855350448226428),(14, 1745242353515959507369162640448801907180639331091045903676506258367483615807837940924528086098806145160),(14, 661802830956812730188942678994417013195737055095422965374012044639810396451605465478781582237906585473104312178706229381853551456220218378),(14, 3436276760174740650821809009670018740337146189379603066366405897800203326943407340333299994113566367427532380577424953845232125699265285263497790072255848159659961932710922),(14, 82237021612080881681219461730577476305971931231863021649556955227757706952367024923932245835873933722560752236675136268748763412027270377041879258177949141842218585898870030588556506293421352588711371444448),(14, 426999029093724325630276003581160870408063034908919010644276226912185539102952814046668097258379775189760866815474795544293485333142680499858410678516721366529202848633591316036536887746037007676582998557546112317001545739506823500554801376)],14278⟩,⟨#[(13, 19051850957544009349710567555170),(10, 619234442441944950386688),(9, 3177319658826919751778),(10, 1202730075909150275011478498),(11, 161772814386480506929770594),(12, 273720899117980451596133041958270),(10, 945396283037651013763156)],#[(1, 0),(13, 19051850957544009349710567555170),(14, 12661337480070452715845839846641816727092949770789728439863062265954),(14, 65741422822619750672504165122242865630387423825541300061139658933561719661427372606631831572510933188),(14, 722863140163449464108682222310506491682084626589767579410577278945617003350476149211413185987718323543764963186710662444829380579075327142),(14, 3753320019498194118293131553550627017977556488538342172844017242911621783620760597528235083818776019845674132543066295977180249340297332868119144788144916632880568133813512),(14, 87175454859272803569566846301148194629224290840772446112313233434085373593723240912005169319166755490709253098421048407803090828071405748173767389682663434471169275798012282368690636303977123156736789484166),(14, 452640840407153237644448340035687097389076913235123408195938407328484120748119086187982677078267559439661317070613039476137835950927258348445559216756967902643387321661675321887542101716284669660910602707519312547998985743163959222877655770)],15224⟩⟩
private def Frame9_8_71Band1 : Band 9 := ⟨12,16,(-48),(-32),#[11,23,35,47],{59,71},#[4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(10, 273559607417994827742349724),(12, 261512179245378026704382534527904),(14, 64357143053304370107432669415241714504),(14, 43046747987758161420055557636288356636)],#[(1, 0),(10, 273559607417994827742349724),(12, 22138563671359646457986729110496398827044631786248990718979388),(14, 2228682593200037935354002020624381462799336738193373152892240594583932901637001748557968061193109152962692),(15, 75579845013954155673876447652554823518768144697873755000559776296558841554447710331808975364612765018122254044948555305834941676557632669000792029600)],24396⟩,⟨#[(10, 496219187403057762985798394),(12, 58961386627315167841925750885960),(14, 476033093306654831057527468141212),(14, 43046788554937158866720549258609601474)],#[(1, 0),(10, 496219187403057762985798394),(13, 474789237510928860975442276225456957857197063167486436061328200002),(14, 161564283674365334585463324505179277154683377742978445639842683204313595475879108397525459813005979007966),(15, 29482836146970096968652122574239453029429592763967164827393138321569163911544572035029016648438463999020757071293908008544737519159882147496439343008)],23264⟩⟩
private def Frame9_8_71Band2 : Band 9 := ⟨13,48,(-48),(-48),#[12,25,38,51,64,77],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6],⟨#[(13, 18378293083436220005640497512448),(9, 1084998341154229260846821),(11, 479959967590826956994704139790),(10, 660531567673489977281745442),(10, 867401068796397493123072),(12, 313661641340313956164783046094710)],#[(1, 0),(13, 18378293083436220005640497512448),(13, 94589393029279869236912841331726690949193577617003599968306225381),(14, 249110236303030075769337818018256725093770627282045679440686013661437478687699628419398705591561028912883),(14, 1690332464371427222045343358534338312298804843604182322754451749014786309466968537973955780206431212037875761083265895725624869293144721685),(14, 8776707951805833169004247753183213110161090362503810732716852246411259193746271344627060834165771475009766914026017174494254540381004413810766322504999974218297108114753813),(14, 123135127822756856403880954226754318347767981478237772082998937193242945029985834290363468022500377172966041147090228277548333513448205295158196584843659526712201980248248582883543437032128880540503918139531)],14979⟩,⟨#[(13, 18497149836088555517830641336418),(9, 1084536271829057407460069),(11, 495451747508080062834824250944),(10, 951424788096947564087083795),(10, 924124860919078040909922),(12, 309223781495385606985957915225918)],#[(1, 0),(13, 18497149836088555517830641336418),(13, 94591803730583904808190180100926912997860374222261060005104083271),(14, 256110275980364173624528839690572075709273940788637158255555319591000262524578426347413567630714810451847),(14, 1901857573019841973120794797674001603083935005792810449655441922646358051303711690783888903021225168780084597364104968596594182261424360090),(14, 9875009109617056808446827708794860133511899720762611986698327410832582332816257128868647921840669426004713210591936761798916800450655274600769201333092496089014056768375548),(14, 127740416631589532951418032300873510708974570831191996950122245693203316108817549283124607757543944841014580673816939564908987334426933671912965038899575007690581081255213042654998904811634236221697558682170)],15326⟩⟩
private def Frame9_8_71Band3 : Band 9 := ⟨14,24,(-40),(-40),#[13,27,41,55,69],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5],⟨#[(10, 916948987446306959794176),(9, 2223560012779252867023288),(12, 303358035129610337072160478678676),(12, 258337249901094663917731829943454),(13, 162765709872615497908831867658247960)],#[(1, 0),(10, 916948987446306959794176),(11, 45075357242643399656863921276348780133073892754562875832),(13, 35866388432490367020875700790253037074137239449498409022023478419724993290161984113592357087776844),(14, 5493816819574465090608330242240335602606081117916427159065423129835856336003469267654894072960914352681247043075835857381853469228903734506),(14, 58809650706583005656995023321919620720175944427121560531640677491399150702695750961773154351045529537536032652130661903600051139282619624482206703173246901375104809470966786)],16160⟩,⟨#[(10, 1065848941682581490767970),(9, 1286314813523895552347484),(12, 309222312055496598390966530076404),(12, 261823289401177414512586494364980),(13, 164997022590175823716800141953933180)],#[(1, 0),(10, 1065848941682581490767970),(11, 26107355020887278378368096903832364329819246547163353534),(13, 34831771744029405896619222867942121867911270331059615856536977655312421668200040308268197270442162),(14, 5435671762326554713683207758325556214162860338456803915285451370018839059976234203706647095304856076231773665476992658622688928477550386662),(15, 64784328345000969152671869617638577876792183655386049677190827374675744800242815805277572807310578076436706581065220272250019444250881414368384602289210217071439906598646963697220795746)],16442⟩⟩
private def Frame9_8_71Band4 : Band 9 := ⟨15,32,(-40),(-40),#[14,29,44,74],{59},#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4],⟨#[(9, 1296753974724727151420690),(14, 47812853768068352452124790681576539224),(11, 445229956070071185552330679806),(11, 365970644818415387321489749246)],#[(1, 0),(9, 1296753974724727151420690),(14, 255649870571007199088438847076103428634710250431312814634187573534819690),(14, 1528719365551344418307087176823764326014223688371295921423336241094854010306108482555248495535997312437096),(14, 8796740571380942289559753662183996460082185036975274262615403526118425196651167436695362552901459795222456643508702183584134389173560381542)],12102⟩,⟨#[(9, 992877554230748675926324),(14, 47564382838821778813893232047070481844),(11, 444582569211919267605252244944),(11, 395695713024006104447555929394)],#[(1, 0),(9, 992877554230748675926324),(14, 252630330219226909499758434145745023591647850137037161153965575171641064),(14, 1512761030436796689784162458359140393079559514422490485782028272365151339926057536126406237194753381143736),(14, 8783660934711212170365833630220195659820292454066841138367800072902836649804305396853582858337052614996861578246702761025615082131002956266)],12088⟩⟩
private def Frame9_8_71Band5 : Band 9 := ⟨16,32,(-26),(-24),#[15,31,47,63],{79},#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(9, 964067422963882773223424),(10, 1168757933540761019005140992),(12, 236789082725353636503154300708782),(11, 325710941396419534788453904470)],#[(1, 0),(9, 964067422963882773223424),(11, 112112495468190233435483241182545296895575315557833244672),(13, 34697207079520469705294275162681799532262788152361008238577069849115971183379902396907326970578862),(13, 881795006024552261101425596302756931334914200869110216930249676332684740314771339974916353010721993706456616314846576120729929732)],3610⟩,⟨#[(9, 972809813095330642657352),(10, 1195342523351093719102128200),(11, 458205020731660331375772303924),(11, 341187926729777621660151812282)],#[(1, 0),(9, 972809813095330642657352),(11, 114408712072566127257770753152371727731577236310320103568),(12, 1330142067809322007970749858001763473583573419175275237075836051861076965583409250046558916),(12, 148816326165331017908664066951562283742936062454151156045839786213240983631959173151065181007474358876182422782641136510)],2168⟩⟩
private def Frame9_8_71Band6 : Band 9 := ⟨17,64,(-32),(-32),#[16,33,50,67],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(14, 2636254563694264677307363954229248),(9, 4694065757051562489856),(12, 43916650866866517711239634944),(9, 2271163147259076243866080)],#[(1, 0),(14, 2636254563694264677307363954229248),(14, 13688216292482054149112506793603427124770637076870508042664256962560),(14, 71074082462662422347384431289829531052718317186336644097822054627980149426556071358958493995747999744),(14, 349272920800004533380040319612629033845429987481160218181244555546359441077122288879552064356288439257456930308011939706366937400018960864)],12312⟩,⟨#[(14, 2651467299408704750930599248363618),(9, 3215438286877113890914),(12, 44847127124538967451291934818),(10, 658222330571729192731771522)],#[(1, 0),(14, 2651467299408704750930599248363618),(14, 13767205331361004907066124199985489100533498390858173155427471327428),(14, 71484242038810821105637944716592471068231343907057489633502188443169888004875331980694282276651696422),(14, 395795568212271320820554339588989377918378663037471699593246195676018435743629606399283592504324734185393176592964964226514050776540447656)],12410⟩⟩
private def Frame9_8_71Band7 : Band 9 := ⟨18,24,(-32),(-16),#[17,35,53],{71},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(10, 309901203475459348013351264),(12, 242176714305482800496475190813042),(13, 81869566242035865041632482443448356)],#[(1, 0),(10, 309901203475459348013351264),(12, 20794985038896999673446877465585745918767193530831428392149714),(13, 61317085687577347495530631932797528101701090907714327047689722226577577769248375548070319536689910)],7444⟩,⟨#[(10, 307480880028819261613242674),(12, 269442806979533354753689909915468),(12, 319840241453967632053964688166904)],#[(1, 0),(10, 307480880028819261613242674),(13, 1503356749743822389957265981202325471581903423645417111224526917758),(14, 1076543844000021756257494158024645861229413802193721070637280116203852596097504179028246570369407982805110)],8258⟩⟩
private def Frame9_8_71Band8 : Band 9 := ⟨19,72,(-32),(-32),#[18,37,56,75],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4],⟨#[(13, 18378303360559939244905145024512),(8, 1819337721437258686562),(11, 207715552880994215233515520),(7, 325387342032412932)],#[(1, 0),(13, 18378303360559939244905145024512),(13, 40692539779638973217611696055689107852167728940526416630528082018),(14, 13782691674224747031238338412454572306892351211511119291325938151871233276472221927174479951704347902050),(14, 74471359041105531282439279973682398790449791019177950360976142060855704844364077221927750703100306880114981322222541712111701114773635174)],9218⟩,⟨#[(13, 18497131095450829091059861405794),(6, 272678883692416),(11, 214972651303771236874350690),(8, 1856347916149614223972)],#[(1, 0),(13, 18497131095450829091059861405794),(13, 375166389488611139676405807432463177503867431572090614412853346),(14, 63827929932430237942334266512145364213150401160964937883686518343845400816046829026053306378539499716),(14, 73019722531931273200414504948903122023561780570560326054097077641019018519776160698451020550697572486063756466359317043268696771047260456)],9216⟩⟩
private def Frame9_8_71Band9 : Band 9 := ⟨20,32,(-18),(-16),#[19,39],{59,79},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(11, 136298014313628944199103702220),(14, 52286959276511505671386395611302832746)],#[(1, 0),(11, 136298014313628944199103702220),(14, 283366966733165353500123304224045195749139185559276124013831381075210038)],11170⟩,⟨#[(11, 121375916785491793391084171934),(14, 68226986102789107127568603116887258218)],#[(1, 0),(11, 121375916785491793391084171934),(14, 364844250223081095628079638639871270586812781513104128572620244118550280)],13810⟩⟩
private def Frame9_8_71Band10 : Band 9 := ⟨21,48,(-24),(-24),#[20,41,62],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(11, 455078113696180239174138262974),(11, 455092627904048915430728726046),(11, 557870703172413660414385387370)],#[(1, 0),(11, 455078113696180239174138262974),(12, 18458449889797947344515769900830220428116898744641066322873308),(13, 39570163812819964629006964350607109606809890951792628821877078759137898191666602696473219263419206)],3578⟩,⟨#[(11, 424748582733687542829807302078),(11, 424745254804506695684264293776),(11, 557292225087060640498533095228)],#[(1, 0),(11, 424748582733687542829807302078),(12, 17227840572925488607566723859939816751899644662417019595115342),(13, 37918042044193360084152057627694362567531052267141721379953313315160342410244310287782209275237002)],3384⟩⟩
private def Frame9_8_71Band11 : Band 9 := ⟨22,40,(-24),(-24),#[21,43,65],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(9, 1514564465533215226389188),(9, 1745507593537821425697137),(10, 1027323167635696946332336977)],#[(1, 0),(9, 1514564465533215226389188),(10, 1008028897964577737623307517206672594380419988425269),(11, 45613568841716216667375641878534117606951850673109821982412747328408243659993095558)],1218⟩,⟨#[(9, 1514564465533215226389410),(9, 1514564465533215226389410),(10, 908732690911929787415823087)],#[(1, 0),(9, 1514564465533215226389410),(10, 936345450961213485517673878831326645847128030334788),(11, 41253952913426597748204876117517987514780163920258534011224137126939777278653179443)],1169⟩⟩
private def Frame9_8_71Band12 : Band 9 := ⟨23,88,(-24),(-24),#[22,45,68],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(14, 2565254988004807679125498586693632),(12, 69921340886586854134306168832),(11, 309307844187893251518230528)],#[(1, 0),(14, 2565254988004807679125498586693632),(14, 13319889838000017174261176932196480290960606147984738907461752684544),(14, 69160822214780611338168506815449014628649616089838107074583786271596856812676663266302927072506904576)],14054⟩,⟨#[(14, 2580467723719247752748733880828002),(12, 70850022644995813402801922146),(12, 40513085203573426903824130146)],#[(1, 0),(14, 2580467723719247752748733880828002),(14, 13398883698968214825975395339246331052430350523471737496909743128772),(14, 69570981792457191178466761818436231744412625248964804547781541370339270981107016079012450270580080934)],14198⟩⟩
private def Frame9_8_71Band13 : Band 9 := ⟨24,32,(-24),(-8),#[23,47],{71},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 114581256574175440674765853427712),(12, 114584467481152337129853873031168)],#[(1, 0),(12, 114581256574175440674765853427712),(13, 1189825750716133781634799011396301125456698932500448884543118643200)],1446⟩,⟨#[(13, 106006594264708675064310683176372542),(12, 226630540329248773760132510646272)],#[(1, 0),(13, 106006594264708675064310683176372542),(13, 3326748561672635127356730972553971828193217777512699672928678562110)],3178⟩⟩
private def Frame9_8_71Band14 : Band 9 := ⟨25,80,(-24),(-24),#[24,49,74],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3],⟨#[(11, 248683194692519408048498688),(10, 907333595605809541828605678),(10, 774222097771943138924347008)],#[(1, 0),(11, 248683194692519408048498688),(12, 4711497446448760298476488866870864864681618420479365693682414),(12, 691647882407548518149535462041536943863062399156528754519390986465469108423038151329428846)],2715⟩,⟨#[(11, 248834384243820762487812194),(10, 849364132867249049174621984),(10, 655560720876990486372859422)],#[(1, 0),(11, 248834384243820762487812194),(12, 4410124554936852278050817665508395789497994228029947345691522),(12, 619021083060624006108678730573185553958445284945937138933744718328847461564026333483943328)],2668⟩⟩
private def Frame9_8_71Band15 : Band 9 := ⟨26,48,(-24),(-24),#[25,51,77],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3],⟨#[(10, 1047894581049646748882749282),(10, 1047894581049646748882749282),(11, 431315774894144263550845715825)],#[(1, 0),(10, 1047894581049646748882749282),(11, 165971390256678051725892997598680365547667036165146713796),(12, 1554508681625349155788406764993406554108230246786291439235287126582169362448524393349925941)],2259⟩,⟨#[(11, 297258117155937214528502074402),(10, 929419850727413089761544034),(11, 464137197118767010367769961947)],#[(1, 0),(11, 297258117155937214528502074402),(11, 165592666955033499996497184873909868019768417382192291716),(12, 1605259943936004272906783379086568481097348644066719856376146738652677677980944118962523487)],2557⟩⟩
private def Frame9_8_71Band16 : Band 9 := ⟨27,72,(-24),(-24),#[26,53,80],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[(10, 951009051894538023293584146),(10, 740542892296465933318969956),(10, 834838871064282828317983410)],#[(1, 0),(10, 951009051894538023293584146),(11, 133965524479907112083949986184182604484652095469666649462),(12, 1038660122369963077987675190559864754399087969170929328447280368038014368867131863713032232)],1512⟩,⟨#[(10, 890563259029937602760966978),(10, 639012093556184080309734002),(10, 890414303877385407345232706)],#[(1, 0),(10, 890563259029937602760966978),(11, 121129284578064562241236744356297090527590146300798018996),(12, 994897136405321847616674923232101288336215907451561296398525061574927230967023893365352694)],1570⟩⟩
private def Frame9_8_71Band17 : Band 9 := ⟨28,48,(-16),(-16),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(10, 70413274964635789530906832),(10, 517699091778690664175635010)],#[(1, 0),(10, 70413274964635789530906832),(11, 46581279073160900041132013482183434997349341466581701394)],636⟩,⟨#[(9, 530312023170499202920536),(9, 1815159618695939125576040)],#[(1, 0),(9, 530312023170499202920536),(10, 725670740736036390202542847725609449604083473842624)],472⟩⟩
private def Frame9_8_71Band18 : Band 9 := ⟨29,112,(-16),(-16),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(14, 53992422969342139639224058988331499520),(13, 105115168677920540617078352768909312)],#[(1, 0),(14, 53992422969342139639224058988331499520),(14, 420060870414022530415257302675582772664364493001658983859576940850020352)],14684⟩,⟨#[(14, 3168694743158392047456785784875214),(13, 85927885383748714213199054985854976)],#[(1, 0),(14, 3168694743158392047456785784875214),(14, 114225757668578295539078725396231220306039817481918760225731870760282318)],14682⟩⟩
private def Frame9_8_71Band19 : Band 9 := ⟨30,32,(-16),(-16),#[29],{59},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(14, 40574724087806758984127082405888)],#[(1, 0),(14, 40574724087806758984127082405888)],0⟩,⟨#[(14, 40574724087806758984127082405888)],#[(1, 0),(14, 40574724087806758984127082405888)],0⟩⟩
private def Frame9_8_71Band20 : Band 9 := ⟨31,120,(-16),(-16),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(14, 50004596990264017014312946464476594176),(13, 96676576943436256182408866818408448)],#[(1, 0),(14, 50004596990264017014312946464476594176),(14, 388138292507653992842220783589669722023373027871125796293385217826062336)],13436⟩,⟨#[(14, 2915149766963301660433732888929742),(13, 76191219434630722871396944953049088)],#[(1, 0),(14, 2915149766963301660433732888929742),(14, 101282876897163995340377093404395478234200262862881632837271300183860686)],13434⟩⟩
private def Frame9_8_71Band21 : Band 9 := ⟨32,64,(-16),(-16),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(10, 302822456159369398477766),(10, 54503364762545521630150)],#[(1, 0),(10, 302822456159369398477766),(11, 11984320409962019949774165734293937850772331714770828)],966⟩,⟨#[(11, 38723431253605142281352182),(11, 7427643639217665925919044622)],#[(1, 0),(11, 38723431253605142281352182),(12, 151079741010472806873074112989441840767289864538179388950532)],1038⟩⟩
private def Frame9_8_71Band22 : Band 9 := ⟨33,80,(-16),(-16),#[32,65],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(11, 48404310382284947596115968),(11, 594453051256099504280944379776)],#[(1, 0),(11, 48404310382284947596115968),(12, 12055469080075795952388642156143265991853848164796591946598272)],1920⟩,⟨#[(11, 48404313408351881669509120),(11, 588260328745123566333067356012)],#[(1, 0),(11, 48404313408351881669509120),(12, 11929896387980201750502218039542404355518521173277311226267500)],1900⟩⟩
private def Frame9_8_71Band23 : Band 9 := ⟨34,64,(-16),(-16),#[33,67],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(10, 302822039065613845135360),(10, 619272251386266449447485952)],#[(1, 0),(10, 302822039065613845135360),(11, 49075798564540559721406842809972797814607259317262877184)],512⟩,⟨#[(10, 302822039294312263712768),(10, 619272251386037751028908544)],#[(1, 0),(10, 302822039294312263712768),(11, 49075798564541692181123955693179203925304451416567841280)],512⟩⟩
private def Frame9_8_71Band24 : Band 9 := ⟨35,96,(-16),(-16),#[34,69],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2],⟨#[(11, 58085149334341602224373760),(11, 357262088778171512676364588162)],#[(1, 0),(11, 58085149334341602224373760),(12, 7246133100094524884897068724506766275701587921568819912385666)],1154⟩,⟨#[(11, 58085149333463644261580800),(11, 416712224883544775930811389250)],#[(1, 0),(11, 58085149333463644261580800),(12, 8451630944285883508747879706541703452253700626181350690137410)],1346⟩⟩
private def Frame9_8_71Band25 : Band 9 := ⟨36,48,(-16),0,#[35],{71},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(14, 60862086131710138476190623608832)],#[(1, 0),(14, 60862086131710138476190623608832)],0⟩,⟨#[(14, 63805925445590889998904101317804818432)],#[(1, 0),(14, 63805925445590889998904101317804818432)],0⟩⟩
private def Frame9_8_71Band26 : Band 9 := ⟨37,144,(-16),(-16),#[36,73],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2],⟨#[(14, 41530342554963423766872565323870994432),(12, 278781593456988983380623165480960)],#[(1, 0),(14, 41530342554963423766872565323870994432),(14, 310488748795427528025897007549827197483864540802900455139584533778628608)],10364⟩,⟨#[(10, 696341937046419496304116288),(12, 183548374738343614967480883396608)],#[(1, 0),(10, 696341937046419496304116288),(12, 18158693995616525993681294720021071701906819866317269388280384)],2892⟩⟩
private def Frame9_8_71Band27 : Band 9 := ⟨38,72,(-16),(-16),#[37,75],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2],⟨#[(10, 340674792141493337620480),(10, 696681282809105278052893248)],#[(1, 0),(10, 340674792141493337620480),(11, 55210273385110330632931942791201078648401147049920889408)],576⟩,⟨#[(10, 340674794446069709439074),(10, 578206552486818842373554752)],#[(1, 0),(10, 340674794446069709439074),(11, 45819152690247437274969738971072762561794256924239921826)],576⟩⟩
private def Frame9_8_71Band28 : Band 9 := ⟨39,96,(-16),(-16),#[38,77],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2],⟨#[(12, 7431269227645237464802000896),(12, 243440915979467670630870916008960)],#[(1, 0),(12, 7431269227645237464802000896),(13, 1263921072874333738186549486483841523195019191992388600187805764608)],3072⟩,⟨#[(12, 7431269227645237464802000896),(12, 243440915979467670630870916008960)],#[(1, 0),(12, 7431269227645237464802000896),(13, 1263921072874333738186549486483841523195019191992388600187805764608)],3072⟩⟩
private def Frame9_8_71Band29 : Band 9 := ⟨40,64,(-2),0,#[39],{79},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(14, 65135092584242643410669280696266129664)],#[(1, 0),(14, 65135092584242643410669280696266129664)],0⟩,⟨#[(15, 21778580339441295266704005952341157085184)],#[(1, 0),(15, 21778580339441295266704005952341157085184)],0⟩⟩
private def data : Array (Band 9) := #[Frame9_8_71Band0,Frame9_8_71Band1,Frame9_8_71Band2,Frame9_8_71Band3,Frame9_8_71Band4,Frame9_8_71Band5,Frame9_8_71Band6,Frame9_8_71Band7,Frame9_8_71Band8,Frame9_8_71Band9,Frame9_8_71Band10,Frame9_8_71Band11,Frame9_8_71Band12,Frame9_8_71Band13,Frame9_8_71Band14,Frame9_8_71Band15,Frame9_8_71Band16,Frame9_8_71Band17,Frame9_8_71Band18,Frame9_8_71Band19,Frame9_8_71Band20,Frame9_8_71Band21,Frame9_8_71Band22,Frame9_8_71Band23,Frame9_8_71Band24,Frame9_8_71Band25,Frame9_8_71Band26,Frame9_8_71Band27,Frame9_8_71Band28,Frame9_8_71Band29]
private def bank (j : J) := data[j.val]?.getD Frame9_8_71Band0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ d : Fin (81+1), mass 9 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 82 : ℤ) := by
  apply all_fin; decide +kernel
private theorem wcheck (i : I) : W i = weight 9 i := (checkRec i).trans (sum_weight table i).symm
private theorem rcheck : ∀ s : S, R s = radius 9 s := by decide +kernel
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
private theorem bounded : ∀ j, (bank j).d ≤ 81 := by decide +kernel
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item26 : (bank 26).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item27 : (bank 27).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item28 : (bank 28).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item29 : (bank 29).verify = true := by decide +kernel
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
  · exact item26
  · exact item27
  · exact item28
  · exact item29

private def test := oneRow pins free more 4 W R row col bank menu
private def page (a : Fin 9) :=
  (List.finRange 9).all (fun u => test (finProdFinEquiv (a,u)))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines8 : page 8 = true := by decide +kernel
private theorem allRows (i : I) : test i = true := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=9) (n:=9)).surjective i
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
    · exact lines8
  exact List.all_eq_true.mp t b (List.mem_finRange b)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem total :
    (∑ i, row i) + (∑ s, col s) +
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 4 * parityCharge 9 (bank j).d)) -
      4 * (∑ d ∈ range (81+1), parityCharge 9 d) < 4 * (4*((298847:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 9 ≃ Cell 9) (h59 : q 59 = (0,0)) (h71 : q 71 = (0,8)) (h79 : q 79 = (7,8))  :
    siteScore q ≤ 298847 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,71,79} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h71]; exact Option.some.inj ((show seat pins 71 = some (0,8) by decide +kernel).symm.trans eq)
    · rw [h79]; exact Option.some.inj ((show seat pins 79 = some (7,8) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end NinePriceLedger.Pack.Frame9_8_71

namespace NinePriceLedger.Pack.Frame9_8_73
open Finset


private abbrev I := Label 9
private abbrev S := Cell 9
private abbrev J := Fin 30
def ix (s : S) := 9*s.1.val + s.2.val
private def rows : Array ℤ := #[501536,511776,515488,525728,518688,548768,519328,548768,541088,560032,457867,603826,461706,553783,577357,576752,447498,620630,461294,630558,570328,558177,451851,651286,540043,561534,580555,618178,432395,651922,473822,594738,577563,554465,595104,640031,485726,565730,577228,630794,501536,655031,501536,592796,629540,512480,501536,645638,519328,615627,530571,601010,501536,658170,551178,648778,542859,501003,501536,919552,501536,519518,626351,596005,555424,660474,501536,592778,533984,667469,501536,882688,501536,532318,634147,605943,554270,667610,501536,641600,580556]
private def cols : Array ℤ := #[0,(-160263),(-264942),(-318369),(-334686),(-318260),(-264912),(-160185),0,(-160241),(-299873),(-379488),(-420128),(-432224),(-420128),(-379488),(-299842),(-160102),(-264912),(-379488),(-443296),(-472288),(-480800),(-472288),(-443296),(-379488),(-264820),(-318369),(-420128),(-472288),(-491168),(-496352),(-491168),(-472288),(-420128),(-318321),(-334669),(-432224),(-480800),(-496352),(-501536),(-496352),(-480800),(-432224),(-334622),(-318308),(-420128),(-472288),(-491168),(-496352),(-491168),(-472288),(-420128),(-318260),(-264851),(-379488),(-443296),(-472288),(-480800),(-472288),(-443296),(-379488),(-264759),(-160229),(-299839),(-379488),(-420128),(-432224),(-420128),(-379488),(-299808),(-160090),731,0,(-264773),(-318369),(-334605),(-318282),(-264742),(-160090),0]
private def weights : Array ℤ := #[81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
private def rs : Array ℤ := #[128,100,80,68,64,68,80,100,128,100,72,52,40,36,40,52,72,100,80,52,32,20,16,20,32,52,80,68,40,20,8,4,8,20,40,68,64,36,16,4,0,4,16,36,64,68,40,20,8,4,8,20,40,68,80,52,32,20,16,20,32,52,80,100,72,52,40,36,40,52,72,100,128,100,80,68,64,68,80,100,128]
private def coeff : Array ℕ := #[0,81,40,54,40,64,26,66,40,54,32,70,24,72,30,40,40,64,24,72,32,36,30,66,24,60,36,54,24,56,16,60,32,40,32,48,24,72,36,48,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none,none,none,none,none,none,none,none,some (0,8),none,none,none,none,none,none,none,some (8,1),none]
private def emptySeats : Array Bool := #[false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[6],#[7],#[8],#[9],#[10],#[0,11],#[12],#[1,13],#[14],#[2,15],#[16],#[3,17],#[18],#[4,19],#[20],#[5,21],#[0,22],#[6,23],#[24],#[1,7,25],#[26],#[8,27],#[2,28],#[9,29],#[],#[3,10],#[],#[0,11],#[4],#[12],#[],#[1,5,13],#[],#[14],#[6],#[2,15],#[],#[7,16],#[0],#[3,17],#[8],#[18],#[],#[],#[],#[20],#[10],#[5,21],#[2],#[0,11,22],#[],#[6,23],#[12],#[3,24],#[],#[],#[],#[26],#[4,14],#[8,27],#[0],#[2,15,28],#[],#[],#[16]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Frame9_8_73Band0 : Band 9 := ⟨11,160,(-56),(-56),#[10,21,32,43,54,65,76],∅,#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7],⟨#[(15, 1215807042968082446055602137443434577),(11, 212874845562941906680020992),(10, 42210773558958885097612288),(12, 315759354172553477726397451321233),(12, 69728521289336218147375628370),(14, 67478016207912393753304348859930047171),(12, 61912116489213973930829152318)],#[(1, 0),(15, 1215807042968082446055602137443434577),(16, 52955019368127420552564738625301861441094814000148336691005011233383182958673),(16, 1357708312034903867720240425034935948801449374053725229690134137333817151276255195489969593213131949758508079644868689),(16, 53892934090117355541848988313638246679042323286658236675182137327579505103910430301948677729082806561624910658918984190602824007474869058079902354068583223266),(16, 18338815174832060534111717258419771598653032050439990564719922190256936786477682345072784662356381894480733619741064719594237560027168661641689703135095865180007300745314407332144349691641058431028),(16, 26415655894014002905505540125972696901967332721003478013389764932768871984998623360735276436228239812413000335082203860126016097849671301339988295731874115042489070844413696411741210626211487188566789804255005767412757009897356132958967),(16, 8988781911384127059645651760515595519538142302902749978354700753228281820358600562583104596847153178159726973557670104375881919318546699109357533574529596489899310982310105735004247571682723467843053410702113667171080193791628319277541874474096314821529085649872859675706165)],57508⟩,⟨#[(15, 1217632440024765986470558636242468912),(11, 19091460444664991098891665408),(10, 1168746466861063755232273),(12, 313423884084357028918388362846067),(12, 69399613166566378406450049072),(14, 67909003152526218643696441190292763414),(12, 49568387674486509869805346864)],#[(1, 0),(15, 1217632440024765986470558636242468912),(16, 7116459749846472868032444999341077907767501529560611670000575010913543665156144),(16, 2421605767775347433723971514161670711317796311171286544114823611445019872248225661680353791652382177994508621158023233),(16, 53852719258918556444742821434809740340207433776954698866675553932099178846457098066117003170531084489113202714643023764670263754235854612575206415457264799668),(16, 18325130776933148032677494830742031262926794766332886879749977276404642299018565638918928260926795549211089422989004337990995996027976663660696706907005641398843520339826839092490247071318658191332),(16, 26539860302630359814944989152452468409494087258100753474930947493543248238678272243181001798815747833979327725021178611542722441566522393648765132727792016293809707769618952579663059094131538230924723237060577093195820012703210051289850),(16, 9031046481530115309340852547877426461033852333080561583837140074674368639938382299231817897687055805557119590482154420474855209275917897719471492243962051271416969768202952556036089767408184208683036383623309573937284351415741450005647699690931193989618366740968923247493930)],56942⟩⟩
private def Frame9_8_73Band1 : Band 9 := ⟨12,64,(-48),(-32),#[11,23,35,47],{59,71},#[4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(12, 26875233371206364174807813632317),(14, 62721751212521431471204202488559888021),(16, 17154900369663491381389304394184976519359027),(16, 11265558608006594805061184255253531700070777)],#[(1, 0),(12, 26875233371206364174807813632317),(14, 334809931642241089723490467081562298138038026393442768485825527228671954),(17, 41535127156158565113192272130354728203419827759672499795590517435452063821469148614802095149715797898340505884933672083164402181),(17, 5524679731225203204948218492579046210509361166348152827004878387516862212395990812515828531455004917451795491768692987793579756507499538935622495144639568341101329324926)],98302⟩,⟨#[(13, 2718808675451441201543291052800833),(15, 197315520614361174976727271245040330),(16, 2289139667128656634219965864425694052992531),(16, 10143292896834858537186972080608889078982970)],#[(1, 0),(13, 2718808675451441201543291052800833),(15, 237027009480518121032010099416966133746118810004245821163272302372450723339),(17, 4535564137039120778441312704666285018859083044142496031924721255328740449151912286193473238601553739639620475676055540097952798),(17, 2111642822687496906055312650133093249947263312088973266712283340852335578269054988206088296161228998353230036891828515316109837870738660112108227683016342075988329485656)],99795⟩⟩
private def Frame9_8_73Band2 : Band 9 := ⟨13,192,(-48),(-48),#[12,25,38,51,64,77],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6],⟨#[(15, 1179499787928246549554702025893740626),(11, 479023680075371556283631257142),(13, 126943765509141259106856327018600562),(12, 204220821231625115059291854805521),(12, 44576723222822181019526889472),(14, 77920362496097730183016788883025672862)],#[(1, 0),(15, 1179499787928246549554702025893740626),(15, 2734963649971983314018043364529094008272076645181106474684043256786047010440),(16, 307554832558773033256084360343743796804247236437146455769200785784732674610509284481844694944520356726099961817180413690),(16, 139207934645053922507861061141312780177778031412724032237665745648488318289653684108939646729580395605249185268189859953608775832220495427463978715912432593163),(16, 47370005496689976092163129182418991912873610520876785956496451747254064933865025200139729428096314265945763830397228016392451548251915844112482523201987799242928711161330520349475615541704138762507),(16, 39416619575288895491057395678064231053572884833558714338512776573967536148609455530015697328708301038498487937809752886119876289426897757157185279279808461005322926023658320750730480436699124607040650896936490857765147231141853009765289)],58157⟩,⟨#[(15, 1178810164956099463466889143419764784),(11, 512447909900733748929434467851),(13, 126659777125364656249729609740621924),(13, 86463912689376685755186058453135527),(12, 44576723222822181019526889472),(14, 77987866475374635116894951808025950891)],#[(1, 0),(15, 1178810164956099463466889143419764784),(15, 2925788039828082253815476216573926904259530832427827274708429603031935813179),(16, 311258667436411914292267339398729912964484286603225755161110222184273713053109525285877508510452938959566460837227011743),(16, 163074193452583079575567377889874877374188629700087932344523707150845275202873874843977620695711326795020001593460928752576696549640762580544254567629633171270),(16, 55491272533263691987999948895948543797577264048963986317517540274649099968240641822696576743853180362721569193500544861610683590180801818860961532192752269785081151233901755964437533202640384110406),(16, 42200326588059902822339809109298868351127343743492257130351580287572628174707414250056557626460353066147559029320888862790562306610455231213269613815674863887743313060440212650189644889125162281400638145279334050439952332759668172810737)],59824⟩⟩
private def Frame9_8_73Band3 : Band 9 := ⟨14,96,(-40),(-40),#[13,27,41,55,69],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5],⟨#[(12, 59590359691927124428552437842),(12, 294324613910878002826411612769900),(14, 77053188409555638053794000932567366113),(14, 56079375808423672470429806549402216986),(15, 38458397573873931126955037345139142029550)],#[(1, 0),(12, 59590359691927124428552437842),(13, 1528192196090998591450934454743368958846992795355821332214313815742),(15, 43574061062233346655819509616511305809195222437912509272246790798337673253165922301230178347031693820325647796383),(15, 91635775125392006461355916829182576980467729141860451283951138466959663638804042758499413843311604132586109408248531212744810616222217421353727292089),(16, 265926123530065619689759380851323703697904156414879232125022660845621318130919309420390733997372622596718671530323416149424338436354060346221129611551017230366933867990643002017366854631071047082919)],61288⟩,⟨#[(12, 61544460891879428842093727792),(11, 320030242703677708065204171810),(14, 77053202354681645594746013041599773223),(14, 64018874688374180160423259538572095553),(15, 40218348784831672238659045082532847973953)],#[(1, 0),(12, 61544460891879428842093727792),(13, 425574617711637211768991974125177693346139316241151656400981714002),(15, 37279782093172106225358697571851404165099510613392868348431572252614037004352039169553233060143797400936405220985),(15, 88042542509400079931377481757893740987797692728677334034297499588129856117672036624505639023366471865043539459190643476908787937160217848012437450426),(16, 266715444832383663069365904656210023598136343908306184987250948357187934013997942329612791142706442481593477534696475273826830041097470557301388442505359474358760319615817536840188086565045563614459)],61685⟩⟩
private def Frame9_8_73Band4 : Band 9 := ⟨15,128,(-40),(-40),#[14,29,44,74],{59},#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4],⟨#[(11, 296244438694455034554092481551),(16, 12237764152716990680625682026170085626292891),(13, 103411231129512576517798565339747475),(13, 82639475898213758631257330301333652)],#[(1, 0),(11, 296244438694455034554092481551),(16, 4275110072256419166272988246471770250236696697629659046702346591547956325409762986),(16, 1655619066926249315929665057526140034665798265677961710938471800903791821030509349562857694780742504640910224861981918013),(16, 618002217819487618103269172836187666569913729275944980130670479998006558840016012672517401384504819558164364808071089799958546498230038306525940819213833556945)],46310⟩,⟨#[(11, 308317680229043101796190456852),(16, 12243889328782987809100501284891308636902157),(13, 103752365314077499009801241559536726),(13, 82984274385294928955385010700603448)],#[(1, 0),(11, 308317680229043101796190456852),(16, 4281710322054307296102021265569877883443098480227697857928746098614015640233449249),(16, 1658534859875967685060049018673020118710399631850556459902260238850994103955097503663794070071566161258396203357089049463),(16, 619222346958708785238976274568231922389351531512524451596885397820562954274391359425949978848714023311679011042782142293591938711984257346197478067472761174959)],46305⟩⟩
private def Frame9_8_73Band5 : Band 9 := ⟨16,128,(-24),(-38),#[15,31,47,63],{79},#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(13, 448172135852235839006008550809600),(14, 67373390885456270352702758718344790266),(14, 66703505360047388217633520413495410688),(14, 66075237437824050736781289500199026688)],#[(1, 0),(13, 448172135852235839006008550809600),(15, 22964453587356650105212523259219770818778473787847971583344176837115060453626),(15, 60695293358979399964374766270058960638825078144011727604873753935570229419916131204527146429570718407262459232506),(16, 517120384205019752283212424674549335835672272998908506876514782888380408106411061378237406847009740382822107706361037421868968000204910999798760648639383798010)],18774⟩,⟨#[(13, 2283504454512744450670915176858),(14, 4200708233948310193465250395891261797),(15, 13131829263484719587545128737145593742547),(14, 3572402284547447523889085901421879532)],#[(1, 0),(13, 2283504454512744450670915176858),(14, 21813445550257998881337211808957269912042528812486010727184345094679295),(15, 25102055263407903024800236796163155786271510097624845851727444830045233874222051682647528931915914726904255049682),(16, 152529739064069967175080104161054980865807235759182993994351721195817974792659031640511207633399259879027257764019790090667655272315146702726796918365865545918)],23469⟩⟩
private def Frame9_8_73Band6 : Band 9 := ⟨17,256,(-32),(-32),#[16,33,50,67],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(16, 169583236282288879884738736133212733522),(11, 189591696295049174719082578),(14, 2683736468893225614682879351390290),(11, 317067392598879534250561897472)],#[(1, 0),(16, 169583236282288879884738736133212733522),(16, 57706185032765902543952110565561939338659203664563274623586835755985382277284),(16, 19636447907082496133253815283680140701543343879815016695180972992942440410640839338428266497045643494387772563128566),(16, 13736486757428585816737287997010535946032364849665463118089501987893197019521505043614794537042883794990138468923967984907712704907100231567378352095953945846)],46350⟩,⟨#[(16, 169494965888794473020027095508716814384),(11, 196848794717825972912566320),(14, 2678074440617292160362376968831024),(11, 302375317113102119057611680768)],#[(1, 0),(16, 169494965888794473020027095508716814384),(16, 57676148174358329523700680397941527685201835121540747627990759896183406264416),(16, 19626226728667558758580769868817603129747745558163833913492461609664491690253758581319330257378668694770645370863760),(16, 13106306690902864881342788406822659381189322518188943115066464472388502932882020133974092029910612939267718463739110023061114870203721445143516245994214982800)],46363⟩⟩
private def Frame9_8_73Band7 : Band 9 := ⟨18,96,(-32),(-16),#[17,35,53],{71},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(11, 58120641862844319648932009),(13, 92577559287165378985969785747423232),(14, 83735850039889306623036943358873419688)],#[(1, 0),(11, 58120641862844319648932009),(13, 1877769208336476051173502632544778729816660152707983437517417046185),(15, 48592856497760456087670155785680051295836325805247748256213335494311298559068108413479725540083396549590781116497)],20860⟩,⟨#[(11, 58119462105778577067538524),(13, 62619372163749135508377276593755186),(14, 84099323201554703626474143305503604639)],#[(1, 0),(11, 58119462105778577067538524),(13, 1270092471158363971780168093048284493575173823672027391129349141646),(15, 45288356238417850758432999581933817826992005685080829522669555870820039392708368983810755791191375541631429661741)],21458⟩⟩
private def Frame9_8_73Band8 : Band 9 := ⟨19,288,(-32),(-32),#[18,37,56,75],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4],⟨#[(15, 1179500042951677577317715930287571026),(10, 668946281105479018894124585),(13, 12093403782986356541581139542098),(10, 1212243282824263183529405384)],#[(1, 0),(15, 1179500042951677577317715930287571026),(15, 978664069911582013250819985095474729492613462131229570871257300588052775547),(16, 21807123495088565058103567839124832122858021774245866258667551952124509772733082747377202702155812844112953663950881485),(16, 20855408143663286668812879042169314664792554543680404034595732243848968681333197762136366781443725552831555179288778837435279035184045160148856631608382785173)],36377⟩,⟨#[(15, 1178810419979530491229903047813595184),(10, 621752086103318875915735554),(13, 12048832500741730724509835608112),(10, 1102128321807673277225305999)],#[(1, 0),(15, 1178810419979530491229903047813595184),(15, 909754014779047236088027018887798505463758560070205215607856252805106008626),(16, 20270411584043827773840971059298572992159944757414334098778048511363201674270481343286299331031100015304659804882272866),(16, 19112363037979442629515821261458180293179239222251438224191982474266902844286834742806270204664046108649749519508759056670121215084223998318379150339230402033)],36246⟩⟩
private def Frame9_8_73Band9 : Band 9 := ⟨20,128,(-16),(-30),#[19,39],{59,79},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(15, 3369660555405192627312728387682183187089),(16, 71244787359377659359341230903701993944)],#[(1, 0),(15, 3369660555405192627312728387682183187089),(17, 19237916329620213751812542694623740729241957190736635383258740592042035051775232509033)],66495⟩,⟨#[(15, 20771129879371064336014023867819553),(17, 3656566801813472986377496502500156083943574040)],#[(1, 0),(15, 20771129879371064336014023867819553),(17, 318531892773603336006104817648417936118036391258206023385988752428431562415002755493945)],43032⟩⟩
private def Frame9_8_73Band10 : Band 9 := ⟨21,192,(-24),(-24),#[20,41,62],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(13, 117849632107402314719728189178943236),(13, 93649981268821622365953063344558770),(13, 126550098087385206101506779552643336)],#[(1, 0),(13, 117849632107402314719728189178943236),(14, 281124976265772150109814842722657515275665682921402617767089735442737590),(15, 39141850747402268984701571386141807913595322447426205567651214718746052621585949610461451874311426747511523459774)],12220⟩,⟨#[(13, 117403364620111157229117614533203660),(13, 116510938597550483527777760036345547),(13, 126900128109072433336129146780588235)],#[(1, 0),(13, 117403364620111157229117614533203660),(14, 310917463319867435074075114924622921095821886476034866400447559038250391),(15, 41777089116865803171821440471960422603089485140996790376129839384020529600347967992429123248929773019237529929314)],13246⟩⟩
private def Frame9_8_73Band11 : Band 9 := ⟨22,160,(-24),(-24),#[21,43,65],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(11, 416486343108869665139985440126),(11, 469063265234143939681004940757),(12, 265634709839774394580567465569621)],#[(1, 0),(11, 416486343108869665139985440126),(12, 17957155470625261967756905447875285287567865332859956656606035),(13, 51837561374990754412500369309435128704491090873490156569451548589976315508380239688534656618248360)],4928⟩,⟨#[(11, 396366340110821726303617459564),(11, 462162112192874585913712930309),(12, 261830829357386651163128580541780)],#[(1, 0),(11, 396366340110821726303617459564),(12, 17410978488980191756319428790707487333455794217048220502956913),(13, 50711067227773613858387154452755178141835033063048351994859612579044179810800305414650477528070341)],4905⟩⟩
private def Frame9_8_73Band12 : Band 9 := ⟨23,352,(-24),(-24),#[22,45,68],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(16, 164930782770044205068384074876742533202),(14, 4387595789974701966812948354891858),(13, 18749227176394850568410999455826)],#[(1, 0),(16, 164930782770044205068384074876742533202),(16, 56123359774402690643354228248426992208455608331305172724663692155759662334116),(16, 19097789704386359384953625275952271923185954035523619893737030950093528810484005272962299798566114563439151914942710)],54716⟩,⟨#[(16, 164837320079690054431777263578056359983),(14, 4381891033425780716721011679068208),(13, 18704655894187122743636497809455)],#[(1, 0),(16, 164837320079690054431777263578056359983),(16, 56091555556664201317143120872001229450246036231089972320416501576496367927391),(16, 19086967289893577607155289858943097686476462279270936359713270298113033351102918362662876956534349572799882357440654)],54663⟩⟩
private def Frame9_8_73Band13 : Band 9 := ⟨24,128,(-24),(-8),#[23,47],{71},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(14, 1135876488579157291994125541549166),(14, 12721416969348290748981749438740442624)],#[(1, 0),(14, 1135876488579157291994125541549166),(15, 4329100670611108141795474086974846061351487764559489648397122727150303531630)],3584⟩,⟨#[(15, 29223823940180042267098017433109982609408),(15, 29223823937644901710362691065171180257280)],#[(1, 0),(15, 29223823940180042267098017433109982609408),(16, 5091449520670152281763372135066555620936267360161340586802249933128756681427124224)],13793⟩⟩
private def Frame9_8_73Band14 : Band 9 := ⟨25,320,(-24),(-24),#[24,49,74],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3],⟨#[(13, 14311947099505960197474867118162),(12, 214582442553756498826140521679508),(12, 202850317639019885160172540135936)],#[(1, 0),(13, 14311947099505960197474867118162),(14, 73021503367013537317853652739607511659370821969001362955371670711962342),(14, 737530355128812764449289941369452989803140019934029401905895731337147827427531131191686041652530701276390)],9768⟩,⟨#[(13, 14267375817261334380406784409648),(12, 209431683738376599589140610693763),(12, 202853818688193489126262489098782)],#[(1, 0),(13, 14267375817261334380406784409648),(14, 71268970250141359825315468436728724420039849775327587593140792933305011),(14, 728430682931599107336347702715724014004456793197603333474450369944685824213093043661271581675094423426257)],9733⟩⟩
private def Frame9_8_73Band15 : Band 9 := ⟨26,192,(-24),(-24),#[25,51,77],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3],⟨#[(13, 88320515824851459902995483771441449),(12, 245191572390699983239320069782528),(13, 107591211797554220000686777441277173)],#[(1, 0),(13, 88320515824851459902995483771441449),(13, 3064306057301636327384575212853548765883833666068802708844858219817),(14, 1785186133820663084522750484651429745733494763518690229177499561273685405353951667616538820716080378049054)],9780⟩,⟨#[(12, 234020188653285749107055608728613),(12, 243448127169605600842958946483248),(13, 107591211797554220000686778918237476)],#[(1, 0),(12, 234020188653285749107055608728613),(13, 2478849809167610415260081021113921290036933856206180865454515820629),(14, 1585977078634450256923333601408412970030403545413687991316407534332863265983815732541591108232395775618425)],8496⟩⟩
private def Frame9_8_73Band16 : Band 9 := ⟨27,288,(-24),(-24),#[26,53,80],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[(11, 590362935994368794711264767871),(11, 339793192836627815091486200917),(11, 590053450910760455758883762046)],#[(1, 0),(11, 590362935994368794711264767871),(12, 18862258292429165272338222685403041647801575503409479945034708),(13, 40973389417654499893520293792187376686009348106195173722374919110723051030397464946593237993780050)],3826⟩,⟨#[(12, 165521171461714528149462458288217),(12, 98996385422567552802844785517841),(12, 165521152118900261112416079427672)],#[(1, 0),(12, 165521171461714528149462458288217),(13, 1373383376031033645457013623823550247086296255317276308436429794666),(13, 45287640080432429497918055810608985659862528778411728116635746900278278275799504749040177222415810)],4431⟩⟩
private def Frame9_8_73Band17 : Band 9 := ⟨28,192,(-16),(-16),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 14862536683561615300092047551),(12, 234876846788134131773277474208851)],#[(1, 0),(12, 14862536683561615300092047551),(13, 1219506313713287662157860501166479371001568045123223685359237123346)],3155⟩,⟨#[(12, 14398195606455170541370142788),(12, 175837006806873089275586318203119)],#[(1, 0),(12, 14398195606455170541370142788),(13, 912992468467677036739631468889312377440488745587468532776276052275)],2287⟩⟩
private def Frame9_8_73Band18 : Band 9 := ⟨29,448,(-16),(-16),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(16, 203473783737983712823615545918557978705),(15, 26630493671351651652321557755235519234048)],#[(1, 0),(16, 203473783737983712823615545918557978705),(16, 2319883351875348962688128443563509189846011329964964064665463809961345251827449937)],57429⟩,⟨#[(16, 203385513344489305958903905294062100482),(15, 21889138100009828880759765784098004107264)],#[(1, 0),(16, 203385513344489305958903905294062100482),(16, 1906846637089336004646020436249593234502144998817503329521942959347356390965747714)],57429⟩⟩
private def Frame9_8_73Band19 : Band 9 := ⟨30,128,(-16),(-16),#[29],{59},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(16, 2658618256417542255285627632641671168)],#[(1, 0),(16, 2658618256417542255285627632641671168)],0⟩,⟨#[(16, 2658618256417542255285627632641671168)],#[(1, 0),(16, 2658618256417542255285627632641671168)],0⟩⟩
private def Frame9_8_73Band20 : Band 9 := ⟨31,480,(-16),(-16),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(16, 12871707248759353396440377898234641356292096),(15, 24418585591832609903476330519995766341632)],#[(1, 0),(16, 12871707248759353396440377898234641356292096),(16, 6507148145686573900415369945161344467014446159171512826958979083371798413202030592)],52356⟩,⟨#[(13, 4754850532172820086450031693568),(13, 38951734398797314655355089696331392)],#[(1, 0),(13, 4754850532172820086450031693568),(14, 51769416916974119625208413867602323947501880321831723993431531868661120)],5760⟩⟩
private def Frame9_8_73Band21 : Band 9 := ⟨32,256,(-16),(-16),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(14, 324581598504058451074816115126687),(14, 324559817439798277890365650973087)],#[(1, 0),(14, 324581598504058451074816115126687),(15, 55219333755152221211480360725327107313116222925316580897395306019480382)],12703⟩,⟨#[(13, 156051309127360664332756452921835520),(13, 156049090431407814693186362915422208)],#[(1, 0),(13, 156051309127360664332756452921835520),(14, 414830847971121800823227667496954747792311463767120353626286999121952768)],7693⟩⟩
private def Frame9_8_73Band22 : Band 9 := ⟨33,320,(-16),(-16),#[32,65],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 3169900446330407663155892469794),(13, 141362198384180386869623324169435995)],#[(1, 0),(13, 3169900446330407663155892469794),(14, 187897443047579663032474215337313204939093049805532583783800161378982781)],7003⟩,⟨#[(13, 3169900443969125321088522502174),(13, 140997070450611804450986149957647173)],#[(1, 0),(13, 3169900443969125321088522502174),(14, 187412134386680611761165603709158846508111605710691720863480226699074403)],6981⟩⟩
private def Frame9_8_73Band23 : Band 9 := ⟨34,256,(-16),(-16),#[33,67],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 19816425081343744422052888576),(12, 162279083871022784913308645328896)],#[(1, 0),(12, 19816425081343744422052888576),(13, 842652624137437772506893179103398090427630788447418170960020244480)],2048⟩,⟨#[(12, 19816425081325450335709298688),(12, 164339016096393683306750811416602)],#[(1, 0),(12, 19816425081325450335709298688),(13, 853349709556585560408517596047274885209488357940264196697632229402)],2074⟩⟩
private def Frame9_8_73Band24 : Band 9 := ⟨35,384,(-16),(-16),#[34,69],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 3803880539083814091266734702626),(13, 155094432723248457689856392206228992)],#[(1, 0),(13, 3803880539083814091266734702626),(14, 206150862316420690848272350578971939803796108771690479342735225478749730)],7680⟩,⟨#[(13, 3803343071569427558649265643551),(13, 101948031953655023556697912459670465)],#[(1, 0),(13, 3803343071569427558649265643551),(14, 135511490384806063809156309747635450947390706050472860409093953355781088)],5057⟩⟩
private def Frame9_8_73Band25 : Band 9 := ⟨36,192,(-16),0,#[35],{71},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(16, 3987927384626313382928441448962506752)],#[(1, 0),(16, 3987927384626313382928441448962506752)],0⟩,⟨#[(16, 16725754297603871187581898107536566021783552)],#[(1, 0),(16, 16725754297603871187581898107536566021783552)],0⟩⟩
private def Frame9_8_73Band26 : Band 9 := ⟨37,576,(-16),(-16),#[36,73],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2],⟨#[(15, 41603353987190652349256663249190150799360),(14, 69466057033812934569793155433304719360)],#[(1, 0),(15, 41603353987190652349256663249190150799360),(16, 5173202244814648408610035931121478243822947883041524874220006691533200505872449536)],40068⟩,⟨#[(13, 5705820539434689523140580610560),(13, 20777427472535248560316646835623424)],#[(1, 0),(13, 5705820539434689523140580610560),(14, 27612462192019862066804414786227483013316216169132553698443632943572992)],5632⟩⟩
private def Frame9_8_73Band27 : Band 9 := ⟨38,288,(-16),(-16),#[37,75],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2],⟨#[(12, 21713376323522491195685617746),(12, 177414390309434398489539534059793)],#[(1, 0),(12, 21713376323522491195685617746),(13, 921239982339189444761450574818006662709180755923204746223524424035)],2321⟩,⟨#[(12, 22293802368327553377557282863),(12, 178840245716630761196652620941568)],#[(1, 0),(12, 22293802368327553377557282863),(13, 928647163548453125284507462806018339241479100134776825538015136047)],2304⟩⟩
private def Frame9_8_73Band28 : Band 9 := ⟨39,384,(-16),(-16),#[38,77],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2],⟨#[(14, 486837260677354913031017049128994),(14, 63629802493113146460826697817464516608)],#[(1, 0),(14, 486837260677354913031017049128994),(15, 21651687512343405494443595413253317489571256402143879703484249404455401893922)],12288⟩,⟨#[(14, 486837260677354913162957370654750),(14, 63650572947617601606155199295625637888)],#[(1, 0),(14, 486837260677354913162957370654750),(15, 21658755116288674588069717486370487313056109589674053642797926748366920691742)],12288⟩⟩
private def Frame9_8_73Band29 : Band 9 := ⟨40,256,0,(-14),#[39],{79},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(17, 5709024118682721453466684235471942614467477504)],#[(1, 0),(17, 5709024118682721453466684235471942614467477504)],0⟩,⟨#[(16, 348449143808175576931269226406298483999744)],#[(1, 0),(16, 348449143808175576931269226406298483999744)],0⟩⟩
private def data : Array (Band 9) := #[Frame9_8_73Band0,Frame9_8_73Band1,Frame9_8_73Band2,Frame9_8_73Band3,Frame9_8_73Band4,Frame9_8_73Band5,Frame9_8_73Band6,Frame9_8_73Band7,Frame9_8_73Band8,Frame9_8_73Band9,Frame9_8_73Band10,Frame9_8_73Band11,Frame9_8_73Band12,Frame9_8_73Band13,Frame9_8_73Band14,Frame9_8_73Band15,Frame9_8_73Band16,Frame9_8_73Band17,Frame9_8_73Band18,Frame9_8_73Band19,Frame9_8_73Band20,Frame9_8_73Band21,Frame9_8_73Band22,Frame9_8_73Band23,Frame9_8_73Band24,Frame9_8_73Band25,Frame9_8_73Band26,Frame9_8_73Band27,Frame9_8_73Band28,Frame9_8_73Band29]
private def bank (j : J) := data[j.val]?.getD Frame9_8_73Band0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ d : Fin (81+1), mass 9 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 82 : ℤ) := by
  apply all_fin; decide +kernel
private theorem wcheck (i : I) : W i = weight 9 i := (checkRec i).trans (sum_weight table i).symm
private theorem rcheck : ∀ s : S, R s = radius 9 s := by decide +kernel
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
private theorem bounded : ∀ j, (bank j).d ≤ 81 := by decide +kernel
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item26 : (bank 26).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item27 : (bank 27).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item28 : (bank 28).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item29 : (bank 29).verify = true := by decide +kernel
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
  · exact item26
  · exact item27
  · exact item28
  · exact item29

private def test := oneRow pins free more 16 W R row col bank menu
private def page (a : Fin 9) :=
  (List.finRange 9).all (fun u => test (finProdFinEquiv (a,u)))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines8 : page 8 = true := by decide +kernel
private theorem allRows (i : I) : test i = true := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=9) (n:=9)).surjective i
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
    · exact lines8
  exact List.all_eq_true.mp t b (List.mem_finRange b)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem total :
    (∑ i, row i) + (∑ s, col s) +
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 16 * parityCharge 9 (bank j).d)) -
      16 * (∑ d ∈ range (81+1), parityCharge 9 d) < 16 * (4*((298849:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 9 ≃ Cell 9) (h59 : q 59 = (0,0)) (h71 : q 71 = (0,8)) (h79 : q 79 = (8,1))  :
    siteScore q ≤ 298849 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,71,79} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h71]; exact Option.some.inj ((show seat pins 71 = some (0,8) by decide +kernel).symm.trans eq)
    · rw [h79]; exact Option.some.inj ((show seat pins 79 = some (8,1) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 16 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end NinePriceLedger.Pack.Frame9_8_73

namespace NinePriceLedger.Pack.Frame9_8_79
open Finset


private abbrev I := Label 9
private abbrev S := Cell 9
private abbrev J := Fin 30
def ix (s : S) := 9*s.1.val + s.2.val
private def rows : Array ℤ := #[249261,254381,256237,261357,257837,272877,258157,272877,269037,278381,226688,299968,228589,275522,286848,288019,221485,308270,228717,312282,284691,277229,223661,320101,267670,279827,287808,307798,213933,322650,217581,302053,286739,274760,294957,310411,242093,281197,290030,313156,249261,324870,249261,294368,312794,253976,249261,321487,258157,305818,263021,298797,249261,325959,275501,321669,269165,248173,249261,459776,249261,251117,311706,302661,275757,326780,249261,293741,264728,329990,249261,441344,249261,259949,315098,301203,275309,330458,249261,320800,287771]
private def cols : Array ℤ := #[0,(-79197),(-130560),(-157344),(-165421),(-157344),(-130560),(-79584),0,(-79243),(-148269),(-188109),(-208557),(-214605),(-208557),(-188109),(-148269),(-79584),(-130560),(-188109),(-220141),(-234637),(-238893),(-234637),(-220141),(-188109),(-130560),(-157344),(-208557),(-234637),(-244077),(-246669),(-244077),(-234637),(-208557),(-157344),(-165421),(-214605),(-238893),(-246669),(-249261),(-246669),(-238893),(-214605),(-165421),(-157344),(-208557),(-234637),(-244077),(-246669),(-244077),(-234637),(-208557),(-157344),(-130560),(-188109),(-220141),(-234637),(-238893),(-234637),(-220141),(-188109),(-130560),(-79584),(-148269),(-188109),(-208557),(-214605),(-208557),(-188109),(-148269),(-79584),1152,(-79584),(-130560),(-157344),(-165421),(-157344),(-130560),0,0]
private def weights : Array ℤ := #[81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
private def rs : Array ℤ := #[128,100,80,68,64,68,80,100,128,100,72,52,40,36,40,52,72,100,80,52,32,20,16,20,32,52,80,68,40,20,8,4,8,20,40,68,64,36,16,4,0,4,16,36,64,68,40,20,8,4,8,20,40,68,80,52,32,20,16,20,32,52,80,100,72,52,40,36,40,52,72,100,128,100,80,68,64,68,80,100,128]
private def coeff : Array ℕ := #[0,81,40,54,40,64,26,66,40,54,32,70,24,72,30,40,40,64,24,72,32,36,30,66,24,60,36,54,24,56,16,60,32,40,32,48,24,72,36,48,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none,none,none,none,none,none,none,none,some (0,8),none,none,none,none,none,none,none,some (8,7),none]
private def emptySeats : Array Bool := #[false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[6],#[7],#[8],#[9],#[10],#[0,11],#[12],#[1,13],#[14],#[2,15],#[16],#[3,17],#[18],#[4,19],#[20],#[5,21],#[0,22],#[6,23],#[24],#[1,7,25],#[26],#[8,27],#[2,28],#[9,29],#[],#[3,10],#[],#[0,11],#[4],#[12],#[],#[1,5,13],#[],#[14],#[6],#[2,15],#[],#[7,16],#[0],#[3,17],#[8],#[18],#[],#[],#[],#[20],#[10],#[5,21],#[2],#[0,11,22],#[],#[6,23],#[12],#[3,24],#[],#[],#[],#[26],#[4,14],#[8,27],#[0],#[2,15,28],#[],#[],#[16]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Frame9_8_79Band0 : Band 9 := ⟨11,80,(-56),(-56),#[10,21,32,43,54,65,76],∅,#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7],⟨#[(14, 4868089046792441562151705273958400),(10, 831948446729008732372992),(10, 809495783417420317373440),(12, 162285525028970455607130472110080),(11, 154818092750364719586476032),(13, 161731393965357533994103087936356133),(11, 232227135688174388911276032)],#[(1, 0),(14, 4868089046792441562151705273958400),(15, 828235995842137695207202659878706296922834433808914462211369368540938240),(15, 1100914472790170000173204915966783844194689309636071029076241792108868566662669270732613904128988522165043200),(15, 6394999512624188869009608558935423455853779665562308216758445385851245490536106270057315659078479047162496474615196225860918225758925946161935157248),(15, 8500412386447654131735784328012564427920445897582043382116803354706964175559288398570079768457764235978493775152717748147426594565208715822984810499830526762428945568413779737878464512),(15, 55276623704485977921810738622996482284675126727964534126247032961969539055904463563595331230593425152015131092601423452354066554592446169172451970673543472364283776258409699549994250259451552199100265261745808328201774885),(15, 73475235743967001609456555322473817693799634162473058518891894139278488912401291209378302420902738669027288650083658154731362458242415887601106702742969072159829637923089777888693645768249122491336065771187673272041023173152757914035012559162808912632260389)],30034⟩,⟨#[(14, 4868088679256561158427237364531200),(10, 831948446729008732372992),(10, 809495783417420317373440),(12, 162290225332557117285361730717696),(11, 154818092750364719586476032),(13, 161731393965357533994103087936356133),(11, 232227137994017398124969984)],#[(1, 0),(14, 4868088679256561158427237364531200),(15, 828235995841183546625119987836684005761953374829005652083892414626922496),(15, 1100914472788901719165762146516938648042608410989819916091013634624445530024533673729995777887915305762553856),(15, 6394999512624187183174986943709016346609436286908644137753855028596306637627535521176249445563596000483830309081855284732598816712338741109253474304),(15, 8500412386447654131667398751373330131894156550603016170166306758295261502005152454151279165826448022076515023876304439232123184192745077622684545458050142667895318700321911157681031168),(15, 55276623704485977921719838600019717118451050888124078885317148721000451421869308784251029866943397302369647454192176332279365740524851474996777587382480327695937391951088247824753186851478963522451803254052821644979906341),(15, 73475235743967001609456551635130819701601014544132053541146026030757800534161078028873959413017081090835974162511366254936340026565510654484597983693405628659011277995106963080963887857927638869197235559577040959241030189929769869606457508298060594043594533)],30015⟩⟩
private def Frame9_8_79Band1 : Band 9 := ⟨12,32,(-48),(-32),#[11,23,35,47],{59,71},#[4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(11, 59514964800886233670180104685),(13, 140979116670654791637192797266278739),(15, 35500707968422091848647742881976037615486),(15, 24794830897863762892722087649662202104029)],#[(1, 0),(11, 59514964800886233670180104685),(14, 192560397938180189318092615254652994287562808756514474384302699577350976),(16, 1333739116908836818917006372719561095762882901494542822154315096668554096836641745071061747738085129866021890137526256318),(16, 703947561091919447896781531532803103409017700958063459637330031260901375390902714369318543022032579832859637631061063290293249928916683269102525597341200386971)],52803⟩,⟨#[(11, 59469478966922107347574326976),(14, 25158254389836503465220832460401241581),(15, 6174436893499852336236474309546005325906),(15, 22888680549920523050597266643631797820995)],#[(1, 0),(11, 59469478966922107347574326976),(14, 135805750950820477972749556265216415601642236142725926833756180751021229),(16, 381496122122913238803285621572459458826251630053534141002434540913465406296516241509542602063486819861759727948030516479),(16, 360688970988634935436580518984428411336309032195614521896372531513808455300850055742967837068559751427912338644712127826613902052409916186728059621187518659394)],55874⟩⟩
private def Frame9_8_79Band2 : Band 9 := ⟨13,96,(-48),(-48),#[12,25,38,51,64,77],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6],⟨#[(14, 4726098561168574439387440174071808),(10, 519514303277623742538954157),(11, 416218715333035784684848022848),(11, 619898523369963144289359759315),(11, 174170348304831766121938944),(14, 50280079296544088014695460145953301971)],#[(1, 0),(14, 4726098561168574439387440174071808),(14, 11591062391466791804256875226186870782830738058493462986064852393083309),(15, 4165161881246090115073041019336925040703849254280196178076056296680122563723642969506322400166783203408285697773),(15, 11789502953850169720219985908732804338353416595515519039922585484534298796514024960799117833481847670978411700802180724048344504545679364361858059968),(15, 15670937385367324076113140065252226950291279268320635420613551944791828006892007203046452371900296290895746683764290135788374400633674822507649929890851942207513743095776226240377130688),(15, 74239939490850821947111493615065225708176479021534787049313051851198688749076600068469864251229060826746192861645430264002127216311860927769654090325246635632329373650729017298409168308394528912655636753546266028771226771)],30739⟩,⟨#[(14, 4726098561168574439387440174071808),(9, 2957248184923686338560),(11, 416218715406858789785299322176),(11, 416150952786020047253072905536),(11, 222551004451049077526626304),(14, 50280079296544088014695460145953301971)],#[(1, 0),(14, 4726098561168574439387440174071808),(14, 24539306715420300392585599459286651566766384202421463844119615897600),(15, 3157606365081935846030223776870132378546895889243197455290590339217833508616495382453661745049685780105946727744),(15, 8392936876135736797448647376786836990221088201522208821273024886245982090485021967464107982072675219277377028166404045851507677593361182737834183296),(15, 11156126666572625339992647583970045219006818796537474701959044999598129724758666582782184287738025001827161013057494184118585656458181014873217828618083080855839276114612752350122609280),(15, 68238726687759089133130811764842595898301026338810901230719792079826005856279360263622191127406437156053268442876174438060154607956395821649983385253098004142369538037502814151482130624556237486473038168678192567026298963)],29971⟩⟩
private def Frame9_8_79Band3 : Band 9 := ⟨14,48,(-40),(-40),#[13,27,41,55,69],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5],⟨#[(11, 229039531390959015294883840),(10, 1109467542610100671703569984),(14, 49501133349526674320686323599892505576),(13, 140147431517136787828914170948819368),(14, 83066188525050006222464436162197945640)],#[(1, 0),(11, 229039531390959015294883840),(12, 5759830167010691057503390822291289601651257388874154532581952),(14, 1462935519225658451778951696862127654490085770439279457030054789719384617534786510901217423575183297668648),(15, 54192231231422402100143278576144949959555010973626989709025609740495894399228642884215333096535681891498296293398105302237204529205490394235437694928),(16, 152187196903799198901073327655361169684844904038831500391312033495383462244412470885644721221881189084286841397360122710967308064427889960066997527902516994935184229473955682261367063904616255290616)],33678⟩,⟨#[(11, 229039531390959015294883840),(11, 389764552126441246330431914901),(14, 49501133032595058059240736239928697832),(13, 133230285464123849462666050293192787),(15, 22540400058936306549923361125611142562024)],#[(1, 0),(11, 229039531390959015294883840),(12, 7907123201602314827526243091894313237430612214379072854688661),(14, 1510812985297810071590819962383363944094612072226805513190223226285542256971004099955429708041358419830653),(15, 54195353075240923363248446614090231177491977366562101682329911122265411091576482459857118149422377370417179896519753529449795762629648425107146522576),(16, 156571769240597482707921080737373063400225038796364599958903516446540803760034840371788270398199520772878617700696901424168403211775978819712363058152820973742351295453948682506932968918499119562936)],34638⟩⟩
private def Frame9_8_79Band4 : Band 9 := ⟨15,64,(-40),(-40),#[14,29,44,74],{59},#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4],⟨#[(10, 619272251191606526085431808),(15, 25802442431062748180195520648182376276819),(12, 209446217302815625525444585273939),(12, 168871492156829853541233755240531)],#[(1, 0),(10, 619272251191606526085431808),(15, 35201982153891718803930748476743530131382831438429716037899298480058926736723),(15, 52998847666777535300357006642563530215936875649024732028906961631220043582767085569919993975295944104439020990374),(15, 77100201246485342180270554728825836933885445618148424149652475175772518805960234170881525265327850601350956705041253511309240111328836287657779443705)],24697⟩,⟨#[(10, 519438376478664509968004525),(15, 25802198393110397043296979714854856788947),(12, 209435946269052179635976279427667),(11, 317019111096270537896047805440)],#[(1, 0),(10, 519438376478664509968004525),(15, 35055329372027376423679881648408659829765894476279606493949942260745434566016),(15, 52803912683463724567651710373655949245766766667151469536731023531468865106703118309739564023376836585602499057619),(15, 73385207098985181170989403208980372183586169636605210799058588101854400712945956543704133176996005731694027521228220992853424826129400341982586969043)],23507⟩⟩
private def Frame9_8_79Band5 : Band 9 := ⟨16,64,(-24),(-26),#[15,31,47,63],{79},#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(10, 518833818345134148940903424),(12, 181152721035177636603696409084467),(13, 152643131582843347179719240872973994),(11, 533444188692812844997802301440)],#[(1, 0),(10, 518833818345134148940903424),(12, 17046100603104818215084977258361804327837030030899281193206323),(14, 1433521943069071414160188988457280683436549496812203219428588778202389596439132791894827688826836086118621),(14, 8695691045223366166847580539024126055404702413783510738218917310961055209510816019572176059872431838733348730178579246093396966657339381981)],8870⟩,⟨#[(10, 441258124098645578348494861),(11, 539330854121968468203636890291),(12, 253572280217488830116606838311013),(11, 404639309497807143770322370816)],#[(1, 0),(10, 441258124098645578348494861),(12, 13228523680376851525123615159022513153642841755675927272698560),(13, 44285046650494691846755921355749733529027526873726575257296825320958084653612576641782338424081189),(13, 1119418497492649308532526878298194498868696030843067794226829619758944143218094432140946110437070876857772778419200334542040927269)],4687⟩⟩
private def Frame9_8_79Band6 : Band 9 := ⟨17,128,(-32),(-32),#[16,33,50,67],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(15, 677617241523639878277014106694221824),(11, 167357387642329321764460544),(13, 11409900083986719005093423742976),(10, 619574483129521704050098688)],#[(1, 0),(15, 677617241523639878277014106694221824),(15, 900707807915362818622319163816268744751304092842781079719383169452998656),(15, 1197252893755135342498418326018173630082160785395866124221344205546506728126305355881377917826884582812680192),(15, 1599975458635911675382492894232382028546650523262538452496788086300623620485542871865019937573079974092185892549093218346914028282828490388895957504)],24403⟩,⟨#[(15, 677617241523639878277014106694221824),(11, 167357387642329321764460544),(13, 11410248254622768018373048532992),(11, 342715962790815357838107870291)],#[(1, 0),(15, 677617241523639878277014106694221824),(15, 900707807915362818622319163816268744751304092842781079719383169452998656),(15, 1197252893755135342498418326018173630082160785395866124221344205546506728126305355881377917826884582812680192),(15, 3457472532385992180023068654155114403696288514034145127793731623259682666992681685453715981739002408920650484455487458598619505253562964923803862099)],24998⟩⟩
private def Frame9_8_79Band7 : Band 9 := ⟨18,48,(-32),(-16),#[17,35,53],{71},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(11, 144319511474964442308240773586),(13, 90814958178862487320684846719148032),(14, 44298127362627466002925839927929528659)],#[(1, 0),(11, 144319511474964442308240773586),(13, 2033690152707371639963064824887161883309110096558933438767019712978),(14, 1886261809828942667311946799058241999784885144852001619635464608368591501459494260845511154215187016885029)],13474⟩,⟨#[(10, 54750584929529010108416),(13, 106454493705091506282087033833421011),(14, 44298127369184680829107213542575366483)],#[(1, 0),(10, 54750584929529010108416),(13, 2159167861546537513233032276071202648825082076712596437600550533331),(14, 1928958302623529494629730803077339275579031932874280196129821952146092425398009256166769543571557443779110)],14886⟩⟩
private def Frame9_8_79Band8 : Band 9 := ⟨19,144,(-32),(-32),#[18,37,56,75],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4],⟨#[(14, 4726097323152968066627721940172800),(9, 909059006730114714173632),(12, 54479943076736014573192085504),(9, 1732352196242139452235118)],#[(1, 0),(14, 4726097323152968066627721940172800),(14, 5201165016538068457043631868869958657880813607122671791333313337098432),(15, 452002746436078103621795751092934197026101791531717578031124624506857782744765463882970592308881505413465374912),(15, 1743409543377412286973145511428841719661970006908978184284766779162676268438516550491793294426563611324732173976075853408910613243916686811456799278)],18734⟩,⟨#[(14, 4726097323152968066627721940172800),(9, 909059006730114714173632),(12, 54479943076736014573192085504),(9, 1727620606387164232768365)],#[(1, 0),(14, 4726097323152968066627721940172800),(14, 5201165016538068457043631868869958657880813607122671791333313337098432),(15, 452002746436078103621795751092934197026101791531717578031124624506857782744765463882970592308881505413465374912),(15, 1740287699555983580242657148807122841720542043899278004998553428680392135587244048284081200234688111434264166258586115190000183870856628871061996077)],18733⟩⟩
private def Frame9_8_79Band9 : Band 9 := ⟨20,64,(-16),(-18),#[19,39],{59,79},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(14, 5748304615563039234645827888163898451),(15, 299296211366048400430427801426787965)],#[(1, 0),(14, 5748304615563039234645827888163898451),(16, 128196834718714478582713374066806459969456860043324753898789012085777237919433424)],33488⟩,⟨#[(15, 1471510683820575888604488187771638269011),(15, 8418288952127699572476536862372756641514)],#[(1, 0),(15, 1471510683820575888604488187771638269011),(16, 861507646434532981397151565056006012417603679944853050698748902827889133374970685)],23568⟩⟩
private def Frame9_8_79Band10 : Band 9 := ⟨21,96,(-24),(-24),#[20,41,62],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(11, 489476746042126794135041306157),(11, 455726400326054812745199650240),(12, 214497881880690492984712442153619)],#[(1, 0),(11, 489476746042126794135041306157),(12, 19168082683827793695299108491323880746959086464037270231374829),(13, 48065184537361209547700791215789266771059037383645140440129102349307905715863946759269942355302016)],4672⟩,⟨#[(11, 489476746046053932073805508141),(11, 455726400314525600447910249920),(12, 214524246134964648817754440022675)],#[(1, 0),(11, 489476746046053932073805508141),(12, 19168082683827793697041354209959085679891195519206449282997229),(13, 48065640833419908472685433427215879178620305972575140231681499128619826263351537785004508256409216)],4672⟩⟩
private def Frame9_8_79Band11 : Band 9 := ⟨22,80,(-24),(-24),#[21,43,65],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(10, 774733183155162841525092992),(10, 1045267855719426515312182112),(11, 564742537536915206382065682208)],#[(1, 0),(10, 774733183155162841525092992),(11, 144135430394426627684867536286367057220394999028521502176),(12, 1655523101939467325755386605727959820637763740557337333531719130293319618728205364240452864)],2688⟩,⟨#[(10, 774733183155162841525092992),(10, 1045267855719426515312182112),(11, 564742537536915206382065682208)],#[(1, 0),(10, 774733183155162841525092992),(11, 144135430394426627684867536286367057220394999028521502176),(12, 1655523101939467325755386605727959820637763740557337333531719130293319618728205364240452864)],2688⟩⟩
private def Frame9_8_79Band12 : Band 9 := ⟨23,176,(-24),(-24),#[22,45,68],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(15, 659442988066531549042659490984361984),(13, 18066142678732721087435884199936),(13, 10300692789994311959452064415744)],#[(1, 0),(15, 659442988066531549042659490984361984),(15, 876560542195633314790013236623102755204371329865317823809639227244675072),(15, 1165148812901849555408150497523921230146283520999386052118700338025099326840380335558337861107513805575815168)],28480⟩,⟨#[(15, 659442988066569327974557632518160384),(13, 18066142678732721087435884199936),(13, 10300705785946872816687037022208)],#[(1, 0),(15, 659442988066569327974557632518160384),(15, 876560542195633316322555546968633896491288753011453590208474272600424448),(15, 1165148812901849555408212664825667939585414067591287728224574657660462788030717141925580729394021469249339392)],28481⟩⟩
private def Frame9_8_79Band13 : Band 9 := ⟨24,64,(-24),(-8),#[23,47],{71},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 55985155243274091956852762955747328),(13, 55983115023793135720218653571944448)],#[(1, 0),(13, 55985155243274091956852762955747328),(14, 148827238817809142780123077704889158894100553848525162960572129011048448)],2760⟩,⟨#[(14, 46333156896120507977067472954806683611),(13, 142253466311510617963110353347584000)],#[(1, 0),(14, 46333156896120507977067472954806683611),(14, 429657151602327772743502842872506617640325250991219700209246041323603931)],4928⟩⟩
private def Frame9_8_79Band14 : Band 9 := ⟨25,160,(-24),(-24),#[24,49,74],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3],⟨#[(12, 64830572696318150097931169792),(11, 441786570905571710819828192659),(11, 396270110988681094448736288000)],#[(1, 0),(12, 64830572696318150097931169792),(13, 587273713448300853582128800778778621288808400783653371937643906451),(13, 22592565047411529056358700566061560500680689268903273254105351046164184148116389031142829195610771)],5418⟩,⟨#[(12, 64830572696318150097931169792),(11, 441786570905571710819828192659),(12, 189155585794590969027782975859027)],#[(1, 0),(12, 64830572696318150097931169792),(13, 587273713448300853582128800778778621288808400783653371937643906451),(13, 31830167874961561867829979887188433178947836747838942613475879909000750082196893346124322171760358)],6525⟩⟩
private def Frame9_8_79Band15 : Band 9 := ⟨26,96,(-24),(-24),#[25,51,77],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3],⟨#[(11, 475601117177150931582292329984),(11, 475601117177150931582292329984),(12, 273879385665416600830090585574784)],#[(1, 0),(11, 475601117177150931582292329984),(12, 19287965506956493425282731576508550822272816206286272090606592),(13, 54474319113140570759035415038460410780779448285601654271469282919031939458979612835983200772692352)],4992⟩,⟨#[(12, 165865033093949530447004018333741),(11, 475601117177150931582292329984),(12, 273879385665416600830090585574784)],#[(1, 0),(12, 165865033093949530447004018333741),(12, 22785164982032469331419475451220258053940184479935173128019501),(13, 59122327039920487900850683856769054034433288525680396668189594189673282932586515187785090192489389)],5549⟩⟩
private def Frame9_8_79Band16 : Band 9 := ⟨27,144,(-24),(-24),#[26,53,80],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[(11, 534964224790612426434803795648),(11, 441896322005573563920657286547),(11, 546369535935763581351285659365)],#[(1, 0),(11, 534964224790612426434803795648),(12, 19809553357480632275642893534950683304438965533836699992853587),(13, 41056319106599582197900685827428809810044385434395482282467673574713165419677175114370212233524024)],3493⟩,⟨#[(11, 534913127457102221157540132544),(11, 441896297065575576267604231571),(11, 535005781615661696904871059136)],#[(1, 0),(11, 534913127457102221157540132544),(12, 19809553230994790407436695768568355205999215616043114842033235),(13, 40747564574738746921512983258838477652444133827982793343820550911763805596068166635546701233394451)],3457⟩⟩
private def Frame9_8_79Band17 : Band 9 := ⟨28,96,(-16),(-16),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(11, 58085149248280614418164053),(11, 251056872553579517647093193856)],#[(1, 0),(11, 58085149248280614418164053),(12, 5092561430523313890800309483072756251777326642489479231002069)],1152⟩,⟨#[(11, 58085149248283543585859925),(11, 356642816527078179121242746325)],#[(1, 0),(11, 58085149248283543585859925),(12, 7233575830884010093720857152894100576653557132863944507696938)],1493⟩⟩
private def Frame9_8_79Band18 : Band 9 := ⟨29,224,(-16),(-16),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(15, 810024139134507258326382756656840704),(14, 3022246161992471201781943146381312)],#[(1, 0),(15, 810024139134507258326382756656840704),(15, 1076720980592426260187088680851036832809846777440417010915779359010717696)],29504⟩,⟨#[(15, 810024139134507258326382756656861568),(14, 44864467103902903181705270227608010752)],#[(1, 0),(15, 810024139134507258326382756656861568),(15, 15267101228544241396915529341120370712800311165638409716274066828912693891456)],29504⟩⟩
private def Frame9_8_79Band19 : Band 9 := ⟨30,64,(-16),(-16),#[29],{59},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(15, 10385861454717265090388536969936896)],#[(1, 0),(15, 10385861454717265090388536969936896)],0⟩,⟨#[(15, 10385861454717265090388536969936896)],#[(1, 0),(15, 10385861454717265090388536969936896)],0⟩⟩
private def Frame9_8_79Band20 : Band 9 := ⟨31,240,(-16),(-16),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(15, 745118526871309138197175949460504576),(14, 2738273857231768147419813643288576)],#[(1, 0),(15, 745118526871309138197175949460504576),(15, 990445043956038218684012543798126576783141256755054580555026077468065792)],27008⟩,⟨#[(15, 745118526871309138197175949460523904),(14, 39879578147404707955261631622053625856)],#[(1, 0),(15, 745118526871309138197175949460523904),(15, 13570790007322755123245654903601148949659006535799838876147800403458530495360)],27008⟩⟩
private def Frame9_8_79Band21 : Band 9 := ⟨32,128,(-16),(-16),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(11, 25437630341502511937636027),(11, 56088979345081304049819323)],#[(1, 0),(11, 25437630341502511937636027),(12, 568810359891392929154507073828014220085584637282604608886)],1723⟩,⟨#[(11, 31258023781746689212235476096),(11, 31901012446203859238650907)],#[(1, 0),(11, 31258023781746689212235476096),(12, 634465605517109990812172546786635104275993647981253647927451)],1152⟩⟩
private def Frame9_8_79Band22 : Band 9 := ⟨33,160,(-16),(-16),#[32,65],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 12385448712268340055532634112),(12, 272361300551594570083408924302701)],#[(1, 0),(12, 12385448712268340055532634112),(13, 1414104553748540549750581826092984157033278310366644565141694033261)],3437⟩,⟨#[(12, 12385448712268340055532634112),(12, 272361300551594570083408924302701)],#[(1, 0),(12, 12385448712268340055532634112),(13, 1414104553748540549750581826092984157033278310366644565141694033261)],3437⟩⟩
private def Frame9_8_79Band23 : Band 9 := ⟨34,128,(-16),(-16),#[33,67],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(11, 77446828777403908159963136),(11, 396256869477685739823660795136)],#[(1, 0),(11, 77446828777403908159963136),(12, 8037437315496656221892111671163884225454428710040746186507520)],1280⟩,⟨#[(11, 77446828777386315973918720),(11, 316990021327965873853206365184)],#[(1, 0),(11, 77446828777386315973918720),(12, 6430106856574843215801408785153553630944121068970660753048576)],1024⟩⟩
private def Frame9_8_79Band24 : Band 9 := ⟨35,192,(-16),(-16),#[34,69],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 14862538454425783801148866560),(12, 304295568803438429629086462643968)],#[(1, 0),(12, 14862538454425783801148866560),(13, 1579915807067262695581121148558103993788168973648159811339852713728)],3840⟩,⟨#[(12, 33436172515530004504393810880),(12, 228217966320155693071619177319232)],#[(1, 0),(12, 33436172515530004504393810880),(13, 1184994713309454800472132239421321351294504379803596080422768873216)],3840⟩⟩
private def Frame9_8_79Band25 : Band 9 := ⟨36,96,(-16),0,#[35],{71},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(15, 15578792182075897635582805454905344)],#[(1, 0),(15, 15578792182075897635582805454905344)],0⟩,⟨#[(15, 32667870509161942900056008928511735627776)],#[(1, 0),(15, 32667870509161942900056008928511735627776)],0⟩⟩
private def Frame9_8_79Band26 : Band 9 := ⟨37,288,(-16),(-16),#[36,73],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2],⟨#[(15, 604922470909505481760048361974530048),(13, 14737889101577661869657592168448)],#[(1, 0),(15, 604922470909505481760048361974530048),(15, 804087782313792334282935940368170469341141121238280663199371495039041536)],20864⟩,⟨#[(11, 356526816351403142559316313216),(13, 97370303986629595697133123113844736)],#[(1, 0),(11, 356526816351403142559316313216),(13, 2448867558030750398863863708986788319770440592194210006416225731712)],5952⟩⟩
private def Frame9_8_79Band27 : Band 9 := ⟨38,144,(-16),(-16),#[37,75],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2],⟨#[(11, 87127682380677288167604224),(11, 356613773993955490402160215168)],#[(1, 0),(11, 87127682380677288167604224),(12, 7233870213646706372860727672321945303858165613942630202999936)],1152⟩,⟨#[(11, 87127682380677288167604224),(11, 356613773993955490402160215168)],#[(1, 0),(11, 87127682380677288167604224),(12, 7233870213646706372860727672321945303858165613942630202999936)],1152⟩⟩
private def Frame9_8_79Band28 : Band 9 := ⟨39,192,(-16),(-16),#[38,77],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2],⟨#[(13, 1901940269548825304185832472576),(13, 93470851297384457965397295734198784)],#[(1, 0),(13, 1901940269548825304185832472576),(14, 124240281091846305510585332428919644397314993119664625969174835112186368)],4608⟩,⟨#[(13, 1901940269548825304185832472576),(13, 93470851297384457965397295734198784)],#[(1, 0),(13, 1901940269548825304185832472576),(14, 124240281091846305510585332428919644397314993119664625969174835112186368)],4608⟩⟩
private def Frame9_8_79Band29 : Band 9 := ⟨40,128,0,(-2),#[39],{79},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(16, 11150502865069247458387932071691044014522368)],#[(1, 0),(16, 11150502865069247458387932071691044014522368)],0⟩,⟨#[(15, 33348419664845540427764643134934351872512)],#[(1, 0),(15, 33348419664845540427764643134934351872512)],0⟩⟩
private def data : Array (Band 9) := #[Frame9_8_79Band0,Frame9_8_79Band1,Frame9_8_79Band2,Frame9_8_79Band3,Frame9_8_79Band4,Frame9_8_79Band5,Frame9_8_79Band6,Frame9_8_79Band7,Frame9_8_79Band8,Frame9_8_79Band9,Frame9_8_79Band10,Frame9_8_79Band11,Frame9_8_79Band12,Frame9_8_79Band13,Frame9_8_79Band14,Frame9_8_79Band15,Frame9_8_79Band16,Frame9_8_79Band17,Frame9_8_79Band18,Frame9_8_79Band19,Frame9_8_79Band20,Frame9_8_79Band21,Frame9_8_79Band22,Frame9_8_79Band23,Frame9_8_79Band24,Frame9_8_79Band25,Frame9_8_79Band26,Frame9_8_79Band27,Frame9_8_79Band28,Frame9_8_79Band29]
private def bank (j : J) := data[j.val]?.getD Frame9_8_79Band0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ d : Fin (81+1), mass 9 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 82 : ℤ) := by
  apply all_fin; decide +kernel
private theorem wcheck (i : I) : W i = weight 9 i := (checkRec i).trans (sum_weight table i).symm
private theorem rcheck : ∀ s : S, R s = radius 9 s := by decide +kernel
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
private theorem bounded : ∀ j, (bank j).d ≤ 81 := by decide +kernel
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item26 : (bank 26).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item27 : (bank 27).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item28 : (bank 28).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item29 : (bank 29).verify = true := by decide +kernel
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
  · exact item26
  · exact item27
  · exact item28
  · exact item29

private def test := oneRow pins free more 8 W R row col bank menu
private def page (a : Fin 9) :=
  (List.finRange 9).all (fun u => test (finProdFinEquiv (a,u)))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines8 : page 8 = true := by decide +kernel
private theorem allRows (i : I) : test i = true := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=9) (n:=9)).surjective i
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
    · exact lines8
  exact List.all_eq_true.mp t b (List.mem_finRange b)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem total :
    (∑ i, row i) + (∑ s, col s) +
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 8 * parityCharge 9 (bank j).d)) -
      8 * (∑ d ∈ range (81+1), parityCharge 9 d) < 8 * (4*((298862:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 9 ≃ Cell 9) (h59 : q 59 = (0,0)) (h71 : q 71 = (0,8)) (h79 : q 79 = (8,7))  :
    siteScore q ≤ 298862 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,71,79} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h71]; exact Option.some.inj ((show seat pins 71 = some (0,8) by decide +kernel).symm.trans eq)
    · rw [h79]; exact Option.some.inj ((show seat pins 79 = some (8,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end NinePriceLedger.Pack.Frame9_8_79

namespace NinePriceLedger.Pack.Grouped80x1
open Finset


private abbrev I := Label 9
private abbrev S := Cell 9
private abbrev J := Fin 30
def ix (s : S) := 9*s.1.val + s.2.val
private def rows : Array ℤ := #[0,20480,27904,48384,34304,94464,35584,94464,79104,116992,(-90659),204025,(-83121),101308,151303,156226,(-111537),232880,(-82282),251105,141806,112135,(-102833),279033,73274,121884,158556,230312,(-141745),296538,(-57151),215569,150492,101124,187136,233689,21760,127972,150612,293948,0,307002,0,181003,253128,18425,0,304888,35584,226049,54607,198543,0,309869,104448,292703,79183,(-4229),0,1839104,0,34241,248112,214692,103759,313005,0,177200,61433,329127,0,1765376,0,59841,262278,208894,104192,327584,0,468714,157952]
private def cols : Array ℤ := #[0,681735,473701,367215,335174,367281,474584,681567,1001826,681501,403456,244096,162816,138624,162816,244096,403456,681567,473460,244096,116480,58496,41472,58496,116480,244096,473310,367215,162816,58496,20736,10368,20736,58496,162816,367281,335207,138624,41472,10368,0,10368,41472,138624,335423,367281,162816,58496,20736,10368,20736,58496,162816,367346,474408,244096,116480,58496,41472,58496,116480,244096,474258,681567,403456,244096,162816,138624,162816,244096,403456,681632,1003999,681567,473376,367281,335730,367346,474258,681632,0]
private def weights : Array ℤ := #[81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
private def rs : Array ℤ := #[128,100,80,68,64,68,80,100,128,100,72,52,40,36,40,52,72,100,80,52,32,20,16,20,32,52,80,68,40,20,8,4,8,20,40,68,64,36,16,4,0,4,16,36,64,68,40,20,8,4,8,20,40,68,80,52,32,20,16,20,32,52,80,100,72,52,40,36,40,52,72,100,128,100,80,68,64,68,80,100,128]
private def coeff : Array ℕ := #[0,81,40,54,40,64,26,66,40,54,32,70,24,72,30,40,40,64,24,72,32,36,30,66,24,60,36,54,24,56,16,60,32,40,32,48,24,72,36,48,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none,none,none,none,none,none,none,none,some (8,8),none,none,none,none,none,none,none,none,none]
private def emptySeats : Array Bool := #[false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (i : I) (s : S) : Bool := (i != 79 || !([0,2,3,4,5,6,8,9,10,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,72,73,74,75,76,77,78,79,80] : List ℕ).contains (ix s))
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[6],#[7],#[8],#[9],#[10],#[0,11],#[12],#[1,13],#[14],#[2,15],#[16],#[3,17],#[18],#[4,19],#[20],#[5,21],#[0,22],#[6,23],#[24],#[1,7,25],#[26],#[8,27],#[2,28],#[9,29],#[],#[3,10],#[],#[0,11],#[4],#[12],#[],#[1,5,13],#[],#[14],#[6],#[2,15],#[],#[7,16],#[0],#[3,17],#[8],#[18],#[],#[],#[],#[20],#[10],#[5,21],#[2],#[0,11,22],#[],#[6,23],#[12],#[3,24],#[],#[],#[],#[26],#[4,14],#[8,27],#[0],#[2,15,28],#[],#[5,9,29],#[16]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private def Grouped80x1Band0 : Band 9 := ⟨11,320,(-56),(-56),#[10,21,32,43,54,65,76],∅,#[7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7],⟨#[(16, 320940989103397572123002052027226391085),(12, 54482660503660972141234356224),(12, 52992902838691622326110990401),(13, 161623522818812034345249649710243616),(13, 2891512411925916991251296672547514),(15, 36679836693885630972716364834870682545098),(13, 15847566973081971063233116635693)],#[(1, 0),(16, 320940989103397572123002052027226391085),(17, 3578583064171139935937707665164864374552963790971015620446619326651794381210911277),(17, 311738551116631075526527453762357369267765688299603396292517454397695573163771905999749737646952414037214750561847977837166),(17, 458876674472784177076419775388579554108622265040276927307507581629261309963745064804578671226751337618779863457208483705218749466509510106137712378267976939761113112974),(17, 40686138333746440155397616692718438979037447270385472221258261589511365161235873770465470481359783763286581967928298388494713779810856823102283771994422175113964085064617317835876224114675961662709257972884552),(17, 15602794376222971373596921918053317477888066435392276435398670796715270106793682894561767107127451095486684343168765793465272638572710332498011937681964434689940682925597956930585036799932500320092807678576952170670917155411890388492605348062084108306),(17, 1359195085040281713890337027237835892595557942917356369319869672687339071431968077073108599092916820364208011697066752668311999761761196340199205807328337110747599822024030650770842710848305030673841447694229964964746243899346793960816978905544824668820177483039235872235511874943169849758271)],116751⟩,⟨#[(16, 319346918393839597780071826831643181273),(12, 51735310301701134305267752960),(12, 51735312957522116457687097410),(13, 161626085354693355231037474247016224),(13, 9118212160246979811403102817354393),(15, 36549568374050154610666449634468006488936),(13, 15847566944744952912648511422464)],#[(1, 0),(16, 319346918393839597780071826831643181273),(17, 3560808780142637197311190692105883673315139214855777735023296637515806722253258969),(17, 310190192604107825420064420080922850544680019384218872227721175264480145378632992488754831607632927979411833132753625415963),(17, 458876539591734709276077848837228419138128274568541772330958417917542881231082035155381385103517560802185934969261683684141856755981765691246823541309356131650149425211),(17, 42226190482261523749089313356585997430308954541341185742895587078605587923981474103979969723869085999337471887737700167599503277057195662988368983526874704519374332795171983025963458682187950344318863535252180),(17, 15694126003199464044586368895224573465078134927625113068270109610331315942405786471203895161019551908225343366873210623860322356076186841985200214529656611723150127599048978232627262146453278513692980861323212056384269893495591091130862388301487443516),(17, 1367151191844751072579415865572691179739981463842467866759231514217379605481459439263628744576891545605985549099225688163805175354212677879354741975899172093994711887999969751289879592415554411866588005609247473371406288778282856241902995010234621734120676394371490617976062237258373593861692)],115997⟩⟩
private def Grouped80x1Band1 : Band 9 := ⟨12,128,(-32),(-32),#[11,23,35,47],{59,71},#[4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(13, 3802987356171439691594475765826),(15, 6097501784990926500251280709416911795185),(17, 874886173083530777303167980369655404556814753),(17, 6171692228395696190824628714043873474563501545)],#[(1, 0),(13, 3802987356171439691594475765826),(16, 531152815879913195640584828033157640125103675510371362245453671404463538027197491),(18, 162257937640574379416986900846878347149874037727065016771954026577641683513427278708993912813221779808378711712978309508958709336374740),(18, 21141156720660523725060568282527948793548271079195484716795083998237130476272654903185979613765217830006788452702660859531661030424664162670536652355349518443439755475705060617149)],202321⟩,⟨#[(13, 3820318516722263677770070548697),(16, 5276518615226306857402132792282824080077820),(17, 1019144189036182497984627150074939637007616385),(17, 5734210990719480496958660400222594235712237494)],#[(1, 0),(13, 3820318516722263677770070548697),(16, 1795506243491606627205088685173147179466109347315135244268715101089145681829147861),(18, 301723689697750849737340943250310611283139628791889391944668832501935407923894762223345972965839656234383676168972521861075384803671638),(18, 23009248906783234033980754888917181351487948855899601889029851373804042120162200832562324124838256867944407112380086051068558740080134858541036767000515778335010282862920854121996)],213670⟩⟩
private def Grouped80x1Band2 : Band 9 := ⟨13,384,(-48),(-48),#[12,25,38,51,64,77],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6],⟨#[(16, 311636170022064667212099988103799898668),(12, 62323213682680752053202408514813),(14, 61678434470980651477377532471704923750),(13, 104507730012368290270735274776728608),(13, 16763754413108372150976330482221),(15, 41103642463576191588884849228518202374346)],#[(1, 0),(16, 311636170022064667212099988103799898668),(16, 91120015197068624151699545296277485275305321810069068637354035835692006255822633),(17, 8371979360152018961829164397313253429945541336181511742577827381651136441493097389448778309375210759025241044780767913376888207),(17, 1025988092899057951960650009328393488721822522252218459973804675037768830082945477108202573717212672846232790058547322429633903530446043746725491343799687633010109860271),(17, 89376168112657699209932510357798474644347384387357902938254315285994189971880474561495283066544486126680084851915621234102642120784490948687889777300446847749644971108086285079471171789245779321347254312520668),(17, 21298624607620136226665990714551263131592215192074937569906051227239330924042655134987190388296242982363837530727465370730985458376202350467334441003990575404681257767429984331650420181832095662215003483124100155921026670694306427412145662530541896870)],120902⟩,⟨#[(16, 310042110563077437361130948590844182745),(12, 62323174989694272936708719838056),(14, 62291115361365372299617714548669263430),(13, 151813836588714909932663359326395709),(13, 16003566432602809604260202275033),(15, 40973374144515668147058153172417889204328)],#[(1, 0),(16, 310042110563077437361130948590844182745),(16, 91119472766742906443728409710808998870762083419521213309247696344434680766334017),(17, 8449983011248661896661235912295729176000787778479410269363288416173772343477846591610149497778786083222876285418908027723592327),(17, 1167132557559765115750014969495946221589186891246516876169168186414604140026685590807867934223094265886479961459529983454492885004752825148073124360712396715480518512580),(17, 101671585075776807655836805580514173082100465844559327955987443146347709457503727990516153406955990347561846148984608930836034461948456603830240480172145294036552530443221019382023413330780734895208548811559069),(17, 22326880649626808245158330983850800842018481558487160754351851639801895620334338914751346457501930787814101282845468386624901890119585882928632954680313858650929467916609828813608138720607644408591715967064148848421777618888065959935541965906783947013)],122489⟩⟩
private def Grouped80x1Band3 : Band 9 := ⟨14,192,(-40),(-40),#[13,27,41,55,69],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5],⟨#[(13, 19871353283647454924502083510829),(14, 45128985535353136241783936175267193488),(16, 11153603908034006719808488770249855512641702),(15, 29479052882011598229710497644638306195262),(16, 21957735165780551487135459484781247290473644)],#[(1, 0),(13, 19871353283647454924502083510829),(15, 15356569192378701446818044937538788538619119194663455567519166315466843268285),(16, 1633952149928859546463627087886027795793705310867080112508050820678181217270490380189699573740235029891354178358917178723),(17, 3665098604450599106846091097722067069856462445799586087256099990150989251099948534430750850583014044645203213382834323847935490657258159775347940595338334709410027994273),(18, 706955047536154463016630168943864950477344601768294490731313458084902305998994227906671875199082438519860499862990423664612959456148445136225426420269698867073773047349899581067244137290913267076285265864696428277430352205)],136380⟩,⟨#[(13, 19046784864390338291028180697305),(12, 234056233617872020776900084329635),(16, 11133527071883629892570928879907137835663525),(15, 33441609563560187838828521195950656578399),(16, 21966582642322274172748467756443350401219691)],#[(1, 0),(13, 19046784864390338291028180697305),(14, 79657201562346696227799435405373208386601476732963679049542445889736060),(16, 1405574437038660638249523230674333023972015033629025309931603177149690826439938444674346068815652049927379658140751793697),(17, 3502992359530555796534334672660632261610756038844512960931914702805391734869781257093524911651172019121608565301011112064982731637599805298035854089704249327868436738432),(18, 691571827685535379176506169952390306014363080247306562149789619565824362276301571556852935003784828859790038293432429946320526772549776783414338645363823995284842886265119058620848559368775482106719846117547874022151810539)],133324⟩⟩
private def Grouped80x1Band4 : Band 9 := ⟨15,256,(-40),(-40),#[14,29,44,74],{59},#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4],⟨#[(12, 112132478194481515150805143914420),(17, 6514568461502941699683379465965575176819188833),(14, 62767990956708819281727443799509872114),(14, 52138222798928068454256538219580319219)],#[(1, 0),(12, 112132478194481515150805143914420),(17, 578236831233249099133312377926890881698098053875166722189643285988494474185986565352469),(17, 58362437695173161930683432913068526196661661463923678408889861487938071032768107546459506582059943707144643731984845626223254023),(17, 5662311767354761105084242935499601315436000966196761922950216813116174452744228971646798179942183515836398643382259385175807251240305379238232620858734853938427764965370)],97610⟩,⟨#[(12, 136455524086360666796489902655379),(17, 6498539678601589205404842823675134414746166336),(14, 61686942957587941959732850165611081170),(14, 51053427624613573673037281865965544914)],#[(1, 0),(12, 136455524086360666796489902655379),(17, 579170230048692892407738421804229213829015656353612393113190265748295730489997915597779),(17, 58306247509117079687424064478161097032497758104276397607595973396554140113662894620490721959558889862703418969777037496974858661),(17, 5645381325793088836927714944461914059964856766729530529815294083739216153132804253030435391035181822695664757765736560139535511292289422688951875074320784030830006665079)],97185⟩⟩
private def Grouped80x1Band5 : Band 9 := ⟨16,256,(-40),(-40),#[15,31,47,63,79],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5],⟨#[(11, 236463675379185960289124453673),(12, 101899705462440015018273061993548),(13, 122595511418840587464857454299324130),(13, 80245396352776412132972706984212154),(15, 872328537015706470055723776769940945)],#[(1, 0),(11, 236463675379185960289124453673),(13, 843391351138399146977810873429380710373760095190884393203498553717),(14, 1133094468244055477521728656811409346624159006593074261616536451918657327325721525267330264234445387247703),(15, 37618156028434114114630568273136981359434155363120419376919100324817890665501615780529003584368419543549758926339894965269856983838441675575248701201),(16, 54979745416821602780141700405163049403980760004878548516770139756993828849721467703253559048830757092138487625781556283726154194037557656958550287444207933858929038279787771454710994187810023777506)],38240⟩,⟨#[(11, 261205391752641498855302497317),(12, 285352993555795735941005813918756),(13, 133584541786926194575194755285653453),(13, 101463539540487843318727736151404957),(15, 29678555280502344395039476497597727768576)],#[(1, 0),(11, 261205391752641498855302497317),(13, 1828747795757847499282892045086749719073812394383724549322550407241),(14, 1544251058504778513721176536835250271652442189529946238558076924437500061943175993020188943232111965841430),(14, 11654090447128049655030795493286787947647452421023551001245873620301996209531341848209630670820296321573333399699191368082085124926592416179),(16, 175017851648221795389178136719193356658171515384153149120527813722041704877256157549381778702244123692568200695603820559502502541831928251663365417717733701716792997189911417667283019415246624471475)],37378⟩⟩
private def Grouped80x1Band6 : Band 9 := ⟨17,512,(-32),(-32),#[16,33,50,67],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(17, 44653126594429458247761924001381264654892),(13, 12378435552271358827564197012012),(15, 762722926728573183831804181216821805),(13, 85967508770126918734353498810355920)],#[(1, 0),(17, 44653126594429458247761924001381264654892),(17, 3889835931657873353647099322329278737723668630506871955615453731346633277665182808),(17, 338852996821896757957976666527187013841011638010996903833290652581435408852358252560652524554795966952453160023534349977221),(17, 244081257490460664605061559035618410153305546679022124935825774713241391051367162036854595993403733832598095729102015540028126186149579259132961126234651855956334745429)],101179⟩,⟨#[(17, 44449753159458193547913239599432893202649),(13, 11699961589214276945478792683737),(15, 750263604915184630892628949547843801),(12, 157069832186890790544777041143808)],#[(1, 0),(17, 44449753159458193547913239599432893202649),(17, 3872119606838808909155024503055172006853400670064526256197334643831870207114215858),(17, 337309675455682632444061882402712677270407535216059063937902488188396053410781475244884313472978487740783776168150047130251),(17, 114165898011436131393758221278324361844665637275139239919361867595638897895979037907577164813812607655521718406226564112366570013241147328229765518064585555990471248523)],98036⟩⟩
private def Grouped80x1Band7 : Band 9 := ⟨18,192,(-16),(-16),#[17,35,53],{71},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(13, 76310529586807080780007787672268042),(15, 36605412816212884943329529184362417975577),(16, 12008745428194654079637511582301047003842610)],#[(1, 0),(13, 76310529586807080780007787672268042),(16, 3624348357082685626940127897836612506020108414089873396319272679482672196726062627),(17, 44020054694341229283565830161589489328074496458890044598651933807214614867978053905709936868552596007081444626675206196549191253)],67581⟩,⟨#[(13, 70083666367233240729384621302361321),(15, 37208875510975092968842510575874141188347),(16, 11915507888143685588109469078316339549603890)],#[(1, 0),(13, 70083666367233240729384621302361321),(16, 3641368954954820540498466089388192095548799476529636848214048058413225919205113316),(17, 43936096808754613704355442367640543685700811138944349077105636992560098454450103686253960355363244007088884286133743785269331478)],67244⟩⟩
private def Grouped80x1Band8 : Band 9 := ⟨19,576,(-32),(-32),#[18,37,56,75],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4],⟨#[(16, 311636130803525788912032771849980084781),(11, 211246690232097970699377101482),(14, 3687152156466146833086812818014765),(11, 293300213229427642677066535859)],#[(1, 0),(16, 311636130803525788912032771849980084781),(16, 79077454148143214837885717997365545777984107081213789661363361835184888741627095),(17, 451146311325620053813108992927527203183465013574467144769883008493485935472223030969330227017118753318843721897579185257449220),(17, 93834835986022057459401537890388115295641327190936775135042061961814489928253358947886922120679719340030435935427578271088522914974936047590773163679984723922037246647)],75073⟩,⟨#[(16, 310042083308173646495336277263855321304),(11, 211589134556068481793904057220),(14, 3589854034292540528871537082613977),(11, 273173865066376799693948259186)],#[(1, 0),(16, 310042083308173646495336277263855321304),(16, 79192705577999942620005897491256443737220627537366582416233639960928318562436188),(17, 451805823973044132616726170402528941466404678479308779465091921029365929704946200496895443105061192993493287973170099772720437),(17, 90149162805503991920057424219243520603920204085296198903174070563924887697638926927691081999417130256156381661024075887899431370933823871476343088770560573187395684519)],74763⟩⟩
private def Grouped80x1Band9 : Band 9 := ⟨20,256,(-32),(-32),#[19,39,79],{59},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3],⟨#[(14, 26155520260675819177103258766159862825),(17, 5286711423468235333082608416227453607546019088),(16, 69120829352570066748692421464939339776)],#[(1, 0),(14, 26155520260675819177103258766159862825),(17, 498761336961798415481753788241650866246476634727428815476056795030191619527120399333689),(18, 728938206461642109575041548619327905569187240689023611521517597657014092276781814935053630716557581682145076450410735462235203924531513)],106685⟩,⟨#[(16, 1818496146055173073355944757412335849749728),(17, 4227766396572361161245536053099638489682109844),(16, 5316911983139663491615228243738624000)],#[(1, 0),(16, 1818496146055173073355944757412335849749728),(18, 26793890838086904972751140350047146718857525026202726242936312197091864417194797453867623028),(18, 597523732457420200108245036304918456324024551943295346677881353931090663436003390195431103606563337450875703193982812412777812779475572)],96884⟩⟩
private def Grouped80x1Band10 : Band 9 := ⟨21,384,(-24),(-24),#[20,41,62],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(13, 133065960587024625100252487500250061),(13, 120103916093556669424697631278454235),(14, 67544987394799825659150373065280631178)],#[(1, 0),(13, 133065960587024625100252487500250061),(14, 336505712610321036649482551466835606487935690186347539044574412896858536),(15, 59863745145259097415431760496166991134616329966923736881219120605583957948028884137970390973822677514176154362674)],20125⟩,⟨#[(13, 134406186635113812224182292839488187),(13, 141849830959653975271282787114490555),(14, 66463856047651983331072626624824455530)],#[(1, 0),(13, 134406186635113812224182292839488187),(14, 367188950859885938687578472022075645958280046166671069557794422899144054),(15, 62047997617094559560740519088118024123160633950517991024357734036251176749998770670778323158305149487923336242912)],20924⟩⟩
private def Grouped80x1Band11 : Band 9 := ⟨22,320,(-24),(-24),#[21,43,65],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(12, 163993700050680290979379683801665),(12, 289390773148294181550996991520389),(13, 150632857279765309199385591392771396)],#[(1, 0),(12, 163993700050680290979379683801665),(13, 2353849664577452536403600435214229369972555740760662396023296563398),(14, 1840496108762271386340476498642208712648549232186052631870143920151885032930117028242709330300858288780810)],11144⟩,⟨#[(12, 177066366213070539920824219224467),(12, 289390773148294181550996991520390),(13, 150632857468659968514171399940611396)],#[(1, 0),(12, 177066366213070539920824219224467),(13, 2421726777789896899188252045270657879141820216050533104020983732249),(14, 1863593484960449648986061997875649994384347466718581455902943860002105302319531953974036632277532274832733)],11144⟩⟩
private def Grouped80x1Band12 : Band 9 := ⟨23,704,(-24),(-24),#[22,45,68],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(17, 43462783021954318820076302124902020153901),(15, 1198887881147847312121352730223116845),(15, 690025146654018898558073756509078061)],#[(1, 0),(17, 43462783021954318820076302124902020153901),(17, 3786153778260265711303132013475603557630618018934438693468894966139703934828151898),(17, 329820510517314221294251227613588694946315569954040887423363289504843090399187761903234566012235071809350738239968446645895)],115032⟩,⟨#[(17, 43258080353916628117225270579597265469657),(15, 1186434101592014639829673029075435737),(15, 677571156648379547751747322510278873)],#[(1, 0),(17, 43258080353916628117225270579597265469657),(17, 3768321524862913615837927807139260284185135681304083430547589353475829116724838834),(17, 328267102160466062907913591307987252477696003634948803923027844248112411854944767986838597396404035635938399871090238292619)],114111⟩⟩
private def Grouped80x1Band13 : Band 9 := ⟨24,256,(-8),(-8),#[23,47],{71},#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(16, 15341827391548956306259747280020339107777745),(15, 33789716058189741852160094922336460865536)],#[(1, 0),(16, 15341827391548956306259747280020339107777745),(17, 535034410137395785372255791929629695830072250671968088751512056068798925615569681140945)],28701⟩,⟨#[(15, 40834839435952799752943931893156665098240),(15, 40834839435952799750582604529936696868864)],#[(1, 0),(15, 40834839435952799752943931893156665098240),(16, 7114361854389760111853605614929502897316089017926148561623652027365080939848794112)],14336⟩⟩
private def Grouped80x1Band14 : Band 9 := ⟨25,640,(-24),(-24),#[24,49,74],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3],⟨#[(14, 4363787107398040424296220359541293),(13, 121867532401082307239450044853786554),(13, 105193193814730485503094202541233218)],#[(1, 0),(14, 4363787107398040424296220359541293),(15, 10616283568764468649522854780081989889840217319433382999895900294955770419687),(15, 26291374866521167223997675293920832792878238158895565098661654484032105232394392924572301729281530580614860942889)],22404⟩,⟨#[(14, 4266488985224434048023350586212569),(13, 121198131170144353783413938111510425),(13, 105193196290610564073854752339481666)],#[(1, 0),(14, 4266488985224434048023350586212569),(15, 10557959282303559680484550897365351852926147865881351684190801529485150099570),(15, 26213848592123147890986417486462176730834171433084373508078425380718848188752332783775640937045663154819980373172)],22064⟩⟩
private def Grouped80x1Band15 : Band 9 := ⟨26,384,(-24),(-24),#[25,51,77],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3],⟨#[(13, 131466425100151439142345373289175443),(13, 131465508912696729646588728805693843),(14, 66543238797015285181368964807596700241)],#[(1, 0),(13, 131466425100151439142345373289175443),(14, 349476213302667191149127459033886781746737758716871130630166776752730918),(15, 60540232061856074179392581717394030306009076983843516065278182449982256583564151632867249083148970638565366785399)],19395⟩,⟨#[(14, 43041489415050343657416270444078850276),(13, 138321797832181905860297022031674084),(14, 66885951305913487570637102260929196691)],#[(1, 0),(14, 43041489415050343657416270444078850276),(14, 407335288409071647434620019548637249730252829897673792414753956486282184),(15, 65735344937306154298580016718221267202368314923043817618178499961270931237699927983530936039733808560526388948571)],21302⟩⟩
private def Grouped80x1Band16 : Band 9 := ⟨27,576,(-24),(-24),#[26,53,80],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[(12, 194538048832862110294285612637008),(12, 129585536176060526896282539714588),(12, 242403514973245647843670023474604)],#[(1, 0),(12, 194538048832862110294285612637008),(13, 1682774999896368008870637046226357624798839296218705433797015098220),(14, 1000814038099791739686692146952298540064449560649115968286295850346038548280335084030657753588823687864600)],5956⟩,⟨#[(12, 227076424604125821756160301829130),(12, 144797353054705689250587035752443),(12, 227112479607770008456666746457098)],#[(1, 0),(12, 227076424604125821756160301829130),(13, 1930855460683400086126358997051020945507969539106790819465448059909),(14, 1058209360420029944232641985379115167945172078180088540046023888458034338986754613406204528907239979769871)],5948⟩⟩
private def Grouped80x1Band17 : Band 9 := ⟨28,384,(-16),(-16),#[27,55],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 9800452574491454553691346285101056),(13, 124626534388749615012019712247969309)],#[(1, 0),(13, 9800452574491454553691346285101056),(14, 178676367783547564911842907011253073777200227859969295803364060646823453)],6144⟩,⟨#[(13, 20714671900674236009777924015768142),(13, 91095618219859350121285225067286492)],#[(1, 0),(13, 20714671900674236009777924015768142),(14, 148614824285604319665875368928430469259972715115588280415459456280334890)],5081⟩⟩
private def Grouped80x1Band18 : Band 9 := ⟨29,896,(-16),(-16),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(17, 53330381470585004899524849610478967932786),(16, 11697063172467921089745899441069460988231680)],#[(1, 0),(17, 53330381470585004899524849610478967932786),(17, 260855465948726421591257503090475400562173817219131149983983358765282296950084542220146)],118200⟩,⟨#[(17, 53126343416545206654905417873884478129727),(16, 198384829228235321114402769595751399640)],#[(1, 0),(17, 53126343416545206654905417873884478129727),(17, 4627972511714135832933618807765602761952174323343080734567192174802716872926906135)],118142⟩⟩
private def Grouped80x1Band19 : Band 9 := ⟨30,256,(-16),(-16),#[29],{59},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(17, 680585503385842633312378023092116586496)],#[(1, 0),(17, 680585503385842633312378023092116586496)],0⟩,⟨#[(17, 680585503385842633312378023092116586496)],#[(1, 0),(17, 680585503385842633312378023092116586496)],0⟩⟩
private def Grouped80x1Band20 : Band 9 := ⟨31,960,(-16),(-16),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(14, 1217093142624986308908980734270976),(14, 19940853900202578724917773394063142144)],#[(1, 0),(14, 1217093142624986308908980734270976),(15, 6785106852486787119453410877311263712999785618741504540919934384461586647808)],11520⟩,⟨#[(17, 48872782676024541796459102276712941956671),(16, 179775333046150617847267892270911652056)],#[(1, 0),(17, 48872782676024541796459102276712941956671),(17, 4257433416071666782047016884381294800813878594733977617391586771443052051716452119)],108158⟩⟩
private def Grouped80x1Band21 : Band 9 := ⟨32,512,(-16),(-16),#[31,63],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 83469328019196544410057208772667663),(13, 36434947575165798038550609258758144)],#[(1, 0),(13, 83469328019196544410057208772667663),(14, 159372160454583571388334215209900962825581160455895394460706022402050319)],4115⟩,⟨#[(12, 266595356473660313362643228733267),(12, 1822257410818560950096024740422)],#[(1, 0),(12, 266595356473660313362643228733267),(13, 1393518576891358802436974204832468130733158963505093204218043830681)],3946⟩⟩
private def Grouped80x1Band22 : Band 9 := ⟨33,640,(-16),(-16),#[32,65],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(14, 811395434159639351855808008683520),(14, 78428427197678515297522004399432416000)],#[(1, 0),(14, 811395434159639351855808008683520),(15, 26687410540688646619858032562053924657354859933153699085580998863293123672832)],15104⟩,⟨#[(14, 811395434236382490946052208721920),(14, 78765947094062892392958821955689020225)],#[(1, 0),(14, 811395434236382490946052208721920),(15, 26802259104799272655475030861530988190649099486347341795853265004841654074177)],15169⟩⟩
private def Grouped80x1Band23 : Band 9 := ⟨34,512,(-16),(-16),#[33,67],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 5071840416522993205569703116800),(13, 128841471706153150195990885507406032)],#[(1, 0),(13, 5071840416522993205569703116800),(14, 171263404517404400308325902750169453771468344796686109029249160907593936)],6352⟩,⟨#[(13, 5071840416522844586781999890432),(13, 84420459372874729054232055491612738)],#[(1, 0),(13, 5071840416522844586781999890432),(14, 112217517441400895416112483578759269723919284405196428042406184096927810)],4162⟩⟩
private def Grouped80x1Band24 : Band 9 := ⟨35,768,(-16),(-16),#[34,69],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2],⟨#[(14, 973674514099966939931147595939840),(14, 47942429453110186992617886681399583761)],#[(1, 0),(14, 973674514099966939931147595939840),(15, 16313962458690151146763730976051813505737815756282442057532138177395262268433)],9233⟩,⟨#[(14, 973674514099969245775109755502592),(14, 47942429453110186990312043672185889809)],#[(1, 0),(14, 973674514099969245775109755502592),(15, 16313962458690151146812770833359521949205282861151251951444831321264340116497)],9233⟩⟩
private def Grouped80x1Band25 : Band 9 := ⟨36,384,0,0,#[35],{71},#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],⟨#[(17, 8563536178024082180200026353207913921701216256)],#[(1, 0),(17, 8563536178024082180200026353207913921701216256)],0⟩,⟨#[(17, 8563536178024082180200026353207913921701216256)],#[(1, 0),(17, 8563536178024082180200026353207913921701216256)],0⟩⟩
private def Grouped80x1Band26 : Band 9 := ⟨37,1152,(-16),(-16),#[36,73],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2],⟨#[(14, 1460511767523110165133808023643136),(14, 10635933376495512560092908373057481728)],#[(1, 0),(14, 1460511767523110165133808023643136),(15, 3618861698011924617918077687286721979238572060414596755633519209038548586496)],11264⟩,⟨#[(14, 1460511767523110175266907185226752),(15, 968346646406241776962402513512820543)],#[(1, 0),(14, 1460511767523110175266907185226752),(16, 42177174089257365772033992363479575315945916796293874202302682834628985721663)],28479⟩⟩
private def Grouped80x1Band27 : Band 9 := ⟨38,576,(-16),(-16),#[37,75],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2],⟨#[(13, 5705820468592890055367350812738),(13, 92128408847571918384683301797368320)],#[(1, 0),(13, 5705820468592890055367350812738),(14, 122463343805407694704541232395781158513383736386210704222397785616421442)],4608⟩,⟨#[(13, 5705820468592741436579647586304),(13, 93467047881412928781282608085471744)],#[(1, 0),(13, 5705820468592741436579647586304),(14, 124242808895369039575503138430263138350807962439691595618602831430291968)],4608⟩⟩
private def Grouped80x1Band28 : Band 9 := ⟨39,768,(-16),(-16),#[38,77],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2],⟨#[(15, 124622731088749960615498666305650688),(15, 32667979545494249603143099358780168626176)],#[(1, 0),(15, 124622731088749960615498666305650688),(16, 2845755235712155802140529314134871381900551819228402061809620741173442325006802944)],24576⟩,⟨#[(15, 124622731088749960615498666305650688),(15, 32667979545494249603143099358780168626176)],#[(1, 0),(15, 124622731088749960615498666305650688),(16, 2845755235712155802140529314134871381900551819228402061809620741173442325006802944)],24576⟩⟩
private def Grouped80x1Band29 : Band 9 := ⟨40,512,(-16),(-16),#[39,79],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2],⟨#[(16, 9692059630073943965149914832138124130256896),(16, 1458620366146179809665734005854600270057662)],#[(1, 0),(16, 9692059630073943965149914832138124130256896),(17, 248665164363776640282205125287030825521507753286572807236971630941168934256919499774142)],32768⟩,⟨#[(16, 14612958025068227291472745874749635644358656),(16, 14612958023770130715111477658782822651920384)],#[(1, 0),(16, 14612958025068227291472745874749635644358656),(17, 651755090167537468129545654539493049733983838295447443040347161442139392226004459061248)],42943⟩⟩
private def data : Array (Band 9) := #[Grouped80x1Band0,Grouped80x1Band1,Grouped80x1Band2,Grouped80x1Band3,Grouped80x1Band4,Grouped80x1Band5,Grouped80x1Band6,Grouped80x1Band7,Grouped80x1Band8,Grouped80x1Band9,Grouped80x1Band10,Grouped80x1Band11,Grouped80x1Band12,Grouped80x1Band13,Grouped80x1Band14,Grouped80x1Band15,Grouped80x1Band16,Grouped80x1Band17,Grouped80x1Band18,Grouped80x1Band19,Grouped80x1Band20,Grouped80x1Band21,Grouped80x1Band22,Grouped80x1Band23,Grouped80x1Band24,Grouped80x1Band25,Grouped80x1Band26,Grouped80x1Band27,Grouped80x1Band28,Grouped80x1Band29]
private def bank (j : J) := data[j.val]?.getD Grouped80x1Band0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ d : Fin (81+1), mass 9 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 82 : ℤ) := by
  apply all_fin; decide +kernel
private theorem wcheck (i : I) : W i = weight 9 i := (checkRec i).trans (sum_weight table i).symm
private theorem rcheck : ∀ s : S, R s = radius 9 s := by decide +kernel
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
private theorem bounded : ∀ j, (bank j).d ≤ 81 := by decide +kernel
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item26 : (bank 26).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item27 : (bank 27).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item28 : (bank 28).verify = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem item29 : (bank 29).verify = true := by decide +kernel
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
  · exact item26
  · exact item27
  · exact item28
  · exact item29

private def test := oneRow pins free more 32 W R row col bank menu
private def page (a : Fin 9) :=
  (List.finRange 9).all (fun u => test (finProdFinEquiv (a,u)))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem lines8 : page 8 = true := by decide +kernel
private theorem allRows (i : I) : test i = true := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=9) (n:=9)).surjective i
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
    · exact lines8
  exact List.all_eq_true.mp t b (List.mem_finRange b)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem total :
    (∑ i, row i) + (∑ s, col s) +
      (∑ j, ((bank j).X.margin + (bank j).Y.margin + 32 * parityCharge 9 (bank j).d)) -
      32 * (∑ d ∈ range (81+1), parityCharge 9 d) < 32 * (4*((298827:ℤ)+1)) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem cap (q : Label 9 ≃ Cell 9) (h59 : q 59 = (0,0)) (h71 : q 71 = (8,8)) (m79 : ([0,2,3,4,5,6,8,9,10,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,72,73,74,75,76,77,78,79,80] : List ℕ).contains (ix (q 79)) = false) :
    siteScore q ≤ 298827 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,71} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h71]; exact Option.some.inj ((show seat pins 71 = some (8,8) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e79 : i = 79
    · subst i; unfold more; rw [m79]; decide +kernel
    simp [more,e79]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end NinePriceLedger.Pack.Grouped80x1

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1.H2 := by
  intro q a branches
  rcases branches with ⟨b,w⟩|⟨b,w⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton] at w
    rcases w with w|w|w|w
    · exact lt_of_le_of_lt (NinePriceLedger.Pack.Frame9_8_63.cap q a b w) (by decide)
    · exact lt_of_le_of_lt (NinePriceLedger.Pack.Frame9_8_71.cap q a b w) (by decide)
    · exact lt_of_le_of_lt (NinePriceLedger.Pack.Frame9_8_73.cap q a b w) (by decide)
    · exact lt_of_le_of_lt (NinePriceLedger.Pack.Frame9_8_79.cap q a b w) (by decide)
  · have h : ∀ c : Fin 9 × Fin 9, c ∈ ({(0,1),(0,7),(1,8),(7,8)} : Finset (Fin 9 × Fin 9)) →
        ([0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80] : List ℕ).contains (NinePriceLedger.Pack.Grouped80x1.ix c) = false := by decide +kernel
    exact lt_of_le_of_lt (NinePriceLedger.Pack.Grouped80x1.cap q a b (h _ w)) (by decide)
