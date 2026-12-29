import OMAStatements.S_oeis_a261177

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

/-!
# Two-Stage Packed 1D+2D Price Certificate Verifier for Delacorte Squares

Extends `NinePriceLedger.Pack` (pure 1D separable prefix-potential certificates) with:
1. `account_dom`: sound reduced-cost domain pruning from a Stage-1 1D certificate.
2. `maskOf` / `mem_of_maskOf`: O(|dom|) kernel-checked bitmask-to-list completeness.
3. `Band0` (all multiples pinned, exact constant penalty).
4. `Band2` (2 free multiples, exact non-separable 2D pair table over Stage-1 domains).
5. `Band3` (3 free multiples, exact non-separable 2D prefix-sum DP table over Stage-1 domains,
   using +1 sentinel in `potAB` so unreachable pairs are skipped cleanly).
6. `account_any`: unified soundness theorem combining `Band`, `Band0`, `Band2`, `Band3`.

No `sorry`, no `native_decide`, no custom axioms.
-/

namespace NinePriceLedger.Pack2D
open Finset NinePriceLedger NinePriceLedger.Pack

/-! ## Bit-packed row lookup & bitmask completeness -/

def pget (f : ℕ × ℕ) (s : ℕ) : ℕ := (f.2 >>> (s * f.1)) % (2 ^ f.1)

def maskOfAux (acc : ℕ) : List ℕ → ℕ
  | [] => acc
  | x :: xs => maskOfAux (acc ||| (1 <<< x)) xs

def maskOf (L : List ℕ) : ℕ := maskOfAux 0 L

theorem testBit_maskOfAux {acc : ℕ} {L : List ℕ} {k : ℕ}
    (h : (maskOfAux acc L).testBit k = true) :
    acc.testBit k = true ∨ k ∈ L := by
  induction L generalizing acc with
  | nil => exact .inl h
  | cons x xs ih =>
    rcases ih h with h1 | h2
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with ha | hb
      · exact .inl ha
      · rw [Nat.testBit_shiftLeft] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        have heq : k = x := by
          have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb.2
          omega
        exact .inr (heq ▸ List.mem_cons_self ..)
    · exact .inr (List.mem_cons_of_mem _ h2)

theorem mem_of_maskOf {L : List ℕ} {m k : ℕ} (heq : maskOf L = m) (h : m.testBit k = true) :
    k ∈ L := by
  rw [← heq] at h
  rcases testBit_maskOfAux h with h0 | hm
  · simp at h0
  · exact hm

/-! ## Stage-1 Reduced-Cost Domain Pruning -/

def oneRowDom {n m : ℕ} (pins : Array (Option (Cell n))) (free : Cell n → Bool)
    (scale : ℤ) (W : Label n → ℤ) (R : Cell n → ℤ)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (b : Fin m → Band n) (menu : Label n → Finset (Fin m))
    (gap : ℤ) (domMask : Array ℕ) (i : Label n) : Bool :=
  (List.finRange (n * n)).all fun z =>
    let s := finProdFinEquiv.symm z
    !permitted pins free i s ||
      let sl := row i + col s + (∑ j ∈ menu i, (b j).grant i s) - scale * (W i * R s)
      decide (0 ≤ sl) && (decide (gap < sl) || (domMask[i.val]?.getD 0).testBit z.val)

theorem oneRowDom_sound {n m : ℕ} (pins : Array (Option (Cell n))) (free : Cell n → Bool)
    (scale : ℤ) (W : Label n → ℤ) (R : Cell n → ℤ)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (b : Fin m → Band n) (menu : Label n → Finset (Fin m))
    (gap : ℤ) (domMask : Array ℕ) (i : Label n)
    (q : Label n ≃ Cell n) (ob : obey pins q)
    (spec : ∀ s, free s = decide (¬ occupied pins s))
    (hw : W i = weight n i) (hr : R (q i) = radius n (q i))
    (v : oneRowDom pins free scale W R row col b menu gap domMask i = true) :
    let sl := row i + col (q i) + (∑ j ∈ menu i, (b j).grant i (q i)) -
      scale * (weight n i * radius n (q i))
    0 ≤ sl ∧ (sl ≤ gap → (domMask[i.val]?.getD 0).testBit (finProdFinEquiv (q i)).val = true) := by
  have t := List.all_eq_true.mp v (finProdFinEquiv (q i)) (List.mem_finRange _)
  simp only [Equiv.symm_apply_apply, permit pins q ob free spec i, Bool.not_true,
    Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hw, hr] at t
  refine ⟨t.1, fun hle => ?_⟩
  rcases t.2 with hgt | hbit
  · omega
  · exact hbit

theorem account_dom {n m : ℕ} [NeZero n] (q : Label n ≃ Cell n) (scale : ℤ) (positive : 0 < scale)
    (pins : Array (Option (Cell n))) (ob : obey pins q)
    (b : Fin m → Band n) (menu : Label n → Finset (Fin m))
    (diverse : Function.Injective fun j => (b j).d)
    (bounded : ∀ j, (b j).d ≤ n * n)
    (valid : ∀ j, (b j).accurate pins scale)
    (verify : ∀ j, (b j).verify = true)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (threshold : ℕ) (domMask : Array ℕ)
    (slack_ok : ∀ i,
      let sl := row i + col (q i) + (∑ j ∈ menu i, (b j).grant i (q i)) -
        scale * (weight n i * radius n (q i))
      0 ≤ sl ∧ (sl ≤ (∑ i, row i) + (∑ s, col s) +
          (∑ j, ((b j).X.margin + (b j).Y.margin + scale * parityCharge n (b j).d)) -
          scale * (∑ d ∈ range (n * n + 1), parityCharge n d) - scale * (4 * (threshold : ℤ)) →
        (domMask[i.val]?.getD 0).testBit (finProdFinEquiv (q i)).val = true))
    (high : threshold ≤ siteScore q) :
    ∀ i : Label n, (domMask[i.val]?.getD 0).testBit (finProdFinEquiv (q i)).val = true := by
  let sl (i : Label n) : ℤ :=
    row i + col (q i) + (∑ j ∈ menu i, (b j).grant i (q i)) -
      scale * (weight n i * radius n (q i))
  let mapD : Fin m ↪ ℕ := ⟨fun j => (b j).d, diverse⟩
  let diff (d) := penalty n q d - parityCharge n d
  have nn (d) : 0 ≤ diff d := sub_nonneg.mpr (parity_le n d q (group_card _ _))
  have sub : univ.map mapD ⊆ range (n * n + 1) := by
    intro d hd
    obtain ⟨j, _, rfl⟩ := mem_map.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (bounded j))
  have small : (∑ j, diff (mapD j)) ≤ ∑ d ∈ range (n * n + 1), diff d := by
    rw [← sum_map]
    exact sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => nn d)
  have menu_le (i : Label n) :
      (∑ j ∈ menu i, (b j).grant i (q i)) ≤ ∑ j, (b j).grant i (q i) := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    unfold Band.grant
    split <;> positivity
  have sum_sl_le : (∑ i, sl i) ≤
      (∑ i, row i) + (∑ s, col s) + (∑ j, ∑ i, (b j).grant i (q i)) -
      scale * (∑ i, weight n i * radius n (q i)) := by
    have h1 : (∑ i, sl i) ≤ ∑ i, (row i + col (q i) + (∑ j, (b j).grant i (q i)) -
        scale * (weight n i * radius n (q i))) := by
      apply sum_le_sum
      intro i _
      dsimp only [sl]
      have := menu_le i
      linarith only [this]
    simp only [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp q col, ← mul_sum] at h1
    rw [sum_comm (s := univ) (t := univ) (f := fun i j => (b j).grant i (q i))] at h1
    exact h1
  have paid (j) : (∑ i, (b j).grant i (q i)) ≤
      ((b j).X.margin + (b j).Y.margin + scale * parityCharge n (b j).d) +
      scale * diff (mapD j) := by
    have u := Band.paid _ (valid j) q ob (verify j)
    rw [show mapD j = (b j).d from rfl]
    unfold diff; linarith only [u]
  have bill := sum_le_sum (s := univ) (fun j _ => paid j)
  rw [sum_add_distrib, ← mul_sum] at bill
  have full := mul_le_mul_of_nonneg_left small positive.le
  unfold diff at full bill
  simp only [sum_sub_distrib] at full bill
  have score_id : 4 * (siteScore q : ℤ) ≤
      (∑ i, weight n i * radius n (q i)) - ∑ d ∈ range (n * n + 1), penalty n q d := by
    have h := ordered_eq n q (fun d _ => group_card _ _)
    have e (a b : Cell n) :
        (coord n a.1 - coord n b.1) ^ 2 + (coord n a.2 - coord n b.2) ^ 2 = 4 * dst a b := by
      unfold coord dst; ring
    simp only [e, mul_left_comm _ (4 : ℤ), ← mul_sum] at h
    have hnn : 0 ≤ ∑ i : Label n, ∑ j : Label n,
        (Nat.gcd (i.val + 1) (j.val + 1) : ℤ) * dst (q i) (q j) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold dst; positivity
    rw [as_nat]
    omega
  have sum_sl_bound : (∑ i, sl i) ≤
      (∑ i, row i) + (∑ s, col s) +
      (∑ j, ((b j).X.margin + (b j).Y.margin + scale * parityCharge n (b j).d)) -
      scale * (∑ d ∈ range (n * n + 1), parityCharge n d) - scale * (4 * (threshold : ℤ)) := by
    have hmul : scale * (4 * (threshold : ℤ)) ≤
        scale * ((∑ i, weight n i * radius n (q i)) - ∑ d ∈ range (n * n + 1), penalty n q d) :=
      mul_le_mul_of_nonneg_left (le_trans (by omega) score_id) positive.le
    linarith only [sum_sl_le, bill, full, hmul]
  intro i
  have hle : sl i ≤ ∑ a, sl a := single_le_sum (fun a _ => (slack_ok a).1) (mem_univ i)
  exact (slack_ok i).2 (hle.trans sum_sl_bound)

/-! ## Non-separable 2D Band Structures: Band0, Band2, Band3 -/

structure Band0 (n : ℕ) where
  d : ℕ
  rate : ℤ
  Z0 : ℤ
  Z1 : ℤ
  frozen : Finset (Label n)

structure Band2 (n : ℕ) where
  d : ℕ
  rate : ℤ
  Z0 : ℤ
  Z1 : ℤ
  a : Label n
  b : Label n
  frozen : Finset (Label n)
  rA : ℕ × ℕ
  rB : ℕ × ℕ
  margin : ℤ

structure Band3 (n : ℕ) where
  d : ℕ
  rate : ℤ
  Z0 : ℤ
  Z1 : ℤ
  a : Label n
  b : Label n
  c : Label n
  frozen : Finset (Label n)
  rA : ℕ × ℕ
  rB : ℕ × ℕ
  rC : ℕ × ℕ
  potAB : Matrix
  margin : ℤ

inductive AnyBand (n : ℕ) where
  | b0 (x : Band0 n)
  | b1 (x : Band n)
  | b2 (x : Band2 n)
  | b3 (x : Band3 n)

namespace AnyBand
variable {n : ℕ} [NeZero n]

def d : AnyBand n → ℕ
  | .b0 x => x.d
  | .b1 x => x.d
  | .b2 x => x.d
  | .b3 x => x.d

def margin : AnyBand n → ℤ
  | .b0 x => -x.rate * (x.Z0 ^ 2 + x.Z1 ^ 2)
  | .b1 x => x.X.margin + x.Y.margin
  | .b2 x => x.margin
  | .b3 x => x.margin

def grant (ab : AnyBand n) (i : Label n) (s : Cell n) : ℤ :=
  match ab with
  | .b0 _ => 0
  | .b1 b => b.grant i s
  | .b2 b =>
    let idx := n * s.1.val + s.2.val
    (if i = b.a then (pget b.rA idx : ℤ) else 0) +
    (if i = b.b then (pget b.rB idx : ℤ) else 0)
  | .b3 b =>
    let idx := n * s.1.val + s.2.val
    (if i = b.a then (pget b.rA idx : ℤ) else 0) +
    (if i = b.b then (pget b.rB idx : ℤ) else 0) +
    (if i = b.c then (pget b.rC idx : ℤ) else 0)

omit [NeZero n] in
theorem grant_nonneg (ab : AnyBand n) (i : Label n) (s : Cell n) : 0 ≤ ab.grant i s := by
  cases ab with
  | b0 _ => exact le_rfl
  | b1 b => unfold grant Band.grant; dsimp only; split <;> positivity
  | b2 b => unfold grant; dsimp only; split_ifs <;> positivity
  | b3 b => unfold grant; dsimp only; split_ifs <;> positivity

def frozenSum (pins : Array (Option (Cell n))) (fr : Finset (Label n)) (axis : Cell n → Fin n) : ℤ :=
  ∑ i ∈ fr, coord n (axis ((seat pins i).getD (0, 0)))

def accurate (ab : AnyBand n) (pins : Array (Option (Cell n))) (scale : ℤ) : Prop :=
  match ab with
  | .b0 b =>
    b.rate = scale * (b.d.totient : ℤ) ∧ 1 < n * n / b.d ∧
    group n b.d = b.frozen ∧
    (∀ i ∈ b.frozen, (seat pins i).isSome = true) ∧
    b.Z0 = frozenSum pins b.frozen x ∧ b.Z1 = frozenSum pins b.frozen y
  | .b1 b => b.accurate pins scale
  | .b2 b =>
    b.rate = scale * (b.d.totient : ℤ) ∧ 1 < n * n / b.d ∧
    group n b.d = {b.a, b.b} ∪ b.frozen ∧ b.a ≠ b.b ∧
    b.a ∉ b.frozen ∧ b.b ∉ b.frozen ∧
    (∀ i ∈ b.frozen, (seat pins i).isSome = true) ∧
    b.Z0 = frozenSum pins b.frozen x ∧ b.Z1 = frozenSum pins b.frozen y
  | .b3 b =>
    b.rate = scale * (b.d.totient : ℤ) ∧ 1 < n * n / b.d ∧
    group n b.d = {b.a, b.b, b.c} ∪ b.frozen ∧
    b.a ≠ b.b ∧ b.a ≠ b.c ∧ b.b ≠ b.c ∧
    b.a ∉ b.frozen ∧ b.b ∉ b.frozen ∧ b.c ∉ b.frozen ∧
    (∀ i ∈ b.frozen, (seat pins i).isSome = true) ∧
    b.Z0 = frozenSum pins b.frozen x ∧ b.Z1 = frozenSum pins b.frozen y

instance accurateDec (ab : AnyBand n) (pins : Array (Option (Cell n))) (scale : ℤ) :
    Decidable (ab.accurate pins scale) := by
  cases ab <;> unfold accurate <;> infer_instance

def verify2 (domL : Array (List ℕ)) (b : Band2 n) : Bool :=
  let dA := domL[b.a.val]?.getD []
  let dB := domL[b.b.val]?.getD []
  dA.all fun s =>
    let sx := s / n; let sy := s % n
    let va : ℤ := pget b.rA s
    dB.all fun t =>
      if s == t then true else
      let dx : ℤ := 2 * ((sx + t / n : ℕ) : ℤ) - 2 * ((n : ℤ) - 1) + b.Z0
      let dy : ℤ := 2 * ((sy + t % n : ℕ) : ℤ) - 2 * ((n : ℤ) - 1) + b.Z1
      decide (va + (pget b.rB t : ℤ) ≤ b.margin + b.rate * (dx * dx + dy * dy))

def verify3 (domL : Array (List ℕ)) (b : Band3 n) : Bool :=
  let dA := domL[b.a.val]?.getD []
  let dB := domL[b.b.val]?.getD []
  let dC := domL[b.c.val]?.getD []
  let stepAB := dA.all fun s =>
    let sx := s / n; let sy := s % n
    let va := pget b.rA s
    dB.all fun t =>
      if s == t then true else
      decide (va + pget b.rB t + 1 ≤ get b.potAB (sx + t / n) (sy + t % n))
  let lastC := (List.range (2 * n - 1)).all fun px =>
    (List.range (2 * n - 1)).all fun py =>
      match get b.potAB px py with
      | 0 => true
      | pv + 1 =>
        dC.all fun u =>
          let dx : ℤ := 2 * ((px + u / n : ℕ) : ℤ) - 3 * ((n : ℤ) - 1) + b.Z0
          let dy : ℤ := 2 * ((py + u % n : ℕ) : ℤ) - 3 * ((n : ℤ) - 1) + b.Z1
          decide ((pv : ℤ) + (pget b.rC u : ℤ) ≤ b.margin + b.rate * (dx * dx + dy * dy))
  stepAB && lastC

def verify (domL : Array (List ℕ)) : AnyBand n → Bool
  | .b0 _ => true
  | .b1 b => b.verify
  | .b2 b => verify2 domL b
  | .b3 b => verify3 domL b

private theorem cell_idx_div_mod (s : Cell n) :
    (n * s.1.val + s.2.val) / n = s.1.val ∧ (n * s.1.val + s.2.val) % n = s.2.val := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  exact ⟨by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt s.2.isLt, add_zero],
         by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt s.2.isLt]⟩

private theorem cell_idx_inj {s t : Cell n} (h : n * s.1.val + s.2.val = n * t.1.val + t.2.val) :
    s = t := by
  have hs := cell_idx_div_mod s
  have ht := cell_idx_div_mod t
  exact Prod.ext (Fin.ext (by rw [← hs.1, h, ht.1])) (Fin.ext (by rw [← hs.2, h, ht.2]))

private theorem frozen_eq {pins : Array (Option (Cell n))} {fr : Finset (Label n)}
    {q : Label n ≃ Cell n} (ok : obey pins q)
    (hfr : ∀ i ∈ fr, (seat pins i).isSome = true) (axis : Cell n → Fin n) :
    (∑ i ∈ fr, coord n (axis (q i))) = frozenSum pins fr axis := by
  apply sum_congr rfl
  intro i hi
  have ht := hfr i hi
  cases hs : seat pins i with
  | none => simp [hs] at ht
  | some s => simp [ok i s hs]

theorem paid (ab : AnyBand n) (domL : Array (List ℕ)) {pins : Array (Option (Cell n))} {scale : ℤ}
    (acc : ab.accurate pins scale) (q : Label n ≃ Cell n) (ok : obey pins q)
    (inDom : ∀ i : Label n, n * (q i).1.val + (q i).2.val ∈ domL[i.val]?.getD [])
    (ver : ab.verify domL = true) :
    (∑ i, ab.grant i (q i)) ≤ ab.margin + scale * penalty n q ab.d := by
  cases ab with
  | b0 b =>
    rcases acc with ⟨hrate, hmany, hgrp, hfr, hZ0, hZ1⟩
    simp only [grant, sum_const_zero, margin, d, penalty, if_pos hmany, hgrp]
    have hfx : (∑ i ∈ b.frozen, coord n (q i).1) = b.Z0 := (frozen_eq ok hfr x).trans hZ0.symm
    have hfy : (∑ i ∈ b.frozen, coord n (q i).2) = b.Z1 := (frozen_eq ok hfr y).trans hZ1.symm
    rw [hfx, hfy, ← mul_assoc, ← hrate]
    linarith only []
  | b1 b =>
    exact Band.paid b acc q ok ver
  | b2 b =>
    rcases acc with ⟨hrate, hmany, hgrp, hab, haf, hbf, hfr, hZ0, hZ1⟩
    have hsum : (∑ i, (AnyBand.b2 b).grant i (q i)) =
        (pget b.rA (n * (q b.a).1.val + (q b.a).2.val) : ℤ) +
        (pget b.rB (n * (q b.b).1.val + (q b.b).2.val) : ℤ) := by
      simp only [grant, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    have hne_idx : (n * (q b.a).1.val + (q b.a).2.val == n * (q b.b).1.val + (q b.b).2.val) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      exact hab (q.injective (cell_idx_inj heq))
    have hv := List.all_eq_true.mp (List.all_eq_true.mp ver _ (inDom b.a)) _ (inDom b.b)
    rw [hne_idx] at hv
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hv
    have hda := cell_idx_div_mod (q b.a)
    have hdb := cell_idx_div_mod (q b.b)
    rw [hda.1, hda.2, hdb.1, hdb.2] at hv
    have hdisj : Disjoint ({b.a, b.b} : Finset (Label n)) b.frozen := by
      simp [Finset.disjoint_insert_left, haf, hbf]
    have hfx : (∑ i ∈ b.frozen, coord n (q i).1) = b.Z0 := (frozen_eq ok hfr x).trans hZ0.symm
    have hfy : (∑ i ∈ b.frozen, coord n (q i).2) = b.Z1 := (frozen_eq ok hfr y).trans hZ1.symm
    have hpx : (∑ i ∈ group n b.d, coord n (q i).1) =
        2 * (((q b.a).1.val + (q b.b).1.val : ℕ) : ℤ) - 2 * ((n : ℤ) - 1) + b.Z0 := by
      rw [hgrp, sum_union hdisj, sum_pair hab, hfx]
      simp only [coord]; push_cast; ring
    have hpy : (∑ i ∈ group n b.d, coord n (q i).2) =
        2 * (((q b.a).2.val + (q b.b).2.val : ℕ) : ℤ) - 2 * ((n : ℤ) - 1) + b.Z1 := by
      rw [hgrp, sum_union hdisj, sum_pair hab, hfy]
      simp only [coord]; push_cast; ring
    rw [hsum, margin, d, penalty, if_pos hmany, hpx, hpy, ← mul_assoc, ← hrate]
    have hsq : ∀ z : ℤ, z ^ 2 = z * z := fun z => by ring
    rw [hsq, hsq]
    exact hv
  | b3 b =>
    rcases acc with ⟨hrate, hmany, hgrp, hab, hac, hbc, haf, hbf, hcf, hfr, hZ0, hZ1⟩
    obtain ⟨hstep, hlast⟩ := Bool.and_eq_true_iff.mp ver
    have hsum : (∑ i, (AnyBand.b3 b).grant i (q i)) =
        (pget b.rA (n * (q b.a).1.val + (q b.a).2.val) : ℤ) +
        (pget b.rB (n * (q b.b).1.val + (q b.b).2.val) : ℤ) +
        (pget b.rC (n * (q b.c).1.val + (q b.c).2.val) : ℤ) := by
      simp only [grant, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    have hne_idx : (n * (q b.a).1.val + (q b.a).2.val == n * (q b.b).1.val + (q b.b).2.val) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      exact hab (q.injective (cell_idx_inj heq))
    have hs := List.all_eq_true.mp (List.all_eq_true.mp hstep _ (inDom b.a)) _ (inDom b.b)
    rw [hne_idx] at hs
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hs
    have hda := cell_idx_div_mod (q b.a)
    have hdb := cell_idx_div_mod (q b.b)
    rw [hda.1, hda.2, hdb.1, hdb.2] at hs
    set px : ℕ := (q b.a).1.val + (q b.b).1.val
    set py : ℕ := (q b.a).2.val + (q b.b).2.val
    have hpx_lt : px < 2 * n - 1 := by have := (q b.a).1.isLt; have := (q b.b).1.isLt; omega
    have hpy_lt : py < 2 * n - 1 := by have := (q b.a).2.isLt; have := (q b.b).2.isLt; omega
    have hl := List.all_eq_true.mp (List.all_eq_true.mp hlast px (List.mem_range.mpr hpx_lt))
      py (List.mem_range.mpr hpy_lt)
    cases hpot : get b.potAB px py with
    | zero => omega
    | succ pv =>
      rw [hpot] at hl
      have hpu := of_decide_eq_true (List.all_eq_true.mp hl _ (inDom b.c))
      have hdc := cell_idx_div_mod (q b.c)
      rw [hdc.1, hdc.2] at hpu
      have hle_ab : (pget b.rA (n * (q b.a).1.val + (q b.a).2.val) : ℤ) +
          (pget b.rB (n * (q b.b).1.val + (q b.b).2.val) : ℤ) ≤ (pv : ℤ) := by omega
      have hdisj : Disjoint ({b.a, b.b, b.c} : Finset (Label n)) b.frozen := by
        simp [Finset.disjoint_insert_left, haf, hbf, hcf]
      have hbc_mem : b.b ∉ ({b.c} : Finset (Label n)) := by simp [hbc]
      have habc_mem : b.a ∉ ({b.b, b.c} : Finset (Label n)) := by simp [hab, hac]
      have hfx : (∑ i ∈ b.frozen, coord n (q i).1) = b.Z0 := (frozen_eq ok hfr x).trans hZ0.symm
      have hfy : (∑ i ∈ b.frozen, coord n (q i).2) = b.Z1 := (frozen_eq ok hfr y).trans hZ1.symm
      have hgx : (∑ i ∈ group n b.d, coord n (q i).1) =
          2 * ((px + (q b.c).1.val : ℕ) : ℤ) - 3 * ((n : ℤ) - 1) + b.Z0 := by
        rw [hgrp, sum_union hdisj, sum_insert habc_mem, sum_insert hbc_mem, sum_singleton, hfx]
        simp only [coord, px]; push_cast; ring
      have hgy : (∑ i ∈ group n b.d, coord n (q i).2) =
          2 * ((py + (q b.c).2.val : ℕ) : ℤ) - 3 * ((n : ℤ) - 1) + b.Z1 := by
        rw [hgrp, sum_union hdisj, sum_insert habc_mem, sum_insert hbc_mem, sum_singleton, hfy]
        simp only [coord, py]; push_cast; ring
      rw [hsum, margin, d, penalty, if_pos hmany, hgx, hgy, ← mul_assoc, ← hrate]
      have hsq : ∀ z : ℤ, z ^ 2 = z * z := fun z => by ring
      rw [hsq, hsq]
      linarith only [hle_ab, hpu]

end AnyBand

/-! ## Unified Stage-2 Checker & Account Theorem -/

def oneRowAny {n m : ℕ} [NeZero n] (domL : Array (List ℕ))
    (scale : ℤ) (W : Label n → ℤ) (R : Cell n → ℤ)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (b : Fin m → AnyBand n) (menu : Label n → Finset (Fin m)) (i : Label n) : Bool :=
  let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  (domL[i.val]?.getD []).all fun z =>
    if hz : z < n * n then
      let s : Cell n := (⟨z / n, (Nat.div_lt_iff_lt_mul hn).mpr hz⟩, ⟨z % n, Nat.mod_lt _ hn⟩)
      decide (scale * (W i * R s) ≤ row i + col s + ∑ j ∈ menu i, (b j).grant i s)
    else false

theorem oneRowAny_sound {n m : ℕ} [NeZero n] (domL : Array (List ℕ))
    (scale : ℤ) (W : Label n → ℤ) (R : Cell n → ℤ)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (b : Fin m → AnyBand n) (menu : Label n → Finset (Fin m)) (i : Label n)
    (q : Label n ≃ Cell n)
    (inDom : n * (q i).1.val + (q i).2.val ∈ domL[i.val]?.getD [])
    (hw : W i = weight n i) (hr : R (q i) = radius n (q i))
    (v : oneRowAny domL scale W R row col b menu i = true) :
    scale * (weight n i * radius n (q i)) ≤
      row i + col (q i) + ∑ j ∈ menu i, (b j).grant i (q i) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hz : n * (q i).1.val + (q i).2.val < n * n := by
    have h1 := (q i).1.isLt; have h2 := (q i).2.isLt
    nlinarith
  have t := List.all_eq_true.mp v _ inDom
  simp only [hz, ↓reduceDIte, decide_eq_true_eq] at t
  have hdiv := AnyBand.cell_idx_div_mod (q i)
  have heq : ((⟨(n * (q i).1.val + (q i).2.val) / n, (Nat.div_lt_iff_lt_mul hn).mpr hz⟩,
               ⟨(n * (q i).1.val + (q i).2.val) % n, Nat.mod_lt _ hn⟩) : Cell n) = q i :=
    Prod.ext (Fin.ext hdiv.1) (Fin.ext hdiv.2)
  simpa only [heq, hw, hr] using t

theorem account_any {n m : ℕ} [NeZero n] (q : Label n ≃ Cell n) (scale : ℤ) (positive : 0 < scale)
    (pins : Array (Option (Cell n))) (ob : obey pins q)
    (domL : Array (List ℕ))
    (inDom : ∀ i : Label n, n * (q i).1.val + (q i).2.val ∈ domL[i.val]?.getD [])
    (b : Fin m → AnyBand n) (menu : Label n → Finset (Fin m))
    (diverse : Function.Injective fun j => (b j).d)
    (bounded : ∀ j, (b j).d ≤ n * n)
    (valid : ∀ j, (b j).accurate pins scale)
    (verify : ∀ j, (b j).verify domL = true)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (feas : ∀ i, scale * (weight n i * radius n (q i)) ≤
      row i + col (q i) + ∑ j ∈ menu i, (b j).grant i (q i))
    (cap : ℕ)
    (total :
      (∑ i, row i) + (∑ s, col s) +
        (∑ j, ((b j).margin + scale * parityCharge n (b j).d)) -
        scale * (∑ d ∈ range (n * n + 1), parityCharge n d) < scale * (4 * ((cap : ℤ) + 1))) :
    siteScore q ≤ cap := by
  let mapD : Fin m ↪ ℕ := ⟨fun j => (b j).d, diverse⟩
  let diff (d) := penalty n q d - parityCharge n d
  have nn (d) : 0 ≤ diff d := sub_nonneg.mpr (parity_le n d q (group_card _ _))
  have sub : univ.map mapD ⊆ range (n * n + 1) := by
    intro d hd
    obtain ⟨j, _, rfl⟩ := mem_map.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (bounded j))
  have small : (∑ j, diff (mapD j)) ≤ ∑ d ∈ range (n * n + 1), diff d := by
    rw [← sum_map]
    exact sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => nn d)
  have allowed (i) : scale * (weight n i * radius n (q i)) ≤
      row i + col (q i) + ∑ j, (b j).grant i (q i) := by
    apply le_trans (feas i)
    apply add_le_add_right
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    exact (b j).grant_nonneg i (q i)
  have all := sum_le_sum (s := univ) (fun i _ => allowed i)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, Equiv.sum_comp q col, sum_comm] at all
  have paid (j) : (∑ i, (b j).grant i (q i)) ≤
      ((b j).margin + scale * parityCharge n (b j).d) + scale * diff (mapD j) := by
    have u := AnyBand.paid (b j) domL (valid j) q ob inDom (verify j)
    rw [show mapD j = (b j).d from rfl]
    unfold diff; linarith only [u]
  have bill := sum_le_sum (s := univ) (fun j _ => paid j)
  rw [sum_add_distrib, ← mul_sum] at bill
  have full := mul_le_mul_of_nonneg_left small positive.le
  unfold diff at full bill
  simp only [sum_sub_distrib] at full bill
  have lt : (∑ i, weight n i * radius n (q i)) - ∑ d ∈ range (n * n + 1), penalty n q d <
      4 * ((cap : ℤ) + 1) := by
    apply lt_of_mul_lt_mul_left _ positive.le
    linarith only [all, bill, full, total]
  apply place_deduction q cap (fun _ => 0) (fun _ => 0) (-4 * ((cap : ℤ) + 1) + 1)
  · simp only [zero_add, zero_sub, sum_neg_distrib]; omega
  · simp only [sum_const_zero]; omega

end NinePriceLedger.Pack2D
