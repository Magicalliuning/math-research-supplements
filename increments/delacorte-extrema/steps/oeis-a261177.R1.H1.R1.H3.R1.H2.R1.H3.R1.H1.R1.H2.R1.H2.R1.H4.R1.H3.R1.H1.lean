import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
/- Side eight. @Magicalliuning, AI-assisted. The problem is due to
Al Zimmermann. Pavlovsky reported the value 137617 in 2015. Centered
moments follow @thehalvo, with prior coordinate pricing by @damred.
Integer prefix-price checks on all seats of the physical grid below. -/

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
set_option maxHeartbeats 4000000 in
private theorem table : ∀ d : Fin (64+1), mass 8 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 65 : ℤ) := by
  apply all_fin; decide +kernel
private theorem wcheck (i : I) : W i = weight 8 i := (checkRec i).trans (sum_weight table i).symm
private theorem rcheck : ∀ s : S, R s = radius 8 s := by decide +kernel
end TileEight.Pack.Common

namespace TileEight.Pack.D750b7401fb90
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[22921,23561,23761,24617,23881,26353,20705,26557,25232,26899,20081,24360,19721,26253,28999,27565,19721,30866,20705,31769,21859,26667,18937,38184,25545,26707,16233,31521,20617,54488,21225,30743,26105,24585,26828,52920,22921,25313,25889,37888,22921,40256,22921,30167,32838,24201,22921,56840,20705,30745,26001,30335,22921,37592,26683,33658,26557,25481,22921,69384,22921,25705,35224,30983]
private noncomputable def cols : Array ℤ := #[0,(-259),(-7481),(-10601),(-10601),(-7513),0,0,0,(-10601),(-15689),(-17961),(-17961),(-15689),(-10581),0,(-7513),(-15689),(-19849),(-21641),(-21641),(-19849),(-15689),0,(-10601),(-17961),(-21641),(-22665),(-22665),(-21641),(-17961),(-10601),(-10601),(-17961),(-21641),(-22665),(-22665),(-21641),(-17961),(-10601),(-7513),(-15689),(-19849),(-21641),(-21641),(-19849),(-15689),(-7314),(-532),(-10425),(-15689),(-17961),(-17961),(-15689),(-10527),0,0,0,(-7433),(-10601),(-10601),(-7465),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (6,7),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,4,(-22),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(8, 13581374865850368),(9, 147574516028081807680)],#[(1, 0),(8, 13581374865850368),(10, 22387963905880366674187487920335313760158016)],64⟩,⟨#[(6, 1134689387520),(9, 4435593027794512355808)],#[(1, 0),(6, 1134689387520),(10, 669698157422676817303522139287435434940416480)],480⟩⟩,
  ⟨7,12,(-59),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(11, 125203846486712938463232),(10, 623993630359993358467072),(13, 16243683642556193897623095345152),(9, 4249427441951661237708),(8, 14669913711490157515),(11, 125203846486712938463232),(8, 13889206803926900928)],#[(1, 0),(11, 125203846486712938463232),(12, 197751452275874716641685308976117101899374001218256896),(14, 225618799827505948971990279307488244821863128810513201423269158697022187932039766002626985984),(14, 76141715224920943032569934772491335607796560897078874320837097538286282102894695345775612744998829160544308602046466687436),(14, 24779236476073082957918630848570146024814318490540531557607345633958497393387463552680811757381887827061608831021845339029145342307143227225404674523799),(14, 7852853504318179904010852401548724386453192353164084064225249104894512916934649340835130600905693289372609765212055087910838668913362760469318702313284771580201613992158238792860311),(14, 2550314594731625609126903538530259366421905043143360558847705550721991191493704177205018060853097342889924217466051206423764927348889624607212669794614626548569553903810074923428110747550094426980052012078318423)],11351⟩,⟨#[(11, 125203846486712938463232),(10, 1158110481025793666547712),(11, 72958885777547430967495),(10, 756317227598101319647872),(8, 12292012965950958250),(11, 125203846486712938463232),(9, 1776078955546593607872)],#[(1, 0),(11, 125203846486712938463232),(12, 366906026613787756604784881482688065514731850909220864),(13, 14878517288950975769276254434537198687785747751413306108623511884962978723285936431303),(13, 60889436638619789782523204717215511835654763442576356285371787416362440817318554531894612829904574690381883302727),(13, 166572884710694824084337301993969651720213283148879547990921920595719341476597696905358427097949552420345871202089910406185193028915005891569),(13, 412414489315869748808194238838766332842971902758629919566897812369237495941983297532321982365399249233508905037684934708529635297940800310377827864953107882607794856945),(13, 1130600761191130421253155878293989026050511174751305702989575567582280764690219039203161076423715508857532195964000382496507654719389239847294700184824170333856492588965683684670781514253976872113)],7241⟩⟩,
  ⟨8,8,(-30),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(4, 3422552268),(10, 1077765898859957100883968),(8, 14106305377139265949),(11, 245834189018915439781086772),(6, 254640021074387)],#[(1, 0),(4, 3422552268),(10, 1289143297770469453738662062743825534748614668),(11, 3863433743246765510622204021644895157576130109399270405317142794619431081),(12, 384350452999204690646173944038293459901119286239976475849217704589955329132719104369416374112162675070685),(12, 7588794731118210237961905216219023827808971034568032583482551827869267466098443495962888938118720986471126326043467261536981468912)],2726⟩,⟨#[(6, 194339225471020),(11, 35729196258856429126672),(9, 2902024116501177607482),(11, 205919120943697834554381642),(9, 1959399104287246768340)],#[(1, 0),(6, 194339225471020),(11, 1010672475219105192985638304284040183374940308540),(11, 1236832066379258713673926322535813932990727700505143400964471738992457078),(12, 240847901725794478233406291114260775860472855643249526879502214311356583543572693176963327377200384969408),(12, 5232845402640615635387909121576624798134675725881741389586968105185419672356127671225724409293771456068885551862124515984393587604)],3040⟩⟩,
  ⟨9,12,(-33),(-23),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(9, 6350094807515398144),(9, 3581453172274718048388),(13, 17353071374815243569060156669952),(10, 586256307798835903741289)],#[(1, 0),(9, 6350094807515398144),(10, 541801163762401403506783711496057082591187076),(13, 112264193184252911078399642406960792704009185377852587272527642254854579014614696493188),(14, 79610997807229693022802334184613986104442235974031494313971589904512537772574453327838523519451319957921002341316740727277)],8001⟩,⟨#[(9, 4783151099960234496),(10, 655758057762004138983538),(13, 601561035710510222986318768),(10, 451153731178573391675952)],#[(1, 0),(9, 4783151099960234496),(10, 774674316145212738545571886227697470606273650),(13, 8428006817588703831184792802836022328360284063851272665749658486612901320190202762274),(13, 35222778894504447093068070376562271654520116941761976708258129126505245503572752637818267986548312450698227897938)],6760⟩⟩,
  ⟨10,8,(-16),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(9, 3056791246136068413708),(10, 1001985237005552165322752),(9, 2512695028948760928528)],#[(1, 0),(9, 3056791246136068413708),(11, 26935447634810469625732128401562063373862609379596),(11, 5009572135652300565907837638787408714247156770282181633284613392389169692)],1388⟩,⟨#[(8, 16921713658839493322),(9, 831195606226642706720),(9, 2804708428787455394064)],#[(1, 0),(8, 16921713658839493322),(10, 452004610714313680529080358287783092986325482),(10, 1034355228052465683090215095001825036986240132531211726375088843514)],794⟩⟩,
  ⟨11,20,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(11, 139379020328428881248256),(8, 16204198715714494688),(7, 425536972664832),(1, 0),(7, 42881729957996108)],#[(1, 0),(11, 139379020328428881248256),(12, 84001315931704578651947526513276194921242457935184096),(12, 1624821783000191680793092236420184162175660910671646986285487776568308285047008),(12, 31428624091859358022236812855940577167064526399554802437005228316112502641675625032542722203270701646048),(12, 813752333616617970088274490521830443026119967908232729712259234875762989611490750627685499815298044928745821545915148907036852524)],2296⟩,⟨#[(11, 139380173249933622312960),(8, 10850860998957504150),(7, 425536972664832),(7, 41660859193917514),(6, 186230497610410)],#[(1, 0),(11, 139380173249933622312960),(12, 56307868532175231878138390056179386632158592569925782),(12, 1089152591669809626236181952554564085338593135677509592581179181126163357458582),(12, 31428624091924559091709368108760938025006209919536569974317702454389274363526120140167283880621292912864),(12, 721668553788714106560437979688094778722493736283702414049859533792020088720530118273740973114222662287797120928606460402276409610)],2294⟩⟩,
  ⟨12,8,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-72)⟩,⟨#[],#[(1, 0)],(-200)⟩⟩,
  ⟨13,24,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(12, 9371573764353881320194048),(9, 2476701012542131140860),(8, 8106620066763669616),(5, 567472570896)],#[(1, 0),(12, 9371573764353881320194048),(12, 100476463064389487897734270290517164468837310224122108),(12, 2754240007251713471088936368149018755487756808611223127895199345805226205692268),(12, 55515041419305668799961742348376098598880259586381866462714246443126367433505426981198701483024983507324)],2492⟩,⟨#[(12, 9371573764353881320194048),(8, 16921713658839493354),(8, 8111141258578137200),(7, 41660859193918026)],#[(1, 0),(12, 9371573764353881320194048),(12, 87752446363671485166553855413078699945127814233759978),(12, 2508121730154107019655487945748973628725220808348150024005774958311700310368602),(12, 58875478951924454699695559748122670149897350414751184112304679613930574358296586341725431450488232362404)],2532⟩⟩,
  ⟨14,12,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(10, 55448582804277215760),(10, 55448530028008440336),(10, 55448530028008440336)],#[(1, 0),(10, 55448582804277215760),(11, 535741196883821966529057778271080181695120416),(11, 80958920693012111054141775824515787870386915457479950252859770963504)],576⟩,⟨#[(11, 6647318754576245105784),(11, 6647318754578124567672),(11, 10632248031169445274798)],#[(1, 0),(11, 6647318754576245105784),(12, 8224962608874558444826383452318408689870002809072),(12, 254526950767434339519051114450050697112773616684883893849752086066748476830)],1240⟩⟩,
  ⟨15,16,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(8, 18156006974846518),(8, 10688238184405437130)],#[(1, 0),(8, 18156006974846518),(9, 12625761907356659961829660854437506351360)],202⟩,⟨#[(8, 18061448970916884),(8, 13147766530903149258)],#[(1, 0),(8, 18061448970916884),(9, 15523794391794164927709730023075049258206)],202⟩⟩,
  ⟨16,16,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(10, 74075559064987501504),(10, 74075559065205605312),(10, 74075559065205605312)],#[(1, 0),(10, 74075559064987501504),(11, 715018494298865855555020141598579060358121344),(12, 113188673800467036767736947626232819148863269152707312062228558057979775808)],960⟩,⟨#[(11, 157211298683400752780673024),(11, 157073538362611892050067456),(11, 157073538362611892050067456)],#[(1, 0),(11, 157211298683400752780673024),(12, 778020846727231058769908149952607882261830245460213760),(12, 22570196834151894180669446841944772053414782310138242227390387688836261466079232)],1040⟩⟩,
  ⟨17,32,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(12, 9371573764353881320194048),(9, 8086241774198292480),(1, 0)],#[(1, 0),(12, 9371573764353881320194048),(12, 181280452208457074507441725528370212677439127814144),(12, 3506473908259513316103989788270126636132532729189715275020341447503772385280)],2496⟩,⟨#[(12, 9371573764353881320194048),(9, 8086241774198292480),(8, 45211918144675840)],#[(1, 0),(12, 9371573764353881320194048),(12, 181280452208457074507441725528370212677439127814144),(12, 3506473915003614748866489578175382699567388448678616329437923598493885923328)],2656⟩⟩,
  ⟨18,12,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(10, 680352923012946840552000)],#[(1, 0),(10, 680352923012946840552000)],(-12)⟩,⟨#[(10, 340121067231160094491584)],#[(1, 0),(10, 340121067231160094491584)],(-12)⟩⟩,
  ⟨19,36,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(11, 125203846486712938463232),(9, 5198299699832045568),(4, 3423387852)],#[(1, 0),(11, 125203846486712938463232),(11, 18921839128762831334699574602058017286242238464),(11, 44290095403263729664513559850094075572423005826590035915446789480996876)],1960⟩,⟨#[(11, 125203846486712938463232),(9, 5198299699832045568),(6, 141575552239648)],#[(1, 0),(11, 125203846486712938463232),(11, 18921839128762831334699574602058017286242238464),(11, 113341275267587494377099685917233050299437520604337723580189581910605856)],1980⟩⟩,
  ⟨20,16,(-9),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(11, 58037884074469040800138496)],#[(1, 0),(11, 58037884074469040800138496)],(-16)⟩,⟨#[(10, 907137230683929120736000)],#[(1, 0),(10, 907137230683929120736000)],(-16)⟩⟩,
  ⟨21,24,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(13, 116092304215324080575355456)],#[(1, 0),(13, 116092304215324080575355456)],(-216)⟩,⟨#[(11, 174127826240381456412181632)],#[(1, 0),(11, 174127826240381456412181632)],(-24)⟩⟩,
  ⟨22,20,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(8, 1777500674871296),(8, 11551821005140826784)],#[(1, 0),(8, 1777500674871296),(9, 13638954245423771833641637140840547737760)],160⟩,⟨#[(8, 22606648951459840),(8, 11551821005140807840)],#[(1, 0),(8, 22606648951459840),(9, 13651249604384782305465994752504606351520)],160⟩⟩,
  ⟨23,44,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(12, 10505310763236855068166496),(10, 548532904633618636865536)],#[(1, 0),(12, 10505310763236855068166496),(12, 173848606649675273776149258403268720133765424272509280)],2864⟩,⟨#[(12, 10278637172059112097906688),(10, 738392620739792076800)],#[(1, 0),(12, 10278637172059112097906688),(12, 198827038130943117390330525536359783204790955868160)],2864⟩⟩,
  ⟨24,16,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-64)⟩⟩,
  ⟨25,40,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(9, 2893580387215294464),(9, 2954361359961681903936)],#[(1, 0),(9, 2893580387215294464),(10, 446669097569439674263757221279967977385984320)],320⟩,⟨#[(9, 2893580387215294464),(9, 2954361359961681903936)],#[(1, 0),(9, 2893580387215294464),(10, 446669097569439674263757221279967977385984320)],320⟩⟩,
  ⟨26,24,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(8, 11928329999380496),(8, 12704760101934765760)],#[(1, 0),(8, 11928329999380496),(9, 15008734110156996521535759034588753715408)],192⟩,⟨#[(8, 27127978741751808),(8, 13862185206168969408)],#[(1, 0),(8, 27127978741751808),(9, 16381499525261738766559193703005527621824)],192⟩⟩,
  ⟨27,36,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(13, 43542585993231559794629520)],#[(1, 0),(13, 43542585993231559794629520)],0⟩,⟨#[(13, 12836050445556909529851053998224)],#[(1, 0),(13, 12836050445556909529851053998224)],0⟩⟩,
  ⟨28,24,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(10, 776517801332613322899552),(10, 889964952687739416969408)],#[(1, 0),(10, 776517801332613322899552),(11, 32215509135214610819760422274448347178133008810272)],849⟩,⟨#[(10, 680796402214737398464608),(10, 794243553480803050684608)],#[(1, 0),(10, 680796402214737398464608),(11, 28514275872917011702499755436915470852378230915360)],768⟩⟩,
  ⟨29,56,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(11, 118122607674441702966624),(10, 718242607397940431814976)],#[(1, 0),(11, 118122607674441702966624),(12, 227681546895512308605109175631511603538570396325906080)],1984⟩,⟨#[(11, 118124913517450916659200),(9, 2958402210320745693504)],#[(1, 0),(11, 118124913517450916659200),(12, 119901642151972298613788722559081631739841941639528768)],1984⟩⟩,
  ⟨31,60,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(11, 103947434114337907410064),(10, 718224250725859286434400)],#[(1, 0),(11, 103947434114337907410064),(12, 227664003879364677009218581955568724025228390460950256)],1776⟩,⟨#[(11, 103948010575090277941248),(9, 4581429710230864978416)],#[(1, 0),(11, 103948010575090277941248),(12, 185749596280870238284056165762889570482704409842614768)],1776⟩⟩,
  ⟨32,32,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(10, 1050589066199760262660111),(10, 1050589066048027658027023)],#[(1, 0),(10, 1050589066199760262660111),(11, 40622344828326161228874564606810065070780661659678)],904⟩,⟨#[(11, 9461208424960571440568),(11, 9461208423534642298296)],#[(1, 0),(11, 9461208424960571440568),(12, 11702207725461158862746654208329165662342277659504)],1464⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,4,(-22),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(8, 13581374865850368),(9, 147574516028081807680)],#[(1, 0),(8, 13581374865850368),(10, 22387963905880366674187487920335313760158016)],64⟩,⟨#[(6, 1134689387520),(9, 4435593027794512355808)],#[(1, 0),(6, 1134689387520),(10, 669698157422676817303522139287435434940416480)],480⟩⟩)
private noncomputable def test := oneRow pins free more 2 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (6,7)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7))  :
    siteScore q ≤ 137617 := by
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
        2 * (∑ d ∈ range (64+1), parityCharge 8 d) < 2 * (4*((137617:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,53,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 2 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D750b7401fb90

namespace TileEight.Pack.D1f4ecd90bd45
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,320,420,848,480,1692,(-1148),1768,1072,1948,(-1476),12180,(-1640),1644,3044,2240,(-1640),3964,(-1148),4614,(-272),1836,(-2032),19092,1296,1984,(-3392),4172,(-1224),27244,(-920),3936,1584,776,1900,26460,0,1220,1444,5550,0,20128,0,3636,4912,608,0,28420,(-1148),3878,1436,3720,0,18796,1828,5428,1792,1248,0,34692,0,1360,17612,3872]
private noncomputable def cols : Array ℤ := #[0,11368,7712,6176,6176,7712,0,0,0,6176,3632,2480,2480,3632,6192,0,7728,3632,1536,640,640,1536,3632,0,6176,2480,640,128,128,640,2480,6176,6176,2480,640,128,128,640,2480,6176,7720,3632,1536,640,640,1536,3632,7832,11248,6248,3632,2480,2480,3632,6176,11304,0,0,7720,6184,6184,7720,11400,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 39 || !([55] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,2,(-22),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(7, 142120535602184),(8, 576469617791758504)],#[(1, 0),(7, 142120535602184),(9, 687226476123984853000647426798258364592)],40⟩,⟨#[(5, 9152774400),(8, 16201928359508236512)],#[(1, 0),(5, 9152774400),(8, 1167799107152085702535196496343656672)],224⟩⟩,
  ⟨7,6,(-59),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(10, 1006330296447294873608),(9, 2883319626187224961024),(12, 64852073188120941966289829888),(9, 2587592986984185917720),(7, 59039406664726640),(10, 1006330296447294873632),(7, 36452658751477856)],#[(1, 0),(10, 1006330296447294873608),(11, 7138028972603990370105576246060150540527382249480),(13, 55617301792600763275988985244381409443848997829671222069718222150051413373750529032200),(13, 148224524819011079385855626555849286436237994358947496561469039023556821531003739357625895657668490888873883205920),(13, 376663006521045356661670193126765271835333138934066129405879300494447556450718284433684041322708439640096107085110851674372741759193124307344),(13, 932572437145982667531553264937489998916873378901357142499188846891893030205765172136578731246569361953542237404040947701670906733356314285390606762515638807069544546736),(13, 2345441499947291035796104250923898390066510674809983111000112983128717224676858010767680340266023540395333111038216835913697180015943466798439596238506177848317723342638142835398108523818466017808)],5890⟩,⟨#[(10, 997097908406494003200),(9, 4657671741559583834112),(10, 286456547812780982384),(9, 2883323545368557412664),(7, 63543006292097136),(10, 997097908406494003200),(6, 214404767419392)],#[(1, 0),(10, 997097908406494003200),(11, 11524586555435647022073658386721286514241709998080),(11, 1741546485138510940038934838268063737932466778184229340773847902692737136),(12, 114284413273630736839287436678248529222887187714576615086591008446854463582637094090170759781595684569512),(12, 2513916851919148590060099772425847687527388368853147803080045205604086712829774474818917677913760626514795276501163428993811579416),(12, 48626225773875190237405551633775723544197395878147088120177001643928103353448191385957856242282577487646556469005126983068420494395731169222831787614896664),(12, 989207007906374901116427764465320672382449520924829754275749173616305000653053550709894683037139097683175589415450576498951499781617606549742484902436428121053567210138748363178520)],3234⟩⟩,
  ⟨8,4,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(6, 2775503177224),(10, 633397195868659184222208),(8, 13305964470336487488),(10, 907561933844304554361480),(10, 1077733053196907757699864),(9, 2439444825447361187984)],#[(1, 0),(6, 2775503177224),(10, 747859719861050454963748542713849285431189512),(10, 1185985722916206960676736270391048670114196638547078752522488504392),(11, 776353302346585930233126313652356085935196876084719990448912643209475280987260469328749212205776),(12, 6500057963467159522647490356767793279759058053029782477160809494093888644129418370530754363774244709698145555574660430351169062376),(12, 139559584852594699697231608402827476108181829597521754283566806621696552233764934530837827865226918536833953484317690988387228426209128621866758147667035768)],2432⟩,⟨#[(6, 1117509453824),(10, 212390181155191144992),(9, 1330189379489207775488),(10, 791787805699381738076942),(10, 784697381234644160864968),(8, 9252821356843673840)],#[(1, 0),(6, 1117509453824),(10, 250746068194471701973411613605046992306720),(10, 237480310236222744207872496790844598869749981191367850424575787808),(11, 424739954258680167685237171390519311851235844966658878633062366649288799245458605157178078819886),(12, 4003057746568006060326969184386493519588315413732296638641863906042980711523214672309867325504569662242525519692729886331993483510),(12, 84135938935707315442265892309563578133658128730542668070204249830037581780203993093266609056365924597036280346109037117171215019761058384517734702919018982)],2390⟩⟩,
  ⟨9,6,(-33),(-23),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(8, 56462810864457736),(8, 16753602340547199056),(12, 68103291106397993448654405632),(9, 2736323521347296690424)],#[(1, 0),(8, 56462810864457736),(9, 19808280457247238065291407087342333317208),(12, 27160229207443208570869064582419235058763036522002458422129969634758126664679512),(13, 152129893971116062362702835384359007354401583459955882448648468252423888023567881196144077039757588451277962936656)],4146⟩,⟨#[(8, 49733730850353152),(8, 16780659465607184392),(12, 4875410525759841162267096),(9, 2365804216127548686600)],#[(1, 0),(8, 49733730850353152),(9, 19804300566795638703749280541816479903752),(12, 1681219410199184796979163995818719692289426507291997476924478666288832692685280),(12, 68364179869085810811884906676195203906877949693145090041164053971564445320353582144932062288467462032104)],3418⟩⟩,
  ⟨10,4,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(8, 9404642499630239882),(7, 35151661618169114),(5, 1056970916186),(8, 10563360051774392986)],#[(1, 0),(8, 9404642499630239882),(8, 1000871851763491296332455616903293604),(8, 83388767143727427216043399650637383791655343636137150),(9, 2668514915062534904717369326381462316189588793583801897513616340154365911940440)],384⟩,⟨#[(8, 10272860878634255502),(8, 15153711146579923130),(5, 436153614668),(8, 11106615552920006810)],#[(1, 0),(8, 10272860878634255502),(9, 30003779132278469224746299623235843685704),(9, 286182409874353971057370983419839653594079005541053161973076),(10, 1007305157704486469261578362837437795134042639404340944628041252263870769509958364410350)],518⟩⟩,
  ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(10, 1117155016952689664008),(7, 59004220128375912),(6, 2792410483208),(4, 2290647176),(6, 179221213219888)],#[(1, 0),(10, 1117155016952689664008),(11, 2386899373773228136252889165093363963097715409008),(11, 360698041820151077075480686608897609855014132884891443025332350639784056),(11, 58681034690743980706348779195954943641011562046807885189786031094647715560283047648537027412096),(11, 12021327633397175697748588946722312326998277290582725916852518574398636698296640224619683916483198515360966925384646832)],1190⟩,⟨#[(10, 1107922628911888793600),(7, 59004220128375912),(6, 3350619950080),(4, 2290092168),(6, 214405585308720)],#[(1, 0),(10, 1107922628911888793600),(11, 2386810127215013010280844484778713481721331925096),(11, 360684561846817501755583353101354100039677314312680172739091798834626664),(11, 58678997654767646220262510750266534262850510578414219253535394954198361178983284311830843981936),(11, 12651759882919604618382062461622914611046789653059346273325547990092793267562354733772084072096333655938593989243109536)],1190⟩⟩,
  ⟨12,4,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩,
  ⟨13,12,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 78547696144966135824392),(8, 10416826558999203984),(7, 45390588774983760),(4, 2155872392)],#[(1, 0),(11, 78547696144966135824392),(11, 3301854914285015587737037601123859482059754193048),(11, 775166926769870512575256399992372431715744778492305438262972945405493480),(11, 121313801746069107091326166207161575649698860654768941716438740101384676104791910360547464773872)],1296⟩,⟨#[(11, 74415337101272803147776),(1, 0),(7, 45390588774983760),(5, 567472570640)],#[(1, 0),(11, 74415337101272803147776),(11, 11245327799631893354500944295319981006476247040),(11, 277904065348170703989956864285963266708217990636836936514134509004914768),(11, 50343450418192820433545168236353344002394622715182414494714047759152048045627686610395520467040)],1152⟩⟩,
  ⟨14,6,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(9, 721424775200780608),(9, 434604530271924544),(9, 433193299545829696)],#[(1, 0),(9, 721424775200780608),(10, 54530384481707233937297822709749880808064),(10, 64378114993602317942738727356967852846496663871733553892844480)],360⟩,⟨#[(9, 434042685203112440),(9, 434042685228302840),(9, 434042686276878840)],#[(1, 0),(9, 434042685203112440),(10, 32731066170866895357255856745292263023600),(11, 40479460355944707915513038360684527273473219951556205678691917661672)],504⟩⟩,
  ⟨15,8,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(7, 9218602007793728),(7, 9219404999430208)],#[(1, 0),(7, 9218602007793728),(8, 167459209457259542897716675460751488)],80⟩,⟨#[(6, 2208567528464),(6, 176497386194488)],#[(1, 0),(6, 2208567528464),(7, 12855712444159726520683424265288)],56⟩⟩,
  ⟨16,8,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(10, 37037779532669977120),(10, 37037779532669977120),(10, 36983736337141531168)],#[(1, 0),(10, 37037779532669977120),(11, 357509247149473512413434133938843535093466176),(11, 54025269953748286867315592069893311490503733820598793093839066236512)],544⟩,⟨#[(10, 642758819160343772692480),(10, 642758819160343772692480),(10, 642758819160343772692480)],#[(1, 0),(10, 642758819160343772692480),(11, 24856594233278963104727499824767993338702050951168),(11, 5634414411846485847125813377120636418893890256920595071683965781643689984)],544⟩⟩,
  ⟨17,16,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 75005921282813901914120),(8, 70079542436886536),(7, 390075558276104)],#[(1, 0),(11, 75005921282813901914120),(11, 11335663921040331909640345426628480625817944080),(11, 1712997115664108948508962899313984031144172400621275169857392183623704)],1384⟩,⟨#[(11, 74415337101272803147776),(8, 67818912035696640),(7, 354614143887360)],#[(1, 0),(11, 74415337101272803147776),(11, 11246373785404202458117127670418111319074897920),(11, 1699503968647736667241517601035269648215719408734691740916888958369792)],1360⟩⟩,
  ⟨18,6,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(9, 2658926908849413759264)],#[(1, 0),(9, 2658926908849413759264)],(-6)⟩,⟨#[(9, 1329030264442023199200)],#[(1, 0),(9, 1329030264442023199200)],(-6)⟩⟩,
  ⟨19,18,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(10, 1006330296447294873608),(8, 42951771464177672),(5, 292075094544)],#[(1, 0),(10, 1006330296447294873608),(11, 9728702816447797062962365686540340702631133200),(11, 29090631952215115055373691785534625803844147427791427843632217362006048)],1022⟩,⟨#[(10, 997097908406494003200),(7, 425536972664832),(5, 566952985104)],#[(1, 0),(10, 997097908406494003200),(10, 1177293166324097057686118008379535992389632),(10, 27743711506088377984511593830997112670138876189575159952247210000)],958⟩⟩,
  ⟨20,8,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(9, 3139407508844274876800),(9, 3139407508844274876800)],#[(1, 0),(9, 3139407508844274876800),(10, 948506329264246272622848507561449210126074624)],332⟩,⟨#[(9, 1846765907185420566912),(9, 1847342790150189056384)],#[(1, 0),(9, 1846765907185420566912),(10, 557992654194079112434870820176534542528086784)],192⟩⟩,
  ⟨21,12,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(12, 907248010319954245192992)],#[(1, 0),(12, 907248010319954245192992)],(-108)⟩,⟨#[(10, 680352923012946840552000)],#[(1, 0),(10, 680352923012946840552000)],(-12)⟩⟩,
  ⟨22,10,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(7, 177317893249032),(7, 40674508524885072)],#[(1, 0),(7, 177317893249032),(8, 376125924470365294759112739586080856)],80⟩,⟨#[(7, 177040850948096),(7, 40709692896972872)],#[(1, 0),(7, 177040850948096),(8, 376125288159475768432197444001359944)],72⟩⟩,
  ⟨23,22,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(11, 83866126425067180229832),(9, 2293457843635911565312)],#[(1, 0),(11, 83866126425067180229832),(11, 5678758978814196611727444272582836641270504408264)],1472⟩,⟨#[(11, 83275542243526081413120),(9, 6061578495927164928)],#[(1, 0),(11, 83275542243526081413120),(11, 12585595194114880446570436426781061900539166720)],1464⟩⟩,
  ⟨24,8,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩,
  ⟨25,20,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(8, 22694471911100416),(8, 11551733182181167264)],#[(1, 0),(8, 22694471911100416),(9, 13651275545547244722826475965456652034208)],160⟩,⟨#[(8, 22694471911100416),(8, 11551733182181167264)],#[(1, 0),(8, 22694471911100416),(9, 13651275545547244722826475965456652034208)],160⟩⟩,
  ⟨26,12,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(7, 212781471897608),(7, 49752351401842784)],#[(1, 0),(7, 212781471897608),(8, 459691363455630240437738063541604456)],96⟩,⟨#[(7, 212504429598720),(7, 49717167029752920)],#[(1, 0),(7, 212504429598720),(8, 459690727144740714110822767956887640)],88⟩⟩,
  ⟨27,18,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(12, 340342610634921182629320)],#[(1, 0),(12, 340342610634921182629320)],0⟩,⟨#[(12, 50145073179075055379212664904)],#[(1, 0),(12, 50145073179075055379212664904)],0⟩⟩,
  ⟨28,12,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(9, 3993158850671548563504),(9, 3993155469660408250416)],#[(1, 0),(9, 3993158850671548563504),(10, 1205482868038875258618383670224372487300366432)],480⟩,⟨#[(9, 4139292220933944664064),(9, 4139285446817010966528)],#[(1, 0),(9, 4139292220933944664064),(10, 1249997160996356507440434327419286770287689728)],448⟩⟩,
  ⟨29,28,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(11, 60834209866573585957576),(9, 3103092170299032060080)],#[(1, 0),(11, 60834209866573585957576),(11, 7685824957310220090561687492983614516445365355384)],1048⟩,⟨#[(11, 60243049224280183767040),(8, 12745310090768212144)],#[(1, 0),(11, 60243049224280183767040),(11, 4030196599148221626903182706050732975962460192944)],1040⟩⟩,
  ⟨31,30,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(10, 840255635830501761632),(9, 3102947492161004876112)],#[(1, 0),(10, 840255635830501761632),(11, 7684753911478074619681230150948714624938015802288)],944⟩,⟨#[(10, 831050269387465113600),(9, 2438864705507454726408)],#[(1, 0),(10, 831050269387465113600),(11, 6039672234567086505067916092764516047005599842568)],936⟩⟩,
  ⟨32,16,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(9, 3992580694463729369104),(9, 3992580703259822391312)],#[(1, 0),(9, 3992580694463729369104),(10, 1205439226721471750684448531069782818776170528)],448⟩,⟨#[(9, 1157438339272630768),(9, 1157438332830179824)],#[(1, 0),(9, 1157438339272630768),(10, 87282676731291792796094425119290171491296)],496⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,2,(-22),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(7, 142120535602184),(8, 576469617791758504)],#[(1, 0),(7, 142120535602184),(9, 687226476123984853000647426798258364592)],40⟩,⟨#[(5, 9152774400),(8, 16201928359508236512)],#[(1, 0),(5, 9152774400),(8, 1167799107152085702535196496343656672)],224⟩⟩)
private noncomputable def test := oneRow pins free more 1 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7)) (m39 : ([55] : List ℕ).contains (ix (q 39)) = false) :
    siteScore q ≤ 137593 := by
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
        1 * (∑ d ∈ range (64+1), parityCharge 8 d) < 1 * (4*((137593:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,53,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e39 : i = 39
    · subst i; unfold more; rw [m39]; decide +kernel
    simp [more,e39]
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D1f4ecd90bd45

namespace TileEight.Pack.Df4dce386f14b
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[184488,189608,191208,198056,192168,211626,166380,212838,202807,215910,161132,194880,158508,191680,233141,223283,158508,223224,166380,256592,175982,215020,152236,305472,205480,215340,133482,191541,176874,435904,179178,247370,210538,197420,215334,423360,184488,205292,208872,276908,184488,322048,184488,242551,262506,194348,184488,454720,166380,246393,208938,244151,184488,300736,214182,310208,213672,204968,184488,555072,184488,205864,281792,248781]
private noncomputable def cols : Array ℤ := #[0,0,(-60906),(-85738),(-85738),(-60789),(-3972),0,0,(-85738),(-126632),(-144808),(-144808),(-126632),(-85738),0,(-60650),(-126632),(-159912),(-174248),(-174248),(-159912),(-126632),0,(-85738),(-144808),(-174248),(-182440),(-182440),(-174248),(-144808),(-85738),(-85738),(-144808),(-174248),(-182440),(-182440),(-174248),(-144808),(-85738),(-60906),(-126632),(-159912),(-174248),(-174248),(-159912),(-126632),(-60906),(-3935),(-85738),(-126632),(-144808),(-144808),(-126632),(-85416),0,0,0,(-60906),(-85738),(-85738),(-60789),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (6,7),none,some (0,1),none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,32,(-10),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(11, 77380697190558204334965248),(15, 7383528967820502133368700495206)],#[(1, 0),(11, 77380697190558204334965248),(15, 842823556659518826040492749376936021620350969900694613989707179878)],25958⟩,⟨#[(11, 58118046646975377795051904),(12, 60923578879385548378167314765)],#[(1, 0),(11, 58118046646975377795051904),(13, 21660492131218436046095169726964904722541893355014071610061)],3595⟩⟩,
  ⟨7,96,(-59),(-47),#[6,13,20,27,34,48],{41,55,62},(3, 5380372916045704068256906679127931908412667429806070263222),⟨#[(14, 266134666391075811905506344960),(14, 4293194602965270750495116074418176),(16, 269531044561062007809791439704206213120),(16, 244238717522552141369170642975196053504),(11, 242205602142050266163320386),(14, 466127730250265380861943934320640)],#[(1, 0),(14, 266134666391075811905506344960),(15, 22291375897882740230643454835811308253108305443391487660872181940224),(17, 19215659262716382598155305062489646869006197962780961060375408640184340991644486646296350344914755597008205774848),(17, 21948616663781353892188541784274628735153480596230463591812575437239963013736529096715024450584845745603389359595770292750094235662657028653917667328),(17, 14795094577197157097593244676410739114457083512847466228255898645793529659174116445022414756600090874943841238090314198778973734557363895032846191059721520918796558143419275524190504514),(18, 43803105283379603555827576314728367961971971749915696981034973060008727813011025835219905950931134661356836956411010900766111928218750763119879266332063516982090472955642155693014975059794420333293033638930236093863179791200939935298)],143263⟩,⟨#[(14, 266134666391075811905506344960),(15, 669380509534752694943053285378719744),(14, 129960662393203768079658517193),(15, 1279575141790316511831791793730617344),(11, 242205602142050266163320386),(14, 266134666391075811905506344960)],#[(1, 0),(14, 266134666391075811905506344960),(15, 27153990257301707194931754508128161731855147680740790544089095274496),(16, 2309941383454163942846899650855329611357198940146144921665062249583031607441361718984806978148644663263945),(17, 9373922456577369987195554356516995964308939679080308729742387655208459485167710178108936127301755225644515505843820425281780258692687063857385833161),(17, 6437776787872185516497214535582072982463737906829040080801521024975576553386003434221536123042256316634362012538039552716037057896166745829996074115797440450317953599060744486501091595),(17, 4278636568562315459079175414374881961588252960375286714208951381421403626611458218141371277469410391660785718552070868022777643006623006093464888779761995239651012489503436851816519515701105515691054867453576966611011851)],91713⟩⟩,
  ⟨8,64,(-42),(-38),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(10, 371892485156999139328),(13, 14743287023991929905437834510336),(13, 5831486812819987794036657950786),(14, 2247369721211674565902016699146946),(12, 17413992351142433618149771923)],#[(1, 0),(10, 371892485156999139328),(13, 36502610664774436205764270231822746966133248596942259257344),(14, 264481329601893204221304529172282225188830973838534896129336154588534937640601904690150608962),(15, 41699652002441347093589905937494952263434842431182771977839573779235145765187542163988380323461576705949471640486599104913022923524),(15, 1790394947641229912754940744811407630690367246218628706532951512698152357378900387274919672136518759171730231967059712382654943016267005329150340350939944551562647)],19980⟩,⟨#[(10, 295774896054927622144),(14, 42577883727456348626901328179),(13, 6358939955999928361380385452735),(14, 3508443825591750406470724151686133),(13, 6465416097562486717090913276650)],#[(1, 0),(10, 295774896054927622144),(14, 13493469965889450432703556458476537997040229036039301030195),(14, 81745333879971014190772687138844399010659808620349001347138433862988143122234543702649123826),(15, 36928720266346448466909180289930150855584010091080652598965446960716536220344217581780109385917567844580769747586466580838414018535),(15, 1784799400424761545334549863869979500432586268816967542708541803634252594740693770372228093668368658225443863889023196155587813706963209627391766674125564672539345)],27711⟩⟩,
  ⟨9,96,(-21),(-21),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(12, 13541445063360137452007424),(13, 3803416056533620696395652333210),(16, 973583824713286458128883244899712),(13, 9508772325926911050322236413184)],#[(1, 0),(12, 13541445063360137452007424),(14, 154293044207769686757305228551894727981176831746117961132498586),(16, 215045023943209609525889668005437021925410240179202313387914120614344501844978532134984068376781080345626),(16, 3907680892415360577135564786542916902786232261840693406563254711311474584459848526369190307458426121072207643396250687645166141626467078426)],54765⟩,⟨#[(12, 10570351358027826364932096),(12, 4448850098477348408771109862),(16, 1338672626992378904221001751518336),(13, 11410248250290375123374306235509)],#[(1, 0),(12, 10570351358027826364932096),(13, 1411742918666457682165288873519251501760987685580753372134),(16, 32232912495949093092325770496044155344526980287127188477712310490564384155977366434614871736299374829670),(17, 943971070759403099571065863384690879402115955093195137000206901062716035518757477267458265812998293675115127376349596450060918665843858042946516187)],66500⟩⟩,
  ⟨10,64,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(12, 38424812069506544425603704770),(12, 64666347769939715920677045402),(9, 2363502612852317880576),(12, 45769018266898416370231535934)],#[(1, 0),(12, 38424812069506544425603704770),(13, 32670758836426766825006862660634303851841924729593086577756),(13, 84774693139553872460888607364493526076357297800664787039731226144131003295610909199708),(14, 80206024115715101375583954048494745383814970644231344602739482483045148813713481952189966680425964202019802638218940552858)],7951⟩,⟨#[(12, 43376570084591985151902492866),(13, 12071200041853798145770487769728),(9, 2368105282892543885568),(12, 45776876284725911464167860542)],#[(1, 0),(12, 43376570084591985151902492866),(13, 43632313486542647374872842116976122297258837930891630105410),(13, 111914662183382890814021457335085407040709062672098680059716564835070916278297623548994),(14, 98242526473527487752652730130509774510291691887824171092717381077298717152595696157794139852846347305693717324971150155136)],9739⟩⟩,
  ⟨11,160,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(14, 295847645333147128100146872320),(11, 193522578490527054113015040),(1, 0),(9, 3548701424818948604288),(10, 683048346040464835152450)],#[(1, 0),(14, 295847645333147128100146872320),(15, 2107078153029460039298688348952289807446299549070348625830238684416),(15, 85473244333298688712502346799117769415309043247606359108712494300023874055752271861867179145102592),(15, 4506989570392106844924947012480817122807717259534032536426635193996318805915983414399795462715125046097350436148111881442091271808),(15, 246312803340418745932228437976750714898674756785771134543053743405606991444072285533622973920739981448557480037024747345583717655121511141811650315761656954620098)],17888⟩,⟨#[(14, 295847645333147128100146872320),(11, 193522578490527054113015040),(10, 1105577413525120153600),(8, 17723072964971591157),(10, 683048346040464835152450)],#[(1, 0),(14, 295847645333147128100146872320),(15, 2107078153029460039298688348952289807446299549070348625830238684416),(15, 85473244361026276655625337027726574661271873423170839615583999107837675444545118991669692595111168),(15, 4130609835823967463522640318392120265284224564600077453623717606554738865399822960710216306612961297854104826016351418673784260085),(15, 231045027454369352355452841578476317353241569897902596857821178049558909369613127732007496104996533871788649853959634361088294712708679307472804215330918224267319)],18707⟩⟩,
  ⟨12,64,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-576)⟩,⟨#[],#[(1, 0)],(-1600)⟩⟩,
  ⟨13,192,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(15, 19884428749829292638048396181504),(11, 270931674450342133741651712),(10, 886308479305954099200),(9, 2365803952279050649856)],#[(1, 0),(15, 19884428749829292638048396181504),(15, 2949640766253672881183856984157709973885752762669517813129876014848),(15, 119651644409573390702096218633815459812360836745811470339079311678002020008692808502839488964134656),(15, 5546835901297679259071520017433722535479984834943415851112991951741040997132596857205391372634076192324657344385010096978184308736)],19646⟩,⟨#[(15, 19884428749829292638048396181504),(11, 270931609886737883274413824),(10, 886308479305954099200),(7, 66379747646339829)],#[(1, 0),(15, 19884428749829292638048396181504),(15, 2949640766253672881183856984157709973885752762669517813129876014848),(15, 119651644409573390702096218633815459812360836745811470339079311678002020008692808502839488964134656),(15, 5170456165604775285701825315719545579613250861394673759180306836394081080841223744888676197050372684424111181893591197246891329397)],19507⟩⟩,
  ⟨14,96,(-26),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(14, 88101717169319821425247237715456),(14, 88101717169319821425247237715456)],#[(1, 0),(14, 88101717169319821425247237715456),(15, 914914495159446950046066460028252996672487134659757933559352945664)],278⟩,⟨#[(15, 1412576216772854748566246834293),(14, 37141815273118043512086819182)],#[(1, 0),(15, 1412576216772854748566246834293),(15, 96420973821432565451040590616734073942410081550981374741410275)],2677⟩⟩,
  ⟨15,128,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(11, 38742322318107673152192768),(11, 154780302289279567382184960)],#[(1, 0),(11, 38742322318107673152192768),(12, 479068584679453957427853942071419589282056922909902080)],1280⟩,⟨#[(11, 17726952140035890796013685),(11, 154772776017697493885125632)],#[(1, 0),(11, 17726952140035890796013685),(12, 427049796827978688481990225287196023716499041758434421)],1141⟩⟩,
  ⟨16,128,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 154780290761263141978380800),(13, 154780290761753747032906240),(13, 154780290761753747032906240)],#[(1, 0),(13, 154780290761263141978380800),(14, 3138934026658878372301748420981683453446924304608403665920),(15, 1043026080171698533798516169058072669060294203251710295731633555527357842549548017374692658688)],6656⟩,⟨#[(14, 2693577296285852049302150245777408),(13, 19776989675667411097254084214784),(13, 19776989675667411097254084214784)],#[(1, 0),(14, 2693577296285852049302150245777408),(15, 27128569728771777447660741812193065914830750666336331562942300422144),(15, 1633610810956449095872343806707661184285373882493517321429757961935440701478786409168327725394427904)],8499⟩⟩,
  ⟨17,256,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(15, 19884428749829292638048396181504),(12, 17826563222596805982937088),(1, 0)],#[(1, 0),(15, 19884428749829292638048396181504),(15, 806612864135433906648266224665353551248163575827549169695784960),(15, 32720105003939009415814090469112958688273861204313909892124652201745836323917016650778442399744)],20348⟩,⟨#[(15, 19884428749829292638048396181504),(12, 17826563222579213796892672),(11, 108519817485036209172480)],#[(1, 0),(15, 19884428749829292638048396181504),(15, 806612864135433906648266224665353551248163575827549169695784960),(15, 32720105005270885113822084705568477407452109025536329064999695730602358215810725704785484251136)],21818⟩⟩,
  ⟨18,96,5,(-7),#[17],{35,53},(1, 18446744073709420543),⟨#[(15, 1308490183428503641147294253926318080)],#[(1, 0),(15, 1308490183428503641147294253926318080)],(-2400)⟩,⟨#[(13, 11409551771660361537144389374464)],#[(1, 0),(13, 11409551771660361537144389374464)],(-96)⟩⟩,
  ⟨19,288,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(14, 266134666391075811905506344960),(11, 108519825334982295810048),(1, 0)],#[(1, 0),(14, 266134666391075811905506344960),(14, 84341992423913785912722444072048882174313555360130442166272),(14, 26729044330154771878120868320164593916335568002742332907528172946736981701934873882624000)],14940⟩,⟨#[(14, 266134666391075811905506344960),(11, 108593648366471026178048),(7, 37444985850700098)],#[(1, 0),(14, 266134666391075811905506344960),(14, 84341992798081042426398537182797103415919899404258897788928),(14, 2127550619016729013825101727887051935425773942294512199830580639133847941266131985088118850)],15007⟩⟩,
  ⟨20,128,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(13, 9852145840431630780810586494976),(13, 9852419964361228397975951120384)],#[(1, 0),(13, 9852145840431630780810586494976),(14, 799293316931572143475535340107199639539482366866271104044904448)],3851⟩,⟨#[(13, 7606213086379198317136369949696),(13, 5071530893721313504218893522944)],#[(1, 0),(13, 7606213086379198317136369949696),(14, 514257838305854905484583185150131530890310540283878966867014656)],2944⟩⟩,
  ⟨21,192,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(16, 243398200049128528484232899645952)],#[(1, 0),(16, 243398200049128528484232899645952)],(-1728)⟩,⟨#[(14, 2920756116422057817850553076556800)],#[(1, 0),(14, 2920756116422057817850553076556800)],(-192)⟩⟩,
  ⟨22,160,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 366988128996471472128),(10, 1131374122261686057042878)],#[(1, 0),(10, 366988128996471472128),(11, 21891087461534508455695944518523147122242976084926)],958⟩,⟨#[(10, 366988128996471472128),(10, 1131374122261686057042878)],#[(1, 0),(10, 366988128996471472128),(11, 21891087461534508455695944518523147122242976084926)],958⟩⟩,
  ⟨23,352,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(15, 21786001367779088861919547703102),(13, 17585305311008739662796821086208)],#[(1, 0),(15, 21786001367779088861919547703102),(15, 11687613761998252551152066816622629164863833842979744826192566304574)],23292⟩,⟨#[(15, 22261370342864674887480811388928),(13, 1604992999198238129660608512)],#[(1, 0),(15, 22261370342864674887480811388928),(15, 903034443287131075258994684424764081938530015438072736053657600)],23292⟩⟩,
  ⟨24,128,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-512)⟩⟩,
  ⟨25,320,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(12, 6047581100233169872879616),(12, 49523646200710927816567294464)],#[(1, 0),(12, 6047581100233169872879616),(13, 15695628235335617757552155465313036005521482976307076663808)],2560⟩,⟨#[(12, 6047581100233171835813888),(12, 51786755335062454246034594421)],#[(1, 0),(12, 6047581100233171835813888),(13, 16412923708943471889539645589581371570407091912234614303349)],2677⟩⟩,
  ⟨26,192,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(11, 32925081638312208760832),(11, 183487429788063588888872126)],#[(1, 0),(11, 32925081638312208760832),(12, 454362992683579960668683244566590716872311050690356414)],1214⟩,⟨#[(11, 32925081638312208760832),(11, 183487429788063588888872126)],#[(1, 0),(11, 32925081638312208760832),(12, 454362992683579960668683244566590716872311050690356414)],1214⟩⟩,
  ⟨27,288,(-2),0,#[26],{53},(1, 18446744073642442751),⟨#[(16, 215337217110519894187615880640485917824)],#[(1, 0),(16, 215337217110519894187615880640485917824)],0⟩,⟨#[(16, 293098058855747145164104575442338447360)],#[(1, 0),(16, 293098058855747145164104575442338447360)],0⟩⟩,
  ⟨28,192,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(16, 60850942758580221297125876601600)],#[(1, 0),(16, 60850942758580221297125876601600)],0⟩,⟨#[(15, 31153781180226727460003805048892416)],#[(1, 0),(15, 31153781180226727460003805048892416)],0⟩⟩,
  ⟨29,448,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(13, 6175386646970833868223147933696),(13, 12043609223310774109685812300098)],#[(1, 0),(13, 6175386646970833868223147933696),(14, 739031437425877381234123052938360199516740433413885174727346498)],4864⟩,⟨#[(14, 251280292780046789547291279360),(12, 45856975665361639773206219074)],#[(1, 0),(14, 251280292780046789547291279360),(15, 3900617157006409349761123096638453753976651597728714469350567840066)],16062⟩⟩,
  ⟨31,480,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(13, 2689386191418199365878969008128),(13, 14262229892189908054019187675714)],#[(1, 0),(13, 2689386191418199365878969008128),(14, 687615697542380374509745633485125867399707692196975270190682690)],5760⟩,⟨#[(14, 221568371740306986261778759680),(13, 11573424126862062096938289862272)],#[(1, 0),(14, 221568371740306986261778759680),(15, 7691898225353036986649091728916172664318072036780264227413849740928)],15294⟩⟩,
  ⟨32,256,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 2682188519949334284255441595236352),(14, 2682188539293222137108982400663552)],#[(1, 0),(14, 2682188519949334284255441595236352),(15, 27852642154232078976712776182934820452133943105738614962691547299840)],8463⟩,⟨#[(13, 309530066882751684076869244),(13, 309531690394521597981464188)],#[(1, 0),(13, 309530066882751684076869244),(14, 6277868035433527211526545143346473167457376479195437083896)],5756⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,32,(-10),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(11, 77380697190558204334965248),(15, 7383528967820502133368700495206)],#[(1, 0),(11, 77380697190558204334965248),(15, 842823556659518826040492749376936021620350969900694613989707179878)],25958⟩,⟨#[(11, 58118046646975377795051904),(12, 60923578879385548378167314765)],#[(1, 0),(11, 58118046646975377795051904),(13, 21660492131218436046095169726964904722541893355014071610061)],3595⟩⟩)
private noncomputable def test := oneRow pins free more 16 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (6,7)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7))  :
    siteScore q ≤ 137610 := by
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
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,53,55,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 16 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Df4dce386f14b

namespace TileEight.Pack.D7bac572acedf
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[7732,8052,8152,8580,8212,9428,6600,9512,8868,9712,6272,12180,6108,8924,10764,10220,6108,10140,6600,11960,7192,9580,5716,19092,9044,9600,5124,9348,7240,27244,7400,11560,9328,8524,9660,26460,7732,8968,9260,13200,7732,20128,7732,11324,12648,8560,7732,28420,6600,11608,9168,11416,7732,18796,9588,19388,9556,8996,7732,34692,7732,9068,17612,11632]
private noncomputable def cols : Array ℤ := #[0,3584,(-16),(-1560),(-1560),0,3568,0,0,(-1544),(-4116),(-5252),(-5252),(-4116),(-1560),0,24,(-4116),(-6196),(-7092),(-7092),(-6196),(-4116),0,(-1560),(-5252),(-7092),(-7604),(-7604),(-7092),(-5252),(-1560),(-1560),(-5252),(-7092),(-7604),(-7604),(-7092),(-5252),(-1560),(-16),(-4116),(-6196),(-7092),(-7092),(-6196),(-4116),(-16),3536,(-1560),(-4116),(-5252),(-5252),(-4116),(-1560),0,0,0,(-16),(-1560),(-1560),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (6,7),none,some (7,6),none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,2,(-10),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(8, 2308094843924021352),(9, 2180541477189594462516)],#[(1, 0),(8, 2308094843924021352),(9, 22839536778938713211132676138954042599836)],308⟩,⟨#[(6, 109732119662360),(8, 64418756413901920)],#[(1, 0),(6, 109732119662360),(9, 2083658522544743022219833079834833139832)],280⟩⟩,
  ⟨7,6,(-45),(-37),#[6,13,20,27,34,48],{41,55,62},(3, 5380372916045704068256906679127931908412667429806070263222),⟨#[(10, 992481714386093568000),(9, 3549858291363818299392),(12, 65007193925148681732567187456),(11, 50213210005286532908976),(7, 56734827046515300),(10, 992481714386093568000)],#[(1, 0),(10, 992481714386093568000),(11, 8782888012407237625710885084758324962418222620672),(13, 56831595861891226718794385119502803748085355475346147824967876953392846613342833049600),(13, 140708216372829464416230532788372066061046019219402233032737185497651188913728655761307563831455681217873326475184),(13, 357681341303853480267333832618328626654918715746594153757506707599834830046156197797907197092669168733781289915778625738230974183018087712788),(13, 885576108028714398663232694330222853627090826461120902825838099611280528845229480781730813276058409936707990183996424049198821558683607225391428580776494902019045066772)],7590⟩,⟨#[(10, 992481714386093568000),(10, 936025490318048280977408),(10, 508096999233690198016),(10, 526471395236243227512),(7, 56734827046515300),(10, 992481714386093568000)],#[(1, 0),(10, 992481714386093568000),(11, 18104512568438136157313133122679274378412877864960),(12, 5734628151251364428062193073473871168937260200501302262002196801431420460711936),(12, 110923840740844793294690533065204143047640861079255842729824809516721360127184310166718817480561251926904),(12, 2416413767875221946658638525859592377944483793827800885099564043327577777069611526223392819750452130331661064401599055007178785756),(13, 205516464635067241244137829661915527804496473692857681880869915235838399509049342996447552549662129593897010392339319063012068500067905286370991036521825840504785798108)],4430⟩⟩,
  ⟨8,4,(-28),(-28),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(6, 2229906031616),(9, 4583454667365875195904),(9, 3363587273296710729900),(10, 1181727158741156541498152),(9, 3289655905009594794148)],#[(1, 0),(6, 2229906031616),(10, 692042474735698759657516919148936614633291776),(10, 1416568702941167619969720049931583486104919785402410039363089133740),(11, 970437044352287804727737514945452918748880909756706161769713146195666790697610688464891802493908),(12, 6001716926000939713748495169976735534568239841175363793185886115237989647880837978246639012058188946745822439853114674650263618680)],1832⟩,⟨#[(6, 2229973140480),(9, 3394464845755769184),(9, 2735171447564003283128),(10, 794252857776793025209000),(8, 16778380314641205368)],#[(1, 0),(6, 2229973140480),(9, 31308412138449834477316607787355267424),(10, 487847917567394546046457788768255359818309536899820855235355124248),(11, 505088319657370654509140105985857431831417887115006387920024959771947482609031102044837702436032),(11, 94618251105625678441038595995594933850675555602288639387119478859276300773972443893937490006454884784542281585054598456)],1560⟩⟩,
  ⟨9,6,(-21),(-21),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(8, 53071623939210240),(11, 13895745478568388560592),(11, 13903826700296446125816),(9, 2292737252823111082376)],#[(1, 0),(8, 53071623939210240),(11, 2099865686479320832956980277202991013152188112),(12, 332548723466955303892445598170404171481192958777936361949517298988623613384),(13, 9321017533204237458309528724538239391573896532946145817665178294818857520855062815882298399958535772767319592784)],4098⟩,⟨#[(8, 39508048495807488),(8, 13258800199527598168),(12, 5064558937054501413031368),(9, 2290719077240118800680)],#[(1, 0),(8, 39508048495807488),(9, 15706912385015005685411021079457756727384),(12, 1333829081940309838669971679985453263815968545212409333271623246821066371943968),(13, 16240026477470514203008982466088418585988214820606607924216914509277016969807856157009967495943377168877206802248)],4142⟩⟩,
  ⟨10,4,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(8, 8395963648836662388),(9, 4657387723952551362616),(5, 566936207376),(8, 10701858934454256788)],#[(1, 0),(8, 8395963648836662388),(10, 865020379711458605744491293458658182218035372),(10, 1047589646204346713699902666932350118648738385237241894123149127868),(10, 1524571605193557446764066749532593887658369230229129509025422267496375666138539608064336)],784⟩,⟨#[(8, 9548902814617465988),(8, 14463530105637967984),(6, 72585219997712),(8, 10681575143947648148)],#[(1, 0),(8, 9548902814617465988),(9, 28298707367264581102425479508034900314356),(9, 273612845506855043705828514597365412595234782523307330758916),(10, 964536054486111739715562147703777104801124420651795397141460959338072000928360866128280)],512⟩⟩,
  ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(10, 1103306434891488358400),(7, 56734827046515300),(6, 2233928386560),(6, 178714270763560),(6, 160804188981540)],#[(1, 0),(10, 1103306434891488358400),(11, 2295377028323616451921069502419295311616452657252),(11, 346867569424201772614622227458644604522444623445509353665506793767370852),(11, 73286583636194623245570665347773823751098983712962943009600578065781184122664481437801007693964),(11, 13913085748274265397648541820598102281137312100809289452726970356239021511286471263963016283040245976179908025073754288)],1186⟩,⟨#[(10, 1103306434891488358400),(7, 56734827046515300),(6, 4188138622720),(5, 566953001488),(6, 160804188981540)],#[(1, 0),(10, 1103306434891488358400),(11, 2295377028323616451921069502419295311616452657252),(11, 346867592472519636568515554604358528452270553521231258622029432717639780),(11, 60764923987232725923617094984083195542789804138883580328316932698231079594558405507856174514292),(11, 12020866041517178953182328925019443232191235546537323359685235276561530714666389631052603301085500573080522238726414488)],1190⟩⟩,
  ⟨12,4,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩,
  ⟨13,12,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 74120045010502253764608),(8, 9548757679082603652),(1, 0),(6, 178714134448680)],#[(1, 0),(11, 74120045010502253764608),(11, 3027020399726061177702315796807061411068972859524),(11, 457430389716128866875033078571650856957955044047772160019842259283574916),(11, 89994364653734987808854638654554638165396994550022517738127301149198071833225822049616540254380)],1224⟩,⟨#[(11, 74120045010502253764608),(8, 9548757679091254404),(7, 407781376470528),(5, 558354415888)],#[(1, 0),(11, 74120045010502253764608),(11, 3027020399726061177702315796807061411068972859524),(11, 457430425954206758443166141759736225636685266139483358242499923837943940),(11, 77472706997953271974878406953666141758024880039031704710698406090180681731832258816703167987860)],1292⟩⟩,
  ⟨14,6,(-12),(-16),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(9, 221361779935539274136),(9, 221361779929119867288)],#[(1, 0),(9, 221361779935539274136),(10, 66934966661833516634494352086871390615741232)],408⟩,⟨#[(10, 27724291505614603032),(10, 83226917505709376280)],#[(1, 0),(10, 27724291505614603032),(11, 803873132308295510348590970008831128656463408)],768⟩⟩,
  ⟨15,8,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(7, 36453234478424096),(7, 36170634019471392)],#[(1, 0),(7, 36453234478424096),(8, 667869374345480563155246591355412544)],96⟩,⟨#[(7, 141854314203136),(7, 36241002763653184)],#[(1, 0),(7, 141854314203136),(8, 334261755941135340578227210143944768)],64⟩⟩,
  ⟨16,8,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(10, 69342152479356760560),(10, 69342152479356760676),(10, 69342152487946687076)],#[(1, 0),(10, 69342152479356760560),(11, 669828697944157947786063724797615361791067220),(11, 101221650959511903321916241916995705236649587485025156027443974678200)],640⟩,⟨#[(9, 3250453059538350260224),(9, 3252401710802118131712),(9, 3252401710802118131712)],#[(1, 0),(9, 3250453059538350260224),(10, 982148319150350207707435533535930831637348352),(11, 3645848324248222998330290685442851599166176783217096557565560719327428608)],352⟩⟩,
  ⟨17,16,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 74120045010502253764608),(8, 66688596835101696),(7, 407806265470464)],#[(1, 0),(11, 74120045010502253764608),(11, 11201728717586137732355518792312926665703383040),(11, 1692757401570442787755644652550408529276555951316992075820667049566208)],1364⟩,⟨#[(11, 74120045010502253764608),(8, 71209788649569280),(7, 407806265470464)],#[(1, 0),(11, 74120045010502253764608),(11, 11201815872428144691312593675432702526422474752),(11, 1692770572037793618551831592958365060605658851729509193833603592577024)],1380⟩⟩,
  ⟨18,6,5,(-7),#[17],{35,53},(1, 18446744073709420543),⟨#[(11, 304766228363098596456038400)],#[(1, 0),(11, 304766228363098596456038400)],(-150)⟩,⟨#[(9, 2658926908849413759264)],#[(1, 0),(9, 2658926908849413759264)],(-6)⟩⟩,
  ⟨19,18,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(10, 992481714386093568000),(8, 44082016871554048),(1, 0)],#[(1, 0),(10, 992481714386093568000),(10, 1171923157984339843068177910957856162410496),(10, 1383562660440998630240721449741668285093984660910956791947161600)],998⟩,⟨#[(10, 992481714386093568000),(7, 407806265470464),(3, 9455908)],#[(1, 0),(10, 992481714386093568000),(10, 1171838004234650927871064886618166492229632),(10, 7971914393337213071383555356076954535341027363397311651707191300)],938⟩⟩,
  ⟨20,8,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(10, 236118729793222371418792),(10, 75557863796455101530656)],#[(1, 0),(10, 236118729793222371418792),(11, 6030926637942916524146172661768729632254313120968)],352⟩,⟨#[(9, 2310353218837823968),(10, 37778931863026082841088)],#[(1, 0),(9, 2310353218837823968),(10, 44819483954685969308120364950059636564460512)],120⟩⟩,
  ⟨21,12,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(12, 907248010319954245192992)],#[(1, 0),(12, 907248010319954245192992)],(-108)⟩,⟨#[(10, 680352923012946840552000)],#[(1, 0),(10, 680352923012946840552000)],(-12)⟩⟩,
  ⟨22,10,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(7, 177317893248000),(7, 45213292524344400)],#[(1, 0),(7, 177317893248000),(8, 417827194926324728393126619777628240)],80⟩,⟨#[(7, 177317893248000),(7, 45213292524344400)],#[(1, 0),(7, 177317893248000),(8, 417827194926324728393126619777628240)],80⟩⟩,
  ⟨23,22,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(11, 82980250152755532080140),(8, 15021791741468506320)],#[(1, 0),(11, 82980250152755532080140),(11, 4764740352704996126859520501335692387501606544604)],1244⟩,⟨#[(11, 82980250152755532079104),(9, 5989379888985053184)],#[(1, 0),(11, 82980250152755532079104),(11, 12540950126296815720808827548675877247268364288)],1456⟩⟩,
  ⟨24,8,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩,
  ⟨25,20,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(8, 22694420170166272),(8, 11551733233922101408)],#[(1, 0),(8, 22694420170166272),(9, 13651275537926485840985674992351398977696)],160⟩,⟨#[(8, 22694420170166272),(8, 11551733233922101408)],#[(1, 0),(8, 22694420170166272),(9, 13651275537926485840985674992351398977696)],160⟩⟩,
  ⟨26,12,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(7, 212781471897600),(7, 54255951029213280)],#[(1, 0),(7, 212781471897600),(8, 501392633911589674071751943733153888)],96⟩,⟨#[(7, 212781471897600),(7, 54255951029213280)],#[(1, 0),(7, 212781471897600),(8, 501392633911589674071751943733153888)],96⟩⟩,
  ⟨27,18,(-2),0,#[26],{53},(1, 18446744073642442751),⟨#[(12, 50145073179075055379212664904)],#[(1, 0),(12, 50145073179075055379212664904)],0⟩,⟨#[(12, 68253687115113197774756413440)],#[(1, 0),(12, 68253687115113197774756413440)],0⟩⟩,
  ⟨28,12,0,(-2),#[27],{55},(1, 18446744073575333887),⟨#[(12, 45502458076742131849837608960)],#[(1, 0),(12, 45502458076742131849837608960)],0⟩,⟨#[(11, 261216549086031291988574256)],#[(1, 0),(11, 261216549086031291988574256)],0⟩⟩,
  ⟨29,28,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(9, 2024953015693271040),(9, 2955229987333203927360)],#[(1, 0),(9, 2024953015693271040),(10, 446603614564613066835853442096778494326784320)],320⟩,⟨#[(10, 937195701454202777600),(8, 11876115362685702308)],#[(1, 0),(10, 937195701454202777600),(11, 3755986548989685807768747910135706432956111159460)],1020⟩⟩,
  ⟨31,30,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(9, 2170196857832140800),(9, 3324741611034677207400)],#[(1, 0),(9, 2170196857832140800),(10, 502420907583751579797093912674960051515392360)],360⟩,⟨#[(10, 826434101781113548800),(9, 2697552312528552452456)],#[(1, 0),(10, 826434101781113548800),(11, 6679346940637836019952256876372668351515900092776)],956⟩⟩,
  ⟨32,16,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(9, 3881178252755136944128),(9, 3881178247532456712192)],#[(1, 0),(9, 3881178252755136944128),(10, 1171917223749169149690673741543442057405673472)],420⟩,⟨#[(9, 1156310242494202336),(9, 1156310229609300448)],#[(1, 0),(9, 1156310242494202336),(10, 87282635213219160485658870606161070916544)],480⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,2,(-10),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(8, 2308094843924021352),(9, 2180541477189594462516)],#[(1, 0),(8, 2308094843924021352),(9, 22839536778938713211132676138954042599836)],308⟩,⟨#[(6, 109732119662360),(8, 64418756413901920)],#[(1, 0),(6, 109732119662360),(9, 2083658522544743022219833079834833139832)],280⟩⟩)
private noncomputable def test := oneRow pins free more 1 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (6,7)) (h55 : q 55 = (7,6)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7))  :
    siteScore q ≤ 137610 := by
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
        1 * (∑ d ∈ range (64+1), parityCharge 8 d) < 1 * (4*((137610:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,53,55,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D7bac572acedf

namespace TileEight.Pack.Df9f3a94b9cd3
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,2560,3360,6784,3840,13568,(-9056),14508,9056,15660,(-11680),97440,(-12992),11596,24436,18329,(-12992),18777,(-9056),35387,(-3424),14794,(-16128),152736,10464,15968,(-25440),32953,(-9376),217952,(-7424),30692,13024,6432,15434,211680,0,10368,11840,43789,0,161024,0,28982,39109,4928,0,227360,(-9056),30956,11520,29654,0,150368,14858,42669,14560,10272,0,277536,0,10688,140896,31346]
private noncomputable def cols : Array ℤ := #[0,90235,61728,49376,49376,61728,90565,0,0,49376,28960,19840,19840,28960,49388,0,61856,28960,12288,5120,5120,12288,28960,0,49376,19840,5120,1024,1024,5120,19840,49376,49376,19840,5120,1024,1024,5120,19840,49376,61728,28960,12288,5120,5120,12288,28960,61740,90324,49438,28960,19840,19840,28960,49450,0,0,0,61728,49376,49376,61728,90968,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (6,7),none,none,none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 55 || !([1,62] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-10),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(11, 38690348595279104583926016),(14, 54091076008595439669695410528)],#[(1, 0),(11, 38690348595279104583926016),(14, 25729720225606830443403011349087145918234115909681614704620128)],12640⟩,⟨#[(9, 1778971392407347888320),(11, 169318120188931422373227360)],#[(1, 0),(9, 1778971392407347888320),(11, 29978275541563550628499901872298656463697337713696)],1312⟩⟩,
  ⟨7,48,(-59),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(13, 2079606267924164641998766080),(12, 70580370126620996010786422784),(15, 1090413953243129042033256140824838144),(12, 45445903874453616670264129837),(10, 968959044391249262727988),(13, 2079606267924164641998766562),(10, 454233058838800692019968)],#[(1, 0),(13, 2079606267924164641998766080),(14, 366446414526651339979766231020817988250952638685778072909119488),(16, 4273512872301377818751350702022304074264355873055486758112324299891084426878351455401128121619669550366720),(16, 23896717677530946683731533252935698401513772308094429781604842821684929070642588259968190588340603271392929488500877017620821945364574439725),(16, 127173548536011008100046309857498521389575028398278303581625287927738443053725711535883120994764720963745856914843237762521932350274920611829255534870469834349501701567876193),(16, 660322816583108087017430281430975455819946596709379842381242869207344252199906117857917263616728946377176195679185526449126839005762436534583050831549171810349116972963856730963685564724881879446652908146243),(16, 3467663079407041162421405080163436821778931400962610702791127808183817320231806227907257773612441412414925160110705501549677994484791008257108504536816437234745775707807471103544518612619767750601698755501922717129011298254724622950047355203)],48295⟩,⟨#[(13, 2079606267924164641998766080),(12, 77777096086050565618888343552),(13, 906274099173100583208370176),(12, 60673874217753004106020293504),(10, 909929463300349429025538),(13, 2079606267924164641998766080),(10, 454233058416588629607168)],#[(1, 0),(13, 2079606267924164641998766080),(14, 403810004504076155483211814538256461469524777214645567101599744),(15, 268355575943711317716159232169865851243423088417552639610629300889354995289591345870643729978621952),(15, 19377355501521554100903765734782736892667175803150570390229154945781528898705225326607824462413767969808427458736302318405727292288),(15, 870615810889470589925377544377826932853187589765479102034895550480918431308118220823350226775999820165613235976562425733064617578926325081283991520370390757084802),(15, 35316372983860207870937916225297907909582598696125122029226455834389650132179507888504377363218816023512862460558681270174074285298165018365423272284555931231322233683498533395789572950927150722),(15, 1502007370272302066709050440804016252439104447198516602564572192207192257801480309747967480557673037652468577533976593011385607341826820543590823685040566648692117680785316487460299104656831435558961016474518141910577967075714)],27974⟩⟩,
  ⟨8,32,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(8, 7538181601369273425),(13, 10776361286193641638971636072448),(11, 217836543789624551777928446),(13, 16818212945443149845155171801573),(13, 16283413746104128429920469653849),(11, 205741379763801457413850286)],#[(1, 0),(8, 7538181601369273425),(13, 27318574971434047941407789983150896748986690086909584629841),(13, 89510387713317090329351208449488516170932938454657806550151530049611846270820755711311),(14, 128000691670225120020298800495043126623724424871201608646973342853472161515822664188213724961989834923116027962979613515572),(15, 2116070237152714907483600317091938513874135664924652391471377327918563558812507079389935281894635901633773920469797441608280514282545561541240418188898943910262925),(15, 91902138616373078199974818005911398935995764919140000737461215641565039895329419566530214129958449466203899033038220351513333775987173655014893882282295780447677322909182623413100797168237067579)],20376⟩,⟨#[(7, 32879805185663034),(12, 6986233603910399556325034),(11, 272443126779265337364350730),(13, 14857100946065469249451359106897),(13, 13245137996541814965013613213035),(11, 185660324806897249892603084)],#[(1, 0),(7, 32879805185663034),(13, 356689237546444692763308486013039367150581314103852093156),(13, 28235594200947698971615194510303066815294246314844948629204634049043514207428665185774),(14, 79288890758523293524857817866220168760332679892847607150298677867161537288103755689080736826610295275848394398364289297727),(15, 1450883031668992629344921474863143351052954781177590942144088002723267998459451136350425963855845381900584610733550434391569781847426188888788870100803428561207978),(15, 64326339182895256938867601338190341468945010438248231242812771095914320351040287624304246678872349423668330323055715822079479824375133060755399940377510859392470960272347457947906208452483368822)],18621⟩⟩,
  ⟨9,48,(-21),(-21),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(11, 108654794876063732072448),(13, 1743125973772449535953346498656),(15, 7489977305417455676839798263488),(12, 38155004513748175893594930228)],#[(1, 0),(11, 108654794876063732072448),(13, 4317135886222039971278813448315506863633739575350666727520),(15, 47005473699143438550650380226770245560565503477239486810334176524028929124320929980804025606496032),(15, 7246486807009813225347674832223137452817527215542131629778138196142737915323367678428737552144148446022354340714464391967126743892)],27748⟩,⟨#[(11, 82669097083728530964480),(12, 5292010633926860302611399),(15, 10404175204538911953083220127296),(12, 38385248227822026371123382432)],#[(1, 0),(11, 82669097083728530964480),(12, 102362380704459279701220798484821092307429866238919),(15, 17120117714237070641957019792190635758349407683050306097531150621224967068268950629645366325767),(16, 1442163241670524711628209108240251633366756956952792416141235475036046680033216786689913359820071279941708319210575392097956387956491516583)],34071⟩⟩,
  ⟨10,32,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(11, 162679947084959961088894004),(11, 226243176513367669582332517),(8, 9259541571362095232),(11, 191642384422567618508858612)],#[(1, 0),(11, 162679947084959961088894004),(12, 962908678471292732008990603610799256579930507233040025),(12, 19551925538909433825258385769927996849376925132727581185311414637456730285512473),(13, 149160056262821857299835731910341173133641601720351604838132516385220577430540717094719336551092830468294236548109)],3969⟩,⟨#[(11, 183836232373373976203887808),(12, 48289756107229985848307372992),(8, 36028799166480384),(11, 191698905678755029391246592)],#[(1, 0),(11, 183836232373373976203887808),(12, 1389150538293982329256056165355796153834752334968653952),(12, 26870550997395756743092053752371553114309538839253297342152864354062199843457152),(13, 187155306172831427147493141640369797305971514588569239054516401068824906824913461397428925317128033806219200171392)],4992⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2311757808834285437810638848),(10, 969031448762458498192180),(1, 0),(8, 9259542123265425536),(9, 2845230150591541569844)],#[(1, 0),(13, 2311757808834285437810638848),(14, 82407486721468606834246107461155700763704182803891382772892468),(14, 26115975001442380926971118862604152621924600852826256968371930620315787578880599225469829940),(14, 9567686594396922976945481013132300971717754076995323146235083141067203685997462563465070254214663471045164342331664827316),(14, 4016755529654615646367124266624010826515559878809765270844302940817425631804076487159386566612239924787512117909220277069162305149124552963295466882280)],9080⟩,⟨#[(13, 2311757808834285437810638848),(10, 909943298358405518592770),(9, 8086213131061395456),(7, 41660859194441802),(9, 2384061545306118030594)],#[(1, 0),(13, 2311757808834285437810638848),(14, 77385498815342726219721999597646726506905257498289295660188418),(14, 24524443528326429001471814939124311459802337050063296380978191989334371574595735780054303490),(14, 8518583556471584189595952919919001122936503316001124092686636568699551040231269940087397166196268102047713290708088193868),(14, 3524438223886925822686972604825770030415999942076781304908059282159702427057188061028244596967855143610126523427483167075729564092632178891433249047630)],9374⟩⟩,
  ⟨12,32,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 155371411395868909875293061120),(11, 162679917543599304863753268),(9, 6931066266442727424),(8, 9259541899054710912)],#[(1, 0),(14, 155371411395868909875293061120),(14, 108122418905557520920898137816058441109123166902459512087970868),(14, 34265362305942291601039441447754507403923437313319164283769480554506484456682077390838760500),(14, 12150330521407329040195470908070076973420940035931959696561528538111639626593048770499726868587908414792274073345230963892)],10004⟩,⟨#[(14, 155371411395868909875293061120),(4, 3435970560),(10, 812449795403158323200),(8, 9947477728637354122)],#[(1, 0),(14, 155371411395868909875293061120),(14, 1254516263198781443825122480587468924442035534503190094938112),(14, 397572111457849642307157513342479641223253170321411051968843714100938649928448621975961600),(14, 1518074672098870586807368142688891079868686789536952376218628933944853386616278290889685734864314047763679583290332446858)],9270⟩⟩,
  ⟨14,48,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(12, 907137356916691986980416),(12, 907137356916692456742464),(12, 1403106923911693441343145)],#[(1, 0),(12, 907137356916691986980416),(13, 143706543702444436986632527979903915449433149317397632),(14, 577030649966896957050262718180133985392044476246718279015307684498689164301593935653673)],3945⟩,⟨#[(12, 2720968916282797968592832),(12, 2721411746253366936211392),(12, 2720968916282812128563136)],#[(1, 0),(12, 2720968916282797968592832),(13, 431119618257399502650314247125168260691273680421396352),(14, 1119113888335067995967955640738127613188422473963123812043641447620526301258202359017280)],4416⟩⟩,
  ⟨15,64,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(10, 651437161432191831703616),(10, 877741582009264208085248)],#[(1, 0),(10, 651437161432191831703616),(11, 29567027080180189492482866423450899047004673016128)],807⟩,⟨#[(10, 295234050279287828492),(10, 604758345942870360601100)],#[(1, 0),(10, 295234050279287828492),(11, 11700579788935472803882810488881440731951124759064)],524⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 77409037152932870651646208),(13, 77409037152932870651646208),(13, 77409037152932870651646208)],#[(1, 0),(13, 77409037152932870651646208),(14, 1569658586964774188310547075849298909816714543647686664704),(14, 497444662479822604633377314904588205961442125105907133809450323589201171984613279544064)],4352⟩,⟨#[(12, 72645876644929886824556748800),(12, 72648388943898773475810435072),(12, 72648388943898773475810435072)],#[(1, 0),(12, 72645876644929886824556748800),(13, 46041531153969979788407469929113211296930982628631838900224),(14, 358571383491890514668118464461323695404756942933914746812666493688534784476365148804298932224)],3842⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 155371411395868909875293061120),(11, 139377865154024814870528),(10, 831948950357835934008000)],#[(1, 0),(14, 155371411395868909875293061120),(14, 49239728484893437982719915342923011621585916960225854226432),(14, 22424368154900860540792838436356644181639301167594049525412458805730889285361193776419701440)],10880⟩,⟨#[(14, 155371411395868909875293061120),(11, 139377866842874675134464),(10, 831948950357835934008000)],#[(1, 0),(14, 155371411395868909875293061120),(14, 49239728484893437982719915342923011621585916960225854226432),(14, 22424368154900860540792838436356644181639301167594049525412458805730889285361193776419701440)],10880⟩⟩,
  ⟨18,48,5,(-7),#[17],{35,53},(1, 18446744073709420543),⟨#[(14, 5111412343582177093373195917983744)],#[(1, 0),(14, 5111412343582177093373195917983744)],(-1200)⟩,⟨#[(12, 44571282023183813503131060480)],#[(1, 0),(12, 44571282023183813503131060480)],(-48)⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2079606267924164641998766080),(10, 849379699238284001280),(1, 0)],#[(1, 0),(13, 2079606267924164641998766080),(13, 5148922967307320236946671068018482587663357786206240768),(13, 12748115800851641581911657363409059155271914016163096306991459611277668479397527552)],7472⟩,⟨#[(13, 2079606267924164641998766080),(10, 849379171472702668800),(7, 36257512752685120)],#[(1, 0),(13, 2079606267924164641998766080),(13, 5148922967307320236946671068018482587663357786206240768),(13, 984201147488873406260963784130486759266039636242699963484066741053171448506321469504)],7536⟩⟩,
  ⟨20,64,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(12, 48518784240587131913202044224),(12, 42329329238282436290463927296)],#[(1, 0),(12, 48518784240587131913202044224),(13, 28789422595573398390062066764650528804087347092129059445056)],2444⟩,⟨#[(13, 4595484894203728087989415842112),(12, 9910774459496540341543111680)],#[(1, 0),(13, 4595484894203728087989415842112),(13, 14518336175144198337959599683787946202974955055022283955520)],1792⟩⟩,
  ⟨21,96,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(15, 1901620979410069616450598889728)],#[(1, 0),(15, 1901620979410069616450598889728)],(-864)⟩,⟨#[(13, 11409551771660361537144389374464)],#[(1, 0),(13, 11409551771660361537144389374464)],(-96)⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 297814740533728575488),(10, 755947932428587950799488)],#[(1, 0),(10, 297814740533728575488),(11, 14625034638044811150415802945492609653300917043840)],640⟩,⟨#[(10, 355460815764070924288),(10, 755947932428587950748288)],#[(1, 0),(10, 355460815764070924288),(11, 14625592156674774415994341338447624422487618355840)],640⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 170228203135255211645862421984),(12, 37769716054562875296169984000)],#[(1, 0),(14, 170228203135255211645862421984),(14, 196112355326134655491575806875936455310835240536505035219019232)],11648⟩,⟨#[(14, 173942023253111352470559784960),(12, 12544856358776911746695168)],#[(1, 0),(14, 173942023253111352470559784960),(14, 55125157930146017893588847243479626473799371584136697872384)],11648⟩⟩,
  ⟨24,64,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47269798585631035883520),(11, 193475354808801612719719680)],#[(1, 0),(11, 47269798585631035883520),(12, 479080293819176383157639763443389491838673693366027520)],1280⟩,⟨#[(11, 47269798585631035883520),(11, 193475354808801612719719680)],#[(1, 0),(11, 47269798585631035883520),(12, 479080293819176383157639763443389491838673693366027520)],1280⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 371673915297599193088),(10, 907137518914305540946688)],#[(1, 0),(10, 371673915297599193088),(11, 17550179830274004270362441056043975246719402377984)],768⟩,⟨#[(10, 429319990527941554188),(10, 892956584407641323090688)],#[(1, 0),(10, 429319990527941554188),(11, 17276571922067100557429340758154549471716367950604)],768⟩⟩,
  ⟨27,144,(-2),0,#[26],{53},(1, 18446744073642442751),⟨#[(15, 841169917767384398173057448700543552)],#[(1, 0),(15, 841169917767384398173057448700543552)],0⟩,⟨#[(15, 1144927127775611358069922592980992000)],#[(1, 0),(15, 1144927127775611358069922592980992000)],0⟩⟩,
  ⟨28,96,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(12, 56245103267753995903451529600),(12, 63674555563659344473914606336)],#[(1, 0),(12, 56245103267753995903451529600),(13, 37998555322664134775239208369593028717905003897208055006336)],3675⟩,⟨#[(12, 55877499398416306833153065344),(12, 55877498300350832063463555456)],#[(1, 0),(12, 55877499398416306833153065344),(13, 35411387033234422610082630944091790856762584168526576091904)],3272⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(13, 1963568283751739063330936288),(12, 46429854613368271066288228704)],#[(1, 0),(13, 1963568283751739063330936288),(14, 241095242624034374015329397481255793715129450092945117518241600)],8000⟩,⟨#[(13, 1963557658427152606629199872),(11, 174196315542362629111481472)],#[(1, 0),(13, 1963557658427152606629199872),(14, 115746424379378801650372923470867265843639419260375573160526976)],8000⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(13, 1731428551784613848606839456),(12, 55716369818293866527957977920)],#[(1, 0),(13, 1731428551784613848606839456),(14, 289301618433135578068181700580284057453485646121588713014697440)],7648⟩,⟨#[(13, 1731428551784613848606834688),(12, 45193879484368134191315421472)],#[(1, 0),(13, 1731428551784613848606834688),(14, 234662390014485996982205688251989567218254202629844888828512544)],7648⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(13, 10372686723871619834333350649856),(13, 10372687026136865246544628088832)],#[(1, 0),(13, 10372686723871619834333350649856),(14, 841483465901449468233964339247110405742818828911035803670544384)],4189⟩,⟨#[(13, 154780290761646943928570174),(13, 154780290761190646603043134)],#[(1, 0),(13, 154780290761646943928570174),(14, 3138934026658607785026307737871718640165425679488004334204)],4414⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-10),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(11, 38690348595279104583926016),(14, 54091076008595439669695410528)],#[(1, 0),(11, 38690348595279104583926016),(14, 25729720225606830443403011349087145918234115909681614704620128)],12640⟩,⟨#[(9, 1778971392407347888320),(11, 169318120188931422373227360)],#[(1, 0),(9, 1778971392407347888320),(11, 29978275541563550628499901872298656463697337713696)],1312⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (6,7)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7)) (m55 : ([1,62] : List ℕ).contains (ix (q 55)) = false) :
    siteScore q ≤ 137614 := by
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
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137614:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,53,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e55 : i = 55
    · subst i; unfold more; rw [m55]; decide +kernel
    simp [more,e55]
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Df9f3a94b9cd3

namespace TileEight.Pack.D759feb3194e3
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[30827,32107,32507,34219,32747,37435,26267,37995,35147,39147,24955,48720,24299,37435,43067,40437,24299,39271,26267,49014,28736,38171,22731,76368,36011,38784,17440,47963,28971,108976,29579,45889,37323,33963,38427,105840,30827,35547,36923,50112,30827,80512,30827,45286,50422,34123,30827,113680,26267,46327,36923,45590,30827,75184,38139,52187,37995,36011,30827,138768,30827,36267,70448,46496]
private noncomputable def cols : Array ℤ := #[0,14261,0,(-6123),(-6123),0,14379,0,0,(-5888),(-16299),(-20907),(-20907),(-16299),(-6123),0,0,(-16299),(-24683),(-28267),(-28267),(-24683),(-16299),0,(-6123),(-20907),(-28267),(-30315),(-30315),(-28267),(-20907),(-6123),(-6123),(-20907),(-28267),(-30315),(-30315),(-28267),(-20907),(-6123),0,(-16235),(-24683),(-28267),(-28267),(-24683),(-16299),0,14592,(-6059),(-16299),(-20907),(-20907),(-16299),(-6123),14645,0,0,32,(-6123),(-6123),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (7,6),none,none,none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,8,(-8),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(9, 2658638115527616250144),(13, 567442346029134995732479936)],#[(1, 0),(9, 2658638115527616250144),(14, 28938157876476020484264441369911259538471278190653421492117728)],8128⟩,⟨#[(9, 3252399445795322069344),(10, 478644033403821841896853)],#[(1, 0),(9, 3252399445795322069344),(10, 1056179115830476792715580705828322443486058229)],757⟩⟩,
  ⟨7,24,(-59),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(12, 16324484034532487141523456),(11, 183846475682935143580696576),(14, 4249415509595322808484727895883776),(11, 243566352707646445285738059),(9, 4140141153889659617728),(12, 16324484034532487141523616),(9, 1777811728697338724736)],#[(1, 0),(12, 16324484034532487141523456),(13, 7457554743034862717393786509372109653626775188686756642816),(15, 976182906150292850743503257292775083412718095293547242998635606304078897449929378438568208165240832),(15, 43960897160248524234697372786458520112210360648651802744026268870799654151587618047960686362563747918332635895630917535292820129355),(15, 1832474216844469459692293184550516503980769302969422189282871243951477651615033871554158231820882563288924327685444724892256908045089673342713633838919416017160203),(15, 74333985322681845416562379177621859661788561543045566295187060799406926565566492143733970674351039086057039674766261684094469650329558872501935945848233179045718936956339211190293340225411582123),(15, 3050047218135090489613481943234767078290149973486510536232822291906957709670431808254230775813226529924571158095342231605150806968040627119347736649345743043855788942180147784484515506293132805321624886094403967716319659657771)],23955⟩,⟨#[(12, 16324484034532487141523456),(11, 304798113757833959108532224),(12, 8366706137099163272654848),(10, 894581350297454658705141),(9, 4140141153889642807744),(12, 16324484034532487141523456),(9, 3548699146579366576512)],#[(1, 0),(12, 16324484034532487141523456),(13, 12362139177960361055636864559491658367992910847307376754688),(14, 64177264397585954169535025219234243315061429095243404886971471440017890755620844462736932864),(14, 27974846598764907690373850681469356149233352464686093988200433805884532355390907863455537369080823122401878396744389968629),(14, 10297778575803560301917681189060419906601090316289383625969168087176722678264623350853025333862093386466507714555969436798416807948995943860565487469749),(14, 3263496304518348742336358001276704289881551021833456451613693258823528864695955987118587169955850881777295745468682463080771848865635907605678930392194085092353450029322616697603253),(14, 1157535222652926843123957796543548680166389112165896509796627140657889397540099357587320462606055724585653439858234465690691210799624572359973612677717318614109139684677037722212913650519596940428282875981153845)],13672⟩⟩,
  ⟨8,16,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(7, 36312488333025344),(11, 251579411986977598965022720),(10, 1083452098875884657760149),(12, 56340327640384510454356380576),(12, 75745906551529443116982472587),(10, 856556930948112420176597)],#[(1, 0),(7, 36312488333025344),(11, 39479821464508846001461141431304142882191093923904),(12, 19146554203753734370014257721387730443371470577972781128790602957642178951467989),(13, 208839404778813570453187446365006985836980912082849638365556288717643313310637570189067058406663838979494880653173),(14, 30280723799504125031701749965421397018913276818961168603917536515098114079203137422273581866388171983506987033385646681229259490429235986861323584544512),(14, 10330861616532746809551897774862723038405847313113532115651518222193318207034501092824607732564375985894139649150172595590711263286196232992491427444652406298001843891774947033702869)],10325⟩,⟨#[(7, 36310289309769792),(12, 2569976593650322738513803),(10, 1109659182671053274918827),(12, 55720049525226065425534814645),(12, 51793354116804073713763310197),(10, 781133886628730553128597)],#[(1, 0),(7, 36310289309769792),(12, 24000800837132970031919566616571182414202254834010059),(12, 7261450716828987500583985672074010384825415673701751649628456510489017941146486),(13, 145930562883862632243421831919447733183865110736004887553882677734551697408947696872648563274379449377056309564715),(14, 20971544726736741762382431180068275070040777040441299598691449210822569484292719818916539876382208409674225398615404578831521930601535861178389706235808),(14, 7315824868434598029276975539970502522192828304764153338168463049724850060510451201538126790340256865678046494143002691437976581757725447629499446936505520443919249255218906355737141)],9269⟩⟩,
  ⟨9,24,(-19),(-23),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(10, 812450006852988239872),(11, 4611686021382014208),(14, 81306911218255913437731764000),(11, 157993080227481931072167509)],#[(1, 0),(10, 812450006852988239872),(11, 7853697463379606178356386736220506061851723008),(14, 8165948056112719623184523157634886753552232380319894683136775006208608371378776228510752),(15, 2829964759050772585844342535193688690320023166102539042172516590863080986597764220072273770736936090555459146211702119934690247285)],17117⟩,⟨#[(10, 664731938937662668800),(11, 40258961330548070202474773),(14, 75115850855756289235565946720),(11, 157987546204259818208298005)],#[(1, 0),(10, 664731938937662668800),(11, 6083762519374071220922069508591133325030506277141),(14, 8474491715511564874069024455134247409981108016689881301750402167208870369816591007351662709),(14, 13227141725261253591742359778306409678777593017649386452818733462166977896937760560496084345883534666071145304626737360010)],13810⟩⟩,
  ⟨10,16,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(10, 567274778721374106485216),(10, 1045119656639131131314581),(12, 62744212381330264859607043243),(10, 743354954765635952399989)],#[(1, 0),(10, 567274778721374106485216),(11, 31186673940477336407555650193143830509657467300725),(13, 69944677581562151356686625025807365227351236628863035974643637390710139644285059862560),(13, 196813251952786620282022963336359924498485397446467158148255510223601500671729163829636525920745747979338595086997)],5237⟩,⟨#[(8, 4647750413750108224),(10, 969954903082272260686485),(7, 36311380164345888),(10, 742899550771316247265909)],#[(1, 0),(8, 4647750413750108224),(10, 1234802815681534966524139420023049244628375253),(10, 1563213244317521081210189439282190569285463452755876454601496155893),(11, 823315655174896386992126143006158097688712923779286057166561193373694929949781465934966093927786)],1578⟩⟩,
  ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(12, 18138463203915170648686592),(9, 3548705928418575974784),(1, 0),(7, 65869181955686517),(8, 13889102078669799616)],#[(1, 0),(12, 18138463203915170648686592),(13, 2357074320400018882125013181031335511686136458855016563072),(13, 5835833353589120776103998035254899708782309603859586577359781627010695994379860967808),(13, 18845832001159386680355361622781742091715435937984583902905944425182419994726663256031885245470150153906866266613),(13, 64524989286432364407185628523308691478026667562173721286215153036654378653390129627994167056835676260362708773314953567665021835127429702325)],4621⟩,⟨#[(12, 18138463203915170648686592),(9, 4140141153889760281024),(8, 54254301773611008),(6, 236795505892725),(8, 13889102078665588928)],#[(1, 0),(12, 18138463203915170648686592),(13, 2749441075194058749184459425040897861221529693816020795840),(13, 6807286399756454883759623616129239207836868025477135749967493914607446375558616187328),(13, 18845832037008427661734783332087432819544189281759484558436586913709849013498116006514588283342761908004095697397),(13, 64524989375190290808849726032811417200867552888832406753208452089554038020231617099255000088952097829860234166278053878221450569355397341877)],4813⟩⟩,
  ⟨12,16,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-144)⟩,⟨#[],#[(1, 0)],(-400)⟩⟩,
  ⟨13,48,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 1276781522632510384853483520),(10, 655868221544044999257643),(1, 0),(8, 10736745614845214869)],#[(1, 0),(13, 1276781522632510384853483520),(13, 3405716609666137547256956131169914602790975508439594000939),(13, 8432145907129940869051352603259256218759307819414078427428358760035070693676079211051),(13, 26476591134426055721207227836337844766401748762903842823081125049001526377486021738471678065556570898847778210496)],4928⟩,⟨#[(13, 1218753083291008184467587072),(1, 0),(9, 5775866522186711040),(7, 48227500573420245)],#[(1, 0),(13, 1218753083291008184467587072),(13, 3017486479616898020349638865695761427773042219430707200),(13, 7470963619097716305320130879284972459966059042539388017181685318569429788375121920),(13, 3212905064929768814842138721986793123617232551219639392137793274770414743863992522035641707344459602166408192085)],4629⟩⟩,
  ⟨14,24,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(11, 7090475702531181446368),(11, 7090475702532838196448),(11, 7090475702532838393056)],#[(1, 0),(11, 7090475702531181446368),(12, 8773294181198029127358337869388640655587139652032),(12, 169700189739601349216348394878516365721104670391194171997734564376828448416)],1344⟩,⟨#[(11, 11815146903612511881184),(11, 11817454998424089397216),(11, 11815146903612646098912)],#[(1, 0),(11, 11815146903612511881184),(12, 14622155574526628475134622765122182157033467416512),(13, 296500133523876032947891767225430512857279433662131261395113700879901475253262240)],2080⟩⟩,
  ⟨15,32,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(9, 2308886491781726208),(9, 2363493588043697291520)],#[(1, 0),(9, 2308886491781726208),(10, 357335052153318601018959833694587093097251072)],256⟩,⟨#[(9, 2308851307409342464),(9, 2364646509548295749888)],#[(1, 0),(9, 2308851307409342464),(10, 357335050824090684462206475055117626359742720)],256⟩⟩,
  ⟨16,32,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(11, 9463190977614070679424),(12, 605053385832055056631936),(12, 605053385832055056631936)],#[(1, 0),(11, 9463190977614070679424),(13, 95827746494145179161261365833053857669979682196426752),(13, 237258008519183090000033242675201650008168110911001473768535966971177868460038272)],2176⟩,⟨#[(11, 291933653427481032738058240),(11, 291933653427481032738058240),(11, 291933653427481032738058240)],#[(1, 0),(11, 291933653427481032738058240),(12, 1445282061574334165220333040610041403149720726524354560),(13, 87931342905612045145570596034600748446385911259818102330022135847564949923547514847232)],1986⟩⟩,
  ⟨17,64,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 1218753083291008184467587072),(10, 1107886564896104448000),(1, 0)],#[(1, 0),(13, 1218753083291008184467587072),(13, 3017556642401154442800221138749039337495817601854996480),(13, 7471108376879890657394497545978476179191601404234294153108405382744773584053862400)],5120⟩,⟨#[(13, 1218753083291008184467587072),(10, 1107886564896104448000),(9, 5775888512419266560)],#[(1, 0),(13, 1218753083291008184467587072),(13, 3017556642401154442800221138749039337495817601854996480),(13, 7471108380414663316474388158709705106633208743858879505092383879477516357718245376)],5440⟩⟩,
  ⟨18,24,7,(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(14, 2981659057521904061088752272932864)],#[(1, 0),(14, 2981659057521904061088752272932864)],(-1176)⟩,⟨#[(11, 87056826111703561200207744)],#[(1, 0),(11, 87056826111703561200207744)],(-24)⟩⟩,
  ⟨19,72,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(12, 16324484034532487141523456),(10, 664731938937662668800),(7, 36310289310818368)],#[(1, 0),(12, 16324484034532487141523456),(12, 315774292225772316665423842933345826585352561229824),(13, 977856783028516099439262417954287180094543056177286036462539464411500010356298219584)],4024⟩,⟨#[(12, 16324484034532487141523456),(10, 664731938937662668800),(7, 36310289309761600)],#[(1, 0),(12, 16324484034532487141523456),(12, 315774292225772316665423842933345826585352561229824),(13, 977856783028516099439262417954287180094543056177286036462539464411500010356298219584)],4024⟩⟩,
  ⟨20,32,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(11, 154780293065907529454192128),(11, 154799182531839008035046912)],#[(1, 0),(11, 154780293065907529454192128),(12, 766411487166855892269836062059871729799002969162648576)],992⟩,⟨#[(11, 159618357527607480975623680),(11, 159634885810297524733871616)],#[(1, 0),(11, 159618357527607480975623680),(12, 790359653709958180958048097505745040163217765812931584)],1024⟩⟩,
  ⟨21,48,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(14, 14857547456391031683368891520)],#[(1, 0),(14, 14857547456391031683368891520)],(-432)⟩,⟨#[(12, 44571282023183813503131060480)],#[(1, 0),(12, 44571282023183813503131060480)],(-48)⟩⟩,
  ⟨22,40,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(9, 2887955294275584000),(9, 2954366985054621614400)],#[(1, 0),(9, 2887955294275584000),(10, 446668884976118029981783119568104531144704320)],320⟩,⟨#[(9, 2887955294275551232),(9, 2955519906559228461376)],#[(1, 0),(9, 2887955294275551232),(10, 446668884976118109209945633832442124688589120)],320⟩⟩,
  ⟨23,88,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 1334833577265613702704665344),(10, 151669273889228143952800)],#[(1, 0),(13, 1334833577265613702704665344),(13, 788038397452737173805888081127400645989113856224423057056)],4992⟩,⟨#[(13, 1363847796936364802897608704),(11, 99205451913979971108864)],#[(1, 0),(13, 1363847796936364802897608704),(13, 3376814217299562766959594699687252041998356487265845248)],5856⟩⟩,
  ⟨24,32,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-128)⟩⟩,
  ⟨25,80,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(10, 369656020914950963200),(10, 755947572281492352751232)],#[(1, 0),(10, 369656020914950963200),(11, 14625727703051235917341807943815561636051964265088)],640⟩,⟨#[(10, 369656020914950963200),(10, 755947572281492352860800)],#[(1, 0),(10, 369656020914950963200),(11, 14625727703051235917341807943815561636051964265088)],640⟩⟩,
  ⟨26,48,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(9, 3465546353130700800),(9, 3545240382065545937280)],#[(1, 0),(9, 3465546353130700800),(10, 536002661971341635978139743481725437373645184)],384⟩,⟨#[(9, 3465546353130668032),(9, 3546393303570152784256)],#[(1, 0),(9, 3465546353130668032),(10, 536002661971341715206302257746063030917529984)],384⟩⟩,
  ⟨27,72,0,(-2),#[26],{53},(1, 18446744073642442751),⟨#[(14, 4472471872392149282043636522418176)],#[(1, 0),(14, 4472471872392149282043636522418176)],0⟩,⟨#[(14, 3285889629486343180576585345401120)],#[(1, 0),(14, 3285889629486343180576585345401120)],0⟩⟩,
  ⟨28,48,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(11, 128978867491154950614941888),(11, 158007233500124864865239424)],#[(1, 0),(11, 128978867491154950614941888),(12, 710317067114587307537602489975727400351826668332515904)],1237⟩,⟨#[(11, 296770920467757488169943040),(11, 296770906625940733301227520)],#[(1, 0),(11, 296770920467757488169943040),(12, 1469232155126920250999201464292242061629886175942279168)],1963⟩⟩,
  ⟨29,112,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(11, 33088867458314195042304),(11, 174137273279190205185000576)],#[(1, 0),(11, 33088867458314195042304),(12, 431160566716737730676038212940691735211819651068855424)],1152⟩,⟨#[(12, 15418084961877071355445248),(10, 605274854776934228492800)],#[(1, 0),(12, 15418084961877071355445248),(13, 3141376792233204149076803660527810213996055768176862429696)],3968⟩⟩,
  ⟨31,120,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(11, 35452359922107487813632),(11, 203163303477834498455569728)],#[(1, 0),(11, 35452359922107487813632),(12, 503016761928830879745287233546217213076606190873609536)],1344⟩,⟨#[(12, 13604290341019712130121728),(11, 159641973971707848166147104)],#[(1, 0),(12, 13604290341019712130121728),(13, 6476206832913096393848160100392157719718470966362317259808)],3744⟩⟩,
  ⟨32,64,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(12, 41480612830368345749749452800),(12, 41479960984507573882499543040)],#[(1, 0),(12, 41480612830368345749749452800),(13, 26288492472135154932775219671383191761961230768282319888384)],2144⟩,⟨#[(12, 1209516331695998403958795),(12, 557670615011487841826827)],#[(1, 0),(12, 1209516331695998403958795),(13, 191608719226062186441275134690759062495483055735836694)],2059⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,8,(-8),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(9, 2658638115527616250144),(13, 567442346029134995732479936)],#[(1, 0),(9, 2658638115527616250144),(14, 28938157876476020484264441369911259538471278190653421492117728)],8128⟩,⟨#[(9, 3252399445795322069344),(10, 478644033403821841896853)],#[(1, 0),(9, 3252399445795322069344),(10, 1056179115830476792715580705828322443486058229)],757⟩⟩)
private noncomputable def test := oneRow pins free more 4 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (7,6)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7))  :
    siteScore q ≤ 137605 := by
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
        4 * (∑ d ∈ range (64+1), parityCharge 8 d) < 4 * (4*((137605:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,53,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D759feb3194e3

namespace TileEight.Pack.D0bda6082fe54
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,10240,13440,27136,15360,54162,(-35949),58615,37566,63735,(-46445),389760,(-51693),49717,97332,81313,(-51693),134509,(-35949),146394,(-11708),59795,(-64238),610944,41756,60435,86017,128717,(-37869),871808,(-29422),128418,52233,26386,62355,846720,0,42130,49034,165926,0,644096,0,116105,155895,19986,0,909440,(-35950),124444,49033,117969,0,164444,60051,165646,58624,40448,0,1110144,0,42752,563584,131442]
private noncomputable def cols : Array ℤ := #[0,365577,246803,197367,197367,246775,360666,0,0,197367,115456,79360,79360,115456,197367,0,246775,115456,49152,20480,20480,49152,115456,0,197367,79360,20480,4096,4096,20480,79360,197367,197367,79360,20480,4096,4096,20480,79360,197367,246775,115456,49152,20480,20480,49152,115456,248168,360609,198135,115456,79360,79360,115940,198959,361273,0,0,247287,197367,197367,246775,360903,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 53 || !([6,55,62] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,64,(-22),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(11, 56040906607346976217088),(13, 633980089517525815728755324909),(14, 498930559472676885801427954035247)],#[(1, 0),(11, 56040906607346976217088),(13, 1570035063138232998401970680100539506052438577101944723437),(15, 122163869212376430492689882125919712425788711049826113030422980924094722974745468378183645653615132)],12829⟩,⟨#[(11, 93820847276622816458752),(12, 58323600199946904929833139171),(14, 4537510407065629159376603143960585)],#[(1, 0),(11, 93820847276622816458752),(13, 18485103759525092269753403076280423955788303754410426321891),(15, 1156941874453255329098109103110969772971765274616005379390446865465112811273510415761379887902999532)],18631⟩⟩,
  ⟨7,192,(-59),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(15, 33898308649994814267313067065344),(14, 4074794644085507000378268812328960),(17, 71138127818838165133216045197195983192064),(14, 3062196922924749337359006514422490),(12, 59606130038265073413660908553),(15, 33899546627814184467235180609536),(12, 59435630766421059821377686528)],#[(1, 0),(15, 33898308649994814267313067065344),(16, 346640587916614438762055596845331748371420858997749541531459037343121408),(18, 73813232272058368180254804854870745209227339489569927147056773630054728698466673409442664692776731389203120361301344256),(18, 6785377278157907286646857903009213494389715371219570771095930377745405956228228371937834057684974882481859045885468235049996921668694274562024031872647963354),(18, 590963533960546088975467971165645102497575090823640734124764652480455406815900054701124963668283957324094022552976481722109295670663482796374934707812643666489732563317697255100828243361167322851),(18, 50273617526611186513217000144140676177181451348486080480494826462046955341256724102625870020818631820389859216802601909069798100845120822763265025472973104239625166157027029497641311364717802957607542628811692534725323950140802215651),(18, 4375861993863380710517181603762086587792847500268502012455234302674010210701257429518321103874993697150794002982044743897220921146006429824983308048767314279245365339397013447364862311801118529950943072982437247503044854475335669791216782417972137630835553264954463763171)],190281⟩,⟨#[(15, 33899546627814184467235180609536),(14, 4309007391115150843646159905357824),(15, 14366996943701065378544486907904),(14, 3813325746676380445387897111211776),(12, 54115056739233948950481263341),(15, 33899546627814184467235180609536),(12, 59435630766421059847153781760)],#[(1, 0),(15, 33899546627814184467235180609536),(16, 366564292926626992156618756190964339661817460408085028055540577775058944),(16, 1903310626992211758853988041718172759499351338689128273295009245393793371549654741897629990664877697859584),(17, 5000339651559194031941886591195573485535650858220255192028564425528845696037154426989607120801765772982890010905592008110951769667212993748467068672),(17, 3685992088989083713404086437960173600544862432427738093055561614652486793547123483184593556538098220525502588915786443504336816339474010278332653140277569617753813433727111485519837677),(17, 2449761938542157940697931271892213285038027998387038392239338646652568126774908318549231520294108008596776980049882519939003799904789584726511744711242620625841105583044377439741075916195858142534595322361247437062420973),(17, 1804104843993254914906339493605741778063567030540650151415479642152688439650308470574580005534200807259188860635237769098159416751526487598745261287376584445901364862041702584923137326259920972647158127021050387104302584551099303367332736768393642078914029)],106977⟩⟩,
  ⟨8,128,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(4, 2416545945),(14, 4576497993746885001816753166123008),(13, 17043563070417161365650229245250),(15, 1056583524966565971544221795204226077),(15, 1210045341361274179005746638845440057),(13, 13968144595548185144485879345256)],#[(1, 0),(4, 2416545945),(14, 1451254065108889680212766290073282090874827948255764000764248073),(15, 1423945813198376731794617069273143680096249589506620206499708422161534897750702526739690429541160267),(16, 34436690541874252308485238450050283160320082106646603058930643711932768793535072667667886594585085820229855906110336300678025106458011136360),(17, 10011690736953312916823297200550331861254470343307144071199362863498436776667451219954622600424321200615703495148261926133459037342571531992781174196203801490515998426372358925185376673),(17, 7140066553183528981157045826116234843020724971815242413684157349476332293607059940354899954517860558142334072922960737825704260128577098513824282675189126956040480884380118155867022488743695540750536212908670478766764553)],80307⟩,⟨#[(4, 2852825770),(14, 3022886446519577768635392),(13, 16456707877632711963062298868214),(15, 1092322221338422257094383548263063495),(15, 996586326429892412846962620560564215),(13, 12044150935414757615618023174912)],#[(1, 0),(4, 2852825770),(14, 1004398539216130710985380232445764346533890104966814512622602),(15, 444298862555951831876050541069681288376136308648279256665165792146786171164841723543177708213126656),(16, 24409797342401315802085752948783754007166541210334259884670992584244058484076993449298635032035993263214633446103426504936789318200090666439),(17, 7540505352335550359198382719777541496332591861811805438575049405860547980766632677044642731979272484712863075334030851660192309419624217351249025139542981790463671706721981281685276094),(17, 5430718178527986662710193936838656090221502130724169270717394208074671193577194492859081818685323879933615599565581797249399656061075885297827336943182815549773845898772593530134009941093857920175975054369923011790575806)],74278⟩⟩,
  ⟨9,192,(-33),(-35),#[8,17,26,44,53],{35,62},(3, 4483644095974021144613933816005030429049751223087113100141),⟨#[(13, 1338287666447054202653424664576),(13, 1049011453934041850030749971),(12, 51906212852378097844654420432),(14, 3008014764058594317676562686960062),(14, 2770649202977724309309161583387534)],#[(1, 0),(13, 1338287666447054202653424664576),(14, 54260778299376115122529829219539779720384245333049748498831635),(14, 102597507114194557463120372162069312157058224825571128624522956309787517500928761001498008291),(15, 34426875045616669847943427481966708107549270840684888133708478406472421459107017833120063616668860334342121010819636433540600282273),(16, 80975592321841720458020272299688802899938834514431423838041841826262142226647563905955999200225823547186682835608188719777013053415041971258640467155031154946894913094377519)],31163⟩,⟨#[(13, 1312726247226954473797509120),(13, 14274769867919669274808925815467),(12, 40729921428491157355737063424),(14, 2764622716061782076006188752168021),(14, 4465094762877653367060351375421819)],#[(1, 0),(13, 1312726247226954473797509120),(14, 579061829458285877603226893777004832185407274348356838846137003),(14, 250515495062563570402834024795237404211089483597291417692835095150812544541500692001957905067),(15, 44930351362316995963212754971572799500526164265127882115256956382155510785573878972390864645621164051986807437880958726822136882944),(16, 115794732103316295372239355388348827598989151178233019141256249148269831091436987988778742383754654496134870437224359755409727060111560354966515078304218642049023935356491899)],34017⟩⟩,
  ⟨10,128,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(13, 10164573772729539468957023547401),(13, 13781869075790387994550670986003),(14, 3383565967882213236151122349860788),(13, 10750354576065777505641997430547)],#[(1, 0),(13, 10164573772729539468957023547401),(14, 971349762060449885239357411346726378626731211369985337847126812),(15, 1358195455675437020865453242310201358688208902188868548745789927491753727220647633432016896699941584),(15, 66852081255627890379402668281470747921232344065072096277878981315221622431447111200002783853038524779103696053399580745858840383971)],24206⟩,⟨#[(12, 59612178219658452625680014345),(13, 14579311636023617518011446326044),(11, 154780302298286766635876352),(13, 10754214712953721211458768794359)],#[(1, 0),(12, 59612178219658452625680014345),(14, 900847329151739850700482438828698857622279324650061368226570021),(14, 318084479414021723326169005978254596327224576137571169147013150738062344319734497665855610661),(14, 144615135015518674242729541183706505523039236149381881374690687488269816109483800016772180572322424383548724968257162261020)],14848⟩⟩,
  ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 37701415197906923746793407315968),(12, 59629104351204515781321731082),(1, 0),(1, 0),(11, 156122109572269935922531337)],#[(1, 0),(15, 37701415197906923746793407315968),(16, 83104351755306799054463392589590403179179401007743679882922503736134666),(16, 431502464549652780926382569517927931576799333773068408108471777144164229498460383793789257246721508903946),(16, 2240488891131197959215173903553380011016080216416183433363183292802295804869340111441202708817076834690942731306870064559019485610056354826),(16, 15531846103188812630917000410892376502072345874584728428964402632216647363896513335536289724332790426996292729667888054069110090884497083138687103670508215876719097235968019)],35273⟩,⟨#[(15, 37702653175726293946715520860160),(12, 54115056739233948950481263341),(11, 150525107382305326872576),(10, 906695230247350675964672),(10, 885126662948630544758509)],#[(1, 0),(15, 37702653175726293946715520860160),(16, 75420650122562572812293559782010992330149077715267797064213641505802989),(16, 391606404733118487482170886250158768183130875552644800166988738135146214482984600035657013655555962833645),(16, 2591557363108186682051365796751843506864623424712341652500874996520613379100661820471802238735907669568302734512544752957834423562685124077),(16, 16282876144015256743239354419730637739652537266892186359226722580629930107351331679545474444040933122236815731872950832957148493497106750567610997129671219199838788063924442)],37512⟩⟩,
  ⟨12,128,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-1152)⟩,⟨#[],#[(1, 0)],(-3200)⟩⟩,
  ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2534628679268258069342208669450240),(13, 10164728534121609948485776388105),(12, 14331157872871531666579456),(10, 973989016585521411712825)],#[(1, 0),(16, 2534628679268258069342208669450240),(16, 110685430338002139911016259299867819006313028404287905561100650077491209),(16, 574711612278409202460305502909539538056391141135184934433020104947889704568591612311790967153603670708233),(16, 3583724396490153406246115629720818073147355135955010943006627880384551244926497578386369467390467901594195747822174645557623594390547665730)],41491⟩,⟨#[(16, 2534549449896799538364432969498624),(12, 73926933071366792610466160365),(5, 31004324736),(11, 154742541817678081912589312)],#[(1, 0),(16, 2534549449896799538364432969498624),(16, 103028688240542647780821763459812826322790695294501986485078545213361901),(16, 534955534290333741214921875858172401393963061186315900206253261675083007768592255289451753055245245288173),(16, 3521942150858583218982334536303905028098453819742037389747717981266590503024106687727331181368753195779683761611945352731064380869088318189)],38399⟩⟩,
  ⟨14,192,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(14, 12651745439385237661558223417),(14, 12651744258793617776565269049),(14, 14857094128660347273890476715)],#[(1, 0),(14, 12651745439385237661558223417),(15, 32843802490470244946514682966796855459905164199107727794103410),(16, 1640488107636473822563861564851244368812490059595970826219657804189262418439057086436319565836359453)],13625⟩,⟨#[(14, 360697215907200688143343772072789),(15, 1831025074250521274802256691541),(15, 1830998211658971189845305016661)],#[(1, 0),(14, 360697215907200688143343772072789),(15, 1872715609910865597058529297352528275532203748045793995256109563050),(16, 159307434798971702189062176689933740182150157775759774890293997320208434870401014185801273614208975486463)],18574⟩⟩,
  ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(12, 4836983838368455265182550),(12, 39618918141002248048069667670)],#[(1, 0),(12, 4836983838368455265182550),(13, 12556502502603747111755706449122971757065473879682133102252)],2902⟩,⟨#[(12, 4837868128880957885599744),(12, 54477825389885655234383272789)],#[(1, 0),(12, 4837868128880957885599744),(13, 17264903630192949104285309533054894450674516364952251747157)],2901⟩⟩,
  ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(14, 19810410316521531232813169228),(14, 19810410316521531232813169228),(14, 19810410316521531232813169228)],#[(1, 0),(14, 19810410316521531232813169228),(15, 51426391339937747147564627750869519788307809730933071843783832),(16, 2187343745922507514964935624733912531323530260074994959568197153191411730154983912714603072455618276)],14924⟩,⟨#[(14, 3569941788028863538757535463899136),(14, 4218978895345716992323847505051648),(14, 4218978895345716992323847505051648)],#[(1, 0),(14, 3569941788028863538757535463899136),(15, 40441205588825078809864832406507967345035450039458500236295427588096),(16, 5303798666239467963790690303618791885442905879794455581058749246083556036435061075651784577646910834212864)],13312⟩⟩,
  ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2534549449896799538364432969498624),(13, 2241319833264313392961609728),(1, 0)],#[(1, 0),(16, 2534549449896799538364432969498624),(16, 13160170050291656816703324926545081612759561111449104287014503972864),(16, 68331509609913494212038505361312548211440354356810278105801310984186116760256873860434175461776818176)],40429⟩,⟨#[(16, 2534628679268258069342208669450240),(13, 2241319833264313392961609728),(12, 14468139935598385462996992)],#[(1, 0),(16, 2534628679268258069342208669450240),(16, 13160581432708184636033372489146546778406522844025934081360748019712),(16, 68333645630301923900379927954347240261394328318680988957874631019593859325347947513284666493905600512)],43493⟩⟩,
  ⟨18,192,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(14, 3894371202146222529737611825643520),(14, 4381178745008194191704250755581440)],#[(1, 0),(14, 3894371202146222529737611825643520),(15, 42968494891384822240584621769913475323544109991236607942113621968384)],4416⟩,⟨#[(14, 59425095888967034419787967270),(14, 486777830487661283157122298261798)],#[(1, 0),(14, 59425095888967034419787967270),(15, 2527726406636196342742987333297984333789985440729247875722790722636)],3174⟩⟩,
  ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 33898308649994814267313067065344),(12, 13258919109695051821707264),(1, 0)],#[(1, 0),(15, 33898308649994814267313067065344),(15, 1375083063666671763957353399861832303195114397633977620763443200),(15, 55779995872663329478799837999359294112631604890464166306561928203363657928776827183871108513792)],29613⟩,⟨#[(15, 33899546627814184467235180609536),(12, 13258919109853381496107008),(4, 2852823210)],#[(1, 0),(15, 33899546627814184467235180609536),(15, 1375133282013097167749038783607141832615109598167002724674797568),(15, 723298352677527728788016339833660006781941448435752047701159142142685977224415423248580114153482)],29624⟩⟩,
  ⟨20,256,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(14, 2875761677559270702509586424803328),(14, 2875784231279361433031469743222784)],#[(1, 0),(14, 2875761677559270702509586424803328),(15, 29863380922783759960860467546943429249885594703704935567974203416576)],8818⟩,⟨#[(14, 2596227659847779717832649914462208),(14, 2596267273929036850001446686437376)],#[(1, 0),(14, 2596227659847779717832649914462208),(15, 26960666591087605296354835400448899955239509306541688878681588523008)],7936⟩⟩,
  ⟨21,384,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(17, 31154375370588168882575605493769216)],#[(1, 0),(17, 31154375370588168882575605493769216)],(-3456)⟩,⟨#[(15, 747702156600474111256012641345226752)],#[(1, 0),(15, 747702156600474111256012641345226752)],(-384)⟩⟩,
  ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 2419328099507038833344512),(12, 49523647676252810060085856768)],#[(1, 0),(12, 2419328099507038833344512),(13, 15695053432595490579622931712275365905993668471613051374080)],2560⟩,⟨#[(12, 6046105558350926357463040),(12, 49523647676252810060082711040)],#[(1, 0),(12, 6046105558350926357463040),(13, 15695628118423315287944816092410547243603326601565998942720)],2560⟩⟩,
  ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2838871013136568077595910763681527),(14, 2431239795725609031165491585859584)],#[(1, 0),(16, 2838871013136568077595910763681527),(16, 206827646859273208996393582958407265843195266119056953419367686006019831)],46318⟩,⟨#[(16, 2838871013136568077595910813974528),(14, 202857137922096445189013749760)],#[(1, 0),(16, 2838871013136568077595910813974528),(16, 14740309195848388615567533729829586793800612041903119038954117464064)],46318⟩⟩,
  ⟨24,256,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-1024)⟩⟩,
  ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773919294024358219812209124),(13, 12677279714813725213746987537892)],#[(1, 0),(13, 773919294024358219812209124),(14, 514267256438427074487863485299027052652610353591082875354224584)],5604⟩,⟨#[(13, 773901437576094868966244836),(13, 12677279714813725213779472192996)],#[(1, 0),(13, 773901437576094868966244836),(14, 514267256257341175616015290121917687139160615979206982478469064)],5604⟩⟩,
  ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 3628549211177224104837120),(12, 59428377211503372072102398976)],#[(1, 0),(12, 3628549211177224104837120),(13, 18834179056280153637211894930757475354714333791926251162624)],3072⟩,⟨#[(12, 7255326670021111628955648),(12, 59428377211503372072099253248)],#[(1, 0),(12, 7255326670021111628955648),(13, 18834753742107978345533779310892656692323991921879198731264)],3072⟩⟩,
  ⟨27,576,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(14, 44572927957164908115323488910),(14, 1923103721375024709152550065283650)],#[(1, 0),(14, 44572927957164908115323488910),(15, 9985342087488822665917959458135462953839153851954817248827107978448)],8770⟩,⟨#[(13, 696511308424481481801918663),(13, 13311259842428469833653932326343)],#[(1, 0),(13, 696511308424481481801918663),(14, 539978264869774639981671215812195607717616908150776883128280718)],7623⟩⟩,
  ⟨28,384,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(14, 4174024072210105977204656654255616),(14, 4174024068583264950052028795586048)],#[(1, 0),(14, 4174024072210105977204656654255616),(15, 43343989928819434850651851903368967615363509043465302210205804661760)],14706⟩,⟨#[(15, 713882812588475214160482818068579840),(15, 695425819568332823718346062984905785)],#[(1, 0),(15, 713882812588475214160482818068579840),(16, 936630430890190383660130013489317533006474159943880042721034040023976505)],18679⟩⟩,
  ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(15, 31996890783994949917039522441709),(14, 1706703369948116970158375905011712)],#[(1, 0),(15, 31996890783994949917039522441709),(16, 145192160706140669680616975446257025622358908717210166955864432588526061)],32502⟩,⟨#[(15, 31998128761814320116961635958784),(13, 13337101869082750653272135046410)],#[(1, 0),(15, 31998128761814320116961635958784),(16, 145219121475572653376048841032530831794355715932293562601089947375047946)],32503⟩⟩,
  ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(15, 28195089916109364357118329342455),(14, 3650982285995486745499383449529600)],#[(1, 0),(15, 28195089916109364357118329342455),(16, 310592693989654998271456882931227713438830158433728902160904845046281975)],30455⟩,⟨#[(15, 28195089916109364357118329323520),(14, 3004797392529146808086438990587145)],#[(1, 0),(15, 28195089916109364357118329323520),(16, 255620523926587543506516917660563605159877088342655763428089216834217225)],30455⟩⟩,
  ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 4198074033501514144946496334495744),(14, 4198074033501350862438406389792768)],#[(1, 0),(14, 4198074033501514144946496334495744),(15, 43594018535631578424970408250234018137849375453060525866011068006400)],13246⟩,⟨#[(14, 39617048412571128743539914392),(14, 39617048412558787825029756568)],#[(1, 0),(14, 39617048412571128743539914392),(15, 102850312147633289323498205613490641129566056334990069871439152)],13976⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,64,(-22),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(11, 56040906607346976217088),(13, 633980089517525815728755324909),(14, 498930559472676885801427954035247)],#[(1, 0),(11, 56040906607346976217088),(13, 1570035063138232998401970680100539506052438577101944723437),(15, 122163869212376430492689882125919712425788711049826113030422980924094722974745468378183645653615132)],12829⟩,⟨#[(11, 93820847276622816458752),(12, 58323600199946904929833139171),(14, 4537510407065629159376603143960585)],#[(1, 0),(11, 93820847276622816458752),(13, 18485103759525092269753403076280423955788303754410426321891),(15, 1156941874453255329098109103110969772971765274616005379390446865465112811273510415761379887902999532)],18631⟩⟩)
private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7)) (m53 : ([6,55,62] : List ℕ).contains (ix (q 53)) = false) :
    siteScore q ≤ 137599 := by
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137599:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e53 : i = 53
    · subst i; unfold more; rw [m53]; decide +kernel
    simp [more,e53]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D0bda6082fe54

namespace TileEight.Pack.Dba8c3cf7c2bc
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[1479760,1520720,1533520,1587366,1538921,1694966,1336151,1701874,1623721,1728171,1297782,1559040,1274744,1553648,1868101,1805082,1275013,1684445,1336114,2066378,1869885,1713971,1223525,2443776,1644374,1721921,1063889,1518240,1423082,3487232,1442444,1970848,1683599,1582031,1720588,3386880,1479760,1645360,1673329,2187493,1479760,2576384,1479760,1940934,2105029,1572023,1479760,3637760,1336151,1986464,1673462,1953066,1479760,2405888,1711832,2481664,1705143,1642621,1479760,4440576,1479760,1652787,2144035,1988988]
private noncomputable def cols : Array ℤ := #[0,0,(-507718),(-700516),(-700382),(-502343),(-45847),0,0,(-697327),(-1020049),(-1164433),(-1164254),(-1019780),(-697195),(-40403),(-502898),(-1018177),(-1285605),(-1397840),(-1397840),(-1285336),(-1017596),0,(-696002),(-1164343),(-1397840),(-1463376),(-1463376),(-1397840),(-1163972),(-694839),(-693641),(-1162646),(-1397840),(-1463376),(-1463376),(-1397840),(-1162275),(-692478),(-500191),(-1015177),(-1283242),(-1397840),(-1397751),(-1282973),(-1014730),(-493888),(-31941),(-689606),(-1015043),(-1162365),(-1162186),(-1014730),(-686513),0,0,0,(-489687),(-687862),(-685060),(-484312),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (6,7),none,some (0,1),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 62 || !([15] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[0,4,12],#[13],#[2,5,14],#[15],#[0,1,6,16],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[0,1,4,6,16],#[],#[],#[],#[0,7,18],#[1,5,11],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[],#[1,7],#[],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨4,256,(-80),(-80),#[3,7,15,19,27,31,39,43,51,63],{11,23,35,47,55,59},(4, 69957720580878483313056702529095965386989536015083632021504738284532295928490),⟨#[(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336)],#[(1, 0),(13, 10607780163404643977342156046336),(14, 860564095586652163120616137524942304635730798870949868743491584),(14, 409086066643734301151032444285461896685395623815359808660574940574466763897202408142918975488),(15, 46400259863783467147708206082622447962385614860704713284556876519740898756941513645251592725840576588519111798141907485652992262144),(15, 2352773203562793908448252723052824554660219797573201758097607305500898554812718560918638281842767177644526163034429352564285650781510105927366913719343194936836096),(15, 114527800209881332494331367074764677653845343737980681245371990912335259739267812349862933084018998250645554186667389735060916965735308623105644322655031662145981879385104456766991820341615132672),(15, 5420099990642196754351814377159992797900570024410805869676572313930863897289694949366353747086467823773369990700002139025132572877242103561056970854562059838020944760542699857485808811051490351530830928801400999323787110514688),(16, 18105981512944409941851625309194738493074010755522324867697381877290676361092786346657861453323412387938843741271368063781181776492268897034152464595312187559359736109298128686839216064825275261458867831415847110026428705903535440872471484606246336230389819700987485988585472),(16, 105763087998711589524078658299945364253276859869519572952692323050178329924948774892061921394178230757456212798345690408648734186282470453497923079677340352514040868076348426314112261292860919303278392622461957802497810174769007447211525981889361011282749816845852473219217910994092258938116561236735272681472),(16, 610170403183908688243485791889784068209842348005901262459772483330716769961579470326038463476005284188694277368981701260506948642918820826759506693230713637925818964287908945003929108738839811578973102516307767330343929126529728227927232651651555532716209956149762161940752733105487088803542538957570025943624053785897290378638048422397214720)],24480⟩,⟨#[(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358)],#[(1, 0),(13, 227938162566284581124019358),(14, 4622570812694761622842186814485462478943282280930200430908),(14, 1464951166327502189502581550364168706815000036080017360939295113009020919330351062072794),(15, 62308327998986872412815272141121413547872764613755666467654788007588740664397903112032403716871761652858718516486439220499064),(15, 2527526060388259219638328836966785486375029095720037935089740778842383869260468956278166763034353425153111761876805127004457137718046562516954247796653975318),(15, 102528637681397401368313339461608087246326269037029329428559968014599334450246919797271097519287339998116584695661176009813416925999887260266991154837971451127150790141892080766253736754100),(16, 1170634366247902764361220374638110532153562566876736901169910941148887249435103798847919952863197230581282328777844995310898067235894658886694560853355344383302007939768079742570663687548995602188681740050858050563777859543470077677650),(16, 6078281142361894374458945257870404493226900749344372985009512650784760497352834536653052142522044622379633902643094798234086814652243059984066213644591440717078820487691433003559016854432320423021869962088225249197645683770886939463646471661402586521796107354486252784),(16, 31560240080777147548342105032303639218465301133164842760486467954416687345824863485233873359419027010727182237414193970033101200660118333932420662373956643662433715186042647271918237948488840215570181502292813121111263239027517751886180592450363747414179055234213981901701088366323841858217971669580174),(16, 163870135426024137771714276800379220625262341217304634434620372140270230865158833845650119104708902941195734978003004819222687701123512803140916343779052951789566972996899262258102668835669860504080701203591039536466077092340874152631719955330632990110562461153838116399927565065875265287047857994248193633635101627169077717848949444140)],22620⟩⟩,
  ⟨5,512,(-70),(-70),#[4,9,14,19,24,34,39,44,49,54],{29,59},(4, 77194726158105484456511223276774281232695960223234374320700760655010327472810),⟨#[(13, 290213045177232357929785920),(13, 290213045177232357929785920),(13, 290213045177232357929785920),(13, 290213045177232357929785920),(13, 290213045177232357929785920),(13, 290213045177232357929785920),(13, 290213045177232357929785920),(13, 290213045177232357929785920),(13, 290213045177232357929785920),(13, 290213045177232357929785920)],#[(1, 0),(13, 290213045177232357929785920),(14, 5885501299982720368605436792978838169476858076515905057920),(15, 1955673900321823580289200312248784801783997163094177204996225619501926878475939675235365703360),(15, 79331558194996548430109630312303126002596623380909071364653310991094417822045075580306508711136460459873169463961514126895360),(16, 55284339838635023317584693274040106717626024293199530866278965934069194012693835021265274211659449992185386433210382490377106389646902347613696098248267299459117908800),(16, 287052704070316450951422950662112885570709018429842775511168551405411063995432868382051190890302177530954427331083333632003378530141001833060719698775367057030971081538907622187891738119568956755844480),(16, 1490462853578231636321978195825711022370583639524757858253467511277097824214455765111410019560569418246725511441288057690268096215462695664757000555996194440278418597052197019718616896614105806500178342770323247402157486951898242136000),(16, 7738925592397106895862848073681151609413560635770023959693809210548236177000956439239960287561223922393167833603940326664089313085084002101728866178790163247209108313241081808244902095828949079709542657300658142214509093395293716027984897606029818383188677798815388160),(16, 40182799041838278045634510385956888129610993485196616777277200578567665586196112660244719396607779748405961469386772163437370228957179841611570074110077424291692793870823529683078923647943350937595987058622149331918849747302940373754288287469959147901342033189450162633465576699828764169614393637661760),(17, 123158041423834744157470823449840504895067765637651468187768785648053695557155887434920456277249336751778224711877298864897902635647110160623549330134512521258300403205193903913527207300479508891324860244561729259364132030018613808438600098266982551171628942636817885251677417390744982271819179156861214892408763289724993720372775387471075288251411422316160)],33600⟩,⟨#[(10, 103965894653006869110),(10, 103965894653006869110),(10, 103965894653006869110),(10, 103965894653006869110),(10, 103965894653006869110),(10, 103965894653006869110),(10, 103965894653006869110),(10, 103965894653006869110),(10, 103965894653006869110),(10, 103965894653006869110)],#[(1, 0),(10, 103965894653006869110),(11, 1004514265401320173868800415020562243222017260),(11, 151797903951859766099969500391854121285571722764955835120343217358690),(12, 3077323747789547037543534590967391137404989989357540184005674085774561413796622533604393663017249240),(12, 59524098144256648758543153599658306504827641865600055284154722711741658850769512496665177981277399736422411913996507600079950),(12, 1151363506173873545026416025822396855128445856670441272758668347083944367863123088348589079529688871945366285504884148793946314186376552048963160026820),(13, 6267088667060344829847183251150584944118550918217307885844590878217742453285513587437389961641289553796641910593565031195568263858389144469392408774175443886019117838093392578516178073030970),(13, 15516559981411289561274675229111202722490514340421626958455885508142461651170005399044661386656450908162895170582340106018129992191485809548957543104417733675322703764139955872072983665691394367426745077414525202518960),(13, 38417141745924502455017136033928085982763948250704258911661509032703616378141708224220767509316231036211678560965870002730942644200869601215672026553032256563088771269587259550053188725173363165122088729150693835168112948820693969051200995825190),(13, 95116235924363602265020129564076152946418406485071149729468120988022989250093913778204151353878795899473549854554629479233160630724798709467017679102167967216076615775500051923580410821399817469168499019874737418945984006493291158117639280358825713198467285308460623222940)],3150⟩⟩,
  ⟨6,256,(-10),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(15, 166154767123715893078123180866945390),(17, 69007536016875759655966685045012871104261)],#[(1, 0),(15, 166154767123715893078123180866945390),(18, 781071195686126557546023349328098073943083448608982690749498352015053602713634931)],116485⟩,⟨#[(14, 3312553389942625206065698353504915),(15, 774769858528039116900103536938861658)],#[(1, 0),(14, 3312553389942625206065698353504915),(15, 48627737753736712675149221812204445693454586178794851003008627959533)],26926⟩⟩,
  ⟨7,768,(-61),(-61),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(17, 567947296213103534953479835401859482),(17, 69444116924379352033669055978213920473088),(14, 3017642265305030872810635157280375),(19, 4036877547060214963994657529667930633289072640),(15, 569549168037124139990802728016399879),(17, 567947296213103534953479835401859483),(16, 211220666880520824543197408363529941156)],#[(1, 0),(17, 567947296213103534953479835401859482),(18, 756178978529545737393069203799855498432057860553567378266001404991305077840949658),(18, 70190895254787929759813155762186119851838796494255564287259121434383353499414407436231321426459325482933599276840536081),(20, 1829381371682662017686364983640130623420885687286521298248890571972481948576906378442049830963894329642968353741738448708927576806533336921554906711506964679571494747277117457),(20, 2623637868540948875713494072407910466344910899797417737701455948751216906984665032756562363515892100930419237290413758075529428328040215720459716093697173750246193717674999090964940360938881282380171904851828201788952),(20, 3656817474972392536724462469379281997090860178489951174885627851207569800081242576482126756497225696259464548116437721662316526931245371848260422432393327990946363236863473354412170705560348681291013735437553458313825263974633156589221193881003140864629852083),(20, 5512546662422849866421894333312928414697785039593623503715030384317892891452219907875807390878815003700756796368406245475653463911558764632083258797006060648546991459476522491287584483616839858089509039890785986307126291276316831169950148617969587882656282731383726596962388375930490970164732527474775)],786047⟩,⟨#[(17, 540717955549744034317219339700274315),(17, 75481453139734033402527279011101757538304),(16, 232223831641829488227070036380222947328),(19, 2975260470361499137682882398820049590774398976),(14, 4758414349016890485831152030006463),(17, 540712884947343121397361535893898379),(15, 1228299866994953764648169775753592832)],#[(1, 0),(17, 540717955549744034317219339700274315),(18, 821920039725450036710879138182183383378352015951154477024786159766905203544032395),(19, 204379274655397950369586102097208959111376022501568511032209901678738600198062600550532676015524135690698317408565784137958539),(20, 1628576168152615658009478039639797186779168621496091748316413100425930654605707472960538722265591676825258416626645576622730559321769350884037867382412095316831691004249638027),(20, 2348879640891174923774360279269869722779104417815349575455879340130613764484313351777143832177671475975354463081689209863385493969217443034029698342788521876035258078323676305543960762830374205526929292078218835149130),(20, 3273860398346347577244331825833576492696177759017603901795387552263062761961103429934076144625475158234647193023164540027756167334570672547025073906844744882506530387267446875720919829734724138475299112536546213428594132555152162484046725021806924213197489621),(20, 4872507794531157977456391106176350972761136750881940557969891660000492670156080555738793217679375606322459490152544436662966242441832305615685614692719793043642171385641881849491814433655288887634975888343714190054046146658956137624428382294576806337271230460127463273854980314896007216874813155984853)],690996⟩⟩,
  ⟨8,512,(-42),(-38),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(15, 2535421988456129463263205837978),(16, 185752339236347251701489777027265334698),(16, 107238305609508469953328127057193770311),(17, 56723261377982958151117846990402763978626),(15, 218694149795713216467079541869797802)],#[(1, 0),(15, 2535421988456129463263205837978),(16, 964481287482382348691355897014366987451508137290882930628732903673780804),(17, 16565285755295295850505693263519473191174443760856726015664223619405068689646184147147911729036991859970843932555),(18, 7425335904985211659496495242925572253197800119749420195283702028885510959532403154274281025415964395002846098523804441333200480298322019955177756149108076301),(18, 655697456729627289398563201914928681989547139507489886746255405723192499904717433431454704505407899126704927365854737827389805913070139814971771695210573440131527685593857375895452934828796596407)],187836⟩,⟨#[(13, 11298095201489645499447789740483),(16, 1277492804538531914464598367656175),(15, 1141283833521856337753348301565980492),(17, 67221559815333058308473558363151112703101),(15, 1024494154885888053159320565101650957)],#[(1, 0),(13, 11298095201489645499447789740483),(16, 123026746902050792088515120244979501582037550058142152713913337291659954),(17, 9598896451009467516336287804367188396529096058707190180921817360042262295940342041488436894837718209276723677694),(18, 7009799545079986443888057543013641707020796160398338731791655445451615381103641850521358132988547669254708895801363428052536723095496721794621762802366207611),(18, 708852089493558363526384184483014850782936527190847925417194116565072554174892394871184678296916657069808274888855719515312954341584869740026180805192368510689288727043887749114328677013221751432)],212374⟩⟩,
  ⟨9,768,(-23),(-35),#[8,17,26,44,62],{35,53},(3, 4385564382089355076344451065369253057656293429095328832365),⟨#[(15, 24570145776556592364128441512302),(18, 50112370788947762597069863571263582208),(19, 2270848653146663406715435838615176682862),(16, 172765808510425685149268702546951904973),(14, 2431472700735070306266491525479116)],#[(1, 0),(15, 24570145776556592364128441512302),(19, 34923150210938119427337445185287625940220941426366638851538922394540437129666926),(20, 398751675709702036748440672326846429124073382327135100575021569159900817474754126022017267456444123898816737749675147708153564),(20, 125571727293808143470553039627470782807163637500247702247509282997112644226418451117996722420268731529208050761663481700568355189793436706771089988396243102156043683023674793),(20, 215377244530381967713889950274400037329405054356255932266452307514704248970481067179919249007433326795989099944549502782338192566904912144928863499737853295455242673784037233626422707631192766084599856252665801087093)],671382⟩,⟨#[(14, 295150656891673340987395540106),(16, 1208986724720416847474538780698464),(19, 2734771083204824864374794955263660976267),(16, 187880936355772132887872579372802677469),(14, 1763092682904393485097730679251776)],#[(1, 0),(14, 295150656891673340987395540106),(16, 6277417974457783001494812155256009464431842853358844252853916150762),(19, 324264813885526993659562302215989564005200156917213757850575056954382029106525994548896656304351244414803598630134420597),(20, 136557660523592446994756758570776341663192081177624771818207291270480240788935423213755817994410930189855594627687659064662417753934119027661856776540731482718819005915180882),(20, 219595763442142724041563877099765829854775986885356037900697652340009963717701925712904294879529688077368628892941652771580575753693666844111617386319832394730141281077044204888898038341614063390461513096278787478162)],550619⟩⟩,
  ⟨10,512,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(15, 752579021972045431389871791433572263),(15, 933599314927533157393499137031385411),(13, 619097274742795420794058543),(15, 403703282380067936610932792040116757)],#[(1, 0),(15, 752579021972045431389871791433572263),(16, 1120660381939910995260149072343960519216497337093342159486569779793924330),(16, 5818810018673330183500935566220811750347316455966655485171449663959184793014685467730125624722377008326681),(17, 10051914961376250951331295485805145252472971890079330767219406452063461376509974154218012919200794561166101511718123590605962062232048007124132100654)],68515⟩,⟨#[(15, 634534629853123282882223436418728086),(15, 871310930724617179432064148533462280),(12, 39614081596243251677691661180),(15, 521514695813222760159153535825168351)],#[(1, 0),(15, 634534629853123282882223436418728086),(16, 1000795572101306122819117409625523056269167774345541130698361110758589854),(16, 5483119406624136480061887887519122189391801268291104745710119851063423624725505523148970380892666976702746),(16, 37814364893472182930079751781567470581694087746947184866551726794498753138415177611674350280832437969374153728386634910043907951743565682937)],58460⟩⟩,
  ⟨11,1280,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(17, 630255411375662022235788536494567790),(15, 543382930937831542913508151844325854),(14, 138639274712877418205185012078),(14, 27994893758909421101195257420),(14, 1803047268491878343145012228517224)],#[(1, 0),(17, 630255411375662022235788536494567790),(18, 96943490928895057000086146077871827818018523266600479483084620727129972698020684),(18, 8247040137761998731026353556725322818627511566971385246543043684373637010834113404989637246839803682868215404878933178),(18, 701580584542408836418513876902513853600345143251824814668927963724395566442306770573810683787792882690584018323629913827691446546718754834427159371215328006),(18, 85031359543058717854819215025865534341464093649639646434540294506062116352949802512578911310671475352416470698274422600628599870874036919001093976600205438379509677650068472071428123387948236910)],168443⟩,⟨#[(17, 605500546773379800921296714350986379),(14, 4134339957413071628294156608845069),(12, 10099787936123527648375604),(11, 196697605160463820220531911),(13, 16129665695192759878497344871307)],#[(1, 0),(17, 605500546773379800921296714350986379),(18, 94410394536544334501466044276563407816217182313354989268875623903168385380530584),(18, 8031548128708744920841242639222300409132081948816006956348010440544581270406075412304635756891648430976334440685649100),(18, 751387710643340397799792599864695081334155149315111076787586774403281938639768944098410096549517404350857609270292058685424746886584501430557930990652637587),(18, 92944289697852386333621159740993380417675474926305479827019404070433139310566010247058748459228897866054742178656842704607370602455453746070029435416409902587423448281478768348753128433690369310)],145124⟩⟩,
  ⟨12,512,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-4608)⟩,⟨#[],#[(1, 0)],(-12800)⟩⟩,
  ⟨13,1536,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(18, 42330044648392178045952575565688746350),(14, 4091912402968615102054336563788883),(14, 144500278846029261942530437486),(13, 1265174806013751123924476681380)],#[(1, 0),(18, 42330044648392178045952575565688746350),(18, 93440936486031069254710399399506300964427561891316087678234177535859037289606593),(18, 7949075758706206717279748087560708330581476711121247149510479148380810942585342104878370073243105575024770356450729775),(18, 702995922205813587326723752225225518222165558884960322980173215251415134365131657454653692577651509382896370347162174370495118629056990372429701682552683475)],167163⟩,⟨#[(17, 634180190791243519659908666172114059),(15, 672179677198782038522902443249648696),(13, 9587845758664518200008817291934),(12, 61699280363233367885499862893)],#[(1, 0),(17, 634180190791243519659908666172114059),(18, 119921092657607137367974635653389395665940746568382790816706334791557334784035011),(18, 12585588781792368648886691695085546068856847923165380240685751354819799372324670962115320777148254980258445903667944289),(18, 1237685604456594789561047951014323754008491604210546444617473360573303085824307355190255613359943877836344495494460562085930248737153842672975866479306894030)],154846⟩⟩,
  ⟨14,768,(-26),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(17, 46731147102135477807127928965813248),(17, 15577365950926512035944950990492672)],#[(1, 0),(17, 46731147102135477807127928965813248),(18, 254427271414166322110898155953646917694214706944456063411148128191860942848)],9216⟩,⟨#[(17, 32097514612400810602741287990454335),(17, 56492257233023345466138382664984639)],#[(1, 0),(17, 32097514612400810602741287990454335),(18, 307571264120143579319847706263235555750690755417712592376289566488539156606)],14399⟩⟩,
  ⟨15,1024,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(14, 79237834806323457540245118392),(14, 1803305499866723370447390342165490)],#[(1, 0),(14, 79237834806323457540245118392),(15, 9363412374173266253772954589680529584289478172314581745022407791018)],13298⟩,⟨#[(14, 79228871451865531418986285224),(14, 2404483806579177798031975575119435)],#[(1, 0),(14, 79228871451865531418986285224),(15, 12485029771979860389367238846798715224182866086354952487483238625011)],9803⟩⟩,
  ⟨16,1024,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(16, 389821091567606692938427330057540),(17, 24947956791746895518304881728490233),(17, 24947956791746600368147885381978873)],#[(1, 0),(16, 389821091567606692938427330057540),(17, 16580761328322211587959524471504491144989929049835317434902639426265149),(18, 11554966840127900721189917872099897548881957333312172878678108099345307550841169154140780769936127829308563450678)],69170⟩,⟨#[(16, 309713727165336609003750645538578497536),(16, 309709078452899875599475704165136596992),(16, 309709078452899875599475704165136596992)],#[(1, 0),(16, 309713727165336609003750645538578497536),(17, 52694382586842001132764143147656855487880160623659998424488806114456204476416),(18, 110167181131866571750470432810941240999922942980179431013811312542816554435980525655551051263292761541730771599968174080)],59648⟩⟩,
  ⟨17,2048,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(18, 42330044647153812988837857638916567406),(16, 2546035960626519343414730972869019),(14, 147091833310910528378520711534)],#[(1, 0),(18, 42330044647153812988837857638916567406),(18, 3601044688024325147307234950550394563704386691181545417367185701027336971017),(18, 306343002457298882680199569365226269791250945937054585739551433696440500430572633756012968151322236609783206286455)],179459⟩,⟨#[(17, 634180183866437324665239261633578123),(15, 33627194869980295731310985479307),(13, 8924215287614507664102519836940)],#[(1, 0),(17, 634180183866437324665239261633578123),(18, 3452794087350743056948606802328401728832988699267590711565598260314988349718),(18, 2219127669350354294009874204654085827476379551023615864187760768504060537645078472203205015710467354225612931423017506)],159129⟩⟩,
  ⟨18,768,5,(-7),#[17],{35,53},(1, 18446744073709420543),⟨#[(18, 21952361851779521620576448065360822863396864)],#[(1, 0),(18, 21952361851779521620576448065360822863396864)],(-19200)⟩,⟨#[(16, 191410291733946988854131048921344020480)],#[(1, 0),(16, 191410291733946988854131048921344020480)],(-768)⟩⟩,
  ⟨19,2304,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(17, 567947299656135484921910462294274458),(15, 16964015121464824970827291210094),(14, 114258956097715090175923810670)],#[(1, 0),(17, 567947299656135484921910462294274458),(18, 3092188851118624437685230259897309106242027518847935536972813497557533614856),(18, 263054335306493027511078419266915632875333975175069430517186673886039480532392057740505238411532841659279980663926)],136284⟩,⟨#[(17, 540712882935701478116677741983958154),(14, 161193657917475281877922415755),(13, 14532480050424187698053811583864)],#[(1, 0),(17, 540712882935701478116677741983958154),(17, 359365565091323330777315068599613510454981012773096198271806846761437461),(17, 1723201536834555098522573988359428006910598800685287431097629380990528892924736499378760525663130949086792131725)],119831⟩⟩,
  ⟨20,1024,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(16, 116583939448800638764585444089236865024),(16, 116583771244845071466354875257529090048)],#[(1, 0),(16, 116583939448800638764585444089236865024),(17, 19835639453953538958503938217744394830502140711617140217947140843614303780864)],21429⟩,⟨#[(16, 170142481544587385752877513725142155264),(16, 170143130581694702606331080037183307776)],#[(1, 0),(16, 170142481544587385752877513725142155264),(17, 28948215559279888336165583653269630975441662829874754906833955633758912741376)],31744⟩⟩,
  ⟨21,1536,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(16, 78207482261174085186799248364682645504),(16, 78207435213782719290990211585116508160)],#[(1, 0),(16, 78207482261174085186799248364682645504),(17, 13306223089963680595193830296591127749108258014400046306411284455815970365440)],13526⟩,⟨#[(17, 15280867347105695292839901038782491470526),(17, 13453233129043626282601988018962580971520)],#[(1, 0),(17, 15280867347105695292839901038782491470526),(18, 312885968613714494714839364756957783045249837083884926664233875633581645706709694)],21456⟩⟩,
  ⟨22,1280,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(14, 99043450447618467716646676046),(14, 1227119985159140424271972605343086)],#[(1, 0),(14, 99043450447618467716646676046),(15, 6371845212177197896894478934695721115808389075442274414365375093692)],13678⟩,⟨#[(14, 99037166955504487494424773235),(14, 2838660830926482956077703207069040)],#[(1, 0),(14, 99037166955504487494424773235),(15, 14739491238290913625626575621403096625898676344202796809088436119523)],9584⟩⟩,
  ⟨23,2816,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(18, 47328953911011125583137714919536750023),(16, 106236907184585113884450238702137901056)],#[(1, 0),(18, 47328953911011125583137714919536750023),(18, 148073725255408989697344787858369833141665953734937371540129383282452833756933575)],179635⟩,⟨#[(18, 44575082818139865932132202132953105547),(16, 3123445893391348655138627766912138)],#[(1, 0),(18, 44575082818139865932132202132953105547),(18, 3792031309008163317515501900349269059745323234229046748298012130183140608277)],179897⟩⟩,
  ⟨24,1024,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-4096)⟩⟩,
  ⟨25,2560,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(15, 12677246868381708827070765596924),(15, 794108458219103902058265884615134580)],#[(1, 0),(15, 12677246868381708827070765596924),(16, 527780181793089345514944537408555352704801535629001988656198202678070896)],19828⟩,⟨#[(15, 12677279739673818850967729406086),(15, 871305664999511139393514330215863405)],#[(1, 0),(15, 12677279739673818850967729406086),(16, 579085743166877044844807029232581316040790891177688071814903457276712179)],21613⟩⟩,
  ⟨26,1536,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(14, 118851419151631701878089118197),(14, 931744049973840248892049973869937)],#[(1, 0),(14, 118851419151631701878089118197),(15, 4838239584477007825183886125755950811235386978839707523535460527974)],15729⟩,⟨#[(14, 75459046455589292559801975052),(14, 3455073751280389785886731187874722)],#[(1, 0),(14, 75459046455589292559801975052),(15, 17940034063666066232937101769472502690463308530745608593216414100654)],11170⟩⟩,
  ⟨27,2304,(-2),0,#[26],{53},(1, 18446744073642442751),⟨#[(19, 3612725507388587114858857256503612526397760512)],#[(1, 0),(19, 3612725507388587114858857256503612526397760512)],0⟩,⟨#[(19, 4917321207003059647175626571214255810328657920)],#[(1, 0),(19, 4917321207003059647175626571214255810328657920)],0⟩⟩,
  ⟨28,1536,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(19, 127606861155190960878675655654166009856)],#[(1, 0),(19, 127606861155190960878675655654166009856)],0⟩,⟨#[(18, 522673715598167499538987587363996986204160)],#[(1, 0),(18, 522673715598167499538987587363996986204160)],0⟩⟩,
  ⟨29,3584,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(16, 47749333910865258105667673562281934848),(16, 206432160277289359852118804341672998753)],#[(1, 0),(16, 47749333910865258105667673562281934848),(17, 21623291416059407643986188833803238287059407351193241744811305618533448316769)],39757⟩,⟨#[(17, 509564404931926266725871558758237323),(15, 946084295063250288165645112927149989)],#[(1, 0),(17, 509564404931926266725871558758237323),(18, 168784862247757997901559190646481114053650781730366874556970839819628242592359472)],126375⟩⟩,
  ⟨31,3840,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(16, 1216981715237445602404646104860692),(16, 228084287431744201527919283177136042923)],#[(1, 0),(16, 1216981715237445602404646104860692),(17, 19403272552344046004736099209356209497285142340179795821694463595750505757631)],45995⟩,⟨#[(17, 447256418903146000799105887019992203),(16, 201234927509398051433781488809956126052)],#[(1, 0),(17, 447256418903146000799105887019992203),(18, 280480893180352067831162963623292683598376408697312507714921159892748787067695599)],117233⟩⟩,
  ⟨32,2048,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(17, 43622895643429145529474201686070280585216),(17, 43622895643429140900964752663459265511424)],#[(1, 0),(17, 43622895643429145529474201686070280585216),(18, 950019594027884398624792292395864781382734696069820885323567618790597407077826560)],65636⟩,⟨#[(16, 649049905351984546931006731381662),(16, 649049905351980445840596057123742)],#[(1, 0),(16, 649049905351984546931006731381662),(17, 27607406640012473308986942910032782406087572966977184212300477582923580)],60318⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨4,256,(-80),(-80),#[3,7,15,19,27,31,39,43,51,63],{11,23,35,47,55,59},(4, 69957720580878483313056702529095965386989536015083632021504738284532295928490),⟨#[(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336),(13, 10607780163404643977342156046336)],#[(1, 0),(13, 10607780163404643977342156046336),(14, 860564095586652163120616137524942304635730798870949868743491584),(14, 409086066643734301151032444285461896685395623815359808660574940574466763897202408142918975488),(15, 46400259863783467147708206082622447962385614860704713284556876519740898756941513645251592725840576588519111798141907485652992262144),(15, 2352773203562793908448252723052824554660219797573201758097607305500898554812718560918638281842767177644526163034429352564285650781510105927366913719343194936836096),(15, 114527800209881332494331367074764677653845343737980681245371990912335259739267812349862933084018998250645554186667389735060916965735308623105644322655031662145981879385104456766991820341615132672),(15, 5420099990642196754351814377159992797900570024410805869676572313930863897289694949366353747086467823773369990700002139025132572877242103561056970854562059838020944760542699857485808811051490351530830928801400999323787110514688),(16, 18105981512944409941851625309194738493074010755522324867697381877290676361092786346657861453323412387938843741271368063781181776492268897034152464595312187559359736109298128686839216064825275261458867831415847110026428705903535440872471484606246336230389819700987485988585472),(16, 105763087998711589524078658299945364253276859869519572952692323050178329924948774892061921394178230757456212798345690408648734186282470453497923079677340352514040868076348426314112261292860919303278392622461957802497810174769007447211525981889361011282749816845852473219217910994092258938116561236735272681472),(16, 610170403183908688243485791889784068209842348005901262459772483330716769961579470326038463476005284188694277368981701260506948642918820826759506693230713637925818964287908945003929108738839811578973102516307767330343929126529728227927232651651555532716209956149762161940752733105487088803542538957570025943624053785897290378638048422397214720)],24480⟩,⟨#[(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358),(13, 227938162566284581124019358)],#[(1, 0),(13, 227938162566284581124019358),(14, 4622570812694761622842186814485462478943282280930200430908),(14, 1464951166327502189502581550364168706815000036080017360939295113009020919330351062072794),(15, 62308327998986872412815272141121413547872764613755666467654788007588740664397903112032403716871761652858718516486439220499064),(15, 2527526060388259219638328836966785486375029095720037935089740778842383869260468956278166763034353425153111761876805127004457137718046562516954247796653975318),(15, 102528637681397401368313339461608087246326269037029329428559968014599334450246919797271097519287339998116584695661176009813416925999887260266991154837971451127150790141892080766253736754100),(16, 1170634366247902764361220374638110532153562566876736901169910941148887249435103798847919952863197230581282328777844995310898067235894658886694560853355344383302007939768079742570663687548995602188681740050858050563777859543470077677650),(16, 6078281142361894374458945257870404493226900749344372985009512650784760497352834536653052142522044622379633902643094798234086814652243059984066213644591440717078820487691433003559016854432320423021869962088225249197645683770886939463646471661402586521796107354486252784),(16, 31560240080777147548342105032303639218465301133164842760486467954416687345824863485233873359419027010727182237414193970033101200660118333932420662373956643662433715186042647271918237948488840215570181502292813121111263239027517751886180592450363747414179055234213981901701088366323841858217971669580174),(16, 163870135426024137771714276800379220625262341217304634434620372140270230865158833845650119104708902941195734978003004819222687701123512803140916343779052951789566972996899262258102668835669860504080701203591039536466077092340874152631719955330632990110562461153838116399927565065875265287047857994248193633635101627169077717848949444140)],22620⟩⟩)
private noncomputable def test := oneRow pins free more 128 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (6,7)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0)) (m62 : ([15] : List ℕ).contains (ix (q 62)) = false) :
    siteScore q ≤ 137611 := by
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
        128 * (∑ d ∈ range (64+1), parityCharge 8 d) < 128 * (4*((137611:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,53,55,59} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e62 : i = 62
    · subst i; unfold more; rw [m62]; decide +kernel
    simp [more,e62]
  apply account q 128 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dba8c3cf7c2bc

namespace TileEight.Pack.D42780c9914a2
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[45521,46801,47201,48913,47441,52353,41089,52797,50009,53401,39777,48720,39121,51745,57729,55296,39121,49545,41089,63992,57866,52833,37553,76368,50769,53457,32433,62875,40913,108976,41905,60845,51889,48849,53281,105840,45521,50561,51553,68060,45521,80512,45521,59873,64977,48081,45521,113680,41089,61089,51681,60241,45521,75184,52993,66274,52753,50641,45521,138768,45521,50865,65882,61607]
private noncomputable def cols : Array ℤ := #[0,(-393),(-14705),(-20881),(-20881),(-14641),(-307),0,0,(-20817),(-31057),(-35601),(-35601),(-31057),(-20817),(-47),(-14697),(-31057),(-39377),(-42961),(-42961),(-39377),(-31057),0,(-20881),(-35601),(-42961),(-45009),(-45009),(-42961),(-35601),(-20881),(-20881),(-35601),(-42961),(-45009),(-45009),(-42961),(-35601),(-20881),(-14705),(-31057),(-39377),(-42961),(-42961),(-39377),(-31057),(-14705),(-177),(-20785),(-31057),(-35601),(-35601),(-31057),(-20785),0,0,0,(-14705),(-20881),(-20881),(-14614),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (6,7),none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 55 || !([1] : List ℕ).contains (ix s)) && (i != 62 || !([15] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,8,(-10),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(10, 151152620975297877508224),(13, 14082805963659895973255715231512)],#[(1, 0),(10, 151152620975297877508224),(13, 35656256994486811296048929202379173442121938180209853536152)],5912⟩,⟨#[(8, 6971748145040506976),(10, 746752437673426858361336)],#[(1, 0),(8, 6971748145040506976),(10, 1015806530867389782597959618878967912000578136)],696⟩⟩,
  ⟨7,24,(-61),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(12, 16022178774633737379643392),(11, 217712934236564097317273600),(9, 3269157428154591265858),(10, 1019846360746122113023839),(9, 4138411771632732537280),(12, 16022178774633737379643392),(12, 75203872731670020966250118959),(11, 208447514085132197662033251)],#[(1, 0),(12, 16022178774633737379643392),(13, 8830790488481629932782138958346562386581839230057337847808),(13, 27237327829988193239783702116271513861076865756787368205269352530629572581988573921346),(13, 99868992412604941643337813450092944614504518174643252594071964384803612807730187055816305765958410421514043925409),(13, 288948577079534198822127022546383517955613656503862811926379365599062081808092095103775756947946580850801940909642008388935012454216083187041),(14, 3145969596094646436318776697681284170363399959487183428177471353574408200963475394200214989058856530874880352607338775216570567485262535786639007221534302500730583922212574922818913),(14, 2245007587292018785224348070060000238197107475693375797316642659448194522496566145145313030224887175265947740068932688841271386858449204989513652385195588786288869282184768804112470874124494574220085465401529488),(14, 851787361735618921915960069322607452513871478373231430400350434288065062852585413333039774460653583909107356789271688990001736962216087585328124490975148727706395768832152690110549826261493208860580847771602837084753621251918318825083034099)],15131⟩,⟨#[(12, 16022178774633737379643392),(11, 275769740065524342676389888),(11, 155574047438194396315058176),(11, 208028029213300515089876320),(9, 3252968049484719374688),(12, 16022178774633737379643392),(12, 77777095409648317374719332276),(10, 1021119235599316518901253)],#[(1, 0),(12, 16022178774633737379643392),(13, 11184991017245869135138816422403936483794198446285691289600),(13, 43311839713700928377207392776370502680097225410503764559704998000721547372726235693056),(13, 158946747094508213261675252252423399631429868915139378450590091398708236236639149596196111846518141698588928116064),(13, 426285528347813733593976625220249838319288430389092975304418729270622589771349871577238550528365988556044495690010496720186671696110541604544),(14, 4641345285447840749146540600948855154650617352831463929769021184160602072573181168255264150810898330391301052268763414130863491366678095897948551816682089878798978928860178545641152),(14, 2761613744014922586307834166718373370277342886957642826550161183103055661254058853610239445220348312910104219156376426392406604247849543170296943233390600462268723697537969531608783170129033459046804382569797236),(14, 963104089282018854013078566232873354098953881412404374208579119471922837087042692016121962829050656124971498559250168563013220717597231753836255192926116659565024727995025289549255127367127436039128343231051669803817717370815773672991512697)],16304⟩⟩,
  ⟨8,16,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(7, 176637149448704),(11, 252938566360048620699426816),(10, 1086926944617985367191251),(12, 60517794398846134491499002739),(8, 14243031076792769536),(10, 732608464349641865330087)],#[(1, 0),(7, 176637149448704),(11, 38223676048910788843531823357517704721400709816320),(12, 18770208697769663762682624402334390252810470025683351607992438553154746770682579),(13, 215002622762830873587304028914767077498781866886592984040702204644600861963693810865898429306886181611983667482182),(13, 550650913384384847057013860984715413192433784760956446965097633495768553951822257558393859743643860186473721104814305766771762943918334561862),(13, 1506176581608471980679612458386476139897686862913771909916587110837639623495344026346841388344669539826254075070337140568362231224181786652261519895234036803199825948653)],6151⟩,⟨#[(7, 22995730432),(11, 50052022343083063285594),(10, 1130865978160242774296369),(12, 57249094967186107807403354826),(8, 13310520914966741036),(10, 677075641179250436260272)],#[(1, 0),(7, 22995730432),(11, 7563647766810178056592334584993383080445908826),(12, 6928703837979858705363732468642696540638092000097123542767712139215397548997259),(13, 147171359304272209525608052671278092440697544068673546711648697419431210441557786708479381548790206647044018386261),(13, 381499232188686347201589523750898987514557368085980742756634153981303475695013384521168541776378948073892311108705813469377982394025180083585),(13, 1076549796006831404059837672571076782377680211263414763776251516249677546577653247916677896217514335604264569491932614810257318798145262253053270790103661042814942000945)],6416⟩⟩,
  ⟨9,24,(-23),(-35),#[8,17,26,44,62],{35,53},(3, 4385564382089355076344451065369253057656293429095328832365),⟨#[(10, 766287996074081280000),(13, 2079613353203587901386661536),(14, 67939327163202515620752926560),(11, 178994253724016244298478744),(9, 3545240395259635134840)],#[(1, 0),(10, 766287996074081280000),(14, 42177100006797440733349263004337147044107164493650183724704),(15, 14015453564956698786406472119542582558537716359851352182416228161889018078593805334999710057984),(15, 3206565707436361503214884937791192558858414181637088733718206752805328405591208672169817718261142726069825404894866544803622439576),(15, 172252362211180368857281226821980691061947443041347188736282006483874022383382470091557264719577624138152157914611165973863367002659574014325375102909738189605904)],20592⟩,⟨#[(10, 590872791730302222336),(11, 37823051949832268038856),(14, 78772587115158589941616883488),(11, 174164007511269407992317056),(8, 13889312357055774912)],#[(1, 0),(10, 590872791730302222336),(11, 5715659478031753523996372281036251200506708680),(14, 7911416692503367582043002865485627028408912959742455452412843763580113568313654447323624),(15, 3119685096818672741096758549086570077871998299991764218961978983376329386431440133301268827414459759689394241810496173270633823848),(15, 147638763942510891857197693314912000146138260910924155202810715355798720953448699448142857620209201947697362852548572875255018318920652706566200364828026618527528)],17208⟩⟩,
  ⟨10,16,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(10, 671157706927366770000440),(10, 878819857234919400061329),(7, 246810130128896),(10, 727355803373511609811560)],#[(1, 0),(10, 671157706927366770000440),(11, 29974706333300626306101011862596418345189234215881),(11, 4529851771273551041406357664127482655805587212298913184354385531420822473),(11, 1005921199384371103590345899619004828596609434819032241578775070907006518529524468401822984539697)],1929⟩,⟨#[(10, 662894125145793908696625),(10, 872703621102813993501411),(7, 36310272012590136),(10, 727881472529217557725800)],#[(1, 0),(10, 662894125145793908696625),(11, 29700630196556838147164116870350522125531491001620),(11, 4709290473332103448485466270971497145063789107252802899886852766306035020),(11, 1033037209378961192632068572767537801430048442162715855024371872198168325843278123078347910916020)],1980⟩⟩,
  ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(12, 17836157944016420886806528),(9, 4140156916488338637248),(8, 54255129628557312),(8, 11529391657818063008),(8, 13862080480901365952)],#[(1, 0),(12, 17836157944016420886806528),(13, 2749393178861686429864750019981814662692533674134018720192),(13, 6807167814181297654540302442773920961047303722776668643416324838035004738134296494528),(13, 22866734203678400749427269140362697119882098187567643172090648963722888820764534287119277133259562440946945884768),(13, 74480260947530485108797220891268603310816983509800326211744238661592175070096196456492005498864042001837432710044981358785924281641731883808)],4856⟩,⟨#[(12, 17836157944016420886806528),(9, 3844416785754668351904),(8, 54255129628557312),(7, 36310289310818368),(7, 54465433964654688)],#[(1, 0),(12, 17836157944016420886806528),(13, 2553209801464666496335026897977033487924837056653516603808),(13, 6321441298337286772200776379390382110991919861663400209827787197314057848120834523552),(13, 18056331786831315019689869543226375082880542910987805952221488494397321518665009123962853466444165585763619308000),(13, 53637796798414891755887796095234690193294524600388702501255879947209008549926994606860795633000934057410252231995668126018885926134336193088)],4632⟩⟩,
  ⟨12,16,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-144)⟩,⟨#[],#[(1, 0)],(-400)⟩⟩,
  ⟨13,48,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 1199407908705667118030389248),(10, 680685505472165969461824),(9, 1186367487239598014592),(6, 142970871449632)],#[(1, 0),(13, 1199407908705667118030389248),(13, 3534270383293603382235656429892673708717316137186466726464),(13, 10693335697660623463685157478628482726145001592361638839186655360594124303901083042496),(13, 27678017431519274433205801853328863610532437886713735145542835582532395418644864327223228947852902410440231617248)],5088⟩,⟨#[(13, 1199407908705667118030389248),(1, 0),(8, 9259541571370516608),(8, 13835199482662224064)],#[(1, 0),(13, 1199407908705667118030389248),(13, 2969590147244578700640233806612562898777022537428631552),(13, 1950258412463126393261639311563894752290289874590542812367411326394421683500372459648),(13, 12044209576753120705024698822249202751543738344000691481191814127096698283470624735364724118924290769347199631680)],4480⟩⟩,
  ⟨14,24,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(11, 7090472324832413615520),(11, 7090472324833923958176),(11, 7090472324833118651808)],#[(1, 0),(11, 7090472324832413615520),(12, 8773293135850660284225009660344530477343367367488),(13, 177900079054735011887356560263886521090324098275927677285622537960480486768775392)],1536⟩,⟨#[(12, 7429906971813276258311604384),(11, 7097396614211225126688),(11, 7090472324833924351776)],#[(1, 0),(12, 7429906971813276258311604384),(12, 143715319138020773250254195723645649899066327905472448),(13, 5828896133639821810821575683690399790733369060918638038179409813647316430214474503904)],2208⟩⟩,
  ⟨15,32,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(9, 2310370845373055008),(9, 2954942319907009839456)],#[(1, 0),(9, 2310370845373055008),(10, 446625286339435303656838092369976580196794752)],352⟩,⟨#[(9, 2307169067515052032),(9, 3250666685838666088800)],#[(1, 0),(9, 2307169067515052032),(10, 491270254496589658054763521041668674916155744)],352⟩⟩,
  ⟨16,32,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(11, 9461137336185063474825),(12, 605053385832055056631936),(12, 605053385832055056631936)],#[(1, 0),(11, 9461137336185063474825),(12, 11703434566041977903663820360698468240294871043849),(13, 237258008519183090000033242675201650008168110911001473845907220579435657427949449)],2176⟩,⟨#[(11, 284505517478534134360268800),(11, 284526030257944099377471488),(11, 284526030257944099377471488)],#[(1, 0),(11, 284505517478534134360268800),(12, 1408607777131984200129906036238108232838730468880465920),(13, 85700053401812215516937310854408459414954981255015118022129660680426266163143400325120)],1927⟩⟩,
  ⟨17,64,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 1199407908705667118030389248),(10, 1034027390132233830400),(1, 0)],#[(1, 0),(13, 1199407908705667118030389248),(13, 2969654463308574830205109365181089441491863835419607040),(13, 7352508325944444002865887523990879017704744467597696988346656803885601780166295552)],4992⟩,⟨#[(13, 1199407908705667118030389248),(10, 1034027460500978008064),(9, 5775866522186711040)],#[(1, 0),(13, 1199407908705667118030389248),(13, 2969654463308574830205109365181089441491863835419607040),(13, 7352508329479216661945778136722107945146351807222282340330635300618344553830678528)],5312⟩⟩,
  ⟨18,24,5,(-7),#[17],{35,53},(1, 18446744073709420543),⟨#[(13, 19967412069197191460837292244992)],#[(1, 0),(13, 19967412069197191460837292244992)],(-600)⟩,⟨#[(11, 174127826240381456412181632)],#[(1, 0),(11, 174127826240381456412181632)],(-24)⟩⟩,
  ⟨19,72,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(12, 16022178774633737379643392),(10, 664731657187808051200),(7, 36310289309769792)],#[(1, 0),(12, 16022178774633737379643392),(12, 309926858080221763939697549331581826342607067021312),(12, 469276320069941121269586790521012196985087614686616703578841988337118005952576)],3960⟩,⟨#[(12, 16022178774633737379643392),(9, 5775888555368939520),(7, 36310289309769792)],#[(1, 0),(12, 16022178774633737379643392),(12, 309921147695313999728051332247986353686120011923456),(12, 469276209615033042327855808024269781798972827913508620512064630795924470759488)],3704⟩⟩,
  ⟨20,32,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(11, 133926322677555176190510592),(11, 133935029540757967098873344)],#[(1, 0),(11, 133926322677555176190510592),(12, 663122413498105293264252152417209214337646115150629888)],854⟩,⟨#[(11, 143594628668258351587001856),(11, 143614257517162253346407936)],#[(1, 0),(11, 143594628668258351587001856),(12, 711028429032657187872509322721473151288265111396944896)],918⟩⟩,
  ⟨21,48,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(11, 126519285086255463424328832),(11, 126538566730234053985567872)],#[(1, 0),(11, 126519285086255463424328832),(12, 626461933464541012916029799988692967991624002321778944)],789⟩,⟨#[(12, 16095033899439365523897846016),(12, 16097149962345548893982820608)],#[(1, 0),(12, 16095033899439365523897846016),(13, 10201535583713712455743584508687418784743699006524062962176)],784⟩⟩,
  ⟨22,40,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(9, 2313750748439068672),(9, 3545815716917934162304)],#[(1, 0),(9, 2313750748439068672),(10, 535915592220705780424196646587118943516262784)],384⟩,⟨#[(9, 2890211500742492160),(9, 3545815716917934145920)],#[(1, 0),(9, 2890211500742492160),(10, 535959148363671660547519958500841412828365184)],384⟩⟩,
  ⟨23,88,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 1344502622351023736460415680),(11, 140329875853758635446894592)],#[(1, 0),(13, 1344502622351023736460415680),(13, 5692646771774341281269492273704744475587581265431114552000)],5728⟩,⟨#[(13, 1344502622351023736460410880),(11, 94480778461651180978176)],#[(1, 0),(13, 1344502622351023736460410880),(13, 3328912038206983154364482926119302145994402720830455808)],5728⟩⟩,
  ⟨24,32,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-128)⟩⟩,
  ⟨25,80,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(10, 369656020914950963200),(10, 755947572281492352860800)],#[(1, 0),(10, 369656020914950963200),(11, 14625727703051235917341807943815561636051964265088)],640⟩,⟨#[(10, 369656020914950963200),(10, 765401528628073189360264)],#[(1, 0),(10, 369656020914950963200),(11, 14808504654275813908089313228219747494885339316872)],648⟩⟩,
  ⟨26,48,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(9, 2891341807294185472),(9, 4136689113928858485184)],#[(1, 0),(9, 2891341807294185472),(10, 625249369215929386420553270500739849745203648)],448⟩,⟨#[(9, 3467802559597608960),(9, 4136689113928858468800)],#[(1, 0),(9, 3467802559597608960),(10, 625292925358895266543876582414462319057306048)],448⟩⟩,
  ⟨27,72,(-2),0,#[26],{53},(1, 18446744073642442751),⟨#[(14, 3285889629486343180576585345401120)],#[(1, 0),(14, 3285889629486343180576585345401120)],0⟩,⟨#[(14, 4472471872392149282043636522418176)],#[(1, 0),(14, 4472471872392149282043636522418176)],0⟩⟩,
  ⟨28,48,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(11, 170534732835849573771509952),(11, 156041783184503017222570080)],#[(1, 0),(11, 170534732835849573771509952),(12, 808366836442996067396442292228926185313508403455721760)],1224⟩,⟨#[(11, 252500716386156346548945088),(11, 252500702539941546779738304)],#[(1, 0),(11, 252500716386156346548945088),(12, 1249965069537065446806149849552584851642532417699053952)],1862⟩⟩,
  ⟨29,112,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(12, 15115779719997118149561024),(11, 183813404508433117710123648)],#[(1, 0),(12, 15115779719997118149561024),(13, 7457363198635983816958334305903090384471957933601014680896)],3968⟩,⟨#[(12, 15115779719997118149558272),(10, 756464441262651818640000)],#[(1, 0),(12, 15115779719997118149558272),(13, 3926062405489625187722338425195690555974021359291466777216)],3968⟩⟩,
  ⟨31,120,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(12, 13301985108149157202233632),(11, 217677500321698867109037472)],#[(1, 0),(12, 13301985108149157202233632),(13, 8830359465346033843291179212995667957813488647736365682368)],3776⟩,⟨#[(12, 13301985108149157202231296),(11, 183827576219567745744635072)],#[(1, 0),(12, 13301985108149157202231296),(13, 7457075823566894308620340286658593442564984014655458903232)],3776⟩⟩,
  ⟨32,64,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(11, 295115865982992533468741632),(11, 295097047520917671379113984)],#[(1, 0),(11, 295115865982992533468741632),(12, 1461008916768264807165443130783814740114019956613447680)],1952⟩,⟨#[(12, 1209416003038150886348896),(12, 845704987193536679381088)],#[(1, 0),(12, 1209416003038150886348896),(13, 191601684779377356367981101795510270832387312561795264)],2144⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,8,(-10),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(10, 151152620975297877508224),(13, 14082805963659895973255715231512)],#[(1, 0),(10, 151152620975297877508224),(13, 35656256994486811296048929202379173442121938180209853536152)],5912⟩,⟨#[(8, 6971748145040506976),(10, 746752437673426858361336)],#[(1, 0),(8, 6971748145040506976),(10, 1015806530867389782597959618878967912000578136)],696⟩⟩)
private noncomputable def test := oneRow pins free more 4 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (6,7)) (h59 : q 59 = (0,0)) (m55 : ([1] : List ℕ).contains (ix (q 55)) = false) (m62 : ([15] : List ℕ).contains (ix (q 62)) = false) :
    siteScore q ≤ 137617 := by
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
        4 * (∑ d ∈ range (64+1), parityCharge 8 d) < 4 * (4*((137617:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,53,59} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e55 : i = 55
    · subst i; unfold more; rw [m55]; rfl
    by_cases e62 : i = 62
    · subst i; unfold more; rw [m62]; rfl
    simp [more,e55,e62]
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D42780c9914a2

namespace TileEight.Pack.Ddce0c738a00e
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,81920,107520,217088,122880,432005,(-298230),462766,270500,509544,(-382198),3118080,(-424182),413820,769434,579749,(-424182),1096295,(-298230),1172768,766690,479847,(-524534),4887552,331776,484147,639714,1046324,(-313590),6974464,(-239862),970507,404357,194314,500328,6773760,0,295690,378757,1339965,0,5152768,0,918528,1249691,149258,0,7275520,(-298230),994755,369664,939213,0,1374332,471982,1369498,462766,323584,0,8881152,0,348160,1303553,1012368]
private noncomputable def cols : Array ℤ := #[0,2902671,1979515,1584251,1584251,1979515,2900296,0,0,1584251,929792,634880,634880,929792,1585070,2904474,1979924,929792,393216,163840,163840,393216,929792,0,1584251,634880,163840,32768,32768,163840,634880,1584251,1584251,634880,163840,32768,32768,163840,634880,1584251,1979515,929792,393216,163840,163840,393216,929792,1985249,2907095,1594163,929792,634880,634880,929792,1594982,2902426,0,0,1985659,1584251,1584251,1985659,2913485,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 53 || !([55] : List ℕ).contains (ix s)) && (i != 62 || !([15] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,512,(-22),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(14, 136279790236266799172209950720),(16, 10633823967666007217788106413122618245),(16, 10633823967666023838304516825638011781)],#[(1, 0),(14, 136279790236266799172209950720),(16, 55217711481837747152839239213099700760061835700584075941713367595123589),(17, 1202478755586352620179412837060977249684083232603089985739921352626742322161534876254984023028678112169649178378)],41861⟩,⟨#[(13, 1584835295122631437969219584),(16, 207147390643877798533268806853650845532),(13, 10751236972969490532623441724539)],#[(1, 0),(13, 1584835295122631437969219584),(16, 1075585641272691929307620760178028962754411755844628162507811115259891548),(16, 6192579950271097052539199903904805389283691859265736947002512102550808584443492448226650936518253393122263)],46285⟩⟩,
  ⟨7,1536,(-61),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(18, 72815426320131809254346416880226140160),(17, 60706305718541995032136749678206617911296),(15, 1179719357945052128564304434529381581),(17, 71432592865642870335449070762537513886679),(15, 1000265565439593471165572875415019602),(18, 72815426320131809254346416880226140160),(18, 19283279799005082819400263171449164734625137),(17, 54772586675181498601902872751693665223148)],#[(1, 0),(18, 72815426320131809254346416880226140160),(19, 10830355619295245829277064802943405601466853344842401582801513722761240056545009991680),(19, 155480696526806573531311029096736020709866945802621292831208810047132968526512565031467883896020083816479200592487616289451213),(19, 3204096355346714416621482843884584468352730116881350298464008253915605695314170189108178604721305518514574624253288432815060393062314382242638297477105322913234014372),(19, 38664422703608653207043980835714136121505476503525888984346868141089344222289597776989669768294466251824377923432575662988051268570331933330195199586615962054219337230672516087840931089737034332938242240758),(20, 1851654646011976740853454316490311628995256211197446441526270031621435916038596497871543479201256953392143171138552140769283730303646687637876942262894438099681418653907291748141896458540448379176197779021280389528986034937201615841205868978058966343391260918),(20, 4897136038199748853792538391711202096425701267178540690554567884953499866680163404021920313297062588883088604144782852161063868506516599593787419822759005918216569279104363230625958445125654524279088449351557580523572808354108967614779774755352007044806907498206245368857242162624889682256374433949287),(20, 7999389562251511138769446543675099426664153024845468813081714507758043428436169492929608156922476033885656678114619617464463228143607615933106833799079421083972308603482756822357575091327912558150618395342272621831843928445450889161353212809619976638244750177491459635558376672920715508500283547709126809409319484031144512883877269318255700051)],1008866⟩,⟨#[(18, 72815426320131809254346416880226140160),(17, 76278330494504770118878193871273428910080),(16, 325401017052999047330223794240146636800),(17, 55752235181740433501081120179664849815470),(14, 4932713695268525657383371317394636),(18, 72815426320131809254346416880226140160),(18, 19332025434016652348315811277354161380489134),(16, 319019586840961088254938522188060720742)],#[(1, 0),(18, 72815426320131809254346416880226140160),(19, 13608481776600619848111359300537283640487868459777325683998772380831009783952088498176),(19, 229096907588026727514217238178668272569946744470107246926335502200103845156057111465851938522619728780524147016570497243021312),(19, 3674008797473605311114420843472864224545750854416919083718905318954238452470388953354187871168888686547668106154219852837182932095308855271330602515797658094197622702),(19, 42389112025023898731322821671286662984873014385752945808075624836710207033712539104780526505973479056993584478474514428936245113894283007090812191638688839079545981215851660508924445587935072355099771241594),(20, 2030031656403693115126618396440054837351522833587761723840372743577670750686161554480050397537679707697701101615290778557956269722043083493627903420762167223458751656669398359056288439828262963405206210469608549365801032006111469593809560623617453153972225146),(20, 5151612626376651937440142320822054682920808093355999655589703339466404067392218185591651798671473326836515780452303306257219465188199795327308936104706142373255438736507455831756007340903131794427801410272957877466105427464217478220626649386556092115754785900109455877978831157713045826565896645442600),(20, 8055378032507643212286295148969365443212726219564684516970939474307532218476660989611801886112262569685449697239095413685945700534021495872335756982401554779919207390240904208880182446321657258162221516785671607313658625015054133088834022937982989245617800842694732544296064125211476064619757908799148654295762009889050669361642776444332767886)],1012797⟩⟩,
  ⟨8,1024,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(7, 46522558178142546),(18, 11631235953368584712462451699098062675771392),(16, 297751614384897015711526816403440066560),(18, 16809247412652244043460108340229078104592630),(13, 10142442741865120592248558325760),(15, 1292718544318278136422930153318775931)],#[(1, 0),(7, 46522558178142546),(18, 990069561828167748898203586732488653102896688094644279195390927404287534320582738),(18, 119530135706125402614626536671870113688214156890941619892595003984553930444111066750148212363834045590615368868412579922),(19, 5507538594759166045343406680729783986680533052385149937306684752133168828420724477157010413099649288788058691430749266998863711996867403689628831226339229295444209992),(19, 60598842865641041619151809281977900370522650747517940482298391455999813920477715839241650574297056792427587962520999395669346779757370373373668240153123485946111056157464814672122675332515128566524777054536),(19, 712985471161974934079298486119442170236532404179911649366674959350046661081400748569771216477586328531234297611312194712966225890590186135814667085249232268476323912921473357350733924866005263045405041398081631728942128999026678011153611002494403)],427704⟩,⟨#[(10, 1063807590821392764770181),(17, 122538110809146014023184266459341619),(16, 255215669472769172835405721407957024768),(18, 16614179801692758657615084372125168275198116),(13, 10142442741865120592523436232704),(16, 170143779648512580404939721509648760832)],#[(1, 0),(10, 1063807590821392764770181),(17, 398066778272209309212522415675128573163684463761596208759984916262737274552),(18, 30815621434692644964416065456919333533122924303548848245093966100731347845151684340397637300111489998612753611904689848),(19, 3449422847294968795484472568379800738427728493278415298645544288011752601469165627463584669226401148885674456072472560936038340376991345456684632815902652517644580700),(19, 38187946931421089792843207511327069314599386557259859215465022563180908400564642595493587779058483363019053637326306756870198656144244560255787316056654496591643855220536170566424419538027068513625754650460),(19, 470454397451681037755064050288004678893189953189984690987018949694758476184073782142614185730492840263541013388477073768195906506922294431449081115604077068412218285708744311858903315471525210565921055777719935696428391856817071970518872494032732)],405914⟩⟩,
  ⟨9,1536,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(16, 3277719097207679219611417940983808),(16, 121652179384353213472649852538868828897),(16, 170143779642372446169999235731591608648),(17, 44699628794582429381356209918587727575040),(18, 11373386139213917325247950422740441851098726),(15, 960395115704186647697028588831912756)],#[(1, 0),(16, 3277719097207679219611417940983808),(17, 10349083344037265940107528154676634123726712099083343954579726693427429411553),(17, 16497849467360128040069890264068497658819056127387295815709098045875832777134645158432579640866053797222084428841),(18, 6465791181894092746257853769031707546198389177274105978972026391647471451998542884161102537887727792749956771741905471060205052399089256369365356808969763881),(19, 39366594909526367156934949900989096093465903816549400114444747552830862306619006547712799832978746387568372979538030362798340436521725633520603484737639040447485271902549379908363940596527146864248900792975),(19, 468130644690569232554522449270651846015369081567589788191003802858152891761514976053785938805100465841362334787560533888899301093837331283259845763481743951118967768309611607747620418187181371460596258770533400177194760570947500153123431137404355)],323933⟩,⟨#[(16, 3686621883235648811549712997089280),(15, 907212507627814330701861070621376512),(16, 220764916153401756083403280004988576727),(16, 326252384975373917632171793099809415168),(18, 11589466133451893338352448974776003595468472),(13, 19878791678606932688582261702656)],#[(1, 0),(16, 3686621883235648811549712997089280),(17, 9878674116638023337343530786247933258538820717105525186922765662467884711936),(17, 19047223450606448497709341064506702242558814810426178371740837430084608544610343869920144353794151092568546649047),(18, 6688959742429608479727324905602427641403811558584321244172139262968220758017638088807090296691001783758872294567824552149359587259090414880246867347425035223),(19, 40407764196013407165024539005740678041004649896466038757872168216178687036610118500646078855098805026879959422567204163733773852010568438093303311807679457220318036243397767265755660141566782113048555651727),(19, 453384319055605590669788674758227872929940130253639360545252762263181923945577374111635253841504153474713914793469268100115634221495336330539196831591981718741962751218932726559629024638947981996508399103598820876875097313184441534883200654082703)],314349⟩⟩,
  ⟨10,1024,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(16, 187578733607506652180989633738155658526),(16, 231817291098635690108187802425301288550),(17, 56732564925503527602028030281663872060785),(16, 161212334621345208008533554669610045768)],#[(1, 0),(16, 187578733607506652180989633738155658526),(17, 35678170535321881697643297461251547140469370341608591240589980476058461328260),(18, 102281233734123408764993570798160279822174228714128663991969377024921390613865290890179864604052673338069975296155197685),(18, 10327246985329582854250649470227799158921997030891065933735851294181791509611928175618435378271281666589667293285334879813133425325480353955412866525087576637)],203326⟩,⟨#[(15, 830795891996277121885235063271378944),(16, 208425318805725381963543586046317711360),(13, 16227908447448932473952643580724),(16, 161211043043345449811079721382012555182)],#[(1, 0),(15, 830795891996277121885235063271378944),(16, 1634364876079126862578671030674251520048255160501399420408746236072271872),(17, 19720574458796801815245519095333181569939620527274608791729534654066494296499485184967498576245271947544094745396),(17, 19164369111072230769620316232863775656969939079635765620038691042609811005894841513683316079996271700225435279107600349619928755723188616767307985634)],103957⟩⟩,
  ⟨11,2560,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(18, 80790834859815254890318841835734958080),(15, 1000237271082055563361053092052787281),(14, 158465997025417433575367639040),(9, 3788982892321917056410),(14, 2622295309008392620987101666910290)],#[(1, 0),(18, 80790834859815254890318841835734958080),(19, 2923669476621415808058694199958457683601560637190807451541960066919826481765016428625),(19, 31835941427175575526528403932139984132601533424052502494196314159555595002618140512712492740590174815624655768804612278083665),(19, 352426948357543207706804102324574563907271676219091399857324067805898628233796968053191907610961091424005961804629471023787460531153437125403738338356068214966870507),(19, 5104259568915502882422111486555346996953939260163546071629201555561278005986108153538729360762300763096108679571287686609730896688413776071650177499088287363437881073905559398014967166402321046064783721021)],296120⟩,⟨#[(18, 80790834859815254890318841835734958080),(14, 4933046469025336130730509722680525),(14, 299503055131888267182986936320),(14, 3401106573083222127056843857471980),(14, 2881846769405181609715068817204101)],#[(1, 0),(18, 80790834859815254890318841835734958080),(19, 1845618984849309082525556958297188407853414268157843290937010278466029671325802446029),(19, 20097011091194008510271479753354082914198067929856170240402340119143312598392995582449690013478818012468560704595504280911053),(19, 369719681238961948564690088604659755845918896370155058068862366742053184124643230895805425516143255221414288164734504383525559282434882836760388060641618227368060601),(19, 5417941789206445488839064847296093579114219610091996782061076613554945143916550330105952671007550214039265449606089112017796166930116995379519059702748553353749033454503801483483204412170726592934008359486)],305460⟩⟩,
  ⟨12,1024,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-9216)⟩,⟨#[],#[(1, 0)],(-25600)⟩⟩,
  ⟨13,3072,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(19, 5425815668556783698702892728114744918016),(16, 174822110503716748704483866342928515973),(15, 332332352731946057367366361849798656),(14, 3790275308802995972724133220855480)],#[(1, 0),(19, 5425815668556783698702892728114744918016),(19, 3992237041367862236062325458595830652781443676329995821039294033510199957044338918277),(19, 54048527506384850753023651102392670207423302496029214560593050392667489853515478455595020678217892872629882500593974358614917),(19, 756683571577280084910553540316887830431601527984136087264585309275454639684699178751981236854626496537045339158753771668783933514577172231123519543018058659745813053)],339640⟩,⟨#[(19, 5425815668556783698702892728114744918016),(15, 963727819649446162094680549454437581),(14, 3608904616256036062341557290724475),(12, 39623755024872327299360360448)],#[(1, 0),(19, 5425815668556783698702892728114744918016),(19, 2816958062656344213241773727475449981728251110353891469970633419436945009279986851021),(19, 45376024749343691439484238526297524920723600111081410053675656021230377640108871948622404477593520541206735945723454818912584),(19, 522894258504994639584135078770107044034305641904396428097957903787583711592026870370764900002653844687768738402958526764308867674092989228567200803633348422990860616)],310723⟩⟩,
  ⟨14,1536,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(17, 31154256526978447630376522674300109),(17, 54418357832020046148471599123232440),(17, 54418357832020046148246405397968568)],#[(1, 0),(17, 31154256526978447630376522674300109),(18, 296279944434507511551573139205939474279259482735714540765287800340886248325),(19, 26428996474714930432434906486631229942361929903021495065992249315498850899506455587759507958619529387849430626504299069)],106661⟩,⟨#[(17, 31154256529251105686154904196994744),(17, 31154256529251133356546856351553208),(17, 31154256529251105686154905807607480)],#[(1, 0),(17, 31154256529251105686154904196994744),(18, 169618612308506297207702578471005068579929765942968255339422820414246858096),(19, 15130428097473215151042843035272771588233563004767498896300652645938986662525325620170419065847984234860549729088275496)],120504⟩⟩,
  ⟨15,2048,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(15, 10141823803109051492867283658425),(15, 697847740210418382989340109192980972)],#[(1, 0),(15, 10141823803109051492867283658425),(16, 463802409622884010362589562661473630144797611004863110193622841404264613)],27116⟩,⟨#[(15, 10141823803107898530899491914547),(15, 1066714897851204883282084478817004011)],#[(1, 0),(15, 10141823803107898530899491914547),(16, 708952945367598265380882420503327549798315314442371683037577528024657182)],27115⟩⟩,
  ⟨16,2048,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(18, 4891831215138736207074068461151464981),(18, 4891506696585077780347285307170893332),(18, 4891506696585077780347285307170893332)],#[(1, 0),(18, 4891831215138736207074068461151464981),(19, 3409095368020329300915728010229641577551409813064632633196812611466426621647913),(19, 37121761308453294100463345309647652901234640157674133468517682033199079067226068781208339907427815462982247348003834429)],149751⟩,⟨#[(17, 82212629006938256231018458912101761024000),(17, 82212629001867615144184163480985011224576),(17, 82212629001867615144184163480985011224576)],#[(1, 0),(17, 82212629006938256231018458912101761024000),(18, 1790427072153135119095817011990444157594172209444833607356729279231911044994564096),(19, 479133464023859691898295552521550061449363868238106181182316860123211448068673376293721564996298837214315016228957559671750656)],123699⟩⟩,
  ⟨17,4096,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(19, 5425815668556783698702892728114744918016),(16, 5120990424222149748532366372700160),(15, 701188253783955335697271073737297920)],#[(1, 0),(19, 5425815668556783698702892728114744918016),(19, 59081923321953357890107431922965749051299043156239878492283994730482282358374400),(19, 22317780483101843342344404586242405168860124468247394742763193524172123563991430478950833736480843558228254183062755247411200)],354550⟩,⟨#[(19, 5425815668556783698702892728114744918016),(16, 5120990424222149748532366372700160),(15, 701188253783955335697271073737297920)],#[(1, 0),(19, 5425815668556783698702892728114744918016),(19, 59081923321953357890107431922965749051299043156239878492283994730482282358374400),(19, 22317780483101843342344404586242405168860124468247394742763193524172123563991430478950833736480843558228254183062755247411200)],354550⟩⟩,
  ⟨18,1536,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(17, 49490672013286637463645282639239008260096),(17, 49000847759777414967606156804714802482463)],#[(1, 0),(17, 49490672013286637463645282639239008260096),(18, 1072476640988812288816428827474415878317166369411989394254911706824250900009262367)],35328⟩,⟨#[(17, 25426207088337099241801382779361549164544),(17, 25426324640534039503720686687112751292416)],#[(1, 0),(17, 25426207088337099241801382779361549164544),(18, 553734318613673005207316542012941173963439735621480146534389846375719977273671680)],36721⟩⟩,
  ⟨19,4608,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(18, 72815426320131809254346416880226140160),(16, 3173849391257292438716764361785344),(7, 46525375676688722)],#[(1, 0),(18, 72815426320131809254346416880226140160),(19, 50744866394099960148144528446913609956743539967387093042226528741472374323937280),(19, 106425009601091646325102529724437244836730475933591638371559018827361188256552823204141648967510334617012427122282701783122)],259912⟩,⟨#[(18, 72815426320131809254346416880226140160),(16, 3173849391257292438716764361785344),(10, 1063807683145185125865349)],#[(1, 0),(18, 72815426320131809254346416880226140160),(19, 50744866394099960148144528446913609956743539967387093042226528741472374323937280),(19, 1163858351571719811819607418408558020630008886033579298260868538326513490821903343137632051114673743072956319517207598990213)],260731⟩⟩,
  ⟨20,2048,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(17, 43556309120013421737910177709378636972032),(17, 43556392196763158295152234197319904493568)],#[(1, 0),(17, 43556309120013421737910177709378636972032),(18, 948571961230661565036273678440556392805936263514535757806868922283376885358592000)],63488⟩,⟨#[(17, 46551082642651255713169187592768826998784),(17, 46551142871266573756804511504131520823296)],#[(1, 0),(17, 46551082642651255713169187592768826998784),(18, 1013791979891130605658202871463002230310149402921326400599374922750350539922538496)],67994⟩⟩,
  ⟨21,3072,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(17, 43937216017872449342796232266237045202698),(17, 33211761302744872613444854205550747000832)],#[(1, 0),(17, 43937216017872449342796232266237045202698),(18, 840075257569261354098463902369041952190780702905229403645616432847430993670995722)],63037⟩,⟨#[(18, 5623939724062054929770295405207920968876032),(18, 5623953202321567639613016395662845513187328)],#[(1, 0),(18, 5623939724062054929770295405207920968876032),(19, 15677263519683404921715309497658058994520363836551269530621837090537848426155722702848)],63037⟩⟩,
  ⟨22,2560,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(15, 406431212760434412786875891712),(15, 830780174258430965135586711389884416)],#[(1, 0),(15, 406431212760434412786875891712),(16, 552148267850788776468139001026782411025595324450235055208272639714938880)],20480⟩,⟨#[(15, 11663019989982397252444612460544),(15, 830780174258430965135586711091924992)],#[(1, 0),(15, 11663019989982397252444612460544),(16, 552152008494023706899774329810476659522630765461779128987873911337144320)],20480⟩⟩,
  ⟨23,5632,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(19, 6063846729130025437031771156973753257083),(17, 44318907577553251296082257956162860613632)],#[(1, 0),(19, 6063846729130025437031771156973753257083),(19, 7906757730152012520656724302563390770676239442884704256487523100627711295023199079547)],381174⟩,⟨#[(19, 6063846729130025437031771156973752942592),(17, 452356090478719659974855825751932928)],#[(1, 0),(19, 6063846729130025437031771156973752942592),(19, 66029472528681624132744201543971946996559840867685397067418289958899956187660288)],381174⟩⟩,
  ⟨24,2048,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-8192)⟩⟩,
  ⟨25,5120,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(16, 1622642286439238935853998104641536),(16, 212678101918355041854522968316768722944)],#[(1, 0),(16, 1622642286439238935853998104641536),(17, 18092720997827318921036314171272208157130436379655703166201924267949642784768)],40960⟩,⟨#[(16, 1622642286439238935853998104641536),(16, 212678101918355041854522968316768722944)],#[(1, 0),(16, 1622642286439238935853998104641536),(17, 18092720997827318921036314171272208157130436379655703166201924267949642784768)],40960⟩⟩,
  ⟨26,3072,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(15, 2941809789191859152304274931712),(15, 996936209110117158162704053602902016)],#[(1, 0),(15, 2941809789191859152304274931712),(16, 662578736933005140151481293234865768653624656387602529448066567291035648)],24576⟩,⟨#[(15, 15212271458588548437104394240000),(15, 996936209110117158162704053278105600)],#[(1, 0),(15, 15212271458588548437104394240000),(16, 662582814493298182100053753248500145768175991624204845438763565456580608)],24576⟩⟩,
  ⟨27,4608,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(17, 93462769586737539344376992066592440),(17, 42848609443581128867105559797652464294543)],#[(1, 0),(17, 93462769586737539344376992066592440),(18, 466579275288769711727667685322398715035432669157423302744216088952061323424414023)],88719⟩,⟨#[(17, 93462769576872874367388858089740452),(17, 61251199891855791393666568804320875741348)],#[(1, 0),(17, 93462769576872874367388858089740452),(18, 666965487132257095046590517174679059574889175272248283792555755770914033587296584)],98468⟩⟩,
  ⟨28,3072,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(17, 57766666089356920236449454176353472483410),(17, 59291352906658394650711578832289849678152)],#[(1, 0),(17, 57766666089356920236449454176353472483410),(18, 1274644296048713996394368419958266778704953799172955147574086506101766545958513050)],93389⟩,⟨#[(17, 83192964977055619835096925595567617998848),(17, 83193015651141151249482603811916549718016)],#[(1, 0),(17, 83192964977055619835096925595567617998848),(18, 1811776720323495229136614234031143472281325979644158400546966294017266735189590016)],125174⟩⟩,
  ⟨29,7168,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(19, 4404967107459857874192253937637555665142),(17, 25099417630954512056342521620450529853440)],#[(1, 0),(19, 4404967107459857874192253937637555665142),(19, 4477894074706306840078791122397981457311463169921720227596903855342407339517119609078)],265339⟩,⟨#[(19, 4404967107459857874192253937637555437568),(16, 196091309638427646038893092970673771397)],#[(1, 0),(19, 4404967107459857874192253937637555437568),(19, 4477894074706306840078791122397981457311463169836649635864502838044396005431556739973)],265339⟩⟩,
  ⟨31,7680,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(18, 60852366752251008019888968762705994875),(17, 57167718027698760692710047168681077723136)],#[(1, 0),(18, 60852366752251008019888968762705994875),(19, 10199073545109212259324929627793447676864086476179585294616158783334598776448723170427)],242811⟩,⟨#[(18, 60852366752251008019888968762705838080),(16, 334331183454383965877110932902749731717)],#[(1, 0),(18, 60852366752251008019888968762705838080),(19, 7634731487745007227087230647922471134103392120407848953581439549171373986191312485253)],242811⟩⟩,
  ⟨32,4096,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(18, 11631317302347062343130521546130665338306560),(18, 11631317302347062184133148203419523595108352)],#[(1, 0),(18, 11631317302347062343130521546130665338306560),(19, 32423326373985025547438532197261293762417373678242639792057146046768934741958074040320)],136725⟩,⟨#[(17, 83077827260361211026765760792230298),(17, 83077827260361155686533539663575450)],#[(1, 0),(17, 83077827260361211026765760792230298),(18, 452316299474211443785805556746044048606669819584267860695675570552455820084)],129434⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,512,(-22),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(14, 136279790236266799172209950720),(16, 10633823967666007217788106413122618245),(16, 10633823967666023838304516825638011781)],#[(1, 0),(14, 136279790236266799172209950720),(16, 55217711481837747152839239213099700760061835700584075941713367595123589),(17, 1202478755586352620179412837060977249684083232603089985739921352626742322161534876254984023028678112169649178378)],41861⟩,⟨#[(13, 1584835295122631437969219584),(16, 207147390643877798533268806853650845532),(13, 10751236972969490532623441724539)],#[(1, 0),(13, 1584835295122631437969219584),(16, 1075585641272691929307620760178028962754411755844628162507811115259891548),(16, 6192579950271097052539199903904805389283691859265736947002512102550808584443492448226650936518253393122263)],46285⟩⟩)
private noncomputable def test := oneRow pins free more 256 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m53 : ([55] : List ℕ).contains (ix (q 53)) = false) (m62 : ([15] : List ℕ).contains (ix (q 62)) = false) :
    siteScore q ≤ 137616 := by
  have emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
  have trueData : ∀ j, (bank j).accurate pins 256 := by decide +kernel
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 256 * parityCharge 8 (bank j).d)) -
        256 * (∑ d ∈ range (64+1), parityCharge 8 d) < 256 * (4*((137616:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,59} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e53 : i = 53
    · subst i; unfold more; rw [m53]; rfl
    by_cases e62 : i = 62
    · subst i; unfold more; rw [m62]; rfl
    simp [more,e53,e62]
  apply account q 256 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Ddce0c738a00e

namespace TileEight.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem Frame23LeftTop (q : Layout) (h12 : q 11=23) (h24 : q 23=57) (h30 : q 29=63) (h36 : q 35=56) (h42 : q 41=8) (h48 : q 47=7) (h60 : q 59=0)  :
    objective q ≤ 550468 := by
  apply cap
  by_cases n63x15 : q 62 = 15
  · have h63 := n63x15
    by_cases n54x6 : q 53 = 6
    · have h54 := n54x6
      by_cases n40x55 : q 39 = 55
      · have h40 := n40x55
        exact (Pack.D750b7401fb90.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63)).trans (by decide)
      have k40 : ([55] : List ℕ).contains (q 39).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 55 → ([55] : List ℕ).contains i.val = false) _ n40x55
      rw [← indexed] at k40
      exact (Pack.D1f4ecd90bd45.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63) k40).trans (by decide)
    by_cases n54x55 : q 53 = 55
    · have h54 := n54x55
      by_cases n56x1 : q 55 = 1
      · have h56 := n56x1
        exact (Pack.Df4dce386f14b.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
      by_cases n56x62 : q 55 = 62
      · have h56 := n56x62
        exact (Pack.D7bac572acedf.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
      have k56 : ([1, 62] : List ℕ).contains (q 55).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 62 → ([1, 62] : List ℕ).contains i.val = false) _ n56x1 n56x62
      rw [← indexed] at k56
      exact (Pack.Df9f3a94b9cd3.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63) k56).trans (by decide)
    by_cases n54x62 : q 53 = 62
    · have h54 := n54x62
      exact (Pack.D759feb3194e3.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63)).trans (by decide)
    have k54 : ([6, 55, 62] : List ℕ).contains (q 53).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 6 → i ≠ 55 → i ≠ 62 → ([6, 55, 62] : List ℕ).contains i.val = false) _ n54x6 n54x55 n54x62
    rw [← indexed] at k54
    exact (Pack.D0bda6082fe54.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) (placed h63) k54).trans (by decide)
  by_cases n54x55 : q 53 = 55
  · have h54 := n54x55
    by_cases n56x1 : q 55 = 1
    · have h56 := n56x1
      have k63 : ([15] : List ℕ).contains (q 62).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
      rw [← indexed] at k63
      exact (Pack.Dba8c3cf7c2bc.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) k63).trans (by decide)
    have k56 : ([1] : List ℕ).contains (q 55).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → ([1] : List ℕ).contains i.val = false) _ n56x1
    rw [← indexed] at k56
    have k63 : ([15] : List ℕ).contains (q 62).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
    rw [← indexed] at k63
    exact (Pack.D42780c9914a2.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) k56 k63).trans (by decide)
  have k54 : ([55] : List ℕ).contains (q 53).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 55 → ([55] : List ℕ).contains i.val = false) _ n54x55
  rw [← indexed] at k54
  have k63 : ([15] : List ℕ).contains (q 62).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
  rw [← indexed] at k63
  exact (Pack.Ddce0c738a00e.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) k54 k63).trans (by decide)

end TileEight.Eight

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  exact TileEight.Eight.Frame23LeftTop
