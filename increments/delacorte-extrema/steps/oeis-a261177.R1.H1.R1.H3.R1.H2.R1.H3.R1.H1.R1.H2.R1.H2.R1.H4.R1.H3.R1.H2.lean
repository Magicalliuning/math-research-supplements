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

namespace TileEight.Pack.D54fb05307cc8
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[1458689,1499649,1512449,1567395,1520696,1678819,1313721,1690032,1603465,1713832,1274958,1559040,1250749,1526195,1832128,1794549,1250906,1618432,1313381,2021358,1397593,1703624,1201297,2443776,1610759,1705073,1031396,1515232,1307533,3487232,1342067,1946456,1666206,1559831,1711498,3386880,1458689,1622132,1653685,2424832,1458689,2576384,1458689,1919542,2066946,1538994,1458689,3637760,1315816,1941478,1643905,1928423,1458689,2405888,1699404,2481664,1689992,1622136,1458689,4440576,1458689,1632094,2254336,1952067]
private noncomputable def cols : Array ℤ := #[0,0,(-471561),(-670362),(-670362),0,0,0,0,(-669957),(-997027),(-1141411),(-1141411),(-996558),(-669701),0,(-472828),(-996828),(-1262648),(-1376769),(-1376769),(-1262648),(-996197),(-472032),(-669957),(-1141411),(-1376769),(-1442305),(-1442305),(-1376769),(-1141411),(-669168),(-669468),(-1141411),(-1376769),(-1442305),(-1442305),(-1376769),(-1141411),(-668672),(-469176),(-994792),(-1262243),(-1376769),(-1376769),(-1261922),(-992688),0,(-5608),(-656107),(-994275),(-1141411),(-1141411),(-993955),(-659456),0,0,0,(-468103),(-668267),(-668267),(-468508),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,some (0,5),none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (6,7),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (0,1),none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,256,(-16),(-4),#[5],{11,17,23,29,35,41,47,53,59},(1, 18446744073709551583),⟨#[(16, 243398819047483234784707411508224)],#[(1, 0),(16, 243398819047483234784707411508224)],(-1024)⟩,⟨#[(15, 1038479654464744535828048082108420096)],#[(1, 0),(15, 1038479654464744535828048082108420096)],0⟩⟩,
  ⟨7,768,(-59),(-47),#[6,13,20,27,34,48],{41,55,62},(3, 5380372916045704068256906679127931908412667429806070263222),⟨#[(17, 561051224334954286566781987459696687),(17, 70067501244910368102169510877058738421760),(19, 4645510747835852502597910097413109472916668416),(19, 4228568121511275983759979560121183264871809024),(14, 4260668234381447903208250093845683),(17, 6811514678633166969196745969272787828736)],#[(1, 0),(17, 561051224334954286566781987459696687),(18, 762967278110302004803782016421909494440623836740865008095507651311210083105376303),(20, 1440617472828471664179322533076532723119164558195998160128479451064351822789332635203493721246797943919726840575855035838232624367663),(20, 3473479473396063782499237166195346728287137301116894667272272257211198117407890907573857973503431515106750056005281057163641970051431262407848267347190280986776427810677327919),(21, 168776357980244489207882266942189558887441141489673073879997333371770368682132793428707641133479645753900648735904987075352403386699844393695468562111918935926595243395547695517717817065230142236842990935155406645511848942650594),(21, 30441150634668991532101600294812157319442370899820338212504392004832429126132308428197447903547820764721361126747642821405076055477316574285557043991674645697001739916211630510823788672326169013935919693006253883575079650812534318300908724815172198274599895943295459673314)],1161438⟩,⟨#[(17, 556487647356803420678769954622145301),(18, 11167769601616194856639493252686414931820544),(17, 220848386864634402611001058995733276),(18, 16469573378617554320891083989496638893726642),(13, 12222596971677932934932906890846),(17, 556487647356803420678769954622145302)],#[(1, 0),(17, 556487647356803420678769954622145301),(18, 950051798113691805712224082048600009296070044548375921617211744480772447001117461),(19, 169494311048563908451884967595418075998817377697919106902987435149652652145369724355962604570371691339897679353214718650615345),(20, 1226063833061044556245760031495763921745517687112233711588845868689535864565377143581411461842123470088470460387462523372639748213277900824806677342119978678429559504287834595),(20, 1734847626710554524182564455387316584254442074979369267502243856254087116677120670459543181574409775527569780699901166624926952743943478583808103218838439570007865325778640804448777048350225332099728284207592974071873),(20, 2418024680097169222060547841458262138201821805751846862444323341997845548049980297151615798646422065621252589437063645183465450138790807949295173469185696011116402834230964991923959282051889204086853632570303124522221095074632867773098600252203820305173461847)],691333⟩⟩,
  ⟨8,512,(-30),(-24),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(12, 32787215763515679556821446350),(16, 169676433238471185466839013109313111770),(15, 872331983689231489670155025856519215),(15, 746009281614767108182236013641191429)],#[(1, 0),(12, 32787215763515679556821446350),(16, 926708218165524694553143025601119719184243339251826681369999778789201320),(16, 7822007036412332297115808879362239718278818383913236795250511190355426531990214035882929270604030185796055),(17, 14490291164503243983424600629078212394595306972654449304792236721076292593971635982795840806270433541657005151154960782909174345523624026135472947676)],77513⟩,⟨#[(11, 124580159898278172674868820),(16, 59020442385176316042229368072),(15, 1063754281955342650029572003948358027),(15, 736352534692034005232247595396581892)],#[(1, 0),(11, 124580159898278172674868820),(16, 22215335339296128934671235199949215252368318585783948145284604164623196),(17, 7940189484207942415924761338930559962582942467448168549024892539937322830517730578833863538284078798775785043175),(17, 8818811828107458454374219567731013244478414431182819350801972123500546512374708651346616408668826828163162508870937755444827015302839516268838485739)],95612⟩⟩,
  ⟨9,768,(-33),(-13),#[8,26,44],{17,35,53,62},(2, 340282366920628978453544255163788492799),⟨#[(15, 24687605988267330872807927777328),(19, 4879669384227382205207875190343137060533043200),(16, 164671116581499755072180390506576131260)],#[(1, 0),(15, 24687605988267330872807927777328),(19, 53134898337107107831604325634057476404491946961200319020243448169934488567235442903088),(20, 1299256980042670426814839264612639227100565359497942242914533101461141694369970928252723516086533952014812860639804207155986831555820)],498614⟩,⟨#[(15, 56284803825338162930238269203349504),(19, 2402753977646230444689956238931341405974),(16, 237878646349088680580626568380319576828)],#[(1, 0),(15, 56284803825338162930238269203349504),(19, 164484592192188682425404657712483822479421695395152013594094087146063293786439872278),(19, 60941498256171691729320720634592999467337231307244431919402045561722539581120125111564149985604883457746368305250895330124306)],405079⟩⟩,
  ⟨10,512,(-16),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(15, 560376350496615526944619553818361382),(16, 290428238947244988374516920282479855616),(16, 225984336184457689213317625112972829265)],#[(1, 0),(15, 560376350496615526944619553818361382),(17, 30808738709940873049722904054351387004966463751674226495520477774585707382310),(17, 33252968838950259581022571682728112887027976380011171813674616214141038454470928826062794162058100126914328815735)],78581⟩,⟨#[(15, 344092097750621161538008199947101240),(15, 759673090705104385334648096441519171),(16, 183533818721105312160537293345372930726)],#[(1, 0),(15, 344092097750621161538008199947101240),(16, 733567971444419157891243826146943289978981150115014136867429148423581819),(17, 18364588378360002242587062068026780552863763215477766355364713100591374097970529440463835380471658784516420596513)],70287⟩⟩,
  ⟨11,1280,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(17, 623364405612409969739113386727966768),(14, 3492887899153329488767540348007228),(13, 506005040564263996775376943),(12, 34569932722868998119383404330),(13, 13228627259830905068844778511630)],#[(1, 0),(17, 623364405612409969739113386727966768),(18, 79762736631026361758015886690767773597937531330112638316456443629041615377021804),(18, 6785463203224272967296758637052850789388037876144597376580436286679869247923516241455009187034510596501376091684094875),(18, 670836511152488772896384968496213110228998750387171376715268045246817369553499561053769109208587505944817412219591783303554265098423724625849420412286161605),(18, 80874331234984418558529681923208221102344268963077646979817127943456954787116100875993758512804094089133191124294204143904326513882129682393526386463763195862006020815851591625899115543605309395)],148939⟩,⟨#[(17, 618795791920466471569667433957819158),(13, 13157861880283447554877106624479),(13, 1505598903674913687580017429),(13, 14347725202513229069317753993664),(10, 178877700987862545180)],#[(1, 0),(17, 618795791920466471569667433957819158),(18, 38460963373628155536464841916735093034101236726542726876314841520930568205245173),(18, 3271896912729299070839797263316492367675079525491730007622628488618327042151671063657336234297457246788524800122560010),(18, 581852141408858546418977229278383372502255357292132363051039853231635306464366581552602726939331733178053027173958363536323118608099502592668961904762042314),(18, 49498505969155744151679827346219501817390917484258432921678595632723313026027232837852538930602338630139475100667068244981093279330768545224703405544653111014278426091714563840284039649692498662)],141357⟩⟩,
  ⟨12,512,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-4608)⟩,⟨#[],#[(1, 0)],(-12800)⟩⟩,
  ⟨13,1536,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(18, 41888697585734270220918235253954054191),(15, 613723878582166383873060750051854153),(12, 987628505838167900362800),(13, 5818318237744867192660257871197)],#[(1, 0),(18, 41888697585734270220918235253954054191),(18, 109492638543425420416003991083260639050828618594117403855653383539325157282697080),(18, 9314603550993894527817696866326796294902176897081600579338192660944993984308508567293924175837992563593372883239327656),(18, 915478792185263141804897235900065345194500651052743520981264527551414496467413536222213180285011233786256676350117784880188808525325173758321300564329393413)],158264⟩,⟨#[(18, 41596629773291395941539019070970266390),(14, 2962046405365316009323871676032923),(14, 195703363781127686266720027414),(13, 15211807400295576243254607149849)],#[(1, 0),(18, 41596629773291395941539019070970266390),(18, 67640850791525800896821204598512561842947168815930549909494179978557798579972785),(18, 5754247202008654087023257735897964099128364802300036307847057843956890289865433126848878647230076547706235797227187655),(18, 811305832281706017584837594253610519862985761123295840431414280259951850984235607947886553763684145425752697859840081655854020982079003289733245646004308192)],161033⟩⟩,
  ⟨14,768,(-26),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(17, 2041694201644476651391361600552215621632),(17, 2041694201644476651391361600552215621632)],#[(1, 0),(17, 2041694201644476651391361600552215621632),(18, 44464247076435573295799862119529886071362400644469260193789508719004063440789504)],3072⟩,⟨#[(18, 996936208776454517395561733849233364),(18, 11284205996635896253689931919793469396)],#[(1, 0),(18, 996936208776454517395561733849233364),(19, 7863927509862934994827803836210788175969075620274303776072894098948964384796584)],34772⟩⟩,
  ⟨15,1024,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(15, 699540307361847720302880245296568325),(14, 3516598173618549556301874732204032)],#[(1, 0),(15, 699540307361847720302880245296568325),(15, 46636462203666212430434228013019556464879216942941794989707987425285)],17245⟩,⟨#[(15, 553001561635001519044134844049176662),(14, 3700272111166462123376161214738610)],#[(1, 0),(15, 553001561635001519044134844049176662),(16, 682314426490205883261670650075431692051994823995216334965766956608874760)],26098⟩⟩,
  ⟨16,1024,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(16, 324538361076853835097864534722126),(17, 20769821265484127514786975570792448),(17, 20769821265484127514786975570792448)],#[(1, 0),(16, 324538361076853835097864534722126),(17, 13803913946765195954729076470506017145171534495129153046410619507938894),(18, 9619777203652968769943172851088099513386153319236262661109087690536626353414934359576563949062155521555518367310)],69632⟩,⟨#[(16, 257802082307608309670082400859524694016),(17, 46278692671931650878189691154640240902144),(17, 46278692671931650878189691154640240902144)],#[(1, 0),(16, 257802082307608309670082400859524694016),(17, 52688690806446076775811603389409808535240719288821714384140421119265216659456),(18, 116306564846812480502956095656524485529010343447693563315331218026351465362762626929202478298951407114292480452954423296)],69632⟩⟩,
  ⟨17,2048,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(18, 41889022105525122550179819458754775087),(16, 2438363579686513588743061274560559),(14, 199166194417548844407591585839)],#[(1, 0),(18, 41889022105525122550179819458754775087),(18, 3563526508643223966161298545368497011387396266209206008981386652717741248606),(18, 303151308736803517777160558839090014413593252803806680399186438438463282527697401655879231060427375901031580309645)],177057⟩,⟨#[(18, 41596629773290649804788439844851024662),(15, 36984593474058463456494469055254),(14, 189571330287181009390735966998)],#[(1, 0),(18, 41596629773290649804788439844851024662),(18, 3538652425035917258866664296971231591764466655843965737312912704741092623916),(18, 301035255725565656150290446687440490134419778419718655483077290473084581315134419687591801653789444509238248081730)],172581⟩⟩,
  ⟨18,768,(-7),1,#[],{17,35,53},(1, 0),⟨#[],#[(1, 0)],(-37632)⟩,⟨#[],#[(1, 0)],(-768)⟩⟩,
  ⟨19,2304,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(17, 561056295749853996468954533737793583),(14, 238782903374473627521219348527),(13, 4357634772026811841022721502991)],#[(1, 0),(17, 561056295749853996468954533737793583),(17, 372886184625976859511628767471113969330528549514748734354501636612558942),(17, 516931135568987605655837945703141240030580102159078555287666068053481319071511656706182489894406110394203250541)],125797⟩,⟨#[(17, 556482576715817232586874248390509333),(14, 230948343873339720132486136604),(11, 101549768856710853247042997)],#[(1, 0),(17, 556482576715817232586874248390509333),(17, 369846417034670647981004133871812320705266826498535562399645613348881969),(17, 197524887178783502258852482503220228803518699472960685221740640562221143778135564663047044644842560414649027558)],121184⟩⟩,
  ⟨20,1024,(-9),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(17, 16333595150579914524881456566988125061120)],#[(1, 0),(17, 16333595150579914524881456566988125061120)],(-1024)⟩,⟨#[(16, 255213722311929318472174731895125360640)],#[(1, 0),(16, 255213722311929318472174731895125360640)],(-1024)⟩⟩,
  ⟨21,1536,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(19, 510425984278916253453180690907370262528)],#[(1, 0),(19, 510425984278916253453180690907370262528)],(-13824)⟩,⟨#[(17, 49000847759777414967606156804714802520064)],#[(1, 0),(17, 49000847759777414967606156804714802520064)],(-1536)⟩⟩,
  ⟨22,1280,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(14, 796718408288809192338703730903506),(14, 2493521890743993147458649841704636)],#[(1, 0),(14, 796718408288809192338703730903506),(15, 17084023439905292295593754076125286450922367716118256711331027036302)],10382⟩,⟨#[(13, 1450510429112588846928306176),(13, 19498598511878004983246025170627)],#[(1, 0),(13, 1450510429112588846928306176),(14, 790992514030176377136650528674867473760269403045955368038637251)],7875⟩⟩,
  ⟨23,2816,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(18, 46821080437151276237814534133786871856),(16, 286316879228599764870537970343192559616)],#[(1, 0),(18, 46821080437151276237814534133786871856),(18, 399068466952469211814812817149368075800473429761520849416407255190928548853450800)],185246⟩,⟨#[(18, 46528688104916803492423182351271199509),(16, 3340455141821264096805943080256277)],#[(1, 0),(18, 46528688104916803492423182351271199509),(18, 3958226283471509413026138065193237116828249776279650546129672082550503245354)],185539⟩⟩,
  ⟨24,1024,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-4096)⟩⟩,
  ⟨25,2560,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(15, 12677279750225694093988146612271),(15, 1123667106748152352294044846311930345)],#[(1, 0),(15, 12677279750225694093988146612271),(16, 746806130593235271172956776242291994188039971881394588277404579475128856)],31209⟩,⟨#[(16, 1818565674332764158412707692872470),(15, 830780173871580453806859905723979832)],#[(1, 0),(16, 1818565674332764158412707692872470),(16, 552157575387973470016412954735813296262489047252307887402250339433929550)],35297⟩⟩,
  ⟨26,1536,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(14, 815416255851248978572278143075853),(14, 3447467383451505666143283608479358)],#[(1, 0),(14, 815416255851248978572278143075853),(15, 22134228085116185322117026043622708734865378359490428603880666672267)],12427⟩,⟨#[(14, 98808862092957361262246723587),(14, 3495668377950427057954847516617497)],#[(1, 0),(14, 98808862092957361262246723587),(15, 18150725690592176396849899463484893279512369929254257089823514536732)],11033⟩⟩,
  ⟨27,2304,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(19, 191410291732786441318013483481249014784)],#[(1, 0),(19, 191410291732786441318013483481249014784)],0⟩,⟨#[(19, 3612725507388587114858857256503612526397760512)],#[(1, 0),(19, 3612725507388587114858857256503612526397760512)],0⟩⟩,
  ⟨28,1536,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(19, 127606861155190960878675655654166009856)],#[(1, 0),(19, 127606861155190960878675655654166009856)],0⟩,⟨#[(18, 522673715598167499538987587363996986204160)],#[(1, 0),(18, 522673715598167499538987587363996986204160)],0⟩⟩,
  ⟨29,3584,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(17, 529902693757283756006216669433169968),(16, 204926371211796542215021145493596754467)],#[(1, 0),(17, 529902693757283756006216669433169968),(18, 285626873742164398002660277774414693405162194371465975259962151188151400204622419)],129635⟩,⟨#[(17, 525334091477599994649833045926216469),(15, 804512605598190706047766921005617294)],#[(1, 0),(17, 525334091477599994649833045926216469),(18, 143527702292154243201311793319081236548320329865039960504634034327607105705759651)],128734⟩⟩,
  ⟨31,3840,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(17, 467594753919202597147889613572933680),(16, 227658512592535887575018036689964994365)],#[(1, 0),(17, 467594753919202597147889613572933680),(18, 317310265787903942250218733389190056509231610316288999587129335536440165977593709)],120701⟩,⟨#[(17, 463026098601525277658464497707647766),(16, 184193795591875808494028687895293169064)],#[(1, 0),(17, 463026098601525277658464497707647766),(18, 256729036127089649049329939265188275630197651378498903478902804425067631374799038)],119800⟩⟩,
  ⟨32,2048,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(17, 46278685177365670629936706075709163962368),(17, 46278713441119086662676403746297673154560)],#[(1, 0),(17, 46278685177365670629936706075709163962368),(18, 1007857963237329649333115250586284660158424457216351912985460006840212863542362112)],69632⟩,⟨#[(17, 41538964637567941903346846560492647),(17, 41539180272893674502972782748310631)],#[(1, 0),(17, 41538964637567941903346846560492647),(18, 226158616799888228896742552829278881868193217086457252411701861560568395982)],72807⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,256,(-16),(-4),#[5],{11,17,23,29,35,41,47,53,59},(1, 18446744073709551583),⟨#[(16, 243398819047483234784707411508224)],#[(1, 0),(16, 243398819047483234784707411508224)],(-1024)⟩,⟨#[(15, 1038479654464744535828048082108420096)],#[(1, 0),(15, 1038479654464744535828048082108420096)],0⟩⟩)
private noncomputable def test := oneRow pins free more 128 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h17 : q 17 = (0,5)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (6,7)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7))  :
    siteScore q ≤ 137613 := by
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
        128 * (∑ d ∈ range (64+1), parityCharge 8 d) < 128 * (4*((137613:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,17,23,29,35,39,41,47,53,55,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h17]; exact Option.some.inj ((show seat pins 17 = some (0,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 128 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D54fb05307cc8

namespace TileEight.Pack.Dfe71f0dae012
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[(-182651),(-172411),(-169211),(-156564),(-167500),(-127417),(-218045),(-127330),(-145919),(-119549),(-228072),389760,(-233874),(-158459),(-89491),(-96166),(-233746),404608,(-218045),(-41222),(-192973),(-124534),(-246290),610944,(-140746),(-122901),(-287499),(-162638),(-219538),871808,(-211517),(-52374),(-130594),(-155879),(-119518),846720,(-182651),(-140371),(-133885),606208,(-182651),644096,(-182651),(-68692),(-38243),(-161186),(-182651),909440,(-217037),(-58217),(-134818),(-65493),(-182651),601472,(-122508),620416,(-125202),(-141819),(-182651),1110144,(-182651),(-139984),563584,(-51742)]
private noncomputable def cols : Array ℤ := #[0,0,428349,379023,379066,428656,0,0,0,379108,298192,262054,262236,298192,380358,0,427837,298192,231718,203131,203131,231718,298192,0,379151,262054,203131,186747,186747,203131,262054,379728,379193,262054,203131,186747,186747,203131,262054,379492,427171,298809,231846,203131,203131,231846,298320,0,542135,381205,298320,262054,262054,298320,381796,0,0,0,431381,380144,380031,431688,551048,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,some (2,7),none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (6,7),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (0,1),none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[0,4,12],#[13],#[],#[15],#[0,1,6,16],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[],#[],#[],#[],#[0,7,18],#[1,5,11],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[],#[1,7],#[],#[15],#[25],#[],#[],#[],#[26],#[],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨4,64,(-62),(-66),#[3,7,15,19,27,31,43,51,63],{11,23,35,39,47,55,59},(4, 62238247965057403618151970195548813606125530739376294681672174449125108550041),⟨#[(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472)],#[(1, 0),(11, 294194332397315870455017472),(12, 1456500270452190916067543469463550856545009459268771840),(13, 88614216065312807884414609515029834163454510553221288253551504560470336059539185647616),(13, 292531321477901376795556080170337380548405265734625034020344730718202739441178106812405852309551650313332708261888),(14, 31105448398255774823632170744917428493821477836765437250509087864444705317743103854175390972633475144171377439318175443646911652080352997137164741738496),(14, 11829255538037428456322608986064893985100766859576214454762281474589155244238438322538460023958783515367789935977645278804639787684205649262153265463362079261493466366453589370830848),(14, 4373648415592371679711607116726768428149068114733288459138094391246351956512079528912924182081772104143394399351751860233894723010136430916206545203074480090271573671865981021727827410912306495207788121636044800),(14, 1584073972148101298125689702445597641736317189628068622237831063882332813308077848031239645603229550438134406429336635510538697945295533216041834567648172968991158469696782326074125758852431075634317792984324544137918782565454615677350805504),(15, 5208879266182325477648986457221563386901270677324612326170295030940713937185381717461048952156594839633332762943785553458790226225295566908454341459780257850648960728309063646087799041868103746648173441588839616553806945135583243948255684230868211746544931904475291787714765292521055256576)],8640⟩,⟨#[(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242)],#[(1, 0),(11, 13442353779366328149242),(12, 16632701569566016642065901800573156246031627971060),(12, 321723238038290012518618067152072765274042773836971747595725318204051132142),(13, 835037350317964842140198394845343413058428324854957397997981020915918814268436374235507252014789696430691304),(13, 2067452340514762495328886295541149360027713083127450160514197467395473421760160725531114395801950336326099882604696252182055751904499938),(13, 5118764063274992961640239043625953690301597746219819758673625041863510737927332655053217244882730567770680922170690183388495101281515526748266926019331068409470428),(14, 3566822440000979194056659241160521372906818545747943838329753560548379051754092931701914914878222766700041892396333017452628936476614257404437785972623554135450001799890227317621556332227903776863336014550),(14, 1130371151743689756664968645220306379903990096259333010251733098081084032361174515856751215855574830805079270021773934017061730984604372242919416878051667981229985627557880623208175317531887834868777742514281741753216671520400374933456),(14, 358228917247140824420450723780960414992080102962657415951927549588948605001956312085770275466776743793467508400308155703896793879846296054729906577352714238259089783142295289443650604473301727136013940565604528237624851624645177219027743181722000701420305150979274)],5460⟩⟩,
  ⟨5,128,(-58),(-56),#[4,9,14,19,24,34,44,49,54],{29,39,59},(4, 69475253542284404761606490943227129538922972906915399477612092099766722271641),⟨#[(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814)],#[(1, 0),(9, 759568905911531814),(10, 57279256564940211885621908916885051181644),(10, 67623410341491186064601090465172518409234243971422677023662962),(11, 10704890317962448109460758599287194124841217936740078637816842492645740162696765614908994712),(11, 1617677287690932611678030338464717671628187927183754252157942673245940717466409941819803988860785179813046515443134),(11, 244456480111716372840134368244133572829841844538528665008275452937329641982114876394465154379580661259812627908109487650274453379238713060),(12, 10392950925471320142794296643664659593656920527829277480343526701582675085721569509782929899369722411416543969471965910102739804202527848991294887033252468456369385563135805450),(12, 201028907452640552235568281460353685308518194236815758827458828167678639696265888291904506622897783096230180470383345102508161113726093459819892794995645384949375337197347127435018731354642501157808432),(12, 3888464587334670636859157793337722814581599867547532290508254689649168035280991543986420985764118788893241240279593182946486534658563762916487992924557605933951861184110328181460230514089348348079929868679669312171548409514582)],1428⟩,⟨#[(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814),(9, 759568905911531814)],#[(1, 0),(9, 759568905911531814),(10, 57279256564940211885621908916885051181644),(10, 67623410341491186064601090465172518409234243971422677023662962),(11, 10704890317962448109460758599287194124841217936740078637816842492645740162696765614908994712),(11, 1617677287690932611678030338464717671628187927183754252157942673245940717466409941819803988860785179813046515443134),(11, 244456480111716372840134368244133572829841844538528665008275452937329641982114876394465154379580661259812627908109487650274453379238713060),(12, 10392950925471320142794296643664659593656920527829277480343526701582675085721569509782929899369722411416543969471965910102739804202527848991294887033252468456369385563135805450),(12, 201028907452640552235568281460353685308518194236815758827458828167678639696265888291904506622897783096230180470383345102508161113726093459819892794995645384949375337197347127435018731354642501157808432),(12, 3888464587334670636859157793337722814581599867547532290508254689649168035280991543986420985764118788893241240279593182946486534658563762916487992924557605933951861184110328181460230514089348348079929868679669312171548409514582)],1470⟩⟩,
  ⟨6,64,(-12),0,#[5],{11,17,23,29,35,41,47,53,59},(1, 18446744073709551583),⟨#[(14, 81129638716911933709939915105280)],#[(1, 0),(14, 81129638716911933709939915105280)],0⟩,⟨#[(14, 3975530553237466028483232464371712)],#[(1, 0),(14, 3975530553237466028483232464371712)],0⟩⟩,
  ⟨7,192,(-59),(-47),#[6,13,20,27,34,48],{41,55,62},(3, 5380372916045704068256906679127931908412667429806070263222),⟨#[(15, 33863645271052448669631326782448),(15, 982712893564901154654228360768454656),(17, 69444687772208724791986235977273101647872),(17, 59257396207882242685849327207780968693760),(12, 43412630075207492902394395487),(15, 71832345760556040587921410426732544)],#[(1, 0),(15, 33863645271052448669631326782448),(16, 653125926706189818701313860843514226696727135822897731701927790784414704),(18, 79243341899465284491488886401384480724136910759761092951955492182023897709824105534637771024249317243785828163071247344),(18, 11410983905183526733445725926908350498264302361949552076225903937424123281757501970243304767088626903977509434206800227818746379382688589777147195563430118384),(18, 980737352062959651203452513687203443418707923228720041459901687463733666176333943945527312733800243589466736190379921982567182991495519425193999312549150822553013933388210812558554550654835363663),(19, 369887222094743083921570794817621947653945684345009811263862166057616891710891617456713153190084393958652607408127444237160446940132094661290681989302792185893199973776287222416934051281356877247871446515853736740349406993950324955738409299087183)],274420⟩,⟨#[(15, 33195137248592540711552573964629),(15, 1214669449995065524241873155500998656),(15, 13296137216439973584422695965429),(16, 241576148332988672672684628245118724666),(12, 52678442166047956675227957923),(15, 33195137248592540711552573964629)],#[(1, 0),(15, 33195137248592540711552573964629),(16, 807285031886306476813429942261200159666943891055172405560855401840116053),(17, 8790428441845334245295160277361131254283966418288470251058028066787766894391794587891506252921635172096936383562),(18, 4004974763068298076519642063589134307032393598738611763424476139334748381317851504655801052160259092004735778898382997970394138150756157016983539422107811460),(18, 352837968656098886145357134668804500115917916316246525045267239522215921497121231605988243160338380817627677358867713773293766640869560519498685403939275898203632683542253132415039111258802506023),(18, 30016134778556965436003645514214385106116943632215864554330051443747363891330917264632447128736989636862097104619218481446682455266058484850749709077589195702074130680756496471281614644984569539309986117575675153144443414153281161852)],165421⟩⟩,
  ⟨8,128,(-30),(-24),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(12, 2418352307572359954598913),(14, 2639423768423111172988386484813824),(12, 203701798315249741577217),(12, 203701798315249741577217)],#[(1, 0),(12, 2418352307572359954598913),(14, 836466781074608552626556636135008981656637407202881105422076929),(14, 265086904275050622383126592048612310033436835766989779958477707298676696683056910813333723138),(15, 22550351252000898143751614593678407185508200099437361633679189306397635948878936205498895339080572956144691324218572947826547729411)],13963⟩,⟨#[(11, 251687986195503131718058947),(14, 20610483057264196689173612733032),(13, 11180099638257409791314743381732),(13, 9615152395001659629028845743212)],#[(1, 0),(11, 251687986195503131718058947),(14, 173763920078625502339719365103149701494944487382011832998438443),(14, 198783278596712553390874583560344278213703256707905297597722980376878596326545524822964909327),(15, 27424315425821854792304678697248065027114125597708364642056670678758169269311821485528537601634857347440343114469662477746427412859)],19132⟩⟩,
  ⟨9,192,(-29),(-9),#[8,26,44],{17,35,53,62},(2, 340282366920628978453544255163788492799),⟨#[(13, 1329603772872769471251866608),(17, 73017717133795691251946687633317331730432),(14, 2830232418162679730403037829640034)],#[(1, 0),(13, 1329603772872769471251866608),(17, 48528606549728688990939028435625770853567895431702362413250836202051209266160),(17, 34874371870259738846829933735372787039226670438909230201739845650023145255410313254934787524095570363585435808594)],124665⟩,⟨#[(13, 2205236545178172138470769217),(17, 146035306157100793175633987565993002),(15, 761778687599373916440067331848155261)],#[(1, 0),(13, 2205236545178172138470769217),(17, 97057108658519836066468127590684510642833215125522273270617112609635947),(17, 5513016711239145604488662010606678691457962566466270450088356890811361559815384391947665496825128250403867815656)],101900⟩⟩,
  ⟨10,128,(-16),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(13, 8112159724471853364298655731559),(14, 3167997587983436657522347968069977),(13, 12593654007480707614821183877954)],#[(1, 0),(13, 8112159724471853364298655731559),(14, 1333040251860397413283874385014751701448522590686423871487103168),(15, 1225427716631896357034217442345942295581408628447057281412498450442089060019175045764357963552498690)],18735⟩,⟨#[(13, 10583088042887539951217257492937),(13, 11305030608290876590959506756333),(13, 12921755529637908241133711553914)],#[(1, 0),(13, 10583088042887539951217257492937),(14, 887885126330749852645879703494999487167996897650731777579001014),(14, 447506085872183246076986491521392200657994393878992449544884101569599597039569063191977278000)],14617⟩⟩,
  ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 37665496122285407534646005892080),(12, 65665535421187279178509158509),(11, 25008065680654141722154090),(9, 931564145111469509477),(10, 231621931084445804887903)],#[(1, 0),(15, 37665496122285407534646005892080),(16, 91515971533737670407412557974772252497410487262531265605298914352041053),(16, 498275811606527729580469306341238326707660328041296743471367704341425845493773355349103620759752042090695),(16, 2660607762617970777961115013584192719249148264247900885283543805188023311835918993042790169138289394457416415107510949426577340225165791788),(16, 14554373249946842591552352709192979217140005381553156802818408404538657306824725564158978929981793142305135044670962471694876153998597408780417943578271810623979784609469835)],36276⟩,⟨#[(15, 36998243795963913503901793321301),(12, 63497199459745833786653965522),(10, 831111110816304497403881),(11, 231962696969777362107444735),(11, 205692416677898990463389009)],#[(1, 0),(15, 36998243795963913503901793321301),(16, 88496189700007616136687473904750753657513923263873905967632717546786343),(16, 557908774002888467208160904546635276726937967593558981451923286575004049720281428786865604429345550045712),(16, 4012542440849665893852003348344110260890335072256362792369575119176161919353984700909718286642244768097275085463683317809685453134521440271),(16, 25970752746416860306612489049929823584853567373987515217542646076696951339978867696197102540928667648236273335463969064106074679758324091874006057379348427603425691806801248)],37769⟩⟩,
  ⟨12,128,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-1152)⟩,⟨#[],#[(1, 0)],(-3200)⟩⟩,
  ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2532331078272413091973507185247216),(12, 70095918251939425588256299000),(10, 917420147903778679749),(8, 12103608690584277)],#[(1, 0),(16, 2532331078272413091973507185247216),(16, 97690525828284332228702136595894038812317632216510980648371597496945640),(16, 507238210366816552013463511241495218592828584836881859627080360953021686359186461273825724792573674327981),(16, 2633731366216449619632437704033886404984884323849514539286890411594259664737449864069381041158355664593464425292073647406273086551808020610)],38257⟩,⟨#[(16, 2489547217684806363974079455560020),(13, 10763634162720549319127678464166),(12, 11175797406921418729578794),(11, 225615836448341519046280704)],#[(1, 0),(16, 2489547217684806363974079455560020),(16, 117209602909666036558797781415875979014265621528735294016649419401990650),(16, 608587053003657658308194871010657026537885539877900453664542788979081883601370847329464196046749187314468),(16, 4245151417465279404227348783373175379642779004912906807598260941151241303848329694994933537042211376069559436475595429300342265985362696484)],41207⟩⟩,
  ⟨14,192,(-26),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(15, 31153781180226727460003805048892416),(15, 31153781180226727460003805048892416)],#[(1, 0),(15, 31153781180226727460003805048892416),(16, 41410794027260384471877002134348534560132503567940349491121623146747904)],768⟩,⟨#[(16, 60850942758580221297125775935232),(16, 547634344028380452818972913469184)],#[(1, 0),(16, 60850942758580221297125775935232),(17, 23293591382923507757667033239601836879719682532795913783838245082172928)],6912⟩⟩,
  ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(13, 12034044467671423275957649494232),(12, 59682312755834542440699488827)],#[(1, 0),(13, 12034044467671423275957649494232),(14, 797989788952680997311319181386835689220367738443245537554160403)],7479⟩,⟨#[(13, 309535273588870025261603038),(14, 1385963421860317597572099060066803)],#[(1, 0),(13, 309535273588870025261603038),(15, 7196062462289309796418718616707295181142940549787310744189880812241)],10739⟩⟩,
  ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(14, 19811876700811141176699876352),(14, 19810718540430839164247749632),(14, 19810718540430839164247749632)],#[(1, 0),(14, 19811876700811141176699876352),(15, 51428294757485796042942188920442985381843056753481006379460608),(16, 2187384226519106673774567055825146341713721782177377856845234194431010687621790682166792379055512576)],13312⟩,⟨#[(14, 3081833983133979888278802247188480),(14, 4190119165461324190965994113466368),(14, 4190119165461324190965994113466368)],#[(1, 0),(14, 3081833983133979888278802247188480),(15, 37757221285750469703660857197369048350063707133836296395921725325312),(16, 5062738867421904497125852647644320846525143831368724153505101849426009464022416010050525054262739067731968)],13222⟩⟩,
  ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2532251850107537632290505064252400),(13, 2232251783447972525405578224),(12, 22988827106028732135586044009)],#[(1, 0),(16, 2532251850107537632290505064252400),(16, 13148239771900543166158287430140046999476575610883651389600339396576),(16, 166371854262084109217472482903636306572062445315546802724833224305723456850369775951485780306617858920521)],42566⟩,⟨#[(16, 2489547217682445144703847613989162),(13, 2069329141236725018692927786),(11, 261126352894619461724622825)],#[(1, 0),(16, 2489547217682445144703847613989162),(16, 12926501265982490660112673423297625280678816619070932602995809452628),(16, 241823255246631221737981879657232151766920969531136731487177836150668055588655020980419336164183146302013)],41359⟩⟩,
  ⟨18,192,(-3),5,#[],{17,35,53},(1, 0),⟨#[],#[(1, 0)],(-1728)⟩,⟨#[],#[(1, 0)],(-4800)⟩⟩,
  ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 33863645271052451660301880591344),(12, 13117214167647612390708208),(11, 38152146407484827124327617)],#[(1, 0),(15, 33863645271052451660301880591344),(15, 1373676903990491147426624174393925163049877642089325702175590368),(15, 16877134211870332700881435807239320898200480430964227587357870339759945736949089263587162579111073)],30772⟩,⟨#[(15, 33195137248592540711552573964586),(12, 11685987102428341514969665),(10, 785021947655278027541442)],#[(1, 0),(15, 33195137248592540711552573964586),(15, 1346558532560453065203681188361371519111935392282411184605332331),(15, 44377706531952190500124613156150058192177478724064511045816604117244467045983322681876776673642285)],29674⟩⟩,
  ⟨20,256,(-9),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(15, 249232784510872182700331008719343616)],#[(1, 0),(15, 249232784510872182700331008719343616)],(-256)⟩,⟨#[(14, 3894341488562743757134070768742400)],#[(1, 0),(14, 3894341488562743757134070768742400)],(-256)⟩⟩,
  ⟨21,384,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(17, 31154375370588168882575605493769216)],#[(1, 0),(17, 31154375370588168882575605493769216)],(-3456)⟩,⟨#[(15, 747702156600474111256012641345226752)],#[(1, 0),(15, 747702156600474111256012641345226752)],(-384)⟩⟩,
  ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 6047581658255662649616997),(12, 23617576287730924362232147754)],#[(1, 0),(12, 6047581658255662649616997),(13, 7486580037401167707558123532252112656619743967016431294863)],3882⟩,⟨#[(12, 6047107691792149078253866),(12, 60571090565825717460560928101)],#[(1, 0),(12, 6047107691792149078253866),(13, 19196275338238888107328735010791543400236614197045334503055)],3429⟩⟩,
  ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2839900994963960983135356581091076),(14, 2102581317894899399199506262818816)],#[(1, 0),(16, 2839900994963960983135356581091076),(16, 178869760909843471042205690074327539881860778194646506174781460837209860)],45294⟩,⟨#[(16, 2797117134376354255136478554095956),(14, 191850405468814668653839483220)],#[(1, 0),(16, 2797117134376354255136478554095956),(16, 14523507090612840065102414748373925203784003237384168896325628330664)],45222⟩⟩,
  ⟨24,256,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-1024)⟩⟩,
  ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773901438729157078583534391),(13, 10639381673659270500766776824832)],#[(1, 0),(13, 773901438729157078583534391),(14, 431605335322515027064268549070621397311363412155621991045257015)],5120⟩,⟨#[(13, 773901436296831190916136960),(13, 12677279719535888924682238301184)],#[(1, 0),(13, 773901436296831190916136960),(14, 514267256257334689590570872140170207640942074301831987215733760)],5120⟩⟩,
  ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(13, 464325707207916667542833808),(13, 3802951857353086022671339229328)],#[(1, 0),(13, 464325707207916667542833808),(14, 154284885124484280322449841096407314894602755041566784928357152)],4240⟩,⟨#[(12, 7256150056986889116926335),(12, 65832137738131936409523982026)],#[(1, 0),(12, 7256150056986889116926335),(13, 20864025617285875974512235400782480276408682583314770415689)],3786⟩⟩,
  ⟨27,576,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(17, 11683024464554946326849750915201280)],#[(1, 0),(17, 11683024464554946326849750915201280)],0⟩,⟨#[(17, 55126035509316436710585263746774298790144)],#[(1, 0),(17, 55126035509316436710585263746774298790144)],0⟩⟩,
  ⟨28,384,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(17, 7788682976369964217899833943467520)],#[(1, 0),(17, 7788682976369964217899833943467520)],0⟩,⟨#[(16, 7975367976566518637037717279196895232)],#[(1, 0),(16, 7975367976566518637037717279196895232)],0⟩⟩,
  ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(15, 31960973332917080950042314725081),(14, 3110301256509505451227528509626220)],#[(1, 0),(15, 31960973332917080950042314725081),(16, 264599574574909489591800627850089480948393368826784445979429111731678789)],32047⟩,⟨#[(15, 31293719382100363854535267909973),(13, 13686071910465930521605483181804)],#[(1, 0),(15, 31293719382100363854535267909973),(16, 149020297883966578780494666625873960344076157326517078178733185278023745)],31507⟩⟩,
  ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(15, 28159188559347628559330864253359),(14, 3664610361488203530908385285253399)],#[(1, 0),(15, 28159188559347628559330864253359),(16, 311751977455696307172098185245831345705065840974236526955159165453365958)],30426⟩,⟨#[(15, 27490680536887722079179350409557),(14, 3198431834112159630380583761915178)],#[(1, 0),(15, 27490680536887722079179350409557),(16, 272093068618278078589531697192443415714112707146896962851634117633126015)],29928⟩⟩,
  ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 3613338682780349068356885452062720),(14, 3613338682780348996299291414134784)],#[(1, 0),(14, 3613338682780349068356885452062720),(15, 37521932260911875415680882525072406037982924905071876588706548482048)],11401⟩,⟨#[(15, 2535567552415812496096232264803),(15, 2535567552415764680534563542115)],#[(1, 0),(15, 2535567552415812496096232264803),(16, 842542587787127854140800769399687527204891372870734330909157009606)],21603⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨4,64,(-62),(-66),#[3,7,15,19,27,31,43,51,63],{11,23,35,39,47,55,59},(4, 62238247965057403618151970195548813606125530739376294681672174449125108550041),⟨#[(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472),(11, 294194332397315870455017472)],#[(1, 0),(11, 294194332397315870455017472),(12, 1456500270452190916067543469463550856545009459268771840),(13, 88614216065312807884414609515029834163454510553221288253551504560470336059539185647616),(13, 292531321477901376795556080170337380548405265734625034020344730718202739441178106812405852309551650313332708261888),(14, 31105448398255774823632170744917428493821477836765437250509087864444705317743103854175390972633475144171377439318175443646911652080352997137164741738496),(14, 11829255538037428456322608986064893985100766859576214454762281474589155244238438322538460023958783515367789935977645278804639787684205649262153265463362079261493466366453589370830848),(14, 4373648415592371679711607116726768428149068114733288459138094391246351956512079528912924182081772104143394399351751860233894723010136430916206545203074480090271573671865981021727827410912306495207788121636044800),(14, 1584073972148101298125689702445597641736317189628068622237831063882332813308077848031239645603229550438134406429336635510538697945295533216041834567648172968991158469696782326074125758852431075634317792984324544137918782565454615677350805504),(15, 5208879266182325477648986457221563386901270677324612326170295030940713937185381717461048952156594839633332762943785553458790226225295566908454341459780257850648960728309063646087799041868103746648173441588839616553806945135583243948255684230868211746544931904475291787714765292521055256576)],8640⟩,⟨#[(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242),(11, 13442353779366328149242)],#[(1, 0),(11, 13442353779366328149242),(12, 16632701569566016642065901800573156246031627971060),(12, 321723238038290012518618067152072765274042773836971747595725318204051132142),(13, 835037350317964842140198394845343413058428324854957397997981020915918814268436374235507252014789696430691304),(13, 2067452340514762495328886295541149360027713083127450160514197467395473421760160725531114395801950336326099882604696252182055751904499938),(13, 5118764063274992961640239043625953690301597746219819758673625041863510737927332655053217244882730567770680922170690183388495101281515526748266926019331068409470428),(14, 3566822440000979194056659241160521372906818545747943838329753560548379051754092931701914914878222766700041892396333017452628936476614257404437785972623554135450001799890227317621556332227903776863336014550),(14, 1130371151743689756664968645220306379903990096259333010251733098081084032361174515856751215855574830805079270021773934017061730984604372242919416878051667981229985627557880623208175317531887834868777742514281741753216671520400374933456),(14, 358228917247140824420450723780960414992080102962657415951927549588948605001956312085770275466776743793467508400308155703896793879846296054729906577352714238259089783142295289443650604473301727136013940565604528237624851624645177219027743181722000701420305150979274)],5460⟩⟩)
private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h17 : q 17 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (6,7)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7))  :
    siteScore q ≤ 137612 := by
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137612:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,17,23,29,35,39,41,47,53,55,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h17]; exact Option.some.inj ((show seat pins 17 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dfe71f0dae012

namespace TileEight.Pack.Dc28947a144d1
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[363290,373530,376730,390426,378650,418304,328424,421403,399745,425984,318438,389760,312680,383514,461184,448922,312678,489499,328422,505165,349057,424629,300134,610944,405530,424219,262682,385434,349056,871808,354944,485607,415718,389991,424474,846720,363290,406375,412518,606208,363290,644096,363290,480026,519962,384769,363290,909440,328832,486912,411034,481920,363290,601472,422580,620416,421428,404506,363290,1110144,363290,407578,563584,489192]
private noncomputable def cols : Array ℤ := #[0,0,(-117530),(-166810),(-166810),(-117530),0,0,0,(-166810),(-247834),(-283930),(-283930),(-247834),(-166810),0,(-117530),(-247834),(-314138),(-342810),(-342810),(-314138),(-247834),(-117120),(-166810),(-283930),(-342810),(-359194),(-359194),(-342810),(-283930),(-166528),(-166810),(-283930),(-342810),(-359194),(-359194),(-342810),(-283930),(-166400),(-117248),(-247834),(-314138),(-342810),(-342810),(-314138),(-247834),0,(-1766),(-163840),(-247834),(-283930),(-283930),(-247834),(-164608),0,0,0,(-116173),(-166400),(-166400),(-116173),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (6,7),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (0,1),none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 17 || !([5,23] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,64,(-16),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(11, 56700697619763096454144),(13, 13880804960577900370109354793446)],#[(1, 0),(11, 56700697619763096454144),(13, 34369450195423765379577928937920875738726025184596526423526)],6374⟩,⟨#[(10, 621022604969548212506),(14, 2863792546029465096066235354850124)],#[(1, 0),(10, 621022604969548212506),(14, 907576952574673733516049318712019140431953911922030111360656486)],9318⟩⟩,
  ⟨7,192,(-59),(-47),#[6,13,20,27,34,48],{41,55,62},(3, 5380372916045704068256906679127931908412667429806070263222),⟨#[(15, 33307793230155228904464906486169),(15, 1035367477285412045377577561206489088),(17, 70557924575231276996235159053201699766272),(17, 60791976674594599096670876690073667764224),(12, 68840467410342801796368961408),(15, 77917254338324447245093765405212672)],#[(1, 0),(15, 33307793230155228904464906486169),(16, 688120286743019499991121959678071649387739181373785819030705850214318489),(18, 81073694146300116500296396832139828088572838439520568397560735245190580670753718947870216326324065884211056569363988889),(18, 11687625657835918979430022350075788013200446758875158094173644919458568847927816255251896490137329038763820827869085624049669319917802067313780059981373243801),(18, 1010125990049949692049106331126284140155114785587002951174547184972628000237798093020955727346240838006046935721972532941823053371255606727752559168904089935686935470541696868902212846689672499481),(19, 381132848457503909478834691160955803942226066322737479983123480693302199582347492790845071240773103638782969007210352841928484217097996087388042811780343106089708963176129622653229237210294790338079335049412640524649901508554876821179136639242521)],280332⟩,⟨#[(15, 33149332069275843314434372829465),(16, 172402463238334574421892390928286482432),(15, 16669680835876421197609302788121),(16, 277018793306783310921358054429162475341),(12, 71335690302027396412962508672),(15, 33150570047095213514356486373658)],#[(1, 0),(15, 33149332069275843314434372829465),(16, 895175783906746031705745154739148677891873216599606026817318788934467865),(17, 9747466763124615093848734069380436395525919552986934690670967918039489484491903042833505085720212983619311110450),(18, 4533223453526757201127515518252157352748018775219241538910166465302499293028018888912134166516514187275046664910987421856932756094019023617737295111718180991),(18, 402071523831412243829523482635465063787161705870350466356257981644985672206261180416016607462638091363007980974308554162906853779199719853267195007406305485214913287340217479951202955391827453951),(18, 34204462451734694119338023036873089035496929537029590796966961015437558017360756527405312574323489910251472048860112837353999714422215808957376592599046167620445350458663245285819721788985933880523827778680742142171267810669520759065)],172915⟩⟩,
  ⟨8,128,(-30),(-24),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(11, 116094657627470613047936153),(14, 3188658247483417093400193964966170),(13, 16607840231938606793362740198221),(13, 11662904085146129496588242916224)],#[(1, 0),(11, 116094657627470613047936153),(14, 1087663869574363639162775143383276213662277806521528438065890739),(15, 1170557192716913747739587372745201420489531308934517043760746099871653331340754288883766164846780672),(15, 60237027621805952093774926999206483071446881776847175394701459670469985761007007103045960465748956158371989204485475720197840286848)],23322⟩,⟨#[(10, 333517133105803328750259),(14, 162259277101212520031065856812774),(13, 14643987646778144411088876214452),(13, 10711810079863379318760470581888)],#[(1, 0),(10, 333517133105803328750259),(14, 79750577739802918985314668381960989696642234627130254167746969),(15, 447770415760023420911994526507641354704588123777743609852028388526521497666900484675476253955670605),(15, 29877529822170030760191809385469836139891376738721643758043982744052783340749117758647693376609084797129721054952245167529183237325)],20609⟩⟩,
  ⟨9,192,(-33),(-23),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(13, 1501326282874515348751860122),(13, 16607422192992089890757428229325),(17, 74130947714766918928748936733960298037248),(14, 2985846026513297346131314868233856)],#[(1, 0),(13, 1501326282874515348751860122),(14, 673679906795655745496690224871073487601350211271091285833406055),(17, 34713496748113539145590320660453610204352693765252585077350165547271714545867502463262252442015959854780513916519),(18, 6686489839114507624738358398703786719425083445296299096906999255051255779863630126034898596357433327954530602987443873788369965923945465544166233723838414055)],131777⟩,⟨#[(13, 1586304307926531753183805721),(11, 208993090752960571885382733),(17, 124748762727390396184275127822007322),(13, 18321203360866559448197113691367)],#[(1, 0),(13, 1586304307926531753183805721),(13, 8482727841128840647542389688609131931572320049440721839462),(17, 406062499583952498252530535455602615978472015564441828352584056817710439696523869258061682217466720250202374528),(17, 1713499430461145614034342582874523255113783637222648573380762974078518418296828830491754797083448619054726024705333426849075697936410540219970707047)],94990⟩⟩,
  ⟨10,128,(-16),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(13, 11727168592702665777188499051546),(14, 4275634942965126527086119614415360),(12, 76760144703189922898758864768)],#[(1, 0),(13, 11727168592702665777188499051546),(15, 29993521770840436449141496462642040965023019230845512304133768287770),(15, 1481552263793869952555893406310775522603092826081407268612090194923446673514889832772893809044170138)],22093⟩,⟨#[(13, 6592301508598422230009677614080),(13, 9126581655961674405378666377216),(13, 11409327672718147650248876708762)],#[(1, 0),(13, 6592301508598422230009677614080),(14, 637605867937709197062994929620483308043555768109175582364802048),(14, 348740907960816908444788727934222036591082050768702830356114661838441217297838471944602038170)],14567⟩⟩,
  ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 37112118412483280924493594034586),(12, 58932593073902970547503786982),(9, 7400357211566454170),(11, 212770989457068095013127552),(11, 228296166820259960354244480)],#[(1, 0),(15, 37112118412483280924493594034586),(16, 82133583044278188649234807178409163486170612784564346662414728518700416),(16, 426461945221015227149275321470489576144632183478575031585151111282890838225269903027655599401657882513178),(16, 3237721558177940838342948366590328494390345463007110768595944095414000761803112604211399333706567660500276750117405638918666650024163284122),(16, 22509981693151006073273732023414505409538256150463782734375785748122709023225759710687450000848093065046011680209186231008289348570411484306446609882691194961768065323899930)],36954⟩,⟨#[(15, 36953676594417009169079611490586),(11, 266962903579286087808792294),(11, 105862194265148026048794),(8, 9259541571370516608),(11, 185832647399079784387392998)],#[(1, 0),(15, 36953676594417009169079611490586),(15, 2907548753039134816543892310877345037403298393771076881600204507136),(16, 247279358361204385569652513462495266662637773145504538044176580032143022612506864757551486247072899402010),(16, 1376984611937772277471861640815063379353959689106326466540556345672585061216662413389752794952647790371121172879255039405101608192202901914),(16, 11787983469313584270213467070450219006867607320947687312817679961836948764257359748379890677413799782206718938148434113127153422516001020383514969264933264897932065805176704)],35392⟩⟩,
  ⟨12,128,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-1152)⟩,⟨#[],#[(1, 0)],(-3200)⟩⟩,
  ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2496757039711080261965424092578201),(13, 12044150766390702458804763628288),(9, 7400357211566454170),(11, 232113812731479219018663424)],#[(1, 0),(16, 2496757039711080261965424092578201),(16, 131148145456828519832400267116006730399150417267850289246469584833811609),(16, 680960103658159553697049058094096358714452497233817279420700252110720966784178209584079621975471165740595),(16, 4652188323072407046477664698785223078859517220773437677356950307589321599374957490889158970429110264786476331304110978660552201763850230835)],39859⟩,⟨#[(16, 2486615680164388296810134498771225),(12, 58932593073902970496400387046),(12, 11610410775347275138441498),(9, 3548705901978857767296)],#[(1, 0),(16, 2486615680164388296810134498771225),(16, 82134161865766093549279361130982590622129101176077017696025430485568767),(16, 426464950664059901472919275960801469638065892497797211729411458328225398887145954912995608207654596972057),(16, 2493442952623357131254267641053409144237401012503599603503735921698245408353000154613063872568973324326020477600051000132475398312754220953)],38809⟩⟩,
  ⟨14,192,(-26),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(15, 31153781180226727459999077274741760),(15, 31153781180226727460003805048892416)],#[(1, 0),(15, 31153781180226727459999077274741760),(16, 41410794027260384471877002134348534560132503567940349491121623146747904)],768⟩,⟨#[(16, 60850942758580221281513388675226),(16, 742380139078135069177075606392986)],#[(1, 0),(16, 60850942758580221281513388675226),(17, 31577098194547110007813414317082922929338668131895299091411742805795124)],9370⟩⟩,
  ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(12, 4951761162128987488938205850),(12, 34162913135552880770090011264)],#[(1, 0),(12, 4951761162128987488938205850),(13, 12396145653536606611580900762198937878157565747630698614042)],2944⟩,⟨#[(12, 4836737016882095122809242),(12, 42600374775229036388730227252)],#[(1, 0),(12, 4836737016882095122809242),(13, 13500634986775507320430107491398361039814233021372659305422)],2612⟩⟩,
  ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(14, 19811876700815456210186677120),(15, 1267805348636386422288394765312),(15, 1267805348636386422288394765312)],#[(1, 0),(14, 19811876700815456210186677120),(15, 51428294757487196351338835766696728935873913990063419824304000),(16, 2187384226519114118616760369056083686251142831927580971223770703009149441974431897470411455464518528)],17408⟩,⟨#[(14, 2904727282696627957948425013559296),(15, 706170120372062338564568313761890304),(15, 706170120372062338564568313761890304)],#[(1, 0),(14, 2904727282696627957948425013559296),(15, 43727445320767974381905776570723462657156268005621187543738871709696),(16, 6156737318771559755056808978063979131690938866151420153624178179931029614821468927391377263594555886796800)],17408⟩⟩,
  ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2496836269082538792943199792529818),(13, 2097137832392129983457477018),(12, 34169686337254880369497868416)],#[(1, 0),(16, 2496836269082538792943199792529818),(16, 12964349025801198815694977842368742798924221217707114673748307084084),(16, 247282912877259559521727154674304356845312093861733046099204877183657463618862652475406414635959107980212)],41652⟩,⟨#[(16, 2486694909535846827787910198722842),(13, 2290287306433457967380767001),(12, 36645566415825640919296116864)],#[(1, 0),(16, 2486694909535846827787910198722842),(16, 12911696087614851828115026004803905701350674509932175201509024399923),(16, 265200870835508966821656352923276511360915529808303843084180981838382356909293014818822777617869589121715)],42163⟩⟩,
  ⟨18,192,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(14, 2920756116422057817850553076556800)],#[(1, 0),(14, 2920756116422057817850553076556800)],(-192)⟩,⟨#[(14, 1460363202023863126407436214221824)],#[(1, 0),(14, 1460363202023863126407436214221824)],(-192)⟩⟩,
  ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 33309031207974599104387020030362),(12, 11005800219520978595717530),(10, 574327848506026252698496)],#[(1, 0),(15, 33309031207974599104387020030362),(15, 1351178399745497524275980063020811220983534878037128348973007668),(15, 32496103445249118635000645922765427836326568718898690312594897182109374707645379521237517361350324)],29556⟩,⟨#[(15, 33150570047095213514356486373658),(12, 11001076699826264537665945),(9, 1899564313161096220647)],#[(1, 0),(15, 33150570047095213514356486373658),(15, 1344750449870503528594676246191267587135482828120445656684397235),(15, 13738634112866247462135339840661408543839522126978562452791388204843195256864876477924960163923098)],29018⟩⟩,
  ⟨20,256,(-9),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(15, 249232784510872182700331008719343616)],#[(1, 0),(15, 249232784510872182700331008719343616)],(-256)⟩,⟨#[(14, 3894341488562743757134070768742400)],#[(1, 0),(14, 3894341488562743757134070768742400)],(-256)⟩⟩,
  ⟨21,384,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(17, 31154375370588168882575605493769216)],#[(1, 0),(17, 31154375370588168882575605493769216)],(-3456)⟩,⟨#[(15, 747702156600474111256012641345226752)],#[(1, 0),(15, 747702156600474111256012641345226752)],(-384)⟩⟩,
  ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 9903521790743328777921205145),(12, 34181052040361488261002561664)],#[(1, 0),(12, 9903521790743328777921205145),(13, 13971551855283714435899135990923910052281538863794724482073)],2688⟩,⟨#[(12, 6045515118390186613932442),(12, 31687156133658571216465692672)],#[(1, 0),(12, 6045515118390186613932442),(13, 10043094510397916370929795215110817879726604152930352236954)],2048⟩⟩,
  ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2801078602950848801196901886753818),(14, 4178362077367685546397514508271616)],#[(1, 0),(16, 2801078602950848801196901886753818),(16, 355459904557124148638922705431092106831532493018667240759670998554016794)],44954⟩,⟨#[(16, 2790937243404156836041612292915482),(14, 191134677692921278593960919321)],#[(1, 0),(16, 2790937243404156836041612292915482),(16, 14491419029867362122266413250612709796834838375005725431651363914291)],45107⟩⟩,
  ⟨24,256,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-1024)⟩⟩,
  ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773901453803137689214730650),(13, 18001071775820884295497296125440)],#[(1, 0),(13, 773901453803137689214730650),(14, 730212736220836321469229694506590970236725048523157211087019930)],7680⟩,⟨#[(13, 773901437544565790799298560),(13, 12677279714811576734491208586240)],#[(1, 0),(13, 773901437544565790799298560),(14, 514267256257341015754475954350431352816653915775073551751582720)],5120⟩⟩,
  ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 1771752352720206012826),(12, 56951892670022823591344712986)],#[(1, 0),(12, 1771752352720206012826),(13, 18048870860864249578656491553076346648665148729111468215988)],3354⟩,⟨#[(12, 7255326670021111628956057),(12, 51517166647945238752822037504)],#[(1, 0),(12, 7255326670021111628956057),(13, 16327284949752317320174970735571837599751555570209323486617)],3072⟩⟩,
  ⟨27,576,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(17, 11683024464554946326849750915201280)],#[(1, 0),(17, 11683024464554946326849750915201280)],0⟩,⟨#[(17, 55126035509316436710585263746774298790144)],#[(1, 0),(17, 55126035509316436710585263746774298790144)],0⟩⟩,
  ⟨28,384,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(17, 7788682976369964217899833943467520)],#[(1, 0),(17, 7788682976369964217899833943467520)],0⟩,⟨#[(16, 7975367976566518637037717279196895232)],#[(1, 0),(16, 7975367976566518637037717279196895232)],0⟩⟩,
  ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 69332500900379981294558248960),(14, 3001910515148607481670470150923520)],#[(1, 0),(14, 69332500900379981294558248960),(15, 15586874822385495383432390598766801111289236431620598689539421119744)],9472⟩,⟨#[(15, 31249152180209878425572729487642),(13, 12933301321407816606280511919488)],#[(1, 0),(15, 31249152180209878425572729487642),(16, 140824334227131132162480007115419144284024192260724017361826183634359962)],31130⟩⟩,
  ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 74283656631507434889365422080),(14, 3164174744946903806198051814516480)],#[(1, 0),(14, 74283656631507434889365422080),(15, 16429411722247062984729501524704975245192128488627551116773061306112)],9984⟩,⟨#[(15, 27446055305180110426118336348442),(14, 2710038917415140623111857891189376)],#[(1, 0),(15, 27446055305180110426118336348442),(16, 230547142044486302907434191559117228252875246815821752471936231534109594)],28314⟩⟩,
  ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 5176421530583379444865596430434304),(14, 5176421530583154408999415981490176)],#[(1, 0),(14, 5176421530583379444865596430434304),(15, 53753617725438485970982008550937072793150653569555329874755643146240)],16333⟩,⟨#[(15, 2535464639464807864447819138048),(15, 2535464639464715962867923108864)],#[(1, 0),(15, 2535464639464807864447819138048),(16, 842525488701088813957586933740436774073553592960611024035699656704)],17408⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,64,(-16),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(11, 56700697619763096454144),(13, 13880804960577900370109354793446)],#[(1, 0),(11, 56700697619763096454144),(13, 34369450195423765379577928937920875738726025184596526423526)],6374⟩,⟨#[(10, 621022604969548212506),(14, 2863792546029465096066235354850124)],#[(1, 0),(10, 621022604969548212506),(14, 907576952574673733516049318712019140431953911922030111360656486)],9318⟩⟩)
private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (6,7)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7)) (m17 : ([5,23] : List ℕ).contains (ix (q 17)) = false) :
    siteScore q ≤ 137611 := by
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137611:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,53,55,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e17 : i = 17
    · subst i; unfold more; rw [m17]; decide +kernel
    simp [more,e17]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dc28947a144d1

namespace TileEight.Pack.D4895311ac5d8
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[90482,93042,93842,97266,94322,104089,81376,103970,99577,106219,78752,97440,77440,105490,114848,109490,77440,123143,81376,125699,88375,105291,74304,152736,100978,105451,64207,126772,86777,217952,87865,120679,102976,96768,105931,211680,90482,100199,102297,151552,90482,161024,90482,119513,129825,95360,90482,227360,81376,121109,101920,120313,90482,150368,105355,138592,105067,100850,90482,277536,90482,101234,140896,119911]
private noncomputable def cols : Array ℤ := #[0,51,(-28665),(-40960),(-41081),(-28665),0,0,0,(-41081),(-61554),(-70642),(-70642),(-61554),(-41081),0,(-28786),(-61554),(-78194),(-85362),(-85362),(-78194),(-61554),(-28210),(-41081),(-70642),(-85362),(-89458),(-89458),(-85362),(-70642),(-41081),(-41081),(-70642),(-85362),(-89458),(-89458),(-85362),(-70642),(-40960),(-28665),(-61554),(-78194),(-85362),(-85362),(-78194),(-61554),0,54,(-40951),(-61554),(-70642),(-70642),(-61554),(-41081),0,0,0,(-28520),(-41081),(-41081),(-28520),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (6,7),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 55 || !([1] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-16),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(9, 5651784461753676665),(11, 186865517481830725504296404)],#[(1, 0),(9, 5651784461753676665),(11, 28242531084236453074771659363328145523782788345677)],1549⟩,⟨#[(9, 1161941923804512256),(12, 39720190329239673652759234565)],#[(1, 0),(9, 1161941923804512256),(12, 768311918968763920858641267030039407752576295994939397)],2053⟩⟩,
  ⟨7,48,(-59),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(13, 2087162976746563496075796480),(11, 213933213921447002908655616),(15, 1084532350250897697177255163603746816),(12, 52968817000795941102918249138),(10, 915852021075017728794375),(13, 2087162976746563496075796680),(10, 907580240772074570121984)],#[(1, 0),(13, 2087162976746563496075796480),(14, 142164587853826043468233533011910330680352936227176923143225344),(16, 3940625783937168662790997963030429501074647053528388023119241072353132278105277475038727879633601790803968),(16, 22451013672461524646063656764153961715700256834115410967138203541904734021803065507324787825021760834434844357128569821331749493773305580210),(16, 119497193271586972681784215319744727276707952818077324524607255402058564653741662134760843236548041279307559993912849727328376150945703544902833269389555511865207085933399481),(16, 620464901259294312602457300286715322197670724251637427345770982000092994563003895860265399435412457078003766545792296232123238522861119509871677514573019776767078959379352164209034297221347337104119981280897),(16, 3299779944127155402579014458899652541825643666393504968789529491611937589410376241266693736546416365008440323511873223006883557927676579821925738633934888550036025106488969298300847765412243522742045056072675477468223838145903584720168030593)],46193⟩,⟨#[(13, 2087162976746563496075796480),(12, 45253886710009622459495555072),(13, 450759418997486864338395712),(12, 40861997369399595427722167808),(10, 915852021075017728794375),(13, 2087162976746563496075796480),(9, 6923228896020332928)],#[(1, 0),(13, 2087162976746563496075796480),(14, 234970924359032317224639046329556171231950234200945960465350656),(14, 74465258501792764453145134727832750732969372154218556265992723769840864017816009938905743936),(14, 44903844248775237083022422374878743256390179367425408981305412439870875279562482677890329011403489426140072910867521226816),(15, 574047585072471125832198461096107657509501046500936269263944970663623088530708916304385467695117857710398685872590922400045732058930113394418287332498611432852295),(15, 23286136527319961712398348720148454585113153689117432744868279387542879949308949028207600098512093900686629613491206971069988740743306004369508903068961759067596434405146951330446381591134473031),(15, 944597918267316699503985531096449375612080283088101698227311797846020731576967020843399814445162971843847173961516994681908319741293603839664068690907926390123356542719312369664800121019136436386056955279983971794736899951815)],23743⟩⟩,
  ⟨8,32,(-30),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(11, 18320290185458058951323648),(13, 12843764358128401665128761376768),(13, 12888258259669425478792757904152),(13, 17157196504408132848492075174356),(13, 12888205369166362262004796752664)],#[(1, 0),(11, 18320290185458058951323648),(13, 32542184896827347899064931771284528822587754488431323627520),(14, 334636105899049164600355437500580210818490381850286356933543945252617383495454503081674113816),(15, 47228916910258030145341792862834312245319040568280359370475369452022908626150454778580483008334506345326492257656853613257762868460),(15, 2487550272399568201397308323915860185912386027966828174883842322016370697916395978631251064189018497929874894526361597378314659016484042905910629385044109783273476)],14786⟩,⟨#[(11, 46729729592592589637632),(12, 135400422354910708712860165),(11, 205155279135831714322981259),(13, 11083355601893865879897683004858),(12, 41112943535980906191862645899)],#[(1, 0),(11, 46729729592592589637632),(12, 2677485130639325226462249785097522806108824426506757),(13, 20705265621778899774543971655149040062462711122362231472394202697119412265947850943376),(14, 58911560730380941094018654547365750286011435624144058745673169717374081782061055195815250162695900239679129022551016134986),(14, 25463158308086396703128319784974208045396389801459666965730809009515256298246821676972852158711405223229139160221136855811789792261502758812171824766421)],9953⟩⟩,
  ⟨9,48,(-33),(-23),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(11, 92863227901013951729664),(10, 654243754533523696142779),(15, 1139054795021485697339562094923120640),(12, 37612413676104374396177615187)],#[(1, 0),(11, 92863227901013951729664),(11, 12671336966539812533221209103282087983008764471739),(15, 1911302040909590176622841228632601206224325361996447027793090037170484191425832893867199521434763707),(15, 82795522503982735597915644729845018245393776955615500365913347957078782668582947907091781274656008594824792505867357539650357922574)],32061⟩,⟨#[(11, 84521228325633617283072),(10, 1123055647488548412936589),(15, 8709376428297798652571430997696),(12, 34074497133738153576851151016)],#[(1, 0),(11, 84521228325633617283072),(12, 356002842292770779080049447799588786974528464631128461),(15, 63495133322713334484335852524145776367253914882280174004796909710678037449826020115475453284929613),(15, 7344047845183832851106736042562635777297327066399445085083515955421270636958201672207360672551039355081348094246004535581327448309)],25128⟩⟩,
  ⟨10,32,(-16),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(11, 175219202516387377214143502),(12, 66666812723713452326615252999),(11, 229042719851913045856705906)],#[(1, 0),(11, 175219202516387377214143502),(13, 28231918325804825562599740472617321265435893676502052619285),(13, 92894958985613998261152831112271085604833550338746970978950046280470336916565114489223)],5871⟩,⟨#[(11, 78505136938081201122458119),(11, 172611394890411553395029110),(11, 228986567962952673472269682)],#[(1, 0),(11, 78505136938081201122458119),(12, 621652410162837605310120245268077867581034903290500733),(12, 22991247268174500132544808940929070293711402099762385337636809814896518860045295)],3560⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2319314517656684291887669248),(10, 915852157308906456751879),(9, 9115074126441607680),(7, 36310289309769792),(9, 2430493904099180941063)],#[(1, 0),(13, 2319314517656684291887669248),(14, 77887850864863582282902148546469044494543670503864934122652423),(14, 24683645254360642802724187284553742433887096737077327021467364743340960384582297172595180295),(14, 8468161304560716701629212853951333248220837851908779726118312837614049529319367013432091650664632750809081180592800793415),(14, 3524443102595594399864647370936129722547818420276246183532573822802680701987414552241410079572678980365186758965926684754393863520893840561308628534350)],9456⟩,⟨#[(13, 2319314517656684291887669248),(10, 915852021075017728794375),(9, 9115074126441607680),(7, 36310289309769792),(9, 2430484650609321578247)],#[(1, 0),(13, 2319314517656684291887669248),(14, 77887850864863582282902148546469044494543670503864934122652423),(14, 24683645254360642802724187284553742433887096737077327021467364743340960384582297172595180295),(14, 8468161304560716701629212853951333248220837851908779726118312837614049529319367013432091650664632750809081180592800793415),(14, 3524443102595594399864647370936129722547818420276246183532573822802680701987414552241410079572678980365186758965926684754393863520893840561308628534350)],9456⟩⟩,
  ⟨12,32,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 155855011240306829289280389120),(11, 155876393753026152412232711),(9, 6931066266442727424),(1, 0)],#[(1, 0),(14, 155855011240306829289280389120),(14, 103602783048952496369554178901371784839962654602433063437730823),(14, 32833032529332694820523965300597149075047849498804709675274062545948867199886715198210311175),(14, 10405203348280392888086371323954792437411042579551941888150225020652061814327216619807453151917356329936129364948531807239)],9856⟩,⟨#[(14, 155855011240306829289280389120),(11, 155876389393541713117592583),(10, 878230497460498457600),(1, 0)],#[(1, 0),(14, 155855011240306829289280389120),(14, 103602783048952496369554178901371784839962654602433063437730823),(14, 32833032574036727804049562549979871340351312100537443504405271696405638149747358274708046855),(14, 10405203362447666449133568364169113415858730736211151992531932997114426206342412543034319797700311964293784018957348373511)],10233⟩⟩,
  ⟨14,48,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(12, 20373861555508969761399523748),(11, 14180944646366088805767),(11, 14169662123854958837127)],#[(1, 0),(12, 20373861555508969761399523748),(12, 394087828523214039939842898624675671456885832245755691),(13, 15983793962150091272615369481266292200623531030544583751965420367995570347989515785394)],2660⟩,⟨#[(12, 907137248777503362587072),(12, 907137248777527775726016),(12, 907137248777527775726016)],#[(1, 0),(12, 907137248777503362587072),(13, 143706539419656011427650810987051364043577925127639936),(13, 355800158109470023755427509796171479237724328861361277788811837939428660094180672)],2496⟩⟩,
  ⟨15,64,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(10, 143286238077673308284025),(10, 604758345943000410227200)],#[(1, 0),(10, 143286238077673308284025),(11, 14465080762070266506698673881598017495202011007609)],633⟩,⟨#[(10, 295436699055214035065),(10, 461838737467291788902912)],#[(1, 0),(10, 295436699055214035065),(11, 8936079381645030446460862309524020219759698641529)],512⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 309551135636212445730378965),(13, 179289377419814647552285184),(13, 232179882027954673945680384)],#[(1, 0),(13, 309551135636212445730378965),(14, 6277772266496877413509452989861267512147028924067388993237),(15, 2086036245514016506185661020572385164389626620117007159487564656871125270664739613538461698261)],7424⟩,⟨#[(12, 49492240390592923488527339520),(12, 54656767076515118241885995008),(12, 54656767076515118241885995008)],#[(1, 0),(12, 49492240390592923488527339520),(13, 33001919340036158866774731339556356638329954448268186394624),(14, 261266321316968047986250849340654863265559794592042025885051833729156365418592762470605078528)],2825⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 155855011240306829289280389120),(11, 141223440282360731125760),(10, 899308453440785718437625)],#[(1, 0),(14, 155855011240306829289280389120),(14, 49392996747342852552360405583049104620264993078866995986432),(14, 24238762632860806761576567598894227573569665581698596220275057487940342451741858880500302585)],10987⟩,⟨#[(14, 155855011240306829289280389120),(11, 150672787062773497448569),(10, 899308453440785718437625)],#[(1, 0),(14, 155855011240306829289280389120),(14, 49393044640751686302900323758821423545877030727309317668985),(14, 24238762648038833875346531651735045743221769595018993912924380488625930466548655468809208690)],11115⟩⟩,
  ⟨18,48,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(12, 44571282023183813503131060480)],#[(1, 0),(12, 44571282023183813503131060480)],(-48)⟩,⟨#[(12, 22284734095866293299562155776)],#[(1, 0),(12, 22284734095866293299562155776)],(-48)⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2087162976746563496075796480),(10, 143869456888305063675904),(3, 16547839)],#[(1, 0),(13, 2087162976746563496075796480),(13, 746986030538496982807382191685147280106142737074367700992),(13, 1955700507321791829789441149187403364518013161960110501428627080533682092519138000903)],7650⟩,⟨#[(13, 2087162976746563496075796480),(11, 93976701004784551315456),(3, 16776767)],#[(1, 0),(13, 2087162976746563496075796480),(13, 5167681529777441491202290320446473951853374901686575104),(13, 119047235092851420424767715351751890721473371014920161830710502608941939692278906887)],8041⟩⟩,
  ⟨20,64,(-9),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(13, 3803106543189599158602553103360)],#[(1, 0),(13, 3803106543189599158602553103360)],(-64)⟩,⟨#[(12, 59428376030911751337508080640)],#[(1, 0),(12, 59428376030911751337508080640)],(-64)⟩⟩,
  ⟨21,96,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(15, 1901620979410069616450598889728)],#[(1, 0),(15, 1901620979410069616450598889728)],(-864)⟩,⟨#[(13, 11409551771660361537144389374464)],#[(1, 0),(13, 11409551771660361537144389374464)],(-96)⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 369159506889718169600),(10, 755947932428718000374400)],#[(1, 0),(10, 369159506889718169600),(11, 14625725302037630065816375646425224026386109170304)],640⟩,⟨#[(10, 369295873819353088121),(10, 613096346321781183021696)],#[(1, 0),(10, 369295873819353088121),(11, 11861224573874223566407500420075385813179257717497)],640⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 174425623097549271884547122681),(12, 38253404470400874915178188800)],#[(1, 0),(14, 174425623097549271884547122681),(14, 198624679494681248803208818180679214438646242855967345533036025)],11698⟩,⟨#[(14, 174425623097549271884547112960),(12, 12662944350924860872429568)],#[(1, 0),(14, 174425623097549271884547112960),(14, 55278426192595432463229337483605719472478447702777839632384)],11698⟩⟩,
  ⟨24,64,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47269795453732293705728),(11, 193475354809805896332608768)],#[(1, 0),(11, 47269795453732293705728),(12, 479080293818207183210653170959241045389599118655489280)],1280⟩,⟨#[(11, 47269797582386805327993),(11, 175181423564001915260110080)],#[(1, 0),(11, 47269797582386805327993),(12, 433797763795722489564997279121161879424591361761842553)],1280⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 443018681653588787200),(10, 907137518914435590521600)],#[(1, 0),(10, 443018681653588787200),(11, 17550870494266823185763013756976589619804594504448)],768⟩,⟨#[(10, 443155048583223705721),(10, 764285932807498773168896)],#[(1, 0),(10, 443155048583223705721),(11, 14786369766103416686354138530626751406597743051641)],768⟩⟩,
  ⟨27,144,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(15, 713140511264460646160101568064)],#[(1, 0),(15, 713140511264460646160101568064)],0⟩,⟨#[(15, 841169917767384398173057448700543552)],#[(1, 0),(15, 841169917767384398173057448700543552)],0⟩⟩,
  ⟨28,96,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(12, 46087277215130332065196671360),(12, 44578537792035102073049579826)],#[(1, 0),(12, 46087277215130332065196671360),(13, 28728890733520688888085441264671521280495921532456888435378)],2688⟩,⟨#[(11, 239059013492349679939879600),(11, 193091511982366260484637056)],#[(1, 0),(11, 239059013492349679939879600),(12, 1069600965818988776192055757547766466426631129809290288)],1965⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(12, 24627633958241573418609147904),(12, 44572491539299238495307432967)],#[(1, 0),(12, 24627633958241573418609147904),(13, 21929341062111507787140719546867534457083269187136981623815)],2304⟩,⟨#[(13, 1971120269775256698387111936),(11, 155904230123888561909138439)],#[(1, 0),(13, 1971120269775256698387111936),(14, 103593366965323353278604510413601451471433796670879439941272583)],7929⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(12, 11010596274210278495844302848),(12, 54478127547553582595764914375)],#[(1, 0),(12, 11010596274210278495844302848),(13, 20752815588798891290514839037981009325570103712571764828359)],2816⟩,⟨#[(13, 1738982899135505707337457664),(12, 43472066811995022294401681607)],#[(1, 0),(13, 1738982899135505707337457664),(14, 225723404776543493073207371685263010666039095098508203101522119)],7609⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(12, 41732914615676781002882023483),(12, 41732914615579929971393560635)],#[(1, 0),(12, 41732914615676781002882023483),(13, 26448015725151390844269208101373846959572148049784416460918)],2216⟩,⟨#[(13, 154773649122639902943572235),(13, 154773686021132477603606795)],#[(1, 0),(13, 154773649122639902943572235),(14, 3138934022570991311039838384311467785320254241264325992982)],4363⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-16),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(9, 5651784461753676665),(11, 186865517481830725504296404)],#[(1, 0),(9, 5651784461753676665),(11, 28242531084236453074771659363328145523782788345677)],1549⟩,⟨#[(9, 1161941923804512256),(12, 39720190329239673652759234565)],#[(1, 0),(9, 1161941923804512256),(12, 768311918968763920858641267030039407752576295994939397)],2053⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (6,7)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7)) (m55 : ([1] : List ℕ).contains (ix (q 55)) = false) :
    siteScore q ≤ 137556 := by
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
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137556:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,53,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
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
    intro i
    by_cases e55 : i = 55
    · subst i; unfold more; rw [m55]; decide +kernel
    simp [more,e55]
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D4895311ac5d8

namespace TileEight.Pack.D6a29c3376af4
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[45008,46288,46688,48400,46928,51840,40384,52048,49376,52944,39136,48720,38416,52055,57043,54548,38416,54416,40384,62784,44506,52429,36848,76368,50256,52515,33552,61953,43024,108976,43920,60525,51184,48144,52800,105840,45008,50112,50912,75776,45008,80512,45008,59437,64461,47440,45008,113680,40384,60448,50656,59741,45008,75184,52467,63549,52240,50064,45008,138768,45008,50608,70448,60456]
private noncomputable def cols : Array ℤ := #[0,0,(-14192),(-20304),(-20304),(-14192),(-64),0,0,(-20240),(-30544),(-35088),(-35088),(-30544),(-20304),0,(-14128),(-30544),(-38864),(-42448),(-42448),(-38864),(-30544),(-13952),(-20304),(-35088),(-42448),(-44496),(-44496),(-42448),(-35088),(-20304),(-20304),(-35088),(-42448),(-44496),(-44496),(-42448),(-35088),(-20304),(-14128),(-30544),(-38864),(-42448),(-42448),(-38864),(-30544),0,352,(-20221),(-30544),(-35088),(-35088),(-30480),(-20080),0,0,0,(-13824),(-20240),(-20240),(-13888),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (6,7),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,1),none,none,none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,8,(-16),(-24),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(8, 27162473236832320),(10, 567274274212439956980384)],#[(1, 0),(8, 27162473236832320),(10, 669807175531383826428889120127862096154919648)],640⟩,⟨#[(10, 37852754868221153674048),(11, 140301541640789868971624128)],#[(1, 0),(10, 37852754868221153674048),(12, 359269276906075016081008790975585210155469324258511360)],960⟩⟩,
  ⟨7,24,(-59),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(12, 16626789294431236903403584),(10, 1165200671406893523278848),(14, 4158136424194073725294346531504128),(11, 204105884253759083266434310),(9, 2366605597419359076672),(12, 16626789294431236903403584),(9, 1777811715503199191424)],#[(1, 0),(12, 16626789294431236903403584),(13, 6047534614326154264468610975021895866623811214357527265344),(15, 941605691163765907935043790035976611542235001357023899535400231806237205575035008425702150503399488),(15, 41851551268247798191158385844369458507042599222898723591302071756917173965228848839373014719165590406102984882305137128106556065094),(15, 1725819680088052542148675803298713140383331022953095749005853515179717383401245665404897574301493124292231006417035800859131594921737216782465079173239351437100678),(15, 70007563321597953182183072746051443932046548876449912917725549977615048996558348257520140541933242923068950980220682709071711355751120399954962573749978176533242348366445839762225632830357178054),(15, 2874546691846622631409539812670205561256931627926563564340461616401425453464763826119860110242172189219624348926020510456764098247064341382384620389675199856821161455786655560868976403306283999066428984723309845166909510846534)],23176⟩,⟨#[(12, 16324484034532487141523456),(11, 239484225467415346369062912),(11, 34285863850991550359728),(11, 101633602958376414650532976),(9, 3548692417619698811264),(12, 16324484034532487141523456),(12, 54794037356218753052746779792)],#[(1, 0),(12, 16324484034532487141523456),(13, 9713663583100591952985602412427122181215434574316300140544),(13, 24049866260310913079510380765321235397229915393197225541519562720875209206709812068528),(13, 84799197454642066750452781735920365411606906850202152074717387116663529252365133139923124169874243631918116767008),(14, 8440399625305252592740362724978581662256019944040222449215299746283838682806454960193610842011241377774298510092402573853279981913543461181977912673952),(14, 2674869424088368868665641272186910769947793961078441362805954716680328091957341136920375926437490123818429385421628683102455220824467869846380231880970517300507458099887268176594592),(14, 1756978165226890715654260041704835650751259239083628203599534206285045071211894495663401691745386593692463940370261992499774101345913057520702459091488805588258998656071603608173657292365399562359715537590424368)],15023⟩⟩,
  ⟨8,16,(-30),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(9, 2312616035250929728),(12, 43705782787220385723887620096),(10, 1070406548997202969477424),(12, 64272212527282091392787733152),(11, 205601474319327963843134198)],#[(1, 0),(9, 2312616035250929728),(12, 845410335323352573135422686052120817496060286213525568),(12, 22910942328073941841053820859551696093874047886522380631136541109775149209915760),(13, 243790278478225981293623314507749195158070587642406554567974031798715739907143272972885771420413358889463537806352),(13, 730139026167373839746390211863928660245913253582455995494000522086948073643447703367053617694903493093234231055866653352287866792462006611718)],6771⟩,⟨#[(8, 36170362370670592),(11, 9453979607107678111104),(11, 149989481098829291814427574),(12, 61603158981765649578889526342),(10, 574616834500927940975158)],#[(1, 0),(8, 36170362370670592),(11, 1428645005642897183288925577985261454387709312),(12, 7181088940006126401715103551775667562883605129501852783272007101402420308568374),(13, 156939966128715901785908206049829892320293801745805992229278572932269748176707751987488519935255399166897653519740),(13, 433786624841493393532969209616281838942604954102189422368775994067723016004477668905720935635474391085703359521629066096697375160989986478002)],6470⟩⟩,
  ⟨9,24,(-33),(-33),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(10, 738464942354126733376),(11, 45939192114726302235558192),(14, 4376199137812106745052057325535232),(11, 149988298194610166018770192)],#[(1, 0),(10, 738464942354126733376),(11, 6952663261406003448273319611640110362790014583152),(14, 449195092795799884252599960904857704067532023141460182200533769962351713521524747780530372976),(15, 40898178986414352732574275842415487511070733173079205733607976197235913102973559758273479037541164886364710543252478307899741832832)],16776⟩,⟨#[(10, 886182816549247385600),(13, 17828362944996539827172472258560),(14, 2829572556705942718931408901062656),(11, 217727101997522909715760291)],#[(1, 0),(10, 886182816549247385600),(13, 44141834660084051287635750860610881274987461676552914206720),(15, 1076571884926309468754794597432520930229863605480724717968821820378594964401280814958282893745881088),(15, 47570129626764721595620524432814419822060005772976568274170583593204314461702323892620275715643480466689414085181764954296554095779)],17947⟩⟩,
  ⟨10,16,(-16),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(10, 529421555549401841598976),(11, 224931086955145067487035456),(10, 586124017937481824911856)],#[(1, 0),(10, 529421555549401841598976),(12, 724520477516497367965877651430274282929941302386623040),(12, 17604695613075698137729223566850132460053001604456910573617911132451585753285680)],2432⟩,⟨#[(10, 529495342384821215625600),(10, 283914468542412061144480),(10, 661501143203150767063776)],#[(1, 0),(10, 529495342384821215625600),(11, 15721674043966017369937435531442043889064324301600),(11, 4309225246160576726254075586850122810323545905083089911833881416356201984)],1680⟩⟩,
  ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(12, 18440694658818827942625344),(9, 3363864687535430228332),(9, 5775888555368939584),(7, 47092758308241491),(7, 25532235673253613)],#[(1, 0),(12, 18440694658818827942625344),(13, 2234507600012533482695759928122945724618314158527271502252),(13, 5532372910190872918937420737715810449688960728650190792167414861226017962070602777068),(13, 16816737192740407794212942395801784587087002055495678271735467547369112615882216512077882330747648707359683371583),(13, 45823326774879352499590204176776535589532379653026112819390062237349794360298156313777919516881330060531174256794384034803804072750351745708)],4804⟩,⟨#[(12, 18138463185896374092693504),(9, 3197519730459428435290),(9, 4620710844295151616),(7, 47092740994154579),(8, 9259401385784208768)],#[(1, 0),(12, 18138463185896374092693504),(13, 2124106559741057623946181041731954894996780317501018554714),(13, 5259033144979448413737591725760878473657254522414762108517622856815845698020274028890),(13, 16139980713372232849113881541079532909070471186572511644606660018156577489271397311655051067445998356562556854701),(13, 51870636230534942834001086676059809691704521714124616549808087586615328236949875890347770782141091097940741673099207257594024963941922611757)],4741⟩⟩,
  ⟨12,16,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-144)⟩,⟨#[],#[(1, 0)],(-400)⟩⟩,
  ⟨13,48,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 1238098257876349250904784960),(10, 605053206181173539635712),(8, 9277626338628387008),(7, 64743218469453939)],#[(1, 0),(13, 1238098257876349250904784960),(13, 3141999421164308153815628996001277756239914941589466645056),(13, 9722119837119382031903381681131449071041494330381193370294873898148674731954830574336),(13, 28392648747587538929210404214016136725346917068610937724343626029240443598147881123505276762833488858011578819443)],5107⟩,⟨#[(13, 1218753083291008184467587072),(9, 3964569904405127846829),(9, 1777818470902741008576),(7, 54468706529980512)],#[(1, 0),(13, 1218753083291008184467587072),(13, 2633100889708415381903200243242293385657205820317412204973),(13, 9433601132765377466836332925082747080603414005299565946117554931546609945352985748077),(13, 26964266926431672784707778268084820710633098233554214620548821355180683131571869596288581368871687215435918451405)],5133⟩⟩,
  ⟨14,24,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(11, 7090475702883159416073),(11, 7090475702893791976714),(11, 10191039277923886472499)],#[(1, 0),(11, 7090475702883159416073),(12, 8773294181253870339537308075242943091689145883155),(12, 243925883545533942421564520943895687423799968489002513040052994665542389574)],1428⟩,⟨#[(11, 11815149158160177170144),(11, 11817455001171794200288),(12, 2267400201800060090452000)],#[(1, 0),(11, 11815149158160177170144),(12, 14622155574951898336748697319011328052329056439744),(13, 889428007543174827809860886158605791256159705703786702381916269605481952573920736)],2144⟩⟩,
  ⟨15,32,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(9, 1305341362137143352013),(9, 2363493588043697324352)],#[(1, 0),(9, 1305341362137143352013),(10, 554052361844218231316246511408049354041865741)],461⟩,⟨#[(9, 2309238335505226477),(9, 177896688880795582720)],#[(1, 0),(9, 2309238335505226477),(10, 26682586850185239219482575525095058194150893)],256⟩⟩,
  ⟨16,32,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(12, 1313581351396502938597955),(12, 1313581381232850469587523),(12, 1313581380951306756962883)],#[(1, 0),(12, 1313581351396502938597955),(13, 208084777175680402864145938184694218170108045231707270),(13, 515192954463102797371790435456297712313891509658039665796975248969366287898197705)],2778⟩,⟨#[(11, 212884331785320307102056448),(11, 233133839268368946102009856),(11, 251569958017492041016279040)],#[(1, 0),(11, 212884331785320307102056448),(12, 1104007261413701070586160907862492478635348587220303872),(13, 70035929173047994790878661640583071260123347365767056536765886604575532850974125195264)],1664⟩⟩,
  ⟨17,64,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 1238098257876349250904784960),(11, 75594774110810979434560),(9, 8086243977516515392)],#[(1, 0),(13, 1238098257876349250904784960),(13, 3065458821493734055395332912316989233499771368290910336),(13, 7589708434884235512369015621289750839988210835338291486898466606775754938165231808)],5696⟩,⟨#[(13, 1218753083291008184467587072),(10, 1107886494458640793600),(9, 6931066266442727424)],#[(1, 0),(13, 1218753083291008184467587072),(13, 3017556642401154442800221138749039337495817601854996480),(13, 7471108382181726087157396879005929392567281321280286913614550953697049743849947136)],5504⟩⟩,
  ⟨18,24,(-7),(-19),#[17],{35,53},(1, 18446744073709420543),⟨#[(11, 174127826240381456412181632)],#[(1, 0),(11, 174127826240381456412181632)],(-24)⟩,⟨#[(13, 174134913250770552161312640)],#[(1, 0),(13, 174134913250770552161312640)],(-600)⟩⟩,
  ⟨19,72,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(12, 16626789294431236903403584),(9, 8086226385330470976),(7, 283691315109952)],#[(1, 0),(12, 16626789294431236903403584),(12, 321618871178868987285327027993312090499854528151680),(12, 6221013725836769010141031787284663248918825189018598352785214452251320647872)],3960⟩,⟨#[(12, 16324484034532487141523456),(9, 6931048639896944640),(1, 0)],#[(1, 0),(12, 16324484034532487141523456),(12, 315770009437091493506689180120649222092987269906432),(12, 6107880279495280369004613613703754182421585944223385120928634149570335997952)],3768⟩⟩,
  ⟨20,32,(-9),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(12, 14856489397244195533041437184)],#[(1, 0),(12, 14856489397244195533041437184)],(-32)⟩,⟨#[(11, 232170434987175275216242176)],#[(1, 0),(11, 232170434987175275216242176)],(-32)⟩⟩,
  ⟨21,48,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(14, 14857547456391031683368891520)],#[(1, 0),(14, 14857547456391031683368891520)],(-432)⟩,⟨#[(12, 44571282023183813503131060480)],#[(1, 0),(12, 44571282023183813503131060480)],(-48)⟩⟩,
  ⟨22,40,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(9, 2204994546087346240),(9, 2778780642782700758893)],#[(1, 0),(9, 2204994546087346240),(10, 420109200266915775697191422131095781409109421)],365⟩,⟨#[(9, 2545011911300562944),(9, 2778780642782700716333)],#[(1, 0),(9, 2545011911300562944),(10, 420134976573052078105217525483400776324166957)],301⟩⟩,
  ⟨23,88,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 1354178751850954769141076800),(11, 150006007084127997634674688)],#[(1, 0),(13, 1354178751850954769141076800),(13, 6085037483504647698428121780315575551437984411359770579776)],5920⟩,⟨#[(13, 1363847796936364802896822272),(11, 99205451913979971108864)],#[(1, 0),(13, 1363847796936364802896822272),(13, 3376814217299562766959594699687252041998356480822607872)],5856⟩⟩,
  ⟨24,32,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-128)⟩⟩,
  ⟨25,80,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(10, 369655950477554483264),(10, 755947572422367347344064)],#[(1, 0),(10, 369655950477554483264),(11, 14625727702881011697716238078904954019600494887680)],704⟩,⟨#[(10, 369583822445985726464),(10, 755947572422367347278464)],#[(1, 0),(10, 369583822445985726464),(11, 14625727354261643669880409779370167946698473472640)],640⟩⟩,
  ⟨26,48,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(9, 3125528987917484096),(9, 3545240382065545979840)],#[(1, 0),(9, 3125528987917484096),(10, 535976885665205333570113640129420442458587648)],448⟩,⟨#[(9, 3465546353130700800),(9, 3545240382065545937280)],#[(1, 0),(9, 3465546353130700800),(10, 536002661971341635978139743481725437373645184)],384⟩⟩,
  ⟨27,72,(-14),(-12),#[26],{53},(1, 18446744073642442751),⟨#[(14, 5572090405124829572405147424)],#[(1, 0),(14, 5572090405124829572405147424)],0⟩,⟨#[(14, 91270843556525925423682404493440)],#[(1, 0),(14, 91270843556525925423682404493440)],0⟩⟩,
  ⟨28,48,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(11, 158763198771047530556817600),(11, 158763181252498201786712256)],#[(1, 0),(11, 158763198771047530556817600),(12, 785912695746729237214383802853568269977764331480940928)],1242⟩,⟨#[(12, 43339388753197174066444763328),(12, 43339388310367203518079566016)],#[(1, 0),(12, 43339388753197174066444763328),(13, 27465816542117926515836007433302729008135801375014184812928)],2432⟩⟩,
  ⟨29,112,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(11, 96747152133038538014720000),(11, 193489538043519039717376640)],#[(1, 0),(11, 96747152133038538014720000),(12, 718515174070832368425588207068557604183442099376751232)],1280⟩,⟨#[(13, 986618074699295309811941376),(10, 756538372354134732767872)],#[(1, 0),(13, 986618074699295309811941376),(13, 3926110295976704755810629947066286477295248752560935797376)],4096⟩⟩,
  ⟨31,120,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(11, 43556773792782100433141760),(11, 178972983475177750330213248)],#[(1, 0),(11, 43556773792782100433141760),(12, 550892623999287770107822594634014170585781434798441344)],1184⟩,⟨#[(12, 13604032041555685048322688),(11, 135451653969051100040791200)],#[(1, 0),(12, 13604032041555685048322688),(13, 5495289925465189526143721147311919074797145319262668984096)],3584⟩⟩,
  ⟨32,64,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(11, 296618533605223045997690880),(11, 296618533609902567485505536)],#[(1, 0),(11, 296618533605223045997690880),(12, 1468482212774928355084243407692155351524936412136538112)],1962⟩,⟨#[(11, 18898121579351465985760),(11, 18898121574953419474656)],#[(1, 0),(11, 18898121579351465985760),(12, 23395446880997595850492033628447361724960075419072)],1760⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,8,(-16),(-24),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(8, 27162473236832320),(10, 567274274212439956980384)],#[(1, 0),(8, 27162473236832320),(10, 669807175531383826428889120127862096154919648)],640⟩,⟨#[(10, 37852754868221153674048),(11, 140301541640789868971624128)],#[(1, 0),(10, 37852754868221153674048),(12, 359269276906075016081008790975585210155469324258511360)],960⟩⟩)
private noncomputable def test := oneRow pins free more 4 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (6,7)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,1)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7))  :
    siteScore q ≤ 137593 := by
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
        4 * (∑ d ∈ range (64+1), parityCharge 8 d) < 4 * (4*((137593:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,53,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D6a29c3376af4

namespace TileEight.Pack.Dc31daabf506e
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[91807,94367,95167,98591,95647,105791,83071,106422,100976,107615,80575,97440,79135,104624,116096,114555,79135,125704,83071,127153,91841,107085,75999,152736,102367,107101,113193,126477,88095,217952,89311,123398,104863,98655,107616,211680,91807,102015,103551,151552,91807,161024,91807,120796,130989,97055,91807,227360,83071,123007,103551,121422,91807,133159,107008,129022,106354,101983,91807,277536,91807,102495,140896,123883]
private noncomputable def cols : Array ℤ := #[0,(-2062),(-30239),(-42591),(-42591),(-30239),(-2094),0,0,(-42463),(-62943),(-71967),(-71967),(-62943),(-42574),0,(-30239),(-62943),(-79519),(-86687),(-86687),(-79519),(-62943),(-30057),(-42591),(-71967),(-86687),(-90783),(-90783),(-86687),(-71967),(-42591),(-42591),(-71967),(-86687),(-90783),(-90783),(-86687),(-71967),(-42591),(-30239),(-62943),(-79519),(-86687),(-86687),(-79519),(-62943),0,(-1311),(-42175),(-62943),(-71967),(-71967),(-62943),(-42207),0,0,0,(-29599),(-42591),(-42591),(-29727),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (6,7),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 53 || !([1,6] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(7, 2199024304128),(11, 189686219745810843181253863),(12, 43976647078603442858693630113)],#[(1, 0),(7, 2199024304128),(11, 28673134571975123403100466019087750238803159629031),(12, 25538390663093189858967892261307006692597189196793742011060325619468989263023496)],3528⟩,⟨#[(8, 18155136006242304),(10, 820057706700321835309393),(12, 49529391550338067008771901952)],#[(1, 0),(8, 18155136006242304),(10, 968327652733165881375967083849302930524592465),(12, 23555080006406263135951792948872913503596033519483545953530250654091501657090897)],3318⟩⟩,
  ⟨7,48,(-59),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(13, 2031243331460811975905771520),(12, 56359373307247399755970572288),(15, 1064450941207885486080967705274351616),(12, 53786151424365426756624059041),(10, 928497264149652065485586),(13, 2031243331460811975905771520),(14, 2750336985215375324658284804186657)],#[(1, 0),(13, 2031243331460811975905771520),(14, 292622211405436243466590542200350687255555678144098646140911616),(16, 4081031529726496281219645691137938522724740178652616640954232869252470707307931057751847892579484409266176),(16, 23210569677479721925148459621820284715851540813668055091387901230071715556911048913962579343661521493692526121152505992932928061912628923041),(16, 123482547750453987192850675951607853085014260669156197278216339672081207886701570720773149387264887203502923452577484019378929341783930208468159497868146800137994434681966003),(16, 641158044799219152739233283324614087548077718833070446116391971276463926579404771715804167135068331437333281447005034863669685260391758397564494462949866435786363748689055592402266276163267741603497602387379),(16, 4212046650191637053962920706073026098619544503664505080604136246340606545355989159058944791095242778516515518296947789972674718744925174548608482648325251912773390093594436915271490397880159361316226991177161825059926190554984498694557282260)],54848⟩,⟨#[(13, 2031243331460811975905771520),(12, 71489146496896081327074639872),(12, 2953581647270154581901312),(11, 290283919550233167213102976),(10, 697229280560336077292110),(13, 2031243331460811975905771520),(10, 454233058416588630000384)],#[(1, 0),(13, 2031243331460811975905771520),(14, 371166102257245016277747589185631040917844009296826884049338368),(14, 117627233151812385610334195565953440269135265962792766708739675467362163251509335299086876672),(14, 56645614395009551867817098249355424366443361969981974374103452461796402014510535727656861890613704455156193904654724106112),(14, 19837862497695834293913796409686903270661300949182238699208843395794820577754966715710655143959642997141327862289684525859231372437381449489384510556622),(15, 27648187229998050894833076861036277866293848171346853309568496522896470913705739852100648938395335938684804504135980063773654065457125312544565912616460503212911625469180852524057784187353500110),(15, 1190948801518864593005914720816938971659705523700813674125135140492828843546368380896909159031187926150423767292793428261841591218670757304498202721977132128053337900737365630270892427172082195845133513470857635108539639205070)],23276⟩⟩,
  ⟨8,32,(-30),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(7, 33548933223421115),(12, 58004108424660150940587786258),(11, 286348653014885897957541617),(13, 12586417217405499485915950404454),(11, 286348653024667153398236913)],#[(1, 0),(7, 33548933223421115),(12, 1144042542100063476148053671197240456127393230099820621),(13, 75151075345968171128494063481829223366850343767114825862764224431763597062038849161022),(14, 101218294041644364668849861103863882229696902179311109924261763275932320515284226330572989389140163422429506011354366253732),(14, 38132221314934394631320148021431016203890294055004207376194597788043346228639264982839729100382976425237953169112548265990455973937433373513161457590677)],11677⟩,⟨#[(7, 62975658021623023),(10, 127974287836435972864),(11, 179764375501810694487354533),(13, 13787383216703392343416343369152),(10, 831948950358110811914944)],#[(1, 0),(7, 62975658021623023),(10, 155013885790448647566204468882468943964258159),(12, 9410600880536747962941587564510743354840823230456124812654990440925186452703252),(13, 258108663897804703512227007727027743665523956775947032274502609223122059012541640003374414611192383089244552994260),(14, 24206688259675309981707378854308645961711001376627458482396568458424429357578679957561948109042499827943792576752311498497958282888524302762177385013396)],8340⟩⟩,
  ⟨9,48,(-33),(-35),#[8,17,26,44,53],{35,62},(3, 4483644095974021144613933816005030429049751223087113100141),⟨#[(10, 1107886405311225856000),(12, 1814938634318894454868176),(11, 108845845826382637369033664),(12, 43978764324647658021827120097),(12, 53438575925786826240120122586)],#[(1, 0),(10, 1107886405311225856000),(12, 87720082988633463640663856546500080030700999870672),(13, 10930625476998778537100670294978900672993151241510158431059460283436059736023497313424),(13, 112485142032736685581706179074804869074894619123155924705622312557204616244153927853821757950367878010404216387697),(14, 18398149060227372501687506648190146627346108023079239756357460952918291280226950578110185712413879974787832679395538251943141821722389075083577327281483)],9691⟩,⟨#[(11, 93312292798345966485504),(10, 1155543196900238502658048),(10, 596907815188172988063335),(11, 158931297015367127222060480),(12, 63150359570890469545448574144)],#[(1, 0),(11, 93312292798345966485504),(12, 366118084862674819624993263420246625689886116734238720),(12, 10737334032764723825452653401356961725792353652784596609848399364090218293850727),(13, 95236734254136051923188568090614283433836216034943331399886547953735178006897610194965703202804510284226219927591),(13, 539499210689351656861613868542431005402434785211145716239782911669630860628939159127842054498623283218035931118432543724347968297500852024551)],7545⟩⟩,
  ⟨10,32,(-16),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(11, 174198654842624465898046592),(12, 67750237291529929840706716206),(11, 188743588591085628661763297)],#[(1, 0),(11, 174198654842624465898046592),(13, 28532707269710400161491609634699443056291745236943253128878),(13, 89602074646206758036074623334392909180176259416045461808797329217846544948908674640783)],5775⟩,⟨#[(11, 152257285780109283335078784),(10, 832096812540801895939776),(11, 156342176580785512003011776)],#[(1, 0),(11, 152257285780109283335078784),(12, 640329126398548031414154040254805400593965852132116032),(12, 19870723145538155900887483306100069004174820719047570084028538308401931566451456)],3072⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2263390149427918772434894848),(10, 907579809271759504147200),(8, 36170086419038208),(1, 0),(9, 2361183259061368520960)],#[(1, 0),(13, 2263390149427918772434894848),(14, 77183638394191366950332971125113503621173157408318019448341248),(14, 24460471384549750999619960485771385039517035862517092602606279891319198524505478035581960960),(14, 7751832808122480332235466887205147140384990245740938340303602701205915961711341787856747938224349929049962532133233754880),(14, 3275051481020944981354626336697548889860571193786563960884695091273531723336236530335869599881700242790185895842720217277008792036101296472749497123840)],8688⟩,⟨#[(13, 2263394871794401650670043136),(10, 626324607960979866012178),(9, 6931048639896944640),(9, 4015893137278110532019),(8, 9254334836196245632)],#[(1, 0),(13, 2263394871794401650670043136),(14, 53278976008925583880542796024701008526242826245330753752957458),(14, 16884781494494867598920656131278448083307796562793972949430368701806138469367051587201303058),(14, 9739076085942939228601777488449171541800213978789944781705720999329145368247441332016111044975571100620018185017302795205),(14, 3495635213003295083340512383696569486592561284447269730152591094116075733161720300448286476676816839672615054636781140220327686126402874496054074623045)],9141⟩⟩,
  ⟨12,32,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 152276372391466225625774161920),(11, 169181066664765448087862367),(10, 756317227598032667280000),(9, 3541788394984398913920)],#[(1, 0),(14, 152276372391466225625774161920),(14, 112440347647812863038331346338859067373435711625178556597257311),(14, 56005371693731210339639696595632323089065556632146181637142550835746924925119923583883658975),(14, 21622422004488732009155064461134738314354216577044594853052726292569510345767268023046038256496150010664905066824396687455)],10399⟩,⟨#[(14, 152276372391466225625774161920),(10, 928851211051566367525650),(10, 756317227598032667280000),(7, 36312471019987008)],#[(1, 0),(14, 152276372391466225625774161920),(14, 78993908193014498145600787967889298823154869089868656426648338),(14, 45405771931138140091076401836093614093563171377721855598307801337696366599891032200820589970),(14, 15035265384516316469943676190589058508946961221253902730229133798609506352644651456729604233161991416306773750027408147922)],9746⟩⟩,
  ⟨14,48,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(12, 907137356863912391740608),(12, 907137356890313555709120),(12, 907137356863912391740608)],#[(1, 0),(12, 907137356863912391740608),(13, 143706543701921827071855160313581426883666940837501312),(14, 373037965557705412949933311289999834557712186594088759723565533817272803536230332507712)],3456⟩,⟨#[(12, 1814053136612947901550336),(12, 1814274551598234969050880),(13, 290184704924547146847883584)],#[(1, 0),(12, 1814053136612947901550336),(13, 287413080980183402387407983648086113486858393872244224),(14, 1865121508600828729464210743437024364094863519037185067340745412692035418113387407617856)],4608⟩⟩,
  ⟨15,64,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(10, 295725352056617811311),(10, 624848003160644669539200)],#[(1, 0),(10, 295725352056617811311),(11, 12088983185086921423052733980392556807814737001711)],896⟩,⟨#[(10, 295241215096291294208),(10, 1058586296565777356686208)],#[(1, 0),(10, 295241215096291294208),(11, 20473873481371752353340508693013611286391299439488)],896⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(12, 1210106771664110113263140),(13, 77409037152932870651646208),(13, 77409037152932870651646208)],#[(1, 0),(12, 1210106771664110113263140),(13, 191655492988290358322522731666107717645802407966285604),(14, 497444662479822604633377314904588205961442125105907133809450323589201171984613279543332)],4352⟩,⟨#[(11, 116139934568067961656649728),(12, 74138073671066791889866215424),(12, 74138073671066791889866215424)],#[(1, 0),(11, 116139934568067961656649728),(13, 28201627685164043262541070298674539431198833113766914990080),(14, 268396565057515295259244394332520281623174851998560845786422127441976114288526111640775114752)],3933⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 152276372391466225625774161920),(11, 127566179835177613000704),(10, 756317227598032667280000)],#[(1, 0),(14, 152276372391466225625774161920),(14, 48258811605217184737020777806116016430039829800922546962432),(14, 20386896975200434549902614629957683043396432834834972517575588948339962426617581338608272000)],10496⟩,⟨#[(14, 152276372391466225625774161920),(11, 127566179833528345559040),(10, 756317227598032667280000)],#[(1, 0),(14, 152276372391466225625774161920),(14, 48258811605217184737020777806116016430039829800922546962432),(14, 20386896975200434549902614629957683043396432834834972517575588948339962426617581338608272000)],10496⟩⟩,
  ⟨18,48,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(12, 44571282023183813503127912569),(12, 49659684157799551411014336896)],#[(1, 0),(12, 44571282023183813503127912569),(13, 29861926274005000869956310235171730920369704951119272215033)],336⟩,⟨#[(12, 5011602427934303019220863232),(12, 7427640235712290247874173309)],#[(1, 0),(12, 5011602427934303019220863232),(13, 3942153287091251709782363525979822359082292237837117928061)],336⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2031243331460811975905771520),(11, 85044112003871258443776),(7, 62408309751166830)],#[(1, 0),(13, 2031243331460811975905771520),(13, 5029220140058213841430252064461370150724880130017591296),(13, 1682136644169304389904577905189379016664239782376957259378019276200142482807065002094)],7838⟩,⟨#[(13, 2031243331460811975905771520),(10, 664731938937662668800),(8, 9254455782475333760)],#[(1, 0),(13, 2031243331460811975905771520),(13, 5029167519575871205458891634098607847653473370117767168),(13, 1955357679049556554303694385842595466473090216127645337749237651047917299023526494336)],7280⟩⟩,
  ⟨20,64,(-9),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(13, 3803106543189599158602553103360)],#[(1, 0),(13, 3803106543189599158602553103360)],(-64)⟩,⟨#[(12, 59428376030911751337508080640)],#[(1, 0),(12, 59428376030911751337508080640)],(-64)⟩⟩,
  ⟨21,96,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(15, 1901620979410069616450598889728)],#[(1, 0),(15, 1901620979410069616450598889728)],(-864)⟩,⟨#[(13, 11409551771660361537144389374464)],#[(1, 0),(13, 11409551771660361537144389374464)],(-96)⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 54307539481330297714734),(10, 663771858135270535220786)],#[(1, 0),(10, 54307539481330297714734),(11, 13890536694996467798245877671100530263984795615840)],608⟩,⟨#[(10, 259680424843228282880),(10, 663771858135270535022130)],#[(1, 0),(10, 259680424843228282880),(11, 12842590976429545250883400375595415842055073272370)],562⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 170846984248708668221040895296),(12, 34674110193199677734517473280)],#[(1, 0),(14, 170846984248708668221040895296),(14, 180042190126094307316684356683407497529997167710125443057198400)],11328⟩,⟨#[(14, 170846984248708668221040885760),(12, 11789093209030037341995008)],#[(1, 0),(14, 170846984248708668221040885760),(14, 54144241050469764647889709706672631282253284424833390608384)],11328⟩⟩,
  ⟨24,64,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47269799712080698540032),(11, 193475354807675163057063168)],#[(1, 0),(11, 47269799712080698540032),(12, 479080293819524917371958534664591853298354478512604416)],1280⟩,⟨#[(11, 47269799712080698540032),(11, 193475354807675163057063168)],#[(1, 0),(11, 47269799712080698540032),(12, 479080293819524917371958534664591853298354478512604416)],1280⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 21206063905996406784),(10, 928277487622776687311634)],#[(1, 0),(10, 21206063905996406784),(11, 17958038355308325352650067774438262179962722489106)],786⟩,⟨#[(10, 443174207591609105408),(10, 927265222541731875407633)],#[(1, 0),(10, 443174207591609105408),(11, 17939272267329406603323140373107480252811883807505)],785⟩⟩,
  ⟨27,144,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(12, 4646130019278561941456683008),(12, 46121805166064269813834975328)],#[(1, 0),(12, 4646130019278561941456683008),(13, 16087468051557091297952452442102489351460069017233988520032)],2384⟩,⟨#[(11, 16673400667499460652302336),(11, 308384147235225273375131530)],#[(1, 0),(11, 16673400667499460652302336),(12, 804659582692418775015400164028461485744586667335657354)],2040⟩⟩,
  ⟨28,96,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(11, 226056713642964242097242496),(11, 232255456037366402516076969)],#[(1, 0),(11, 226056713642964242097242496),(12, 1134343758459061669667218535665880498773144148333204265)],1920⟩,⟨#[(12, 52646461453872848151817224576),(12, 60075913749923437810262999808)],#[(1, 0),(12, 52646461453872848151817224576),(13, 35717923560423777823400723232358817165186059300435811894400)],3489⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(12, 21049213974958185226618535936),(12, 48287218130159161408445744512)],#[(1, 0),(12, 21049213974958185226618535936),(13, 21972394661331050062015271194593509404064499861538759247232)],2496⟩,⟨#[(13, 1915193541804577563910602752),(11, 212889028778519580990637440)],#[(1, 0),(13, 1915193541804577563910602752),(14, 141458021589759965935911644997857407753487172198775550624400768)],7936⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(12, 4535686243689581787217920),(12, 55716369818293866527957977920)],#[(1, 0),(12, 4535686243689581787217920),(13, 17657222498428888376243571856678262423010267858686579837760)],2880⟩,⟨#[(13, 1683065615321261182513840128),(12, 48288729582581584878563232576)],#[(1, 0),(13, 1683065615321261182513840128),(14, 250731770457075899737611697049906149220317182641475856103377728)],7488⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(12, 60905969155421752798369349632),(12, 60905969155265252711318224896)],#[(1, 0),(12, 60905969155421752798369349632),(13, 38599067527313188392247212130508023853460964796191821922304)],3148⟩,⟨#[(13, 154776342676422244660531214),(13, 154776305778022578733043726)],#[(1, 0),(13, 154776342676422244660531214),(14, 3138934024214886534310168655708865415465634476522878738460)],4110⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(7, 2199024304128),(11, 189686219745810843181253863),(12, 43976647078603442858693630113)],#[(1, 0),(7, 2199024304128),(11, 28673134571975123403100466019087750238803159629031),(12, 25538390663093189858967892261307006692597189196793742011060325619468989263023496)],3528⟩,⟨#[(8, 18155136006242304),(10, 820057706700321835309393),(12, 49529391550338067008771901952)],#[(1, 0),(8, 18155136006242304),(10, 968327652733165881375967083849302930524592465),(12, 23555080006406263135951792948872913503596033519483545953530250654091501657090897)],3318⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (6,7)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7)) (m53 : ([1,6] : List ℕ).contains (ix (q 53)) = false) :
    siteScore q ≤ 137596 := by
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
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137596:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e53 : i = 53
    · subst i; unfold more; rw [m53]; decide +kernel
    simp [more,e53]
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dc31daabf506e

namespace TileEight.Pack.D051c42d09cb4
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[61440,64000,64800,68224,65280,75488,52960,75932,70549,77148,50464,97440,49024,67260,86048,84232,49024,96216,52960,97237,56932,76148,45888,152736,72000,76316,82169,66685,57856,217952,59456,93412,74496,68544,76861,211680,61440,71904,73440,151552,61440,161024,61440,90648,100637,68352,61440,227360,52960,93020,73440,91256,61440,102454,76285,155104,75876,71616,61440,277536,61440,72512,140896,93789]
private noncomputable def cols : Array ℤ := #[0,0,0,(-12352),(-12352),0,28964,0,0,(-12316),(-32576),(-41600),(-41600),(-32576),(-12224),0,0,(-32576),(-49152),(-56320),(-56320),(-49152),(-32576),860,(-12352),(-41600),(-56320),(-60416),(-60416),(-56320),(-41600),(-12352),(-12352),(-41600),(-56320),(-60416),(-60416),(-56320),(-41600),(-12352),0,(-32576),(-49152),(-56320),(-56320),(-49152),(-32540),0,28814,(-12252),(-32576),(-41600),(-41600),(-32576),(-12160),29632,0,0,0,(-12352),(-12352),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (7,6),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (0,1),none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(7, 281492290805760),(10, 973989016570074561002425),(12, 49123696873956594463139871339)],#[(1, 0),(7, 281492290805760),(10, 1151093316164218655264630971307402124828075961),(12, 24351345020551030916935372665085988465591941346454462629749008479025037431950884)],3556⟩,⟨#[(7, 281492290805760),(11, 176433483016743672666901647),(12, 54482964530214623282711120640)],#[(1, 0),(7, 281492290805760),(11, 26663301383901891681027694547075661081165338934415),(13, 60457890869008398110787634927462207652006151842336114460072348172062615222673307463567)],4047⟩⟩,
  ⟨7,48,(-59),(-47),#[6,13,20,27,34,48],{41,55,62},(3, 5380372916045704068256906679127931908412667429806070263222),⟨#[(13, 1992552982290129843031375872),(13, 17590799337205423054953074130944),(15, 1084654048481089232730796551439384576),(15, 895414579917321031615306832831053824),(10, 1142631681242496956796871),(13, 1111186828181990856152646680576)],#[(1, 0),(13, 1992552982290129843031375872),(14, 713564453011297224407155243927819236183213917077458062211547136),(16, 4737426465616506868681900551178339806222506989725653677029063257285210516831833237455507959176192170393600),(16, 40641880524625382448259269459695976872471425814753758787691579464116290217353420849930280991357002664114895339556893431439139200160661241856),(16, 214674185924367689479363674021017308892147254504002698758938561266927766501323325817153734637604441313917683489679516039310598695114853267076086100167724735962773302687499207),(17, 4940859908959200130291601953192786407656196759898044988559927647826563001582899581044965239343482837679670051548037665105001388702526492223619617922458256578503805709928388377741790947011257221602788123112281648128721863)],70018⟩,⟨#[(13, 1992552982290129843031375872),(13, 16412136557629333323921603575808),(13, 1227299804739114386237892359),(15, 681953362906210075732929271285419399),(10, 1091825889251661823505308),(13, 1992552982290129843031375872)],#[(1, 0),(13, 1992552982290129843031375872),(14, 665755128144978840956885737067213793830394537606372538744569856),(15, 442443245504981259376006950328778854096372561124713104307618448999732895837878786633874575244625671),(16, 17036705928708391940257488078865782089496672311766242347425646807590531784014008888746914008561936126179275614696731574764374659456796857486),(16, 91946829164314517268080026526101470273323482279940092599044955817965586442423772762015179363832104482508743757026148856058888403307538429429960739855674661324536045762123818),(16, 477415232233661126541685065887095558007716867441050774933858100180542356014039084961015278532888327229950020503306479086568566649038903123676744359969940981825105155632384686859313187281761128035445656655914)],44582⟩⟩,
  ⟨8,32,(-28),(-26),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(9, 2700790711054138165540),(12, 43339086521940472781810434176),(11, 160251469530249759679914404),(11, 169927600757243930408067556)],#[(1, 0),(9, 2700790711054138165540),(12, 947576706140962624798587473144058304716594165136376228),(12, 26001898365120318550556858256688125028588050673029001381054910349262423128310600),(13, 177233851324707922951845682740739057219753640083835168059311736551068101198947267884575010105275929500055428760876)],4076⟩,⟨#[(8, 36029348922317824),(11, 19342817737284007868616377),(11, 193543594938364239186421532),(11, 97854783508355540500612451)],#[(1, 0),(8, 36029348922317824),(12, 47913872536390553950005265077149332199781724872857273),(12, 10192694143396295365099150992233836933516559705880522386065549249620371967778261),(13, 77231691388019327361494044708407904891414441173158445496106723067045333529866046120755132998720323266625178604344)],4920⟩⟩,
  ⟨9,48,(-33),(-35),#[8,17,26,44,53],{35,62},(3, 4483644095974021144613933816005030429049751223087113100141),⟨#[(11, 88215410261989188261888),(8, 12346149987092433124),(11, 119468567110964691369038571),(12, 44035427663452093628754692381),(10, 454233058416588226917084)],#[(1, 0),(11, 88215410261989188261888),(11, 3920188074048529220160380913124769988586951702756),(12, 6958572781019054941475335358238004212810554501356055852706233939363233473733583),(13, 121656049719662717759615904679415485798523705374573748469586951686406069808643089146209634057123859575585536929004),(13, 336935728479917323726412740595585568329874607959942772861062821122669576559085538117785868299362271430393252125458027617970380558475543343048)],5571⟩,⟨#[(11, 84008796008265384505344),(8, 6135122205498234283),(11, 93633537203124946942428032),(12, 26006112287491264322264107029),(13, 10211760871110067136184060481600)],#[(1, 0),(11, 84008796008265384505344),(11, 1954700162885803517883203475624173522206402939051),(12, 5098107529624925064087629685240004932964288176481178813018097147316736430445611),(13, 76971659668135197287012335099566034420094492719330046721690984477825928206870540128805110349897476668336597814336),(14, 19731276765359459881959531456456244444890314757049025079829434864173965995711098537085511859194739720975817771853795751487565665764555534189289508543616)],8664⟩⟩,
  ⟨10,32,(-14),(-16),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(11, 160265607679584214419055652),(10, 722531376315886506943076),(11, 164425461435222723565904960)],#[(1, 0),(11, 160265607679584214419055652),(11, 38201093489839253995668664102181488238850687387272),(12, 19979126160396696506492548276225675893791041265129738301633181952831084060510920)],2760⟩,⟨#[(11, 271937473939703962548888860),(12, 61502461166859996455816397796),(11, 169920821578793786665731136)],#[(1, 0),(11, 271937473939703962548888860),(13, 30518244598065750597208591252579592717683305174096946399488),(13, 92621567401840135748383470977870406277956650229128213486098442528986887374115184315712)],5448⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2224704522623719517795647488),(10, 1143928717936280246100936),(9, 4620710844295151616),(8, 16429383112391393508),(9, 4203047433966739212743)],#[(1, 0),(13, 2224704522623719517795647488),(14, 97270805380977965894927961517185949738573787090888986487555016),(14, 30826348706471854030223983982154283498838927922005270797208799105522176124231666512429188040),(14, 12069216536037171099589345251053605762874863187001587781217480705214641145064540047624543008436987515273185691655030375596),(14, 5279461261254334526373904809596094844753509991083901721612541696329834802964162461903474782515898982901299464438204867253847952934741563873559975872115)],9443⟩,⟨#[(13, 2224699800257236639560499200),(10, 1134474761589699380184000),(9, 4620710844295151616),(1, 0),(9, 3805793915074924198300)],#[(1, 0),(13, 2224699800257236639560499200),(14, 96467287268104416341259525929134291490053405749751033635013568),(14, 30571703667129352375740782475822783482359622177533197230418045856404947735879936169937470400),(14, 9688559625909021361850681759361961436064260680920610100960235807437362855688231229473435266629295672414333618456151196608),(14, 4387535748610136174483334536311584565133327482506628326755661955279606107677300514211155715139683666674970670649858957394307120514036072660328562230620)],9036⟩⟩,
  ⟨12,32,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 2340780293655311036749185024),(11, 183846449566000701524804800),(10, 605053782078426133824000),(7, 36312471019987008)],#[(1, 0),(13, 2340780293655311036749185024),(14, 122182219500086739261662096202212804154398001885967605269791936),(14, 55018373489486374195295014798977641782685372532230402966718960352503619135122892101634754240),(14, 18081620418315054537853996510242858911871174656577519738361622885683874106690338949203782989526629390858285595007160157952)],9920⟩,⟨#[(13, 2340780293655311036749185024),(11, 183846493377017876467549376),(10, 605053782078426133824000),(9, 2693234924296963359012)],#[(1, 0),(13, 2340780293655311036749185024),(14, 122182219500086739261662096202212804154398001885967605269791936),(14, 55018373489486374195295014798977641782685372532230402966718960352503619135122892101634754240),(14, 20381577094201288447410193333649313729073095362734147309577211076530552376877102466998801300889857812778123175757104089060)],10148⟩⟩,
  ⟨14,48,(-26),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(13, 58042610765462201844112320),(13, 58042610765462201844112320)],#[(1, 0),(13, 58042610765462201844112320),(14, 1177100268767159747383382664609681627742541373383881275264)],192⟩,⟨#[(13, 174113658277508600467299648),(13, 58056779594504199695506752)],#[(1, 0),(13, 174113658277508600467299648),(14, 3531157099763666285441558225636941404227604052583704967808)],576⟩⟩,
  ⟨15,64,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(10, 295333327576347508800),(10, 756021647347288684036800)],#[(1, 0),(10, 295333327576347508800),(11, 14625011488125049126470110480182985256236914574080)],704⟩,⟨#[(10, 295653083150188638300),(10, 722932800165072175825600)],#[(1, 0),(10, 295653083150188638300),(11, 13985293705082101447606889775924961868796297011996)],704⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(12, 1209959161665116195784768),(13, 77404314209848502623670272),(13, 77404314209793527042281472)],#[(1, 0),(12, 1209959161665116195784768),(13, 191643799547595547979245465251966603777227010656442432),(14, 497429484452652295563251552931582800764665006064075350283816028420310703358654464141376)],4096⟩,⟨#[(12, 30823044823829573956818812928),(13, 10370086013012619402814369267712),(13, 10370086013012619402814368514048)],#[(1, 0),(12, 30823044823829573956818812928),(13, 35442136485099776147810081361669557825484853922422460219392),(14, 317320544410654577405652917376456951670234296846117670948113206019714624939977463090940149760)],4280⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 2340780293655311036749185024),(11, 118116832928870765297664),(10, 590872834611255705600)],#[(1, 0),(13, 2340780293655311036749185024),(14, 47474078101476182140461467776670420276802960073479901151232),(14, 15045135901081093786070385673656169529961147398332690102558648152621119714149096641003520)],10112⟩,⟨#[(13, 2340780293655311036749185024),(11, 118116832928870765297664),(10, 590872834611255705600)],#[(1, 0),(13, 2340780293655311036749185024),(14, 47474078101476182140461467776670420276802960073479901151232),(14, 15045135901081093786070385673656169529961147398332690102558648152621119714149096641003520)],10112⟩⟩,
  ⟨18,48,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(12, 44571282023183813503131060295),(12, 44571282023183813503131060295)],#[(1, 0),(12, 44571282023183813503131060295),(13, 28249544141023243291258913908032923573884049662605126070414)],2071⟩,⟨#[(12, 29578788471232989793012418816),(12, 29580568803397031649257982208)],#[(1, 0),(12, 29578788471232989793012418816),(13, 18747486554983043121218997421265556449636649974475992863232)],1481⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 1992552982290129843031375872),(11, 75594765099213678182400),(9, 2365146426733512210688)],#[(1, 0),(13, 1992552982290129843031375872),(13, 4933415781873054616240028517325470358716972597146812416),(13, 3898026672605733147269608349332799825718954934832971293296198764831744324885710110976)],7728⟩,⟨#[(13, 1992552982290129843031375872),(9, 8086243977516515328),(8, 15914596131804339420)],#[(1, 0),(13, 1992552982290129843031375872),(13, 4933363161390711980268668086962708055645565837246988288),(13, 3351584211999216947720774598026294466059345102955018889986759870962921264204454527196)],7116⟩⟩,
  ⟨20,64,(-7),(-9),#[19],{39,59},(1, 18446744073709027327),⟨#[(12, 59428376030911751337508080640)],#[(1, 0),(12, 59428376030911751337508080640)],(-64)⟩,⟨#[(13, 3803106543189599158602553103360)],#[(1, 0),(13, 3803106543189599158602553103360)],(-64)⟩⟩,
  ⟨21,96,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(15, 1901620979410069616450598889728)],#[(1, 0),(15, 1901620979410069616450598889728)],(-864)⟩,⟨#[(13, 11409551771660361537144389374464)],#[(1, 0),(13, 11409551771660361537144389374464)],(-96)⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 295549469542272270336),(10, 798490735948580604252836)],#[(1, 0),(10, 295549469542272270336),(11, 15447508813908608093802941704904177088050700952228)],676⟩,⟨#[(10, 263267667413280555008),(10, 798490735948580604281508)],#[(1, 0),(10, 263267667413280555008),(11, 15447196603475828665078960204849368817306148217508)],676⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 168370953045186520821422630080),(11, 38756470948283216199288448)],#[(1, 0),(14, 168370953045186520821422630080),(14, 25765936964296922669657743724558135084435513268800432201804608)],9664⟩,⟨#[(14, 168370953045186520821425766400),(12, 11184482689232537818234880)],#[(1, 0),(14, 168370953045186520821425766400),(14, 53359507546728762051330399677227035129016414697390744797184)],11072⟩⟩,
  ⟨24,64,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47268504928287341150208),(11, 193475354805422263882745088)],#[(1, 0),(11, 47268504928287341150208),(12, 479080293017395158653493644011710676897200868743972096)],1280⟩,⟨#[(11, 47269801964980174921764),(11, 193475354806055891818063140)],#[(1, 0),(11, 47269801964980174921764),(12, 479080293820221985812281597949061770704782485104657736)],1316⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 369408644306142887936),(10, 949680322434298194400036)],#[(1, 0),(10, 369408644306142887936),(11, 18372654006137801213749579815455542681469186286372)],804⟩,⟨#[(10, 337126842177151172608),(10, 949680322434298194428708)],#[(1, 0),(10, 337126842177151172608),(11, 18372341795705021785025598315400734410724633551652)],804⟩⟩,
  ⟨27,144,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(12, 2722740236128349827018795),(12, 55718182764301433651904297835)],#[(1, 0),(12, 2722740236128349827018795),(13, 17656935190591015376623807441980228278632324128406802975638)],2923⟩,⟨#[(12, 2722740268181793232154631),(12, 57788369724940259135509703602)],#[(1, 0),(12, 2722740268181793232154631),(13, 18312923358763571234385845948917275561260717053345852763065)],2994⟩⟩,
  ⟨28,96,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(15, 475427007509640430773401045376)],#[(1, 0),(15, 475427007509640430773401045376)],0⟩,⟨#[(14, 121694458075367900564909872657920)],#[(1, 0),(14, 121694458075367900564909872657920)],0⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(12, 4233307106720553333424128),(12, 48287218130159161408445745600)],#[(1, 0),(12, 4233307106720553333424128),(13, 15302974067482701750439744932435363844043332749573663230400)],2496⟩,⟨#[(13, 1876503192633895431036207104),(11, 232231841892353647785936384)],#[(1, 0),(13, 1876503192633895431036207104),(14, 154313525943831887961830490447945688222851778666077344733595136)],7808⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(12, 4535243413719026979569664),(12, 48286916193852162934799600064)],#[(1, 0),(12, 4535243413719026979569664),(13, 15303021934584327612129587941730121626887158695681747585472)],2496⟩,⟨#[(13, 1644361097321537051791196160),(12, 43335156036710641835203102912)],#[(1, 0),(13, 1644361097321537051791196160),(14, 225018407548420832321139737935926871135610889472098082943404224)],6976⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(12, 66863876793713213224522874880),(12, 66863876793821299615579766784)],#[(1, 0),(12, 66863876793713213224522874880),(13, 42375417909034224939147154048949464302982596759246327513088)],3456⟩,⟨#[(13, 154780290761593061281337564),(13, 154780290761190640025571548)],#[(1, 0),(13, 154780290761593061281337564),(14, 3138934026658471184624539872090512433243873951226245554616)],4316⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(7, 281492290805760),(10, 973989016570074561002425),(12, 49123696873956594463139871339)],#[(1, 0),(7, 281492290805760),(10, 1151093316164218655264630971307402124828075961),(12, 24351345020551030916935372665085988465591941346454462629749008479025037431950884)],3556⟩,⟨#[(7, 281492290805760),(11, 176433483016743672666901647),(12, 54482964530214623282711120640)],#[(1, 0),(7, 281492290805760),(11, 26663301383901891681027694547075661081165338934415),(13, 60457890869008398110787634927462207652006151842336114460072348172062615222673307463567)],4047⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (7,6)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7))  :
    siteScore q ≤ 137610 := by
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
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137610:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,55,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D051c42d09cb4

namespace TileEight.Pack.Db4059d49ee6f
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[247150,257390,260590,274286,262510,301715,210450,302592,282955,309540,200466,389760,194706,294930,343351,321244,194708,386579,210450,388536,227219,307292,182162,610944,288768,312210,328723,377289,230656,871808,236911,366262,298222,272147,309961,846720,247150,284544,294638,606208,247150,644096,247150,361947,401188,273409,247150,909440,210450,370670,292992,364635,247150,380543,307328,418413,305152,287086,247150,1110144,247150,290524,563584,369262]
private noncomputable def cols : Array ℤ := #[0,114176,0,(-49408),(-49408),0,115529,0,0,(-49371),(-131072),(-167790),(-167790),(-131072),(-47799),0,0,(-131072),(-197998),(-226670),(-226670),(-197998),(-131072),3584,(-49408),(-167790),(-226670),(-243054),(-243054),(-226670),(-167790),(-49390),(-49408),(-167790),(-226670),(-243054),(-243054),(-226670),(-167790),(-49408),(-18),(-131072),(-197998),(-226670),(-226670),(-197998),(-131072),0,113225,(-49371),(-131072),(-167790),(-167790),(-131072),(-47799),115529,0,0,0,(-49408),(-49408),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (7,6),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 55 || !([1] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,64,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(10, 886267552623755001856),(12, 25113277615401968795268790546),(14, 4555264259979954201689844534049829)],#[(1, 0),(10, 886267552623755001856),(12, 485828219375645279111445468994115776478362234725148946),(15, 1046066389106077096292660082666231148426061863447021468309333739734561276441989613677634174597186871)],17463⟩,⟨#[(10, 611604008684807014674),(13, 10955979553711113425908335120494),(15, 832293840794628796774932512597561162)],#[(1, 0),(10, 611604008684807014674),(13, 27128879293803985802291545176081750647979101079416297492864),(15, 1664920284276819174436982262832832881993734715597497555022270394175494298370084242877726818690228426)],25253⟩⟩,
  ⟨7,192,(-59),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(15, 34363788310078009438027759681536),(14, 4624671654188718464708897228718080),(17, 71459814988752273333049556512956896772096),(14, 3871324302299566772434035231993783),(11, 265334941521099463924760283),(15, 34363788310078009438027759683950),(12, 14508880722806626219723776)],#[(1, 0),(15, 34363788310078009438027759681536),(16, 393416963812402089032408598425962500554862040788269937343471302722060288),(18, 75179379800140233951400594222912341962391956423787019152541314715956983255324326515831649876759746681269770581806940160),(18, 7035308226384655421149693192243646734950996771981316290992851267435184796817861314787100357052591811233945133904536684126505669553624230083173656592945262519),(18, 606317280921413409378262633038117223316764348636524725345774670860566886565683885059190858992120847256567651123301145231809214941049082526751506112319780678673889558371948628915315339794002753170),(18, 51579769864404634077169702037969109474728510611066655388037494702828310018220140041427148324007342609329929660706663993924398187062585274418153070760891906737012159908391199666159814514513217069134727045423339165731106166198941270016),(18, 4387921543674225522964393158797086138495399385150812246503434523010175884049589202935549619419415804499317907485938205108905685976895311855681669224228408147868004076840026271706482593737354077090474357365614424430151637311472429922362258780609920158450027470927531887616)],194478⟩,⟨#[(15, 34363788310078009438027759681536),(14, 4578399582215484672204698340851712),(15, 20644869057681755815547425298304),(14, 3755229569968597524691477035380297),(12, 63684658519652642658108427484),(15, 34363788310078009438027759681536),(12, 6378294395174214601873034240)],#[(1, 0),(15, 34363788310078009438027759681536),(16, 389480751537165282560765027279117820562271496876487452418702343744126976),(17, 4240975296037092443993763822545957887156074511212459295588730441193937365765769097970633220744673699622874257280),(17, 5130479095405384207791319209352034338060455082868319752403503389687962455821642034974023620848016629169255926431520446885396095514286839902438835657),(17, 3836672893721260226783354835931925077843937374783891928546565788029762598176077036442235688703796975010596410442992028242624560757883284639211095432251796109918924127308659743705682597),(17, 2549906510557305214678827502242687698691618711519014436739994962445558860370522547809191417255790519335890741954804427117915820392913911251725958929798062803624051332391794983166919428062844428431086451375184359348130469),(17, 1713548102784304024336708173987522241869666175639879495305314847900035545719064591414045578757347888975809538030463766615633839001309135014193561203620121091255793587392191161041527557444162489013689072520350381307881240824705157748488132499733240082751141)],116252⟩⟩,
  ⟨8,128,(-28),(-28),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(12, 19463536808575910193978523648),(15, 821867684676901717595772577358413824),(14, 5007174622902871791923277638670117),(15, 1131225047794182051948862653849423141),(14, 4949176067991587459104666699175534)],#[(1, 0),(12, 19463536808575910193978523648),(15, 34994366955388582751540005949944583695382158991050047235440363307008),(16, 5188587812419846552318399156203382933519331128742453963916102680000568845499300021000296492113142762510117),(17, 12672639788497687583317344564743879286646487523052326198166461345062352858683022727189356209748158402928252119991687308679255511477519485730178229322),(17, 10447392840662472198525786256210819661225809284685132434393115408136127179699920898058693206427046439056481035873738824607492782626558837819568604937525975547288594774605855430498876088)],62026⟩,⟨#[(12, 8464295075656225654833170),(14, 34666553078281982579465793024),(14, 2839694398180301541084904913114368),(15, 1051106473409978546482071290171348791),(13, 14579606878376126809567748163840)],#[(1, 0),(12, 8464295075656225654833170),(14, 10986269204381982298889087765798354631619605770328539672082),(15, 598098273048511632412674349123590677818209716294715053024288442084351095520575368964547613168780050),(16, 25345999778975958839444835878230302207371473475651493527950476517718607060698807652896987406919990396486061311793606148589092573344014244425),(16, 153825384858260976846567476265260766687198999214485320589697436252819074247900416251326724649209461475883094149315065519864438694647601371462531660137812302123937887082226505)],50231⟩⟩,
  ⟨9,192,(-33),(-35),#[8,17,26,44,53],{35,62},(3, 4483644095974021144613933816005030429049751223087113100141),⟨#[(13, 1558468649824811725609009152),(12, 20156679963249387107795413157),(13, 14351941788587328560520767886976),(14, 2967456890524657080991660449474853),(15, 759601322267322684678274977141640997)],#[(1, 0),(13, 1558468649824811725609009152),(13, 6392079807983642962319445857207596217739761968795677698213),(14, 217667864385135564248433120533262781029114835412112740158474935049761487173385415845383135013),(15, 43868973533868256840334698335918632883209526400683453003621955949793443348587043221384594031812477929555014951778232971367420479562),(16, 131811719851809942913980206493500007778691165096297329267838128321602801944397602709739422378268318298228351717935610614003877387386572283230075914302578234748576210982508399)],43000⟩,⟨#[(13, 1425772844881211848490065920),(11, 110616738867817990438970807),(12, 14684579712032755571231415),(14, 2515172304786853621739053188653531),(15, 853062711531623413689857306881346743)],#[(1, 0),(13, 1425772844881211848490065920),(13, 4491224800556352526190147500235067021064594368991836014007),(14, 23309185596907538918019739247034105446433585349529916817001316942837106201312835417411080302),(15, 23471321801955431134920839864507168804243770313735787551806613662442208695328487970922412600171024517597887118379292932975917478473),(16, 112077343930824420621681655585971512946963429330137254885454707393964246301923891254987626021535267876496919479536444075366995375629448184768903202818873398673386713293618944)],38062⟩⟩,
  ⟨10,128,(-14),(-16),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(13, 9464118091274106939839876927214),(13, 12224497803789422970393983980361),(13, 12677036608044392035300398560256)],#[(1, 0),(13, 9464118091274106939839876927214),(14, 879754869278196272520703964610618279423240259707705911591658039),(14, 441778272308286125974541278166415483989806830984603808840824397667894012886493252846640264759)],13879⟩,⟨#[(14, 1530237141431000287287644786201308),(14, 3332202829612889533311024380856302),(13, 12677429282262175612039231181824)],#[(1, 0),(14, 1530237141431000287287644786201308),(15, 25246333676766480414426904452616938867914606167110784624411323734730),(15, 1365881316935132054623064356609972809929936339037011345760090578450934426509805578601137596096917194)],19950⟩⟩,
  ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 38166875514586691258134333685760),(11, 268210198626714839139448558),(11, 118872784038063211817767698),(1, 0),(6, 162728351367205)],#[(1, 0),(15, 38166875514586691258134333685760),(16, 47840358103047633146299744011427577899732441151410469952825513782019822),(16, 358430480460548686734924054837628906988496547906510456572383570021876255009924503211259882274959502739968),(16, 1861077457698435862947534104671911193601388992248477624403182649247332553833604474543791772683264637782230051358454873527785524324259990016),(16, 9802905377534054389415005727470527917432893898001784101921780211365576989254841061156149216429317341913596180268094132687154357390520233262996448091698227405800647060294181)],34131⟩,⟨#[(15, 38166894857399805092750884798464),(12, 64386180227792512636601502976),(11, 116151372129521983321277202),(11, 248736546718080730076808814),(11, 187836849244500772564425947)],#[(1, 0),(15, 38166894857399805092750884798464),(16, 89736754515288887706969171338178451238245401719265645599061748466191616),(16, 573449256652455678872383208841501255749376536145765185144550915278812786355959333844437035813204932956178),(16, 4173913569572070129053679711402415077008188409134092856427894733090678915941077107104512732384806511977745117201410565514492047279830996608),(16, 26363305189748394465731529021109026659145371361439733298189608562358514129533024808955600361064357342749867506105837950509716840167928976709382043132958522300244738284526427)],39031⟩⟩,
  ⟨12,128,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-1152)⟩,⟨#[],#[(1, 0)],(-3200)⟩⟩,
  ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2564339693565207186008096151306240),(12, 55546774364798236472779176759),(12, 22643873186694094921986024594),(11, 232113812728770022367823360)],#[(1, 0),(16, 2564339693565207186008096151306240),(16, 77416502773242453007592651826210936177754052058589342326075371393714999),(16, 565753297562978179426877433746929849343899476698844201922626965804391318272347521748532144704311927443401),(16, 4054000385702565765020071946201312889215638961132088294323022501824990958275129649889521060783539470435988633097682978312773039361055200713)],41015⟩,⟨#[(16, 2564339693565207186008096151306240),(1, 0),(11, 193522624584858250502472960),(9, 3375767050543034831726)],#[(1, 0),(16, 2564339693565207186008096151306240),(16, 13314812935114787807084959148770023169383287247280393258839709712384),(16, 179251447940724424388713698886987767899198140172527230358650863321161412461576032413060902102972586919168),(16, 1196753762373006185793826876371488889312440552719068968941122004686641010841863574689179703288457930728772892248742753665211808315661354606)],35548⟩⟩,
  ⟨14,192,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(14, 14857094136888925544599533824),(14, 14857094136888926025635870976),(14, 44569468579147939009259388672)],#[(1, 0),(14, 14857094136888925544599533824),(15, 38568867154966819510673684820675613190595184815802270259114496),(16, 4921414257827753622660111968153501182160027678143707214800808091749709920956478328446940894950633728)],16896⟩,⟨#[(14, 28301169812256329245488183406),(14, 28302983261586189277044013166),(14, 44569468518543803852820183991)],#[(1, 0),(14, 28301169812256329245488183406),(15, 73472971873102964615600290281288836666139083753399239379710172),(16, 4921436910013450111708529082487864697207050338268467802214637930941719969727294955877181320333143187)],15982⟩⟩,
  ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(12, 4836062866650514338086912),(12, 70749102749589852413361430089)],#[(1, 0),(12, 4836062866650514338086912),(13, 22420847874372337164922433498611108050610506292854667161161)],3657⟩,⟨#[(12, 4838319134317849883072037),(12, 40334776953773974696370826826)],#[(1, 0),(12, 4838319134317849883072037),(13, 12783339638503663122548096288832658475740348991229383275631)],3658⟩⟩,
  ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(15, 2806595194090571776363292643108),(15, 2806595231869519085731174010661),(15, 2807833171908804466006058782501)],#[(1, 0),(15, 2806595194090571776363292643108),(16, 932620472623971622940982264920678411737618105134384983977716915785),(16, 4844578337247132302288897160015898043699533468296699551392951586514414487426842546637875064718355822)],21505⟩,⟨#[(14, 3732171354297041819302147347447808),(14, 4218978895345716992323847505051648),(14, 4218977483320359682436971448238080)],#[(1, 0),(14, 3732171354297041819302147347447808),(15, 41283626789147411871914950613796898427781689736919191552273820942336),(16, 5375467217113070524010641897843641425910750505951818026356894258658487761383327426840087822161836727336960)],13312⟩⟩,
  ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2564260464193748655030320451354624),(13, 2354670468482941363994607616),(12, 13301431435543752572141568)],#[(1, 0),(16, 2564260464193748655030320451354624),(16, 13314440810438658247786968516779204238138729056668301934508582436864),(16, 69132529193825144737865046172528277893538107627746074996347327980196858352820060352863817068039700480)],43995⟩,⟨#[(16, 2564260464193748655030320451354624),(13, 2360111299411529291233493010),(12, 13301431435544989522722834)],#[(1, 0),(16, 2564260464193748655030320451354624),(16, 13314440923428213568538127282284069142511617931655887123355906539538),(16, 69132529780500457877048405951431012478903760528466017048987136617516594994308655211359733837397557284)],44013⟩⟩,
  ⟨18,192,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(14, 2920756116422057817850553076554606),(14, 2920756116422057817850553065773934)],#[(1, 0),(14, 2920756116422057817850553076554606),(15, 30330634214257412735714314706834538337689254374063141388252159096540)],6830⟩,⟨#[(14, 1947170744885834788374487435846656),(14, 1947200455446777637501085014828032)],#[(1, 0),(14, 1947170744885834788374487435846656),(15, 20220499943315703972266126550336674966429631979906266659011191392256)],5952⟩⟩,
  ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 34363788310078009438027759681536),(13, 1470233268485911153622384640),(6, 162728351367205)],#[(1, 0),(15, 34363788310078009438027759681536),(15, 1393968314362155970478210301451612023500056933289955285077000192),(15, 2526356455567677069378351318531366002493158598635910395397759100193508510192248164166700167168037)],32083⟩,⟨#[(15, 34363788310078009438027759681536),(13, 1470233268485921049227034642),(8, 15780614038592674779)],#[(1, 0),(15, 34363788310078009438027759681536),(15, 1393968314362155970478210301451612023500056933289955285077590034),(16, 30716265738251763255820196654162125867299896325184771858529740061293802980442559239894553104101265834221)],32265⟩⟩,
  ⟨20,256,(-7),(-9),#[19],{39,59},(1, 18446744073709027327),⟨#[(14, 3894341488562743757134070768742400)],#[(1, 0),(14, 3894341488562743757134070768742400)],(-256)⟩,⟨#[(15, 249232784510872182700331008719343616)],#[(1, 0),(15, 249232784510872182700331008719343616)],(-256)⟩⟩,
  ⟨21,384,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(17, 31154375370588168882575605493769216)],#[(1, 0),(17, 31154375370588168882575605493769216)],(-3456)⟩,⟨#[(15, 747702156600474111256012641345226752)],#[(1, 0),(15, 747702156600474111256012641345226752)],(-384)⟩⟩,
  ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 6046168984517346694529024),(12, 50587762148427895196815161911)],#[(1, 0),(12, 6046168984517346694529024),(13, 16032818303348968497884904065597221562971037446855790619191)],2615⟩,⟨#[(12, 1120740742885543989288978),(12, 50239506489024536708386171447)],#[(1, 0),(12, 1120740742885543989288978),(13, 15921684688304783910324988896935933950102790413799844817481)],2615⟩⟩,
  ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2868582027433517194261798245498880),(13, 18382094309875088228735827057152)],#[(1, 0),(16, 2868582027433517194261798245498880),(16, 200168592689436144884368825092611043118387255127793478499481283636107776)],40046⟩,⟨#[(16, 2868582027433517194261798295830528),(14, 210091791594887719622264176640)],#[(1, 0),(16, 2868582027433517194261798295830528),(16, 14894579949718192528831668499757883591159063938511895287067789099008)],47067⟩⟩,
  ⟨24,256,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-1024)⟩⟩,
  ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773901436508601537062240256),(13, 12677279714812693753642633663488)],#[(1, 0),(13, 773901436508601537062240256),(14, 514267256257335763137305245840844399630482691832584715643130880)],5120⟩,⟨#[(13, 773901436508611433874997266),(13, 12677279714812693763539446420498)],#[(1, 0),(13, 773901436508611433874997266),(14, 514267256257335763162395115553309543117315772416284382124905508)],5138⟩⟩,
  ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 7255390096187531966021632),(12, 60492491683678457208831704119)],#[(1, 0),(12, 7255390096187531966021632),(13, 19171943927033631555473867284079331011691702767168990407735)],3127⟩,⟨#[(12, 261565335058824657182738),(12, 60144236024275098720404507703)],#[(1, 0),(12, 261565335058824657182738),(13, 19060482561478265688949127429872197792217947581874254195785)],3127⟩⟩,
  ⟨27,576,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(14, 44576722658512537219170533413),(14, 3998709740417296167083571169440110)],#[(1, 0),(14, 44576722658512537219170533413),(15, 20762080318261763324858917143504064677776718533866473124175402643859)],12654⟩,⟨#[(13, 696511308424552958770357065),(13, 17114675870627890127224110136905)],#[(1, 0),(13, 696511308424552958770357065),(14, 694253733345961692641056415993362550927917044642362477146055058)],7753⟩⟩,
  ⟨28,384,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(14, 3732220873107963342752129233192448),(14, 3732220868876243342992274538628608)],#[(1, 0),(14, 3732220873107963342752129233192448),(15, 38756183214258102329710721451805018314433711800771086691828016090112)],13312⟩,⟨#[(14, 4335025525188051288356057977456128),(14, 4335025521560931254199315261818368)],#[(1, 0),(14, 4335025525188051288356057977456128),(15, 45015873580897748402134261434667999633738285261000999852120341482496)],15214⟩⟩,
  ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 69333105455529138614666526720),(14, 3407583466929120962466091219560960)],#[(1, 0),(14, 69333105455529138614666526720),(15, 17693184936024761216101407960306036434534205478181657404628149479936)],10752⟩,⟨#[(16, 2077556292337945434523605119401984),(13, 13676452201241321452607442523539)],#[(1, 0),(16, 2077556292337945434523605119401984),(16, 148912844796769602312568885893149048648405898431591824270495058707420563)],33390⟩⟩,
  ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 74285470086101518010621624320),(14, 3453850585695912280690702617455250)],#[(1, 0),(14, 74285470086101518010621624320),(15, 17933448789561234024399209032361422094869842887712770662552446773906)],10898⟩,⟨#[(15, 28658093619837833024132875714560),(14, 2689140380452226599692600883863845)],#[(1, 0),(15, 28658093619837833024132875714560),(16, 228768161166242366486514503190004424926556694067758637151067317269045541)],30208⟩⟩,
  ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 3291966255613940595787007112937472),(14, 3291971188332335414695056167288832)],#[(1, 0),(14, 3291966255613940595787007112937472),(15, 34184751193057437971659331439356386868629225239240605281790814617600)],10387⟩,⟨#[(15, 2535455950045351561339936459520),(15, 2535465621746939290237261597440)],#[(1, 0),(15, 2535455950045351561339936459520),(16, 842525651908226072033339792404788699078013786513076382196513674752)],19200⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,64,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(10, 886267552623755001856),(12, 25113277615401968795268790546),(14, 4555264259979954201689844534049829)],#[(1, 0),(10, 886267552623755001856),(12, 485828219375645279111445468994115776478362234725148946),(15, 1046066389106077096292660082666231148426061863447021468309333739734561276441989613677634174597186871)],17463⟩,⟨#[(10, 611604008684807014674),(13, 10955979553711113425908335120494),(15, 832293840794628796774932512597561162)],#[(1, 0),(10, 611604008684807014674),(13, 27128879293803985802291545176081750647979101079416297492864),(15, 1664920284276819174436982262832832881993734715597497555022270394175494298370084242877726818690228426)],25253⟩⟩)
private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (7,6)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7)) (m55 : ([1] : List ℕ).contains (ix (q 55)) = false) :
    siteScore q ≤ 137614 := by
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137614:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e55 : i = 55
    · subst i; unfold more; rw [m55]; decide +kernel
    simp [more,e55]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Db4059d49ee6f

namespace TileEight.Pack.D2ea1d90ad23b
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[45465,46745,47145,48857,47385,52264,40967,52735,49967,53370,39655,48720,38999,52488,57679,56067,38999,54563,40967,52465,43503,52906,37431,76368,50689,52986,32800,62472,43512,108976,44184,61045,51992,48727,53226,105840,45465,50695,51400,75776,45465,80512,45465,59951,65168,47959,45465,113680,40967,60990,51592,60263,45465,75184,52938,66982,52730,50521,45465,138768,45465,50841,70448,61753]
private noncomputable def cols : Array ℤ := #[0,(-240),(-14616),(-20792),(-20792),(-14535),0,0,0,(-20792),(-31001),(-35545),(-35545),(-31001),(-20792),0,(-14616),(-31001),(-39321),(-42905),(-42905),(-39321),(-30977),(-14616),(-20792),(-35545),(-42905),(-44953),(-44953),(-42905),(-35545),(-20792),(-20792),(-35545),(-42905),(-44953),(-44953),(-42905),(-35545),(-20792),(-14576),(-31001),(-39321),(-42905),(-42905),(-39321),(-31001),0,(-329),(-20728),(-31001),(-35545),(-35545),(-31001),(-20728),0,0,0,(-14616),(-20792),(-20792),(-14480),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (0,6),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (6,7),none,none,none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,8,(-4),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(10, 151706347662132371292288),(11, 275597281407297702124911743)],#[(1, 0),(10, 151706347662132371292288),(12, 730169096757439261332590939247195819524171443571651839)],1151⟩,⟨#[(8, 6974317703716790624),(10, 632123107865607548412335)],#[(1, 0),(8, 6974317703716790624),(10, 880488398554392020548063105991903146079306255)],632⟩⟩,
  ⟨7,24,(-59),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(12, 16178054924269030225612800),(11, 154818079185523463357464576),(14, 4242121740904231843258893334102016),(11, 222551005843074228997588416),(9, 3834022477745843552159),(12, 16178054924269030225613048),(9, 3548699146579366478208)],#[(1, 0),(12, 16178054924269030225612800),(13, 6280431278866750274044963534267996888844161607342469423104),(15, 961831242126555901614143526496316254562473964669074235721804450106921437896756307696385566018928640),(15, 43002344768108771317435787154683532931154313026307057291708287591562388294330284903638994459536268579516759189116801556975855896000),(15, 1789965988574252075589367638940531570118130245580397186667817165612462768622837100110688373450957139017966297904531951617142744584264816394602143532903474535597919),(15, 72609646727949057497449500452302589917317255387230227552850244219381324482897687150921407250667845784913471406109701956600333439845631991511150528548739703883037827093811183082090117890538473559),(15, 3014802277349738810031396031180091632110576980803162385182590628435129707162041920656010671761918764374101604456906580234036480336877065104091472251338860467113756572865559540198945485211106970079161760570423009667367489505751)],23506⟩,⟨#[(12, 16178054924269030225612800),(11, 244171115941956290631202816),(12, 8470293807610844148666368),(11, 274560208029299356477211914),(9, 3243726662980501421919),(12, 16178054924269030225612800),(9, 1777811715503249621290)],#[(1, 0),(12, 16178054924269030225612800),(13, 9903693030167962171422037443793731502223145232121178365952),(13, 24520356683245413753855881742423271421489601730318386180382742350185928745013853560832),(14, 34612421779452719023824354602082936463542260636661240064057481400789957452667703182237268094564594996406429370264078435594),(14, 12091214149506715203390330333768640100502068372197893035096843300416766774471961462021886045833083703559335804018469544543475890172609909271686305449577),(14, 3831858724687253283620706964745317374086511025797855288259977978475364070097352693182074057200039739850687744728660215972874787851825483413566298089881747959115349043111976162723433),(14, 1276010483253195323909384922582146276931335862554396241671141399866375118233779833318377499557318130137060594662368356491906839254951209030916783968194569440830300903090425063167268327459089726119300109208192915)],14097⟩⟩,
  ⟨8,16,(-42),(-28),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(6, 252132560996345),(11, 201235211079435181818380314),(10, 944214816977132410938137),(12, 74294344911725159074582499067),(10, 706683938951046849701457)],#[(1, 0),(6, 252132560996345),(11, 31712091088682763151321299994982440189111226714195),(12, 15831242185013550080774170866986806108089468369106825139272452072380359381427052),(13, 226502426826000684391819011598215429282937725960359855329672147733892345669441299609479001436888391914586622243431),(13, 616434781867369207357412182459402711884940462534982805848564731816470016596865102555806137227276265221952198031889654239791255739071957554360)],6662⟩,⟨#[(5, 371682449226),(11, 3173430867455497842017684),(10, 1015095312355651639652187),(12, 58100953065902017552446393323),(9, 4407779634340984232925)],#[(1, 0),(5, 371682449226),(11, 708439066870520476183469807924209575805433255326),(12, 6442536109197594519505193525587410022545434285119820693646461581793741014882553),(13, 146304173368810956128085444182100291293168103018077000629118115879331794951655596788365844372191495859094973002980),(13, 406614871287423888029249012423254714815400641760011683908413560724633651109074110007648234915296469783287022397930523393987704931704769271489)],5862⟩⟩,
  ⟨9,24,(-21),(-21),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(10, 850398296887172760576),(13, 222847863065258799457492374),(14, 58189963747526001609144805216),(11, 146363874677219512503239840)],#[(1, 0),(10, 850398296887172760576),(14, 4518844165457964389136971326557806600784060393024980376982),(15, 6127761310242476855493164415820130026973313901821767884030223000002177802596550742782824400118),(15, 2621367881966609495907433781407239770086934081159040441995739655320168541710536559946169897996424029029131078357688878268778531222)],19383⟩,⟨#[(10, 628821195220368024576),(11, 50219262559251544213608),(14, 80319453711568447436784809760),(11, 146351480807073785919243369)],#[(1, 0),(10, 628821195220368024576),(11, 7588927606842281460191010382438567943163152488),(14, 8066774116451143659020173700244362251235033787637599734252299159093778309114457620510600),(15, 2621462415771919737227622197282388001063601574837506925339763243796631987480877895953985816760719959506116587516016536769715846129)],16987⟩⟩,
  ⟨10,16,(-28),(-16),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(10, 566055636251527086636511),(14, 3486242667169656228373411132473344),(10, 681793463530056555497025)],#[(1, 0),(10, 566055636251527086636511),(14, 1152947983309164494706339295381449868246735484464265220904829407),(14, 383750074287753918668707676355708826487963235359842897083679935053360263903265872533763261472)],12056⟩,⟨#[(10, 641761074070837377072671),(12, 48736747546136940682216996928),(10, 709749485033464964245057)],#[(1, 0),(10, 641761074070837377072671),(12, 1145915830992220688033326363771907475414676307607417439),(13, 55600625786569658484913371508801435183976958229405182307017914220294726782742375957664)],4103⟩⟩,
  ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(12, 17992034093651713732775936),(9, 3835175399250450399135),(8, 63579259890950400),(6, 178671321254440),(8, 11483898260385472415)],#[(1, 0),(12, 17992034093651713732775936),(13, 2547103767467389100561448212397973850454860110005783232927),(13, 6306323497868425021808907504452233876714080776611563816691225672652502518269293363615),(13, 17116951472659823934125322527295473396710790240580814171689763010426755027687914921491396658702151372242492391879),(13, 57173946834294915307503544869266988153586649354059603280921184647110628354033490624268551721318406716841343403242195081908799297853839696486)],4736⟩,⟨#[(12, 17992034093651713732775936),(9, 3243726662980501421919),(1, 0),(7, 45673734932285649),(7, 53898085694189535)],#[(1, 0),(12, 17992034093651713732775936),(13, 2154737012673349233502001968388411500919466875044779000159),(13, 5334870444237017770788253089046642993873999787965989750485879663552443095926073459039),(13, 16252582234053422235031200563526501665886309422415112730753979130401796216418255010273923958969466637498732126640),(13, 49078882499009779466192681621496325237520825386943098139741540670514388364368142746782188040822210333810695913621319963244990009233714840079)],4424⟩⟩,
  ⟨12,16,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-144)⟩,⟨#[],#[(1, 0)],(-400)⟩⟩,
  ⟨13,48,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 1209382764351233605412069376),(10, 641687287024173711916575),(8, 54255129628557312),(7, 54045136989454432)],#[(1, 0),(13, 1209382764351233605412069376),(13, 3331980971899306052932354622308832896479642573058231239199),(13, 8249585310507634158230629452241388857804720634715435384509771910824525482817767342623),(13, 24032785739391147624011456299655932641577299862600223643874805714900605402334588487496184043298046107647706661503)],5024⟩,⟨#[(13, 1209382764351233605412069376),(9, 4426624135520399376351),(9, 6371515977196552704),(7, 45955201251961041)],#[(1, 0),(13, 1209382764351233605412069376),(13, 2939614217105266185872908378299270546944249338097227006431),(13, 7278132315235241971787021033338901242223320587989262392157515694898775812714443833823),(13, 21063865587904068721554437214913769492016726471744837689389661594289043917380764952672580789038394078518188843568)],5106⟩⟩,
  ⟨14,24,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(11, 7089318838452533134336),(11, 7089318840378557531136),(11, 7089318838453472658432)],#[(1, 0),(11, 7089318838452533134336),(12, 8773292961626026082710550968448139156737696073728),(12, 169700169519641348853296692683757452744423352790780577788359689805233785856)],1120⟩,⟨#[(11, 31605692077331524151381809),(11, 7090475705833790375520),(11, 21264492681820294743840)],#[(1, 0),(11, 31605692077331524151381809),(12, 78224052425065901898960972721983066247396895866690961),(13, 3172934963410723145067594351272095539211884451035067330462135624537987873985570419889)],2033⟩⟩,
  ⟨15,32,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(9, 76236952669538816008),(9, 2363493588043697291520)],#[(1, 0),(9, 76236952669538816008),(10, 368496210118936456232193090218984367576195336)],264⟩,⟨#[(9, 455133799342460461617),(9, 2363493588043697291520)],#[(1, 0),(9, 455133799342460461617),(10, 425697730549967106401684512259482217516287281)],305⟩⟩,
  ⟨16,32,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(11, 9454431439067108371792),(11, 9454431702949953564313),(11, 9454431702949953564314)],#[(1, 0),(11, 9454431439067108371792),(12, 11698014161617811093385561286977379164169295260649),(13, 237203045798763765696795659147489847994599713739779477337438496135179043181433475)],1690⟩,⟨#[(11, 212736174822796227191767040),(12, 40028494385466290982550503424),(12, 40028494385466290982550503424)],#[(1, 0),(11, 212736174822796227191767040),(12, 1300859031393161951526496466296627140208161575146094592),(13, 84167610971310555592856803950292355957025827103265813899875223016879144930684433334272)],2070⟩⟩,
  ⟨17,64,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 1209382764351233605412069376),(10, 1072111061169281598464),(9, 3262221831767023075840)],#[(1, 0),(13, 1209382764351233605412069376),(13, 2994354024403186192949463873427063606618902496237854720),(13, 5365584289381453079492004088766241173477549622981293350424982782617805137125739601920)],5411⟩,⟨#[(13, 1209382764351233605412069376),(10, 1072110990869256897536),(1, 0)],#[(1, 0),(13, 1209382764351233605412069376),(13, 2994354024403186192949463873427063606618902496237854720),(13, 7413661477208033684107202066578233804096405075550942401426933414859862241545822208)],5058⟩⟩,
  ⟨18,24,5,(-7),#[17],{35,53},(1, 18446744073709420543),⟨#[(13, 19967412069197191460837292244992)],#[(1, 0),(13, 19967412069197191460837292244992)],(-600)⟩,⟨#[(11, 174127826240381456412181632)],#[(1, 0),(11, 174127826240381456412181632)],(-24)⟩⟩,
  ⟨19,72,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(12, 16178054924269030225612800),(9, 6371509436095578624),(5, 1098471408639)],#[(1, 0),(12, 16178054924269030225612800),(12, 312936967030918019957661472557328145208410941820928),(12, 230455039801396383817823160906321673809188593773095921013510132525148120023071)],3737⟩,⟨#[(12, 16178054924269030225612800),(9, 6371509470455316992),(5, 1099511596031)],#[(1, 0),(12, 16178054924269030225612800),(12, 312936967030918019957661472557328145208410941820928),(12, 230455039801396383817823160906321673809188593773095921013510132525148120023071)],3737⟩⟩,
  ⟨20,32,(-21),(-9),#[19],{39,59},(1, 18446744073709027327),⟨#[(14, 19809760988386150279370780928)],#[(1, 0),(14, 19809760988386150279370780928)],(-1568)⟩,⟨#[(12, 14856489397244195533041437184)],#[(1, 0),(12, 14856489397244195533041437184)],(-32)⟩⟩,
  ⟨21,48,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(14, 14857547456391031683368891520)],#[(1, 0),(14, 14857547456391031683368891520)],(-432)⟩,⟨#[(12, 44571282023183813503131060480)],#[(1, 0),(12, 44571282023183813503131060480)],(-48)⟩⟩,
  ⟨22,40,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(9, 1735033789668737024),(9, 2954366985054621647168)],#[(1, 0),(9, 1735033789668737024),(10, 446581772690186269735136495740659592520499520)],320⟩,⟨#[(9, 2887955294275584000),(9, 2954366985054621614400)],#[(1, 0),(9, 2887955294275584000),(10, 446668884976118029981783119568104531144704320)],320⟩⟩,
  ⟨23,88,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 1325463258325839123648361185),(11, 145319131019417837824968704)],#[(1, 0),(13, 1325463258325839123648361185),(13, 5894913740532919476331008857738867165565299846460062323425)],5794⟩,⟨#[(13, 1354477477996590223842091008),(11, 96916938210508213389312)],#[(1, 0),(13, 1354477477996590223842091008),(13, 3353611599301594517108837434365276311121441381648703488)],5794⟩⟩,
  ⟨24,32,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-128)⟩⟩,
  ⟨25,80,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(10, 369683032607446859776),(10, 784309468352737869890200)],#[(1, 0),(10, 369683032607446859776),(11, 15174058687369461000632633577890400278370766996120)],664⟩,⟨#[(10, 369683032607472050176),(10, 755947572317811670057624)],#[(1, 0),(10, 369683032607472050176),(11, 14625727833695727043609356196201519189991396180632)],664⟩⟩,
  ⟨26,48,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(9, 2312624848523853824),(9, 3545240382065545970048)],#[(1, 0),(9, 2312624848523853824),(10, 535915549685409875731493119654280498749440384)],384⟩,⟨#[(9, 3465546353130700800),(9, 3545240382065545937280)],#[(1, 0),(9, 3465546353130700800),(10, 536002661971341635978139743481725437373645184)],384⟩⟩,
  ⟨27,72,(-2),0,#[26],{53},(1, 18446744073642442751),⟨#[(14, 3285889629486343180576585345401120)],#[(1, 0),(14, 3285889629486343180576585345401120)],0⟩,⟨#[(14, 4472471872392149282043636522418176)],#[(1, 0),(14, 4472471872392149282043636522418176)],0⟩⟩,
  ⟨28,48,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(11, 160879848807716058820902912),(11, 189879880607705134060798144)],#[(1, 0),(11, 160879848807716058820902912),(12, 868244559952039386885913041742191804956404714992828608)],1256⟩,⟨#[(11, 146365665800456208016998592),(11, 175394031797936844232327552)],#[(1, 0),(11, 146365665800456208016998592),(12, 796391297737091801185295650801688368291163975202636352)],1352⟩⟩,
  ⟨29,112,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(11, 92062564582031850231169024),(11, 193489535737676030503682719)],#[(1, 0),(11, 92062564582031850231169024),(12, 706916697076974322887492951670260492653576735930315423)],1280⟩,⟨#[(12, 15271582100674911639572480),(10, 793136712596374617391775)],#[(1, 0),(12, 15271582100674911639572480),(13, 4116139743044074932046900092921448774454716186937572983455)],4065⟩⟩,
  ⟨31,120,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(11, 38872194316168519387906048),(11, 212839434707077410980693119)],#[(1, 0),(11, 38872194316168519387906048),(12, 623122967912629242718637735874314574993930752513930367)],1408⟩,⟨#[(12, 13457824355286904351100928),(11, 174002692751957448877474943)],#[(1, 0),(12, 13457824355286904351100928),(13, 7058603031852216915646356887712917946579568909027447669887)],3777⟩⟩,
  ⟨32,64,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(11, 246295667554034619185887232),(11, 262455674861710490246053995)],#[(1, 0),(11, 246295667554034619185887232),(12, 1259313190930448387117621560490996469545220986347888747)],1736⟩,⟨#[(12, 1209516331703215711053845),(12, 108936244849282926073877)],#[(1, 0),(12, 1209516331703215711053845),(13, 191608719226205122483629051292645280613342736849989674)],2069⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,8,(-4),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(10, 151706347662132371292288),(11, 275597281407297702124911743)],#[(1, 0),(10, 151706347662132371292288),(12, 730169096757439261332590939247195819524171443571651839)],1151⟩,⟨#[(8, 6974317703716790624),(10, 632123107865607548412335)],#[(1, 0),(8, 6974317703716790624),(10, 880488398554392020548063105991903146079306255)],632⟩⟩)
private noncomputable def test := oneRow pins free more 4 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (0,6)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (6,7)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7))  :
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
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,53,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D2ea1d90ad23b

namespace TileEight.Pack.D4dc88906d0e8
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,320,420,848,480,1708,(-1156),1808,1068,1984,(-1468),12180,(-1648),1584,3044,2440,(-1648),4092,(-1156),1680,(-348),1884,(-2040),19092,1296,1904,2720,4076,(-1184),27244,(-904),3800,1592,784,1948,26460,0,1212,1428,18944,0,20128,0,3628,4820,608,0,28420,(-1156),3848,1508,3720,0,4996,1876,4628,1824,1296,0,34692,0,1384,17612,4016]
private noncomputable def cols : Array ℤ := #[0,11376,7704,6176,6176,7716,0,0,0,6192,3616,2480,2480,3616,6176,0,7720,3616,1536,640,640,1536,3616,7740,6176,2480,640,128,128,640,2480,6176,6176,2480,640,128,128,640,2480,6176,7720,3616,1536,640,640,1536,3616,0,11256,6192,3616,2480,2480,3616,6176,11276,0,0,7720,6192,6192,7800,11348,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (0,6),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 53 || !([55] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,2,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(5, 17734058512),(8, 8391460115991268492),(9, 3363868467332673362292)],#[(1, 0),(5, 17734058512),(8, 604994212806817877661229727933570204),(10, 790640007905631332419697169424032472188345002303193904608994411024)],520⟩,⟨#[(6, 2233383127040),(8, 17361640756762902700),(8, 12731764866239475880)],#[(1, 0),(6, 2233383127040),(9, 20462224208897450303918932212449862064300),(9, 327097191800149775693580040628520041737717116406669872654676)],448⟩⟩,
  ⟨7,6,(-59),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(10, 1015562684488095744016),(9, 2550627882448024807424),(12, 63381736266251220901419565056),(9, 2771989073823280447788),(7, 36380662382471248),(10, 1015562684488095744016),(10, 1044663063347824586392436)],#[(1, 0),(10, 1015562684488095744016),(11, 6315621938651604537713847146555964657291084136464),(13, 53917273810343619841453059169208438249503849875393071609704450207420545478782022975504),(13, 144767084782360128722545604553839539959951636342431713442479369221205795255566986757768352819848527324072308343100),(13, 364380931024483984526921478604788518969693099572691682396448087617445141232234837496983995453571917473655768267211979928473438784531044598156),(13, 902163491100547636956909892752254234585918429688417150049978702480947688193217234157095799120760556440139156526405803817370681615762352371485154732629386620438109454748),(13, 2737859852700272136077045513112033237318710806582299245479767274375981236988250921534554122798331905496971701723459686602050420176018783809417591731942529350507855544364065650607521769945897501968)],6570⟩,⟨#[(10, 997097908406494003200),(9, 4509811809839516516352),(10, 443335095717057642496),(9, 3437807153712022612340),(7, 54465433964652640),(10, 997097908406494003200),(7, 54467057261752416)],#[(1, 0),(10, 997097908406494003200),(11, 11159032652986491040578647818503498555903627165696),(11, 1686305653170314971664545626298392119041279218770098981690428980656275456),(12, 120445216551595261063763489841200823453718639168279436230504338213140662921368438268916887349121268924788),(12, 2589750574906893854328400224716052052519968962735444135712829116520304343756363044568055736211697702653216765097303402849886224852),(12, 50093062880844370344738428513263422483760533219777216041051954030574894548750494879718748088334707037973116239515340151588888046681271924778819651554722260),(12, 1066218774266122560176717361731097454191098643692241292936527093355674852323809095735570946341555209995406376708618176783852759945173839598112442297400923114496006077479335400915508)],3454⟩⟩,
  ⟨8,4,(-42),(-28),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(5, 17734058512),(9, 3327200600103996882944),(8, 17072253385545896172),(10, 921761152760869756334860),(8, 10127606207927287948)],#[(1, 0),(5, 17734058512),(9, 30688014198905126653772800812851677634576),(10, 981705148714845728046789051974384787546104588336983701455599038716),(11, 717912764282861336302763293568677555680686223888057815696296889636174218657375245439671742776328),(11, 119525860981235574163115228221020313264838960491742310129956498565856073517602244153171655243361566232744496156482249876)],1548⟩,⟨#[(1, 0),(10, 152334658112485597704),(8, 18229722880952551676),(10, 831948657650248165556928),(8, 9833759320490656904)],#[(1, 0),(1, 0),(10, 179845020912452119653761453959906398315016),(10, 415284816200789888641503080162205795917984625921915747169211257604),(11, 498813208949075667436781795462229946698130388930371794580531766958973988982513218038878362805700),(11, 86101102253750432487957315194399281857838104262811106496033817733625791593162107872644547499410104538490844730478454348)],1612⟩⟩,
  ⟨9,6,(-33),(-35),#[8,17,26,44,53],{35,62},(3, 4483644095974021144613933816005030429049751223087113100141),⟨#[(8, 45212590776819728),(8, 23732206142004436),(8, 8107662713019466880),(9, 2846643838554704210228),(10, 690139434761930896573000)],#[(1, 0),(8, 45212590776819728),(9, 26663897394171011819823259617802250468),(9, 88297330848237249937790493003404334173710522917349912471908),(10, 817022505950965610974529132483125334995097992286132785170888523015452548873775511020184),(11, 79164040901078698115072550836557416522654404519688204958240195265111423309347861217106804787483545235861013566042375392)],1406⟩,⟨#[(8, 53124607464225792),(8, 12970512476298040404),(7, 9288678560242192),(9, 2993497495579475968360),(10, 666546048523715658474024)],#[(1, 0),(8, 53124607464225792),(9, 15373970625297211646320270324871781818452),(9, 154378766377646702188334039368670309160925142134001396498532),(10, 1011532399361316316443645386096771957911335451939540207736958789926661350041588209426892),(11, 85472518926411002351749695136265427379641990642601854634449130107040301493320045216963281367458858950274441388023448564)],1338⟩⟩,
  ⟨10,4,(-28),(-16),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(7, 54535807037356144),(12, 54946474580435245700684185600),(8, 10995723208189581480)],#[(1, 0),(7, 54535807037356144),(12, 1098757725046383984741279034656989443915069048519590000),(12, 22353358855358543275643869887575543312308310069530757250047965250630134130376984)],3104⟩,⟨#[(8, 9259542191984898176),(10, 548551585661655862738960),(8, 12123945283591090344)],#[(1, 0),(8, 9259542191984898176),(10, 826195762270168250505209462848416441528615056),(11, 2624268525439680244423715028033313911641188868618760328980285307715404088)],968⟩⟩,
  ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(10, 1126369372985598361616),(7, 45387861637212240),(6, 2233928386576),(5, 550310002704),(5, 17734042128)],#[(1, 0),(10, 1126369372985598361616),(11, 1838657679502867283023460917312337092113254645856),(11, 277850105949865242479126819135219853925408470685279896064507521842380912),(11, 50335296304465027647345003568376159121073483305501967949306953638448504375477406789721133285504),(11, 7606454917552646523298404064367440800459216555858055777891827696529357456629046702715155797702614930181014551429021840)],1126⟩,⟨#[(10, 1107922611302522880000),(7, 45387861637212240),(7, 283678329544704),(5, 567069917712),(6, 142937056871456)],#[(1, 0),(10, 1107922611302522880000),(11, 1838479273541258268850892074404002272502563766352),(11, 277823159180096334931276188761195286898588999479795464659413384462106704),(11, 50331224223748922238734420319164902558861593101171212498428491392744106612553130489891281502304),(11, 10128799872896414408001944898288267721005047649499248117664231660640320965317958197565257055382916249834539540614873216)],1174⟩⟩,
  ⟨12,4,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩,
  ⟨13,12,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 75596505464355000680464),(7, 63543006292097136),(7, 45461507275239520),(4, 2290092168)],#[(1, 0),(11, 75596505464355000680464),(11, 2570301138060154015763664286583222967426493939840),(11, 664617645711949180112177873918090997414027076475584637176562216518189280),(11, 104608066719724663758014943929063634068284014672919700432827462565110932849716488377074899665128)],1288⟩,⟨#[(11, 74415337101272803147776),(7, 63543006293932144),(7, 54468706529980512),(5, 825036398616)],#[(1, 0),(11, 74415337101272803147776),(11, 2570122644943723763819574925953922004673726972016),(11, 719831616479842798150508071115652704961110885214422137568488380554412240),(11, 121299541499102388388045156521419071307223107092442985259930867168976640792615257397675159896296)],1288⟩⟩,
  ⟨14,6,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(9, 433193297394119016),(9, 434039374863311208),(9, 433193297394143592)],#[(1, 0),(9, 433193297394119016),(10, 32731003751662063195141795395387746083536),(11, 40479441053849969756627583445466660637743796076974978042311330563128)],384⟩,⟨#[(10, 151290971758350261863016),(9, 434042684154552808),(9, 434041584613564904)],#[(1, 0),(10, 151290971758350261863016),(11, 2924699090191731453513075534261396647705753797712),(11, 441968030592024900316850372135452333435342836160428145020484888378279480)],616⟩⟩,
  ⟨15,8,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(7, 141583799291920),(7, 45318570796392544)],#[(1, 0),(7, 141583799291920),(8, 417663668018427143302634749302964336)],96⟩,⟨#[(7, 9218735118749696),(7, 36170634019473456)],#[(1, 0),(7, 9218735118749696),(8, 417661756580675223268370827418030128)],64⟩⟩,
  ⟨16,8,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(9, 723398965573403068),(9, 723398965573403080),(9, 723398965573403080)],#[(1, 0),(9, 723398965573403068),(10, 54551672990197202024933206535035281056644),(11, 67465735100717245323060975412703473698333171422574904369969627759948)],464⟩,⟨#[(10, 614410771681064700116992),(10, 614410771681064700116992),(10, 614410771681064700116992)],#[(1, 0),(10, 614410771681064700116992),(11, 23760066395800734905599567960895145385074066784256),(11, 5385850394177594340609240497464626793325926861662467510359660558815395840)],520⟩⟩,
  ⟨17,16,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 75596505464355000680464),(9, 4620709742636040208),(5, 17734058512)],#[(1, 0),(11, 75596505464355000680464),(11, 11424954056676461361163563182838849932560990240),(11, 1726490243381524278109081898655914790176611020057522302190501973000240)],1328⟩,⟨#[(11, 74415337101272803147776),(8, 67818843316219904),(7, 425511001534464)],#[(1, 0),(11, 74415337101272803147776),(11, 11246373785404202458117127670418111319074897920),(11, 1699503975078628928389367301689765720740782447260283790290918645399552)],1376⟩⟩,
  ⟨18,6,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(9, 2658926908849413709892),(9, 2658926908849406355524)],#[(1, 0),(9, 2658926908849413709892),(10, 803415282071959272033729994583283523110686856)],62⟩,⟨#[(9, 866242270413814092),(9, 36965545747924746576)],#[(1, 0),(9, 866242270413814092),(10, 5646034214176520407393239735307029023568540)],42⟩⟩,
  ⟨19,18,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(10, 1015562684488095744016),(8, 49733592874528784),(1, 0)],#[(1, 0),(10, 1015562684488095744016),(11, 9818080106925933473442658325870485870093271072),(11, 1483666317538440021255023896711210754770834370465861275314510404255776)],1038⟩,⟨#[(10, 997097908406494003200),(7, 425536972664832),(1, 0)],#[(1, 0),(10, 997097908406494003200),(10, 1177293166324097057686118008379535992389632),(10, 1389902447290098615335626003998451210083016538997865249311129600)],942⟩⟩,
  ⟨20,8,(-21),(-9),#[19],{39,59},(1, 18446744073709027327),⟨#[(12, 1209590172714049606519872)],#[(1, 0),(12, 1209590172714049606519872)],(-392)⟩,⟨#[(10, 226747378154106729661056)],#[(1, 0),(10, 226747378154106729661056)],(-8)⟩⟩,
  ⟨21,12,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(12, 907248010319954245192992)],#[(1, 0),(12, 907248010319954245192992)],(-108)⟩,⟨#[(10, 680352923012946840552000)],#[(1, 0),(10, 680352923012946840552000)],(-12)⟩⟩,
  ⟨22,10,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(7, 177317893248016),(7, 36206093269603408)],#[(1, 0),(7, 177317893248016),(8, 334424654014405861125098859394529376)],80⟩,⟨#[(7, 176763808648192),(7, 36206093269601344)],#[(1, 0),(7, 176763808648192),(8, 334423381392626808471268268225091648)],64⟩⟩,
  ⟨23,22,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(11, 84456710606608278996000),(9, 3916771322122352107520)],#[(1, 0),(11, 84456710606608278996000),(11, 9699941152164139691972274881033317617666727052320)],1480⟩,⟨#[(11, 83275542243526081462272),(9, 6061578495927164928)],#[(1, 0),(11, 83275542243526081462272),(11, 12585595194114880446570436426781061900639879168)],1464⟩⟩,
  ⟨24,8,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩,
  ⟨25,20,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(8, 27215663725568016),(8, 11551733251169079456)],#[(1, 0),(8, 27215663725568016),(9, 13653939193835711850731866250037241708720)],176⟩,⟨#[(8, 22694402923188224),(8, 11551733251169079456)],#[(1, 0),(8, 22694402923188224),(9, 13651275535386232880372074667982981292192)],160⟩⟩,
  ⟨26,12,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(7, 212781471897616),(7, 45248751774472288)],#[(1, 0),(7, 212781471897616),(8, 417990092999670806803724183350055024)],96⟩,⟨#[(7, 212227387297792),(7, 45248751774470224)],#[(1, 0),(7, 212227387297792),(8, 417988820377891754149893592180617296)],80⟩⟩,
  ⟨27,18,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(9, 1302118124362960896),(9, 2660224789976715473184)],#[(1, 0),(9, 1302118124362960896),(10, 401903995063371742297140544935503790487216416)],288⟩,⟨#[(8, 10252622471110676),(8, 11570956922689982644)],#[(1, 0),(8, 10252622471110676),(9, 13643947949623983903415013465304239024328)],180⟩⟩,
  ⟨28,12,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(10, 567293261300387241001008),(10, 567293153108339988627504)],#[(1, 0),(10, 567293261300387241001008),(11, 21933769887635320335451278371916967028964395679840)],528⟩,⟨#[(9, 4324120655799345229824),(9, 4324544957039058640896)],#[(1, 0),(9, 4324120655799345229824),(10, 1305836189530912843505133600574600372052606976)],468⟩⟩,
  ⟨29,28,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(10, 960240607540420608720),(9, 2659505621401547661440)],#[(1, 0),(10, 960240607540420608720),(11, 6589252235056441251186691779791907630465412891472)],1008⟩,⟨#[(10, 941811860255871385600),(8, 9272999593691361408)],#[(1, 0),(10, 941811860255871385600),(11, 2933534891673085456831930491078340974387237060736)],992⟩⟩,
  ⟨31,30,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(10, 849460975859439207016),(9, 2881155062137192808688)],#[(1, 0),(10, 849460975859439207016),(11, 7136512173630292747767947431771432337419519558488)],928⟩,⟨#[(10, 830996199777837465600),(8, 17347988909941375216)],#[(1, 0),(10, 830996199777837465600),(11, 5491341119492660624751550045996917348978539757808)],912⟩⟩,
  ⟨32,16,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(9, 4066439878712432265216),(9, 4177047853175018618892)],#[(1, 0),(9, 4066439878712432265216),(10, 1244498203248244248036630162792278889672491020)],452⟩,⟨#[(10, 73931303001912734236),(10, 73913248844874215964)],#[(1, 0),(10, 73931303001912734236),(11, 714321255562729009650017706946425173579908152)],540⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,2,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(5, 17734058512),(8, 8391460115991268492),(9, 3363868467332673362292)],#[(1, 0),(5, 17734058512),(8, 604994212806817877661229727933570204),(10, 790640007905631332419697169424032472188345002303193904608994411024)],520⟩,⟨#[(6, 2233383127040),(8, 17361640756762902700),(8, 12731764866239475880)],#[(1, 0),(6, 2233383127040),(9, 20462224208897450303918932212449862064300),(9, 327097191800149775693580040628520041737717116406669872654676)],448⟩⟩)
private noncomputable def test := oneRow pins free more 1 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (0,6)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7)) (m53 : ([55] : List ℕ).contains (ix (q 53)) = false) :
    siteScore q ≤ 137603 := by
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
        1 * (∑ d ∈ range (64+1), parityCharge 8 d) < 1 * (4*((137603:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e53 : i = 53
    · subst i; unfold more; rw [m53]; decide +kernel
    simp [more,e53]
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D4dc88906d0e8

namespace TileEight.Pack.Dc4ab9954f02f
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,10240,13440,27136,15360,54783,(-36480),57414,34115,64538,(-46976),389760,(-52224),48889,97422,70291,(-52224),136355,(-36480),147463,(-15814),60481,(-29440),610944,41857,61377,80643,134182,(-38912),871808,(-29569),122162,50944,25473,63386,846720,0,41217,47359,189824,0,644096,0,114792,156888,19456,0,909440,(-36480),123390,48768,117313,0,144360,59457,164426,58241,39936,0,1110144,0,43135,563584,123212]
private noncomputable def cols : Array ℤ := #[0,362707,247040,197632,197632,247040,362198,0,0,197632,115839,79360,79360,115839,197823,0,247040,115839,49152,20480,20480,49152,115839,247040,197632,79360,20480,4096,4096,20480,79360,197632,197632,79360,20480,4096,4096,20480,79360,197632,247040,115839,49152,20480,20480,49152,115839,0,362796,199445,115839,79360,79360,115839,199448,363559,0,0,247040,197632,197632,247040,363468,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,some (1,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 39 || !([6,55,62] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,64,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(10, 152740916258860996887552),(13, 13857637917117303479373987321821),(14, 4475708661023106367536334312749354)],#[(1, 0),(10, 152740916258860996887552),(13, 35104754701695624674425206398528022114895328026513587820509),(15, 1324886912866938970676830707774181990036015311446475683712721242802778546422190772537786295946334471)],20616⟩,⟨#[(10, 740033040395735270400),(13, 12118281644427955019258128757022),(14, 3993021235781157226662378897010487)],#[(1, 0),(10, 740033040395735270400),(13, 30004275015741823948390920821338092497195618793553550111006),(15, 1167687603858791045225095223194841188075918310428105048429665147456828586096739599764630866777292885)],17622⟩⟩,
  ⟨7,192,(-59),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(15, 34227610749947287446595269820416),(14, 4314395831618907022962827123326976),(17, 71459809679750589378568527245571529637888),(14, 2834946220224267401276847031395057),(12, 58189712880105565077733379008),(15, 34227610749947287446595269823034),(12, 59435630766421059821377686528)],#[(1, 0),(15, 34227610749947287446595269820416),(16, 367022728030004607001231573633526767160647921158874926809287515390869504),(18, 74576649679032410875588855165941643193842406630521364486124216181028099265580744844876440545230108625754620726838558720),(18, 6812769168401221960382089032356789237752802429736654106106466193091769772465086575300457924329030432995370159328904411866118081764589239417978881156281803505),(18, 592968524917069216963214704987544472380113776448970826912345129207243330793562762811577845684449050657964473879688020125844689878530394605242290132499051714432783328201484136543443479723841433265),(18, 50444183292251773638601136177243414322463137657474989195981550763377198556303359768434259906643494377598317891081500116800076934002698906930615581673638918094855602619532410745539532509769864813132917462284774943284548723983082338539),(18, 4390372124475345977213018811405565242318810015749029244348887907759909413172421930832245024743417679507371541287463023838783528345956873781907720758702501041516048624039341662321521300955085941754239010446181688396304582545422789897851433387001271848331163519183733146859)],191293⟩,⟨#[(15, 34227610749947287446595269820416),(14, 4572377874609549698543533062176768),(15, 17828404083507643363763748343795),(14, 3245383614248840733257667243419648),(11, 237958202425097672757163558),(15, 34227610749947287446595269820416),(12, 59435630766421059847153780502)],#[(1, 0),(15, 34227610749947287446595269820416),(16, 388968459482157688315972777856888858573158997482120448761739722853711872),(17, 4235397218434853007250267232672037476337723859211476200371995942326287622925626517582197584934192805397538410483),(17, 4812838593237957053912979110632135454844021930299821321125410217653833436806729439678047333285800422848410479095437216970148953747913282799060531187),(17, 3402785752911413849280200254215467818726172889281867691093400238318283335191403085944025564349903942174889817243528148691199381031791795249780595303002566158083636873447996350021123609),(17, 2261539043280406064852712792719336364419129339859220694160948652658315948149542163741152379466876323677827218953445387482513465579591233042074511703155180726774751614440704343471560272368649432095231771733170390014508569),(17, 1679009273078448622780295237141453273908904271915990187256604073501520581980909636250341676046939584925636811737767580363665127964591246542016740430333667708510190193682942727480977607937940738213662854368052692490458991831762728021577773022948936730428719)],108679⟩⟩,
  ⟨8,128,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(10, 513624202561606579200),(15, 706173845469162730189400479720210432),(13, 17370252010873933199482344707376),(15, 801828607831533630251255381023016704),(15, 1289959501037974404682155314802357760),(13, 18375582043713683244621845681862)],#[(1, 0),(10, 513624202561606579200),(15, 28645839882084391036007236920273457564607750362933221423345939709952),(15, 1630276014132377589348914577298207253415275767307553371074250016137823968764098319693549156629157168),(16, 32118771416819456213975389945521702820642097498446585432213002006789532834160257161190312727305867761548370733941204657117238157642834533424),(17, 9853619025149729117349327605661600391835330371267033087883762432344018447309695779308511468481763292373632796520868031665959810745495239870361453809023544400638808533247151642080236080),(17, 7188415129804736196509173258165203346058953646902758742560338629752682287840067433907732490990005933717588457562347453237276241467383663778318362563989141394628788575806355045293016219551719405008478920644877755723868406)],80610⟩,⟨#[(10, 367060183288820265984),(15, 4830737101952398534029589497450),(13, 14077192775308860705318492266216),(15, 615062952729772957193444245972173805),(15, 994436719046861827953278063807817018),(13, 10469395095841094542991076309303)],#[(1, 0),(10, 367060183288820265984),(15, 195957977178711533141383807840008872536000541353257967952316010),(15, 379490976753187237116274252188029350454539048688814698049914731947780193133990846893177299521758546),(16, 15152681373449277424432999058518031939066201440337163416150643290109668981130569900942938326328050066131378457069061076103785542290369194303),(17, 5882116728601940211616577929122648419933882692844766819929582062951142252193787470807030039521213898091976896872447945366975343612468170513734615180943336383890047881191045558602370681),(17, 4273717672700450207754726104385396914312542976798354514170119620742056380774397773092224672329281855574791485917154021828191029447918978205603719147218462247473458308653487098038399432808831331949219066091330899734636464)],72388⟩⟩,
  ⟨9,192,(-33),(-35),#[8,17,26,44,53],{35,62},(3, 4483644095974021144613933816005030429049751223087113100141),⟨#[(13, 1673055331108106289959657472),(12, 555708165263460404194),(13, 11432533725388494447600553526507),(14, 2548776399685760512930716477039405),(15, 761182093610889294623324901398826255)],#[(1, 0),(13, 1673055331108106289959657472),(14, 33931522301543188537339932601569135510172965622423157230562),(14, 146972771658659674829224182421848068721080949832786579494931161085375538483923864963279163597),(15, 34278091010150677053426783381724146708080502037959733839634724037360327954895230032048748924702175181487037378638542072623737385978),(16, 118591349575023149190710992973944642069022436741263133596035906875559270588783043984324927096489388941640654322512215508177114979155262681896121256063830278695949350166102281)],41253⟩,⟨#[(13, 1673055333278841310352236544),(9, 4454365220713045426176),(13, 11177660296084702676695926960637),(13, 18232303820129347290897758854912),(15, 698020145926358211229858519584587063)],#[(1, 0),(13, 1673055333278841310352236544),(13, 2959154406412625052456947603353664924936909153397353209856),(14, 159036580465408701381720775988738817392006125822513706483910786964364874977422431529789231613),(15, 33465760645577898446314798224777685359767965586148840603936931621251556782593936123564448676211086367010041930693648364600057278717),(16, 111582994413196419899147316665003725336237262010479626121170299989454144279068470853095707854457758226732246237666166646325095554809842732720839186574153661761224932284657204)],36055⟩⟩,
  ⟨10,128,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(12, 78001591987320470326398947264),(14, 2737975494685229807856238467219456),(1, 0),(13, 12995926460374606296061983609985)],#[(1, 0),(12, 78001591987320470326398947264),(14, 1272672174562435984203043800797711365748009624232593817156456384),(14, 403325911687137516875512035730075020066098268945377282997222555224620494111036885029264297920),(15, 48523200457675102178308842120273748554905559755348620772904440769910228057132418508744862924172423464588397351411702756724682302529)],17920⟩,⟨#[(12, 50263995206596623292921178662),(13, 15710851108472547722375397902228),(1, 0),(13, 12997326396473720036646322189441)],#[(1, 0),(12, 50263995206596623292921178662),(14, 898231586063081785174694146690086392734839308237670642097230266),(14, 284661323353963445143848483587251274915248742733683927223120614898096525833399326242369343930),(14, 143162215544637858089568181218352661253200257288486221450401875458316043905660297563802192433626920017045328710540297430587)],14192⟩⟩,
  ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 38030717297859396926075610071040),(12, 58216734261120826731342339009),(11, 75594775237260642091008),(11, 274426226512779225892310808),(10, 1134474761589699380184000)],#[(1, 0),(15, 38030717297859396926075610071040),(16, 81136355045411192218583399667820052916973753079285546242110765288983489),(16, 421284041415255454297895151806319516010883192699917330137544846403603498068646437481169845662080212995009),(16, 3507391069092094285366945234210354880015840126454216740247970652788617194134209419200290296301383010067663900471773031629071620281806164697),(16, 21834474841024937971480024977850580703581400182915241549725261900231309016678232063750819044231452915712207860364556107232788272778855986355195128988607098507689248496883353)],38233⟩,⟨#[(15, 38030717297859396926075610071040),(11, 237972295737569986854598182),(11, 141814010804660288096256),(1, 0),(11, 174005037814556310343253119)],#[(1, 0),(15, 38030717297859396926075610071040),(16, 42448241244282306692497614765613780387601060746692073976840224374130214),(16, 220403869692252019409285163324963834775845506104551377689237187848046299830584765026806956801448057636390),(16, 1144402320211999666269438050894748563490185184700996077313274103252269518922652405711488819306524104202876102678770905044392624660905592358),(16, 10285973605714872424799464197637825342665026353069969318039328191073517399321286322163416402657505862586421009091849088832157411475246759606771723429707687110356597832223397)],36070⟩⟩,
  ⟨12,128,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-1152)⟩,⟨#[],#[(1, 0)],(-3200)⟩⟩,
  ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2677318920326678800996452664344576),(12, 78009263057773071978836266944),(11, 213026076593800996060925313),(9, 2365803934652571975936)],#[(1, 0),(16, 2677318920326678800996452664344576),(16, 108718065090474127890437123838700969301535646884669598385162091252158400),(16, 761736998844943860550707305767165342699501538712880597495118521055897230542789591252804275626070931215681),(16, 4141238178809115397711743132910048341880156355352736233993459014949168389909582863071880461821577467873249634552761692487536102061373462081)],39489⟩,⟨#[(16, 2555624462704768778452769156628480),(12, 51986827836368116127323650687),(12, 27267934442038082336315676033),(11, 299662559012477243718895551)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 72455751640056276106490887066794493375104610735464289030014511358085759),(16, 573452302633134786738244382927532278868898823785198491371115820725274112301039858578758811190181484302336),(16, 4418877772911380106350969376298249815003815381165358619296158312707973838802324736032609074549804526060739298991460806186742572963938113471)],41407⟩⟩,
  ⟨14,192,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(14, 14857094136875414402104472877),(14, 14857094136875415376281433389),(14, 14857094136875414402120037677)],#[(1, 0),(14, 14857094136875414402104472877),(15, 38568867154962435030023204084195712983059425907992002061757018),(16, 1640488107693169536683657966950416020874197788347848806821013766777112485227059715493675057828831111)],14381⟩,⟨#[(14, 23697299260275007008652179547),(14, 23697838790656450737236916315),(14, 35729263345067882785168964297)],#[(1, 0),(14, 23697299260275007008652179547),(15, 61519351800466180416781418053934929498917503928493411006869686),(16, 3945268181875292879138150676162537376588040147839656831231900611784778312313588809697944710717811583)],15506⟩⟩,
  ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(12, 4836353090075873502245171),(12, 43314297417742782908206098930)],#[(1, 0),(12, 4836353090075873502245171),(13, 13727471986473152596494407129520015135063398260914402929445)],2546⟩,⟨#[(12, 4837459895001839787831487),(12, 45577959068939864471746066931)],#[(1, 0),(12, 4837459895001839787831487),(13, 14444767547771116120050524920019132828681502587680007277234)],2547⟩⟩,
  ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(15, 1267805348636386422288394765312),(15, 1267805348636386422288394765312),(15, 1267805348636386422288394765312)],#[(1, 0),(15, 1267805348636386422288394765312),(16, 421274878173347436631450630020776959058267954219076601014156036096),(16, 2187384226519114118616760369056083686251142831927580971223770703009311701251298889765674786729544704)],17408⟩,⟨#[(15, 731240237099459413855148547610378240),(15, 731240235861519374569768271637512192),(15, 731240235861519374569768271637512192)],#[(1, 0),(15, 731240237099459413855148547610378240),(16, 971973662125131648752062162612362546688445746622755997604979039015796736),(16, 7570166716476813943440541931262531398460293025792316963702942375599069364523606764104385177063138129608704)],18391⟩⟩,
  ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2555624462704768778452769156628480),(13, 2321420948506830459937751040),(1, 0)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 13269599436545398980665813959578660100341134858647500418923230134272),(16, 68899699468390193899864694612784319342211434330995438295481578852799058131228072572369825792278921216)],40960⟩,⟨#[(16, 2555624462704768778452769156628480),(13, 2321420948506830459937751040),(12, 13910764645882221739642880)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 13269599436545398980665813959578660100341134858647500418923230134272),(16, 68899699469090944688587907853970222909261623920978725054731635945351665727823993528904768623743074304)],43905⟩⟩,
  ⟨18,192,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(14, 2920756116422057817850553068656158),(14, 2920756116422057817850553051387422)],#[(1, 0),(14, 2920756116422057817850553068656158),(15, 30330634214257412735714314706193795273883153156436481354599099149372)],5470⟩,⟨#[(14, 1947170744885834788374487435846656),(14, 1947200455446777637501085014828032)],#[(1, 0),(14, 1947170744885834788374487435846656),(15, 20220499943315703972266126550336674966429631979906266659011191392256)],5952⟩⟩,
  ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 34227610749947287446595269820416),(12, 14510651934294548194263040),(7, 71494678442164223)],#[(1, 0),(15, 34227610749947287446595269820416),(15, 1388441549939541414122960295043992172410428887128044044516589568),(15, 8533779140728559221351919266784678524749869233706626568226058928722369736565891554233722062471295)],30271⟩,⟨#[(15, 34227610749947287446595269820416),(12, 14510651934294548194263040),(1, 0)],#[(1, 0),(15, 34227610749947287446595269820416),(15, 1388441549939541414122960295043992172410428887128044044516589568),(15, 56321880453205530281397618664987573492429806128942330240498242237063455907889837586297108037632)],30144⟩⟩,
  ⟨20,256,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(14, 1334241870821468585302339764238120),(14, 753699717496743259840806469513216)],#[(1, 0),(14, 1334241870821468585302339764238120),(15, 10841006858795555046781488022709315998066844948469614721514857588520)],3954⟩,⟨#[(14, 753657898334791150588395033473024),(14, 753624665353605179269128090824704)],#[(1, 0),(14, 753657898334791150588395033473024),(15, 7826241941020838989776725553428979012566282363977634817221763031040)],2122⟩⟩,
  ⟨21,384,(-17),(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(17, 31154375370588168882575605493769216)],#[(1, 0),(17, 31154375370588168882575605493769216)],(-3456)⟩,⟨#[(15, 747702156600474111256012641345226752)],#[(1, 0),(15, 747702156600474111256012641345226752)],(-384)⟩⟩,
  ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 6673272398588082495198433625),(12, 49523647676252810060087953920)],#[(1, 0),(12, 6673272398588082495198433625),(13, 17809514186622677135084198035743774383818866851598358489945)],2905⟩,⟨#[(12, 5144133560122824121647104),(12, 49523647676252810060083493376)],#[(1, 0),(12, 5144133560122824121647104),(13, 15695485195255197424286639117663386259900924644767804951040)],2560⟩⟩,
  ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 8873786447601988460226763820544),(14, 2515226774149080270960436438892544)],#[(1, 0),(13, 8873786447601988460226763820544),(14, 1157083275601239518383003093242884114983223492435509889527188992)],11520⟩,⟨#[(16, 2859866796573078786706471301152768),(14, 207983296273138390977279426560)],#[(1, 0),(16, 2859866796573078786706471301152768),(16, 14849327199685602960199975200261700115735224056524685376516599578624)],46848⟩⟩,
  ⟨24,256,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-1024)⟩⟩,
  ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773901435927576162236104704),(13, 12677279714813193724119771780096)],#[(1, 0),(13, 773901435927576162236104704),(14, 514267256257332817143356080924843697283837693262207399650923520)],5120⟩,⟨#[(13, 773901435927576162236104704),(13, 12677279714813193724119769150464)],#[(1, 0),(13, 773901435927576162236104704),(14, 514267256257332817143356080924843697283837693262207399650923520)],5120⟩⟩,
  ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 1771752333336580718592),(12, 59428377211503372072105544704)],#[(1, 0),(12, 1771752333336580718592),(13, 18833604370452328928890010550622294017104675661973303593984)],3072⟩,⟨#[(12, 6353354671793009393139712),(12, 59428377211503372072100035584)],#[(1, 0),(12, 6353354671793009393139712),(13, 18834610818939860481875602336145495708621589965081004739584)],3072⟩⟩,
  ⟨27,576,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(14, 44576722576781946197690846485),(14, 2589655092747638371196429200796928)],#[(1, 0),(14, 44576722576781946197690846485),(15, 13445943785643420881434187499638010136594699367841459225714269698581)],11520⟩,⟨#[(14, 82758714915321241870009230163968),(14, 3650061201484679466479881090509816)],#[(1, 0),(14, 82758714915321241870009230163968),(15, 19381446596771371744485948884346481978693335346600231434925530426360)],11517⟩⟩,
  ⟨28,384,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(14, 3894490053457269628257021921854976),(14, 3894490049830492155902335515624960)],#[(1, 0),(14, 3894490053457269628257021921854976),(15, 40441231304541732980001991666101586092490595682019424699849159740416)],13824⟩,⟨#[(14, 4572375268545383838709512913944576),(14, 5016395418093109842160825267127673)],#[(1, 0),(14, 4572375268545383838709512913944576),(15, 49786252960701396847510177194432754349148507459405681646034922014073)],15828⟩⟩,
  ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(16, 2068841680447526669658415574308864),(14, 3407583466929120962466091219560960)],#[(1, 0),(16, 2068841680447526669658415574308864),(16, 289888511789104379792146915001430179743846029403718342944993652305330688)],33280⟩,⟨#[(16, 2068841061477507026968278124724224),(13, 13946323129805534352535451604480)],#[(1, 0),(16, 2068841061477507026968278124724224),(16, 151851478572106605522208954380784200524781200263454104085396631886763520)],33280⟩⟩,
  ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(15, 28523139568469981412006551374592),(14, 3529597332274044591123722982681473)],#[(1, 0),(15, 28523139568469981412006551374592),(16, 300266985870606986298093607203650831881588280233602521456395500120012417)],30337⟩,⟨#[(15, 28523139568469981412006551355392),(14, 2799430586542584455861621936382593)],#[(1, 0),(15, 28523139568469981412006551355392),(16, 238150320924404232115444417699439375981825103298187253026968969077138049)],30337⟩⟩,
  ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 5012883577077304598326930560827392),(14, 5012883577077484670254431342739456)],#[(1, 0),(14, 5012883577077304598326930560827392),(15, 52055402485076026062201648994958728616704187602849079448891323154432)],15817⟩,⟨#[(14, 39618316445364929577939238327),(14, 39618316445354018024545189303)],#[(1, 0),(14, 39618316445364929577939238327),(15, 102850312197863246636433060617430771623900018853142457518357358)],15799⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,64,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(10, 152740916258860996887552),(13, 13857637917117303479373987321821),(14, 4475708661023106367536334312749354)],#[(1, 0),(10, 152740916258860996887552),(13, 35104754701695624674425206398528022114895328026513587820509),(15, 1324886912866938970676830707774181990036015311446475683712721242802778546422190772537786295946334471)],20616⟩,⟨#[(10, 740033040395735270400),(13, 12118281644427955019258128757022),(14, 3993021235781157226662378897010487)],#[(1, 0),(10, 740033040395735270400),(13, 30004275015741823948390920821338092497195618793553550111006),(15, 1167687603858791045225095223194841188075918310428105048429665147456828586096739599764630866777292885)],17622⟩⟩)
private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (h62 : q 62 = (1,7)) (m39 : ([6,55,62] : List ℕ).contains (ix (q 39)) = false) :
    siteScore q ≤ 137587 := by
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137587:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (1,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e39 : i = 39
    · subst i; unfold more; rw [m39]; decide +kernel
    simp [more,e39]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dc4ab9954f02f

namespace TileEight.Pack.D7c9e16bb2031
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[61845,64405,65205,68629,65685,75573,52597,75221,70229,77525,49973,97440,48661,73963,86261,81813,48661,95349,52597,80683,85568,76597,45525,152736,72213,76758,82261,74219,57685,217952,59861,91307,74325,67989,77237,211680,61845,71541,73909,151552,61845,161024,61845,90677,100544,68373,61845,227360,52597,92586,73269,91349,61845,104543,76661,155104,76245,71829,61845,277536,61845,73301,101878,91563]
private noncomputable def cols : Array ℤ := #[0,29269,0,(-12373),(-12373),0,28501,0,0,(-11989),(-32789),(-42005),(-42005),(-32789),(-12373),0,0,(-32789),(-49557),(-56725),(-56725),(-49557),(-32789),171,(-12373),(-42005),(-56725),(-60821),(-60821),(-56725),(-42005),(-12373),(-12373),(-42005),(-56725),(-60821),(-60821),(-56725),(-42005),(-12373),0,(-32789),(-49557),(-56725),(-56725),(-49557),(-32789),0,28544,(-12245),(-32789),(-42005),(-42005),(-32789),(-12245),28544,0,0,0,(-12373),(-12373),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,some (7,6),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 62 || !([15] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(8, 18155137079984128),(10, 807034292999383905185579),(9, 1181744546628654629120)],#[(1, 0),(8, 18155137079984128),(10, 952980903349230828891469533115254903561629483),(11, 2800133288623025059589778576558492988247678329750375254922303882632846379)],1003⟩,⟨#[(8, 18155136006242304),(11, 206291902008300796538520789),(8, 13871157222123241536)],#[(1, 0),(8, 18155136006242304),(11, 31187031623438260186465036917953014228042096618709),(11, 5375742297562276374962296606280557047775866098208581594205895890102299925)],1493⟩⟩,
  ⟨7,48,(-47),(-51),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(13, 2108624029802176241654562816),(12, 65201197065565762943101259776),(11, 198281912245704291749397003),(14, 111212322826670884457297574997),(10, 983063886091816453079872),(13, 2108624029802176241654562816),(12, 56127203330470941344655215445)],#[(1, 0),(13, 2108624029802176241654562816),(14, 338524750238647456621032926856530049851043863589760567574790144),(14, 149044562160051566019414766229750960858652242192996895749877602303521382907530629903683863051),(15, 12678345699615693146332410965016214751275957012706336555067838125424148461541929287335456423300052178481905335294567727427201547872),(15, 605681776513421239760779182830138637447524677381251256628218604917912139232665180952130351502216345688398836485784113784982374569412701590078697004562249627484576),(16, 108053504949985442220212193392365633443449115266103580004605591312322201299215889328044261511812594289990046696206961797119141018682016610798488360759853483615121698221814619322149544491620467946553811681696),(16, 856215018576249920301653942865544951878463371806805259884766496785908139750440287736405617649506821469208412678704316627083006734288348264340746252327515281586259850842672517328382569768506811718333723921811060630607226076241598406509022453)],37764⟩,⟨#[(13, 2108624029802176241654562816),(13, 10697107683624470312744762212352),(11, 285445871295896182792978432),(14, 82329875765936980882613609280),(10, 831948158499112878801600),(13, 2108624029802176241654562816),(12, 40455699100101580265115706006)],#[(1, 0),(13, 2108624029802176241654562816),(14, 433942520455039188296990976263200553302129807672380768394412032),(14, 197618103414457047098416531404093514369424321049362806668347530249722562171747430267450556416),(15, 16810399484824411649622112011934580424160578857809656171330260975768229187071067267278908773789417080983719801391570217252228703040),(15, 759238256594371128418648612464844098443326716061540743024676492186778379389454469066632008898696948100912054483717972116281132669098659522247140184014595790218752),(15, 30798362625306216934112531314242011983908612879974626946671478011413417468817898719771612734267257152269681686030574854368580543380460809598051481194913493153630879429948544258359145103515198976),(15, 1627262389367542573873703595320904757026252351352920886803854680202468234457612425004377467445557001448649840392273310839003053852360674994310397870892845118274427603247508222301094151456815082938105196482702659091484371527830)],32347⟩⟩,
  ⟨8,32,(-26),(-14),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(11, 47249049377894684164096),(13, 14579645573467071650563475111936),(12, 75937267011551822853634524373),(12, 75937267011587851650653488341)],#[(1, 0),(11, 47249049377894684164096),(13, 36098220410227107199680133919942341122168538267835039744000),(14, 312355214773933170770984523282427930990683603935068031527046745161860939527376189066319316181),(14, 138582871297944385699896313869892576465497916669039481984192434849523535181785738096082522760286810125932147797316103473578)],10922⟩,⟨#[(11, 96794371183928316177154048),(11, 33088850568167311671872),(12, 62742247027635299634782404907),(12, 57789277649454209924417454123)],#[(1, 0),(11, 96794371183928316177154048),(12, 239551844636382311345088091457183974432611377008607808),(13, 58940707107315611775812246936314832248756752800328200572221008459511390831853774398315),(14, 69301602002708264520374800860704322545106073873716840636391676091519844578683914764723464376768589607874543140136636744598)],4118⟩⟩,
  ⟨9,48,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(11, 99218142498904592744448),(9, 2310355422237141973),(11, 200036345164742857803432278),(12, 48717498003774003453229009366),(13, 11199888738797810880264290702038),(10, 605053205664998912077227)],#[(1, 0),(11, 99218142498904592744448),(11, 14994119018877219080748835912029558311235398101),(12, 9579271784442037656633236134739517415629330529608553685619891441319884343391019),(13, 144355819546989608235525410743700281421703125871608840493698294127607433849611985483652828180690100058494245285121),(14, 26738846432960395224156753727687919680685704966561782109528545979974294112305208474331693285928746425801827845081679752409099329752675271801618995470295),(14, 8992599788872073307289079954684743587884902437631607195512327879209846871899660174123105215345565661542114917516857459297706463148356864546351060367692580946671445437984807859560834)],11111⟩,⟨#[(11, 108667487150662847692800),(11, 180671512814790869814172715),(10, 787445412478501957419),(12, 48697749065989721092328348117),(13, 11358248361566204613107409318379),(10, 907580673962888764194816)],#[(1, 0),(11, 108667487150662847692800),(12, 447346254437053935176238639415751162996805951614268459),(12, 8652935291439840985981514471841185720897618705106310328911872523855135861991254),(13, 139508423355300756430071187992112124639953399724690768063162490005135271177383165625947235246162328361247325385003),(14, 26531075145647304767953576453695254521791751904516859409577568003507779333934469139607870540923134031344148160277134472819579255086053349911587466879766),(14, 9186114992770865243099864065663874742598592769604569706331780716842287733404153558432993195795002320814732146229918954317197244587828090364356754164811145978881725212835729919812374)],11430⟩⟩,
  ⟨10,32,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(11, 164484746983982256705635392),(15, 778015063751386320909806743550525440),(11, 209690457139096986624941419)],#[(1, 0),(11, 164484746983982256705635392),(15, 33350452209036354330577611460430213108129026191853813929445434950720),(15, 1445439577944370997768901907163819333143392568662973139401601496333734840739541072609562995020466603)],21526⟩,⟨#[(10, 1134474761589699380184000),(12, 13212958853932030825271919275),(11, 267706278907652769676133739)],#[(1, 0),(10, 1134474761589699380184000),(13, 10072790546330652618662289368804252678703534116125503481451),(13, 51820948310517929068745934836451924105633692928897069592351474202630884672727433268182)],5782⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2340775570712297037466435584),(10, 831948158499112878801600),(9, 8086243977516515328),(8, 9259519033528221824),(8, 13889102078665605312)],#[(1, 0),(13, 2340775570712297037466435584),(14, 70757063293464312935184691761705135445851394718953790916002496),(14, 22423808461355607101669443231693911695297421419422439395909994783595642717313693908442546880),(14, 8397592311726027014100950481146565550084623903853133327928250748729794913096393682867865852376353202282347657284076700480),(14, 3275101435857572542428402928630520921306200212889823585323664875224573576091576090921743909141964108109328520243416878248112764846373020387193778078720)],9392⟩,⟨#[(13, 2340775570712297037466435584),(10, 983211460044406129492800),(9, 8086243977516515328),(8, 9259519033528221824),(9, 2957243681349744820544)],#[(1, 0),(13, 2340775570712297037466435584),(14, 83613352333146567308366407892288109543256643501295133924524864),(14, 26498129090820811281297376352477559597472512448150108263690318914978439911395670175806128960),(14, 9688796059591982893150043434637908605355877633625275122294896750608631836710015306893139290334656877746116123670010135488),(14, 4093499038857181716546331574068221350255682348066066848323332911830919424231327478140316472052719368299161387128998642934296850960756623509114894419200)],9648⟩⟩,
  ⟨12,32,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 157228434798510520425004400640),(11, 164494191716948000559465536),(9, 6931044233260498944),(8, 9259542123273781376)],#[(1, 0),(14, 157228434798510520425004400640),(14, 109328284517235481395018438247190849888675627599863263239603264),(14, 34647516372551828498197841485801643079806467778309230515004918366329147639543739807151686720),(14, 12271439979386638592022173398077268223432420698116245518246888843494165422635726567784934324385175454176365027368581989568)],10112⟩,⟨#[(14, 157228434798510520425004400640),(10, 1134475842453609949058965),(9, 6931044233260498944),(8, 12370169369906053291)],#[(1, 0),(14, 157228434798510520425004400640),(14, 96471995477553227021836722116607875791270375718856249056773013),(14, 30573195743086624318569908365017995177631376749581561647224594234946299676923407019927749525),(14, 11413999990569402266091135108649423225791353768189432607925287982871500278048555958080651181990989368920167923639312712768)],10027⟩⟩,
  ⟨14,48,(-12),(-16),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(12, 3713820339433336394724240875),(12, 3713820339433340731550948843)],#[(1, 0),(12, 3713820339433336394724240875),(13, 2354056857313707323975630203103274370087668563744471915478)],3563⟩,⟨#[(13, 58042610765462127407796544),(13, 174141997664974827294822720)],#[(1, 0),(13, 58042610765462127407796544),(14, 3531444468985678579989407138095628344238275773054204256896)],4224⟩⟩,
  ⟨15,64,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(10, 295196882375101644800),(10, 604758345942870360588800)],#[(1, 0),(10, 295196882375101644800),(11, 11700579609234466013228268959024800246206983307776)],512⟩,⟨#[(10, 295196882375101513728),(10, 604905919895460037001728)],#[(1, 0),(10, 295196882375101513728),(11, 11700580072018485106834217683820948049200755769856)],512⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 232170436141785854873966336),(13, 232170436141785920707761920),(13, 232170436141785920707761920)],#[(1, 0),(13, 232170436141785854873966336),(14, 4708401039986176338443151018523944644666698059713347595776),(15, 1564539120257458865136013554793471825570847036177451439754071335412403625578178065917137667328)],6400⟩,⟨#[(11, 174151448867928509759094827),(12, 43744983144298921280422281258),(12, 43744983144298921280422281258)],#[(1, 0),(11, 174151448867928509759094827),(12, 1277270658317187058058205388330375041786962768126193749),(13, 86125462525001561607936570392471418401170582489698440251781442251540501615322713464959)],2347⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 157228434798510520425004400640),(11, 146464877022192494051328),(10, 812450147590476595200)],#[(1, 0),(14, 157228434798510520425004400640),(14, 49828278612699189930139397865007208736513569255807838584832),(14, 15791211825248046253771305514568452592779744311806261406381834590194293382857665224376320)],11072⟩,⟨#[(14, 157228434798510520425004400640),(11, 146464877022192494051328),(10, 812450147590476595200)],#[(1, 0),(14, 157228434798510520425004400640),(14, 49828278612699189930139397865007208736513569255807838584832),(14, 15791211825248046253771305514568452592779744311806261406381834590194293382857665224376320)],11072⟩⟩,
  ⟨18,48,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(12, 44571282023183813503131059883),(12, 44571282023183813503130187435)],#[(1, 0),(12, 44571282023183813503131059883),(13, 28249544141023243291258913907012736446951503182973058248022)],1659⟩,⟨#[(12, 29714188163029828260579510528),(12, 29716001551759250204341569792)],#[(1, 0),(12, 29714188163029828260579510528),(13, 18833316781954754313668716912970751443658464805755141755392)],1488⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2108624029802176241654562816),(11, 89768788838847571427328),(7, 36310289310818368)],#[(1, 0),(13, 2108624029802176241654562816),(14, 42765820750487122738186078695030638698867705965719810211840),(14, 2050713344318504057090400108466187676714939796978514488747086752939370140969561319922466880)],8112⟩,⟨#[(13, 2108624029802176241654562816),(10, 960168356243290521600),(7, 36310289310818368)],#[(1, 0),(13, 2108624029802176241654562816),(13, 5220776235946189655839338728370407431669288435859324928),(13, 984379047565276576242756699163468155008269921647654859231209363921460206212152819776)],7728⟩⟩,
  ⟨20,64,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(15, 1901611307118014937934709412864)],#[(1, 0),(15, 1901611307118014937934709412864)],(-1600)⟩,⟨#[(12, 59428376030911751337508080640)],#[(1, 0),(12, 59428376030911751337508080640)],(-64)⟩⟩,
  ⟨21,96,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(12, 38791809523479173109528836843),(12, 29294488284586646304797493504)],#[(1, 0),(12, 38791809523479173109528836843),(13, 21574408237789658962324598413517669540516132610624951514091)],1909⟩,⟨#[(13, 5439792334264901935353592549888),(13, 5440120881881794634853170287104)],#[(1, 0),(13, 5439792334264901935353592549888),(14, 441331248428689887488272612492639513967387599617208644653818880)],2101⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 369295873819353088000),(10, 755947932428587950736000)],#[(1, 0),(10, 369295873819353088000),(11, 14625725961145965599733190552756827967092426670720)],640⟩,⟨#[(10, 369295873819352956928),(10, 756095506381177627148928)],#[(1, 0),(10, 369295873819352956928),(11, 14625725961145965680862828967363509662881431552640)],640⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 175799046655752963020271134272),(11, 38756470948283216199288448)],#[(1, 0),(14, 175799046655752963020271134272),(14, 25768291021127919176195801900119154916118387765037433180138688)],10048⟩,⟨#[(14, 175799046655752963020271124480),(12, 12998314248625036389515264)],#[(1, 0),(14, 175799046655752963020271124480),(14, 55713708057951769841008329765563823588727023879718682230784)],11840⟩⟩,
  ⟨24,64,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47269798585631035883520),(11, 193475354808801612719719680)],#[(1, 0),(11, 47269798585631035883520),(12, 479080293819176383157639763443389491838673693366027520)],1280⟩,⟨#[(11, 47269798585631036670336),(11, 135418581268402194462541056)],#[(1, 0),(11, 47269798585631036670336),(12, 335373752258125999370220802930296966650270496540591744)],1280⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 295581095993547292672),(10, 907137518914305541014272)],#[(1, 0),(10, 295581095993547292672),(11, 17549443905682452759798770377343355751392956646144)],768⟩,⟨#[(10, 443155048583223748650),(10, 857504248140980778566400)],#[(1, 0),(10, 443155048583223748650),(11, 16591292159446124294889093245352651655846836917034)],768⟩⟩,
  ⟨27,144,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(12, 2722740236047669570130901),(12, 36743691928415133176317872960)],#[(1, 0),(12, 2722740236047669570130901),(13, 11642688527263623764891916629005158799338559337054181437205)],2880⟩,⟨#[(12, 12385144857198964402523734016),(12, 45812245262624075478831990464)],#[(1, 0),(12, 12385144857198964402523734016),(13, 18441668594938129582828777210332567642949643977819510802112)],2368⟩⟩,
  ⟨28,96,0,(-2),#[27],{55},(1, 18446744073575333887),⟨#[(15, 763284751850407572046615061987328000)],#[(1, 0),(15, 763284751850407572046615061987328000)],0⟩,⟨#[(14, 4381186172648457574102113793868160)],#[(1, 0),(14, 4381186172648457574102113793868160)],0⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(12, 4233307160776940853919744),(12, 52001945163740942092760779392)],#[(1, 0),(12, 4233307160776940853919744),(13, 16480074331866962484494000399566378261476250001432217913984)],2688⟩,⟨#[(14, 127516664920617843936539443200),(11, 203231796238580184170104128)],#[(1, 0),(14, 127516664920617843936539443200),(14, 135031446560870102346531363997535463256383434936974224765486400)],8384⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(12, 4535021944677359907766272),(12, 40857462348049530453905377344)],#[(1, 0),(12, 4535021944677359907766272),(13, 12948821388277786496018340517125036811392686862312186841152)],2112⟩,⟨#[(13, 1760425059554265769918857216),(11, 222527381075899535547696576)],#[(1, 0),(13, 1760425059554265769918857216),(14, 147883027295313804565457089907241046989466896935214809230607808)],6976⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(12, 61910907415640201113417809920),(12, 61910907415604172316398845952)],#[(1, 0),(12, 61910907415640201113417809920),(13, 39236483870681906002671589289803726722339535615823393587200)],3200⟩,⟨#[(13, 154778704148084887147344939),(13, 154778741045866077784208427)],#[(1, 0),(13, 154778704148084887147344939),(14, 3138934025699707866190735017396287834436720923304969742422)],5163⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(8, 18155137079984128),(10, 807034292999383905185579),(9, 1181744546628654629120)],#[(1, 0),(8, 18155137079984128),(10, 952980903349230828891469533115254903561629483),(11, 2800133288623025059589778576558492988247678329750375254922303882632846379)],1003⟩,⟨#[(8, 18155136006242304),(11, 206291902008300796538520789),(8, 13871157222123241536)],#[(1, 0),(8, 18155136006242304),(11, 31187031623438260186465036917953014228042096618709),(11, 5375742297562276374962296606280557047775866098208581594205895890102299925)],1493⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h55 : q 55 = (7,6)) (h59 : q 59 = (0,0)) (m62 : ([15] : List ℕ).contains (ix (q 62)) = false) :
    siteScore q ≤ 137608 := by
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
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137608:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,55,59} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e62 : i = 62
    · subst i; unfold more; rw [m62]; decide +kernel
    simp [more,e62]
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D7c9e16bb2031

namespace TileEight.Pack.Daba8f7cafe26
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,81920,107520,212408,118932,437367,(-288902),446016,281892,499642,(-370568),3118080,(-414608),438256,770023,658073,(-414607),1062468,(-289025),607957,774741,476546,(-513217),4887552,324498,479197,646847,1064756,(-302214),6974464,(-233559),992767,406090,202023,495693,6773760,0,329149,381545,4849664,0,5152768,0,917516,1229688,156843,0,7275520,(-288902),975731,380489,930914,0,1325671,475279,1309118,452423,325755,0,8881152,0,345257,1291538,1007556]
private noncomputable def cols : Array ℤ := #[0,2877381,1959399,1566474,1566474,1962908,2881399,0,0,1572295,923402,634634,634798,923402,1577811,0,1961976,924900,391473,163840,163840,391473,924900,1980664,1573895,634634,163840,32768,32768,163840,634634,1573895,1577367,634757,163840,32768,32768,163840,634757,1577367,1963436,926643,393216,163840,163840,393216,926643,0,2889433,1586905,926889,634757,634757,926889,1592422,2908818,0,0,1981191,1585033,1585033,1984950,2905621,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 55 || !([62] : List ℕ).contains (ix s)) && (i != 62 || !([15] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[0,4,12],#[13],#[2,5,14],#[15],#[0,1,6,16],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[],#[],#[],#[],#[0,7,18],#[1,5,11],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[2,5,14,23],#[1,7],#[0,3,4,10,24],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨4,512,(-72),(-68),#[3,7,15,19,27,31,43,51,55,63],{11,23,35,39,47,59},(4, 69957720577508464268654158424972848731672977489535195015723088443923266931370),⟨#[(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552)],#[(1, 0),(14, 2777567775703026166830714588823552),(15, 28843221232613717849277521765161386821029104362843332264416917979136),(15, 1755031357248198560568934946370258768906361143946790144350060727415111569368736783960123129115836416),(16, 25480433233721021858195705212414049702747699943632085436392333150431510107648840082459600098798534812971439350951504389546341163895617748992),(16, 165377484816943402958935154698042782203600628908604469294145331544179660224375350894246323564564769857179210943264137824929049944334413753492815199491174631569871186811944960),(16, 1030426868737801306244930048268402062944242395128344567619270979771783419950380499975990027387475217340243384640867327628032164103070102931669159607174798756979086340806311495799715623991510700244446596038656),(16, 6241996216382020981564225210878220336800412163550932747764588673738785796285128325878856469813098232848819793182057640507834699009574909005314111930047187441403089129464995831457636141752915617156207237911122622210683576964115320913113907200),(17, 2669017874237670626655550396456017602569856357253751434944430885418834460658686930772774339725953183705487585910224293480760224100499523624805239099529305597500321444696362663851632834485878222057522072625813313446994589346272101805538754997618126254087278934201206996279957229469246366941184),(17, 1995600000032972194985222533203330659101876805617701006842314271538868131545551779919570992420112237711367699103744376755202273666794629638096977719128569937169577168018604219272124656814753462245509687948011507862233944435854045109238385070326510526317821000437157378101309991650946383500354133431465157104790743103035880767488),(17, 1473670789197737862226242558638607425594225982589735678844724493682967743723513989811845467885043566250097536532654377509630367654734192073395020196866205835673174463024097597561749678295175437890456991682113779422297611043056739162995739656099626380663377868438405322394563826255523871104543915673748984888662813142165806832122742755479844183644479724487338098688)],45072⟩,⟨#[(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590)],#[(1, 0),(13, 353697148809751936226926590),(14, 7172954709353940449237876091442959019049920780753759289340),(15, 2383477566017222488477462880553206477174246542521028468589149973767973383142551479193101950970),(15, 96685336550152043399196111943119434815664634745482930725671222770396321720617435863498557491697561185470425284203095342153720),(16, 67377789178336434668306344927736380062106717107336928243277489732146830202970611432167052945459954677975939715475153660147098412382162236154192119740075771215799951350),(16, 349845483085698174597046721119450079289301616211370882654236672025344734244433808340624888897555778865850708309757812864004117583609345984042752132882478600756496005625543664541493055833224666046185460),(16, 1816501602798469806767410926162585308514148810670798639746413529368962973261367963729530961339443978488196717069069820310014242262595160341422594427620361974089322665157365117782064342748441451672092355251331457771379437222625982603250),(16, 9431815565733974029332846089798903523972777024844716700876829975355662840719915660323701600465241655416673297204802273121858850322446127561482055655400511457536100756762568453798474429291531690896005113585177110823932957575514216409106593957348841154511201067306254320),(17, 225843667845205825052848017581847968630665333690898490591184300675184451657795159417762979557797944968903188777127453286593857943493501772013977384619038557406334421804677297075822457704278793122006233073977679847670522675947817871497613627714310494057636658611464494556488376090292539746584109553553187988957981885145070),(17, 150098862985298594441917566079493115340863839370887726853843207508565441460283737811309306087897629166229711367600457991594318837194915508259950746101437135283553616406330070394611283897459401461302173423059607534850035911585185579034543869762884984240422773838621797650481852444970447143779624597424605650123180259352336096704320003480373007556407670947820)],42120⟩⟩,
  ⟨5,1024,(-68),(-56),#[4,9,14,19,24,34,44,49,54],{29,39,59},(4, 69475253542284404761606490943227129538922972906915399477612092099766722271641),⟨#[(14, 38187374489186841711258711546),(14, 38187374489186841711258711546),(14, 38187374489186841711258711546),(14, 38187374489186841711258711546),(14, 38187374489186841711258711546),(14, 38187374489186841711258711546),(14, 38187374489186841711258711546),(14, 38187374489186841711258711546),(14, 38187374489186841711258711546)],#[(1, 0),(14, 38187374489186841711258711546),(15, 99134041174593477410159493206013700000335432740649989482441716),(16, 4216567087341637725820160183012631287128923560868202314986295309968226560162879329472188778364314094),(16, 21893668041405333712212953483593911763783745719534170784556908710290504962286076881157389587065199588683482752351243779485652468553704),(17, 1952950649579968124838083590220946908278921329291489498200477921038793105494194200372887152063585056545555078566084821086299300040016917107494191026108219924771906412089750130146),(17, 1297958338904015293297776625090370226764623381118700649498758325300615965615905460759646980808863080681579225766322953753343743437546754939332565097330675693909637309401338272906163316497850682992626671130904445916),(17, 862641280716851424166580580109048435145136183657526999974071956269342162342091686699377266157666251232099158808146372153697425853436936491492659155620273933244642306553584556326901864127520298612844159866016098594222094074160228295842797083999435222),(17, 573323470324296707557281975599804892157944671945828063327416048865587127975876597039607895633598222817226135596106383841530382154258634460680258863700725496662961069646832081670665301414092533302339247349396009092748814148852189416569700032744252914212954475192635232145123846896594896),(17, 381038803697808802268651270689374265023019973252849248228203256010952228694433884350994975766746276383431533885512472468150662889278779912782556715588018899418892434737122208912541479921578066344307952211993111127608215181470933742167768633425682833563910054785496506200434234531826900392954728426251276145472697642116554)],57246⟩,⟨#[(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0)],#[(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0)],0⟩⟩,
  ⟨6,512,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(15, 11052743340500564846967821158527),(16, 113973141914533531559683217118032204636),(14, 118847079917421163500871859614)],#[(1, 0),(15, 11052743340500564846967821158527),(16, 591783532048781387209796683312651326853124319803662669890716308952832987),(17, 6443882870956487609220536816846528678553874196595359567118938653727876935649714573387354221516024830300404259193)],54235⟩,⟨#[(12, 28968467023081817669665714727),(16, 252964047238020837626473017168420187727),(13, 10141823771847960814358098141184)],#[(1, 0),(12, 28968467023081817669665714727),(16, 1353841793157028970566637274880531182012917764415751235655928845757231222),(16, 7602931892696317656890292844495308792091071826756461292674213110420664155806507544102908849567243842269302)],51318⟩⟩,
  ⟨7,1536,(-61),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(18, 73109116579266069923438520263576930431),(16, 304849730561681231459671188811950850048),(16, 194836069619826635734592330732784418425),(17, 61943826423633620779690148272868989827136),(15, 884703287288099614871680915656763315),(18, 73109116579266069923438520263576930431),(18, 20097752738881624412004808295088723777279749),(17, 69478606096207758307909163774225563100297)],#[(1, 0),(18, 73109116579266069923438520263576930431),(19, 6961492043058133494313870872708847567030591928060773780125426282615949336433925834879),(19, 124252200291217107262340105157669831163014789331666233808430334312064676764249236696241543504718416051795352967787039713969912),(19, 2663325910073074255266679581802599828068813063229503046600709958004443225526162726339590829008167126970565999087531282224283763876956609139104320248118759716185849656),(19, 32339799460442601488638278415419808595967281902535697372829189803608269255538966162118503835231943235837181940114830924430547547662254796910448052152759643659153558279951335701039915416078967323472208504555),(20, 1548765649860721180684839810854842434183364277953260072298982156882609289394003905955397262618753990656545735055131799873713407262568960537416369969724362103445680084698461455881128434957058921692308775111148701167992227742846931045221170909302343049156947818),(20, 4572804342720727413158955027611188232970161774924699126392270422673090397969246099218529965777224902583368641972831390361531813345186825451616868452031205388841708074111298551150441867012103824761505995980305263746452126326859394719401652847474030339439036652728659658149526714528861741235930423281263),(20, 7862487723589686644360527341048382713035845684028405091756296554573207016140102047568292629503450788526360715186964273869442921173650100848210097902559579582294901166655485223899397637812722700849257077099347166143827701087921371441534555702723974323547436743827205003842994304355300685507257759426460846754230259063428679310539833795156667128)],1026192⟩,⟨#[(18, 69534531227023574564106054481520885760),(17, 81752133142809903604784656930938504478720),(16, 337317520174743974066295301095811121152),(17, 58725076275889676691924053143833164986666),(15, 903315224158642295372564338955507452),(18, 69534531227023574564106054481520885760),(18, 15327822477165761427782680990812335723954129),(17, 46745317565762948171566307782398069458050)],#[(1, 0),(18, 69534531227023574564106054481520885760),(19, 14585032927268213410968780206623510868209778881250743804840341324350290506184122695680),(19, 242693745357860610212306647759365737944633309829967756649156511264155692264238203828616127219727385778525321200561425379491840),(19, 3884951749251123762357071266026930382604796017012842834002151386541710232460960865778563217741740291390683625239920488099720525673739345461909018044984179767815780650),(19, 45712395377469454916295293166150688177300850880165645984775602794078951566826819842053584009059117093282518248701662884949582941688920721330637239428162523683603481432205111865534463177178744580972056514598),(20, 2189185229019127201409490391955943183572296081301756404602103273485311426063113385875275245598570938721084848818546186687561075315242903724271698019164015534061743251092902446572652365067623890842239360054805069776408194954857640341227229019499154531962425382),(20, 4892455769518831666216821256125717795868473872615321667834878330453834833588280389889556651009855690199693736487691937605149960126250135438774868961462560285153456455247740090544888895666570393591968025260576797149388387183499151057628612869951813788007055261367135076947175422818194062182082792411127),(20, 7820841609325418098985127002858958811353436294069764750918367430480566180666119908829375315273491227125680703314406071097327487878891170367071222363936893033393950334543064175919196547745770238862924179260147930229930852131790193799988585792786835356187421620539680018763414339298704286010009684317511997851018690972748014844821737640506463353)],976110⟩⟩,
  ⟨8,1024,(-40),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(15, 4996630964055087145246283033273),(17, 68949596497209734922547328390790034882560),(16, 162282842026046564883999083155549120628),(16, 959383507230107229925158700879335),(17, 25107335017255308799771981440108566348271)],#[(1, 0),(15, 4996630964055087145246283033273),(18, 750791645101841552959222028825034534913974570932191168033467546067806312090069689),(18, 83112086380030368122888567738178936514780906468406917766590694667733981315678079606037476546096823406212664070601003821),(18, 7070395981009984392573570071624643010374517537297814130712991549779664543445522773419053182035085669885832600350650003949262044297303740370148774780264636692),(19, 26450043520098314407033183402195349960231670172409768231716973213624752948287454350864714996543007099835648675085752996377885977919700625530250068061437958926380150652600912606925264317003454388258326373123)],241393⟩,⟨#[(13, 20276336176145012973134456954880),(17, 2465053318236101161052618719877630204981),(16, 306770678949811567751028234883438659276),(16, 268367865344002808752742151730295908840),(16, 196110759764352797127563534862827549580)],#[(1, 0),(13, 20276336176145012973134456954880),(17, 5255514191304468117466307059785862589708256876043942310849617051458015796277),(18, 43698835790866033579754961367552375703358790524911190051715600424728712632975635313781608815256065977662592123816239873),(18, 6424459242041238251843700292480750806100515640903469759729090377597668354713463841522744322143101394568124975791882446071125417246308030895250167770729319657),(18, 714813288557858009316433986021881262653925212797814384535679440932906640917036011091404827350844357527720700147879096181521364189456562125854681745538218278838836170610628778235131501266765545589)],211934⟩⟩,
  ⟨9,1536,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(16, 3245552268543105046253158938069119),(15, 304990691214821870456586325074),(15, 1077274066801069811009021004800122140),(17, 53865400621699800292304175704266441310954),(18, 14279580055494315198210747368374175749281282),(15, 760649972018628520011233897171923322)],#[(1, 0),(16, 3245552268543105046253158938069119),(16, 16851870855972351997414283040604484852722635899230356641290076329169),(17, 7796138332262096964591792909395707428309097607232427079832608499554047145746956452787610634835977598510791979501),(18, 5635656075903538952923493486177895517938997446151086273418218256029552519518085840176285257173531815123876088033221867465740144586026808314319301264859083991),(19, 42169986112545411845958417106149303094116333805509609740471649873210155405679912217878231519365449645390115317854248637957778316117893125344354510900489204007875364267798276972458881494062439427253339474649),(19, 490448530274522386060896670983924378549554691988423908886060774657347021653687620895936637230578820071620950997716126053120648362031243077429192887994047444772615920453349197047265502522563987827906710399631403971689706667309201710505343126404179)],358157⟩,⟨#[(16, 3046210873635179822174377383821312),(16, 209465643762227489949368223806046707093),(16, 152314877918905984302960289194551191961),(17, 38796535677260668292040288295492318861178),(18, 12622652411299604258941455359925066488229206),(15, 675911644373610699296180457891337381)],#[(1, 0),(16, 3046210873635179822174377383821312),(17, 17819359880486705446828928655258043259518430431184479201416601648733409156501),(18, 42896109897222988921076537516466500198715403443156813827777094165073304399865195046017857888373358575411343528805615406),(18, 6706503568104485195966881082046377041152098791755083562816415240601600931730729234489107385991838778910388368379003140883296972324046375286991496542425341608),(19, 42318329971086930136128955673346450448977862927826661350065575791649010023673320984981900511144432552941291884093821752505945935800301980283897286601358864906076648806805753991807291041528909189506770701310),(19, 488581474672529696549492582224616900748815566893520851047246495226496368031445606139937543905940674606161344064376568202784298137386235334299190991041959187446996584230459848505303942292928430922015716065876266942405785669773049773554022913712291)],365765⟩⟩,
  ⟨10,1024,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(16, 196614188426105790371580308991020672620),(20, 833241603294620725614709433073888713773624066048),(16, 238007810598893840978056288220828714384)],#[(1, 0),(16, 196614188426105790371580308991020672620),(20, 1234930530225283134460710506640268684576581493566674874511346706124578178077484989036930668),(20, 1845356938048186031443512020199582864328157207434311726577328156214687345661907668421577503993912263154122836935433325090277230210044)],682168⟩,⟨#[(15, 1163433506350866508470862813845778440),(17, 20998849294790423416859436232127788637038),(16, 281911324292776383166057995793645941764)],#[(1, 0),(15, 1163433506350866508470862813845778440),(18, 436213317576168394231873919487618799839803137637051955947564802294058017461947254),(18, 70535498253243335965044589986326983347689157630420399866617217073179411868784336975061336000930522719177791038783061882)],177840⟩⟩,
  ⟨11,2560,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(18, 81084522421467299027454465182044801151),(15, 862312676837114879697464314298778695),(15, 18658810985172704482092824643711),(14, 2137575834367080226627270207253969),(14, 1721550373004141379611986220132282)],#[(1, 0),(18, 81084522421467299027454465182044801151),(19, 2520527174470427900673822801387368139694320159078541454782225392874694845115927661766),(19, 27446110490198086410961758681992465382158811523367305839446065559933293305307876845776852105910816728314349980432688002684229),(19, 393690526289382282737579428829177111042196893026118622983151549270985349807458911948857144289557582837437033067480472773063839915040816058243355690805944493072778006),(19, 5118497239953695480479914937110072149953787617688900761924019708976136195252759777705063154857475897340807429107066429689536202331636705607512743753942623103563013452810300491290150019480001623155368078032)],311911⟩,⟨#[(18, 77509939614429524438863985879832330240),(15, 883972253826422689373629967804290335),(14, 189048850892505537738063953920),(13, 14483190547156466248455467046617),(13, 19457941601311846277870584471219)],#[(1, 0),(18, 77509939614429524438863985879832330240),(19, 2583841771189756040524075695666865062812653359069945537438068534786680256417513887007),(19, 28135545396796486852977698360642890927966176534880584404870146848877639561440484582259584917475285833828015448944199975589151),(19, 388600824977190729661148273787440757282305613408675643997484892512491142289480717020573447608430978816626225954321001070610491017554935760472554582018398440997284856),(19, 5434625690220630505372269886146363518118206640926856136387992030831389207341460319280481059993285717028512671305272240293095646445382146399853283448214656702529410013243503465179764056336078028724448037547)],289626⟩⟩,
  ⟨12,1024,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-9216)⟩,⟨#[],#[(1, 0)],(-25600)⟩⟩,
  ⟨13,3072,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(19, 5444611814162950404157661560045693323391),(15, 1206434539628723596239834834246362473),(15, 305436904556232440992480800302094989),(13, 304100081036391517149975416)],#[(1, 0),(19, 5444611814162950404157661560045693323391),(19, 3526370508009340388556884059954334927231469531009683621761858618958512168960956345832),(19, 48119672706579609819804393307590937698858894285320985781095642520073854657269768621549595124789033510977518449594955119265909),(19, 523976835969785306931129194746937317278050828735491120273850875060059087016941291537687283718084240996716465718307019979510514682757149838862508441671562429395966957)],330720⟩,⟨#[(19, 5215838773353427291815174094102712549376),(15, 1216292091448808531299608827473687839),(14, 3894460342895773349789501711462400),(15, 751308733318452631267328841838774361)],#[(1, 0),(19, 5215838773353427291815174094102712549376),(19, 3555180848996738115756833423742134373280386197172438251386093602651835978791386117407),(19, 54577864843879693041499236674580136078755450404857663844293679748366888020751077404169375591507716257886696703225139990406431),(19, 854689512595890711228619693664628654462207471556442444490322010979653182202187404015738368086648766742689214620705823859933577680801948582363412292191687066740387192)],323967⟩⟩,
  ⟨14,1536,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(17, 31154256528483124976775074074930646),(17, 31154256529251078015616575841840598),(17, 93462294203502919564463599132696022)],#[(1, 0),(17, 31154256528483124976775074074930646),(18, 169618612308506274388606438859648736772418992902631939759391926822381444012),(18, 43288557062935342586092170644606497357172389803651518346953857842601754837353298960118502150725188186241710143874)],95702⟩,⟨#[(18, 2245361003529309912508200279449670200),(18, 2245361003529310054841350284628070968),(18, 2245361003529309912508200283695092280)],#[(1, 0),(18, 2245361003529309912508200279449670200),(19, 1564782268848232065947725096520905280824032623125906334930063502316607225209968),(19, 17038970053106965780658685337173303164773552342893643496047106712283002413068026005531404726079037889490832357728335528)],136511⟩⟩,
  ⟨15,2048,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(15, 10141933891347758660902807738577),(15, 918204561907946974602608059112845628)],#[(1, 0),(15, 10141933891347758660902807738577),(16, 610251074566424375123557671286755511077440554332191583437876616562117133)],28988⟩,⟨#[(15, 10141530712576108007932519912844),(15, 820641195195424512582008888082654354)],#[(1, 0),(15, 10141530712576108007932519912844),(16, 545411413390225940245095827497644632588479545806259877919745584211589662)],25746⟩⟩,
  ⟨16,2048,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(18, 2658493484003569896249509357914033307),(18, 2658493482765625134579631746140474523),(18, 2658493482765625134579631746140474523)],#[(1, 0),(18, 2658493484003569896249509357914033307),(19, 1852686491971833269093272120216968816152193222363172624701096469886342838098230),(19, 20173969428820021803534821049340097321754988231567015628366208172013855589869478439478398116374007675498118372133316049)],134299⟩,⟨#[(17, 51333874059149828581423268132849325178880),(17, 73058200873391734499703010155778409496576),(17, 73058200873391734499703010155778409496576)],#[(1, 0),(17, 51333874059149828581423268132849325178880),(18, 1354504985868120046793938186177598224108533616696234670658580075381631434646093824),(19, 383578470351048174948562939401015172091117645582013598406652696886736017848582278267491501742698665434595497135460401608130560)],109925⟩⟩,
  ⟨17,4096,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(19, 5444611814162950404157661560320571230335),(17, 332329826347856384871348020997015679),(15, 18660048927487856947646011787391)],#[(1, 0),(19, 5444611814162950404157661560320571230335),(19, 59286595666698729397656405195719622274645102155362474952551207839532769036243198),(19, 645573859204790768672753103135555849655317437365488550153804720029126766064981413516587784673505250674703499390616131965)],354563⟩,⟨#[(19, 5215818004165993152504659972117395144704),(16, 4668590713142655134407771839856640),(15, 22241509488637480006518771744768)],#[(1, 0),(19, 5215818004165993152504659972117395144704),(19, 56795248891394376764520748111851866547137878207544095551082807140482792724365312),(19, 618445495124132578278224205099241955398500245285945145338613507886117820781852808372618820241885605677397400992499105792)],335970⟩⟩,
  ⟨18,1536,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(17, 49000847759777414967606156804714802503311),(17, 49000847759777414967606156804714217266831)],#[(1, 0),(17, 49000847759777414967606156804714802503311),(18, 1067142947531892565771109352864955444293116244269992389930378051574985994736090398)],55439⟩,⟨#[(17, 32667231840010066303432633282033977729024),(17, 32667294147572368721364175647989928370176)],#[(1, 0),(17, 32667231840010066303432633282033977729024),(18, 711428970922996173777205258830417294604452197635901818355151691712532664018944000)],47616⟩⟩,
  ⟨19,4608,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(18, 73109116731533275608833466511692417151),(15, 35500256577554507189950375610495),(15, 18507472133481503372107960567935)],#[(1, 0),(18, 73109116731533275608833466511692417151),(18, 6219438841173127935094364294523313636169570715519573793405052677086693069054),(19, 554791290620941172045757967690587535145886438645108922455447793312369801150891668680681227684367996898202833379431864701)],268034⟩,⟨#[(18, 69534531227024155417399218464548454400),(15, 26009909320643563200774610157568),(14, 2055937450893298018431782051961175)],#[(1, 0),(18, 69534531227024155417399218464548454400),(18, 5915345929787060789928454135924998534833418022434251406290504151261519282176),(18, 3994281178845059258660790739035441925173468844721949305722160376606896465782817382868586075778150495923460688988608855)],241215⟩⟩,
  ⟨20,2048,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(20, 65334359833369908787695153620721475420160)],#[(1, 0),(20, 65334359833369908787695153620721475420160)],(-51200)⟩,⟨#[(17, 65334463679703219956808209072953070026752)],#[(1, 0),(17, 65334463679703219956808209072953070026752)],(-2048)⟩⟩,
  ⟨21,3072,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(17, 30930706829632973940978775460601126789120),(17, 30930706829531888399645878627528895176704)],#[(1, 0),(17, 30930706829632973940978775460601126789120),(18, 673608574739720454693928127598777831832492675874688286672279690776235922191171584)],43467⟩,⟨#[(18, 4779274302631564702151157921585916673146880),(18, 4779283591030185359447834912723583889457152)],#[(1, 0),(18, 4779274302631564702151157921585916673146880),(19, 13322673799997203737571210467992556846099308163589292652295139983053078210009010307072)],53108⟩⟩,
  ⟨22,2560,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(15, 12677105055113584379777314576193),(15, 283385827369077401553626760311337611)],#[(1, 0),(15, 12677105055113584379777314576193),(16, 188349273925475199898226025896879719703288820114850050202669319879838156)],29323⟩,⟨#[(15, 5848404026972926469548609110016),(15, 818326394714196778883538704915025613)],#[(1, 0),(15, 5848404026972926469548609110016),(16, 543873246337153052378111648743079720831543205921801768436491843902721741)],20173⟩⟩,
  ⟨23,5632,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(19, 6080088264681661309685635464116468240265),(17, 457568709516499762401658531909449855)],#[(1, 0),(19, 6080088264681661309685635464116468240265),(19, 66206327633239225953010217090250686199314635138109801543432538914198084267706376)],382984⟩,⟨#[(19, 5848760613817739062149911473091702685696),(17, 401091909091339379889880171183472640)],#[(1, 0),(19, 5848760613817739062149911473091702685696),(19, 63687387770504336452280051953190914740464849916742884781747348085815196410970112)],360708⟩⟩,
  ⟨24,2048,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-8192)⟩⟩,
  ⟨25,5120,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(16, 1622650121639516664215874555414781),(16, 234382233965803180792712864357186320721)],#[(1, 0),(16, 1622650121639516664215874555414781),(17, 19939090267366971632210935142403397711570725274824731116415784572554810540622)],47441⟩,⟨#[(16, 1622652211885060592297845101559808),(16, 212678101918355028461982419970542321682)],#[(1, 0),(16, 1622652211885060592297845101559808),(17, 18092720998038408055424208252458684736216552985104188270317494789898603380754)],49170⟩⟩,
  ⟨26,3072,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(16, 973579940429665073122094953551681),(16, 79484232468846863796616964768824922893)],#[(1, 0),(16, 973579940429665073122094953551681),(17, 6761816716152852827398780153535188654600508541912697196649027772706707401294)],37645⟩,⟨#[(15, 8383864926209173220346157858816),(15, 1072875868089942554461837173495588688)],#[(1, 0),(15, 8383864926209173220346157858816),(16, 713050335623054287683682243337063578232020223164231982931532271563335504)],26448⟩⟩,
  ⟨27,4608,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(17, 93464195697424780003305716948163614),(17, 51762478316357793781466120590416411855961)],#[(1, 0),(17, 93464195697424780003305716948163614),(18, 563642364362132716446181313734016149554913184831546725913306233868360637000575095)],101465⟩,⟨#[(17, 93462769583672192824161268892570109),(17, 61251199891855791393666568379290688911869)],#[(1, 0),(17, 93462769583672192824161268892570109),(18, 666965487132257104301345838723406922249396511776271151405243611697708255356226554)],96765⟩⟩,
  ⟨28,3072,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(17, 39671839128891891930329598041873323143168),(17, 57167936105592940587864708595653254616789)],#[(1, 0),(17, 39671839128891891930329598041873323143168),(18, 1054486733441419415696705497458076966563473830220995955287607711564691742515316437)],98304⟩,⟨#[(17, 77329155550508764261507341047802977320960),(17, 85495877795562442741015930192986451750912)],#[(1, 0),(17, 77329155550508764261507341047802977320960),(18, 1773001099086578827748124256752293575663721248030697005285418609807442142174392320)],128639⟩⟩,
  ⟨29,7168,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(19, 4423763420197687954340275683571873271935),(17, 53084308855380836829325050358226312706171)],#[(1, 0),(19, 4423763420197687954340275683571873271935),(19, 9470577083718798165867652868267964050669783607928847296324362574868753387891786516730)],264319⟩,⟨#[(18, 65546867522262188022623881580135055360),(16, 237956636942089491758658838033915228932)],#[(1, 0),(18, 65546867522262188022623881580135055360),(19, 5433932386057962181937044535167280250055559792712680408119702437758102343995099755268)],253181⟩⟩,
  ⟨31,7680,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(18, 61146053303769140964755779386232170623),(17, 59178855329081266275867383818269721582669)],#[(1, 0),(18, 61146053303769140964755779386232170623),(19, 10557870580851356509173328204060115246000488528332808267706551316934282205466007422156)],246865⟩,⟨#[(18, 57571143280706362346594645241291079680),(17, 51525160534542944863177772638207570554582)],#[(1, 0),(18, 57571143280706362346594645241291079680),(19, 9192400704636385692769216805755624594008180023667832631846027431970081307899771039446)],235727⟩⟩,
  ⟨32,4096,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(18, 11207920095321004463201622520666764893487104),(18, 11207920095321004624073782508793364050870272)],#[(1, 0),(18, 11207920095321004463201622520666764893487104),(19, 31243067917501188348817890115439080471034259021644366948513646521913410186165284765696)],131748⟩,⟨#[(17, 83077738669601264271798283776423526),(17, 83077738708287121844875692941899366)],#[(1, 0),(17, 83077738669601264271798283776423526),(18, 452316299473291875741222892755265425120587105485587332972138280202156633292)],128614⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨4,512,(-72),(-68),#[3,7,15,19,27,31,43,51,55,63],{11,23,35,39,47,59},(4, 69957720577508464268654158424972848731672977489535195015723088443923266931370),⟨#[(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552),(14, 2777567775703026166830714588823552)],#[(1, 0),(14, 2777567775703026166830714588823552),(15, 28843221232613717849277521765161386821029104362843332264416917979136),(15, 1755031357248198560568934946370258768906361143946790144350060727415111569368736783960123129115836416),(16, 25480433233721021858195705212414049702747699943632085436392333150431510107648840082459600098798534812971439350951504389546341163895617748992),(16, 165377484816943402958935154698042782203600628908604469294145331544179660224375350894246323564564769857179210943264137824929049944334413753492815199491174631569871186811944960),(16, 1030426868737801306244930048268402062944242395128344567619270979771783419950380499975990027387475217340243384640867327628032164103070102931669159607174798756979086340806311495799715623991510700244446596038656),(16, 6241996216382020981564225210878220336800412163550932747764588673738785796285128325878856469813098232848819793182057640507834699009574909005314111930047187441403089129464995831457636141752915617156207237911122622210683576964115320913113907200),(17, 2669017874237670626655550396456017602569856357253751434944430885418834460658686930772774339725953183705487585910224293480760224100499523624805239099529305597500321444696362663851632834485878222057522072625813313446994589346272101805538754997618126254087278934201206996279957229469246366941184),(17, 1995600000032972194985222533203330659101876805617701006842314271538868131545551779919570992420112237711367699103744376755202273666794629638096977719128569937169577168018604219272124656814753462245509687948011507862233944435854045109238385070326510526317821000437157378101309991650946383500354133431465157104790743103035880767488),(17, 1473670789197737862226242558638607425594225982589735678844724493682967743723513989811845467885043566250097536532654377509630367654734192073395020196866205835673174463024097597561749678295175437890456991682113779422297611043056739162995739656099626380663377868438405322394563826255523871104543915673748984888662813142165806832122742755479844183644479724487338098688)],45072⟩,⟨#[(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590),(13, 353697148809751936226926590)],#[(1, 0),(13, 353697148809751936226926590),(14, 7172954709353940449237876091442959019049920780753759289340),(15, 2383477566017222488477462880553206477174246542521028468589149973767973383142551479193101950970),(15, 96685336550152043399196111943119434815664634745482930725671222770396321720617435863498557491697561185470425284203095342153720),(16, 67377789178336434668306344927736380062106717107336928243277489732146830202970611432167052945459954677975939715475153660147098412382162236154192119740075771215799951350),(16, 349845483085698174597046721119450079289301616211370882654236672025344734244433808340624888897555778865850708309757812864004117583609345984042752132882478600756496005625543664541493055833224666046185460),(16, 1816501602798469806767410926162585308514148810670798639746413529368962973261367963729530961339443978488196717069069820310014242262595160341422594427620361974089322665157365117782064342748441451672092355251331457771379437222625982603250),(16, 9431815565733974029332846089798903523972777024844716700876829975355662840719915660323701600465241655416673297204802273121858850322446127561482055655400511457536100756762568453798474429291531690896005113585177110823932957575514216409106593957348841154511201067306254320),(17, 225843667845205825052848017581847968630665333690898490591184300675184451657795159417762979557797944968903188777127453286593857943493501772013977384619038557406334421804677297075822457704278793122006233073977679847670522675947817871497613627714310494057636658611464494556488376090292539746584109553553187988957981885145070),(17, 150098862985298594441917566079493115340863839370887726853843207508565441460283737811309306087897629166229711367600457991594318837194915508259950746101437135283553616406330070394611283897459401461302173423059607534850035911585185579034543869762884984240422773838621797650481852444970447143779624597424605650123180259352336096704320003480373007556407670947820)],42120⟩⟩)
private noncomputable def test := oneRow pins free more 256 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m55 : ([62] : List ℕ).contains (ix (q 55)) = false) (m62 : ([15] : List ℕ).contains (ix (q 62)) = false) :
    siteScore q ≤ 137617 := by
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 256 * parityCharge 8 (bank j).d)) -
        256 * (∑ d ∈ range (64+1), parityCharge 8 d) < 256 * (4*((137617:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,59} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e55 : i = 55
    · subst i; unfold more; rw [m55]; rfl
    by_cases e62 : i = 62
    · subst i; unfold more; rw [m62]; rfl
    simp [more,e55,e62]
  apply account q 256 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Daba8f7cafe26

namespace TileEight.Pack.D7f9c4747fdd9
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 27
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[727049,747529,753929,780304,757769,838401,656632,841211,798907,854057,636136,779520,625144,830075,920688,898062,625145,999376,656633,1011577,913731,847787,600056,1221888,811265,845228,893211,991863,697088,1743616,706816,978010,830704,781239,853657,1693440,727049,808119,821824,1212416,727049,1288192,727049,956448,1041633,768505,727049,1818880,656633,975625,825857,958793,727049,1069854,846586,1071158,843968,808457,727049,2220288,727049,812553,1032857,986323]
private noncomputable def cols : Array ℤ := #[0,(-4732),(-234365),(-332991),(-333056),(-234050),(-4804),0,0,(-333056),(-496137),(-568329),(-568158),(-496137),(-332369),(-1125),(-235297),(-496137),(-628745),(-686089),(-686089),(-628745),(-496137),(-230371),(-333056),(-568329),(-686089),(-718857),(-718857),(-686089),(-568329),(-333056),(-333056),(-568329),(-686089),(-718857),(-718857),(-686089),(-568329),(-333056),(-235802),(-496137),(-628745),(-686089),(-686089),(-628745),(-496137),0,(-3123),(-330271),(-496137),(-568329),(-568329),(-495872),(-329583),0,0,0,(-232384),(-332801),(-333056),(-232730),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (6,7),none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 62 || !([15] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[],#[1],#[2],#[0,3],#[4],#[5],#[6],#[],#[8],#[2,9],#[10],#[0,3,11],#[12],#[1,4,13],#[14],#[0,5,15],#[2,16],#[6,17],#[18],#[],#[20],#[8,21],#[4,22],#[0,2,9,23],#[24],#[],#[25],#[0,3,11,26],#[6],#[12],#[2],#[],#[],#[14],#[8],#[],#[],#[],#[],#[0,6,17],#[4,10],#[18],#[],#[],#[2],#[5,20],#[12],#[0,8,21],#[],#[1,4,13,22],#[6],#[0,2,3,9,23],#[14],#[24],#[],#[],#[],#[25],#[2,4,16],#[0,3,11,26]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨4,128,(-62),(-68),#[3,7,15,19,27,31,43,51,55,63],{11,23,35,39,47,59},(4, 69957720577508464268654158424972848731672977489535195015723088443923266931370),⟨#[(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224)],#[(1, 0),(11, 292077826408845972106420224),(12, 1446021851240304650484323732273165598584253995533025280),(13, 87976703719519190561505151892619547586739010477298832942374875031258319253355450499072),(13, 290426779596765395667530496859759413781869976053080969027392610353323583042320710360518040422432573692373480144896),(14, 30881668193951776443606040020133849871563769363119642737915497304268844128406822531483481685060572445292446666373440368512761208540206572697329024172032),(14, 11744152980209821057356259281129175323337451990082860393936653550311535422337442363383507074146130396552194324927446391906764681297988342432929141251395445597741714809860398080393216),(14, 4342183319077318646044617137469741317155189926857509405475230402820119208623503417194126166383342089005672137485911918793363106297833291125442469338304160089622137890053995546751368220905743139127156552415641600),(14, 1572677756521136540585217114658219241436055914882542948696551703710517469327444194448281087001767467341457180483801839571613959111156716430314914894499624962019999056245726338116757947637665384442703995912494871158509294921098827075355475968),(15, 5171405314627056949032806698536516168290470168854651086413674203379989376486206309421760830198633725679136124361456160987863677835185526858753231089566011391291773960479502037123138617106462712499625431217696885499463010278492717013376146934243260582900723761277627818018975614157594427392),(15, 233085701997309933012080185490046883683222305735885529295537363503178692521771640873091512384283362639634832967793148339903761136537437895488907412600549715956980158702606465359495106393309887903076657698414743771687889041104336654234668649628642241389832611786404155326117276645490654175945009634786073897198982617759744)],8556⟩,⟨#[(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890)],#[(1, 0),(11, 14033226472964848067890),(12, 17363809330865621769189677703895053223879172057700),(12, 335864918831181881200755125048867172538835862796838637599933024498734698390),(13, 871742288793479780256251071541842024621436163310120360547342824033102058851664346729375702652802430339732680),(13, 2158329366471455352266419759081419661567392779089096321415920432995274451288079878301712830782255845615159218103803779750497762977225210),(13, 5343764681440926718195853946642479127237931713086625022791147021725643078056006617912699321580872570749611951716654587053923457381801923528410527163037928559337260),(14, 3723605843957066191597611295717027806880744635670930380673918552220835273809217895732768317730012778423120656897270732505491746871190708279358128213178435635909342538346940606308218149029130316505680454750),(14, 1180057795776379416298593640614605561438231419171831164548512574919813000816610758311993027541534164027280556616137623424405103775136432561289501136427565474910424556241743507744798408412410377060811928998425994137973448290527863941520),(14, 373975243279982179340030975375727905760962744851125873795968320999451840386657688441188749113668029234938607670651371339232916687751627749443309064269317061918829993390308269199415466208391912944190377513543188819498471476277932261622369255643846886098120762011330),(14, 118517485403591880894518045025878275575106869914809344443588415966819158172709443818265274052790770617663099687648282265803765385036774252173491505798164317009434834989709941907358518430413021411459020361255981018161516586510763650327186955231720053772014331581945969476639263709905412491686900)],6840⟩⟩,
  ⟨6,128,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(11, 37815834360438435891390),(14, 2909575051325211991215274236111077),(11, 37476718863804779529766400)],#[(1, 0),(11, 37815834360438435891390),(14, 922140558256843499498443019018386015806289043874783468050950563),(14, 300132004261859384086053161511593395192258034528767325121897849349729786830539077907218411427)],11494⟩,⟨#[(11, 1247322721907659563352072),(14, 3026056774467461535684245612273996),(11, 232189333676483187623608832)],#[(1, 0),(11, 1247322721907659563352072),(14, 959805467454001418255111284128186154466503994607347510459834708),(14, 353066341783682749566093438288201954693859120881099911628336223576086394062850848956855165780)],10580⟩⟩,
  ⟨7,384,(-61),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(16, 4280366793047136074332189886054400),(15, 1004983500480352093134061756811018240),(14, 4623534321236679298451261081217262),(15, 1106642039739127826644804778303449744),(13, 15391107524545619818286441633864),(16, 4280287563675677543354414186102784),(16, 268565268361692436463775092619673848331),(15, 1012362720044049373043185319875207548)],#[(1, 0),(16, 4280366793047136074332189886054400),(17, 10943232849835618678160121046718851032048734617174445026317199187509140127744),(17, 11555919377593598803055671496732448353319460782044637215975878742558382938857559591212002252121169071686412019950),(17, 13002847663536486738052003070616569866454239282679164975832897101789571270023870904401692639340806627838900086088397252344475342523326957932765942654),(17, 9447924118574743568397920722697550162420217909336563638090028958945408494406088623099511279854209756644605943700880726052512397153824161189223431839556093435074652809592068027820452806),(18, 27616129674588832961403296546638242371917038831892661668649218316385391103973412649396298205205246816674029740304014743304151658224401979414149006284068757038284646529308194846979634475550058580064963396470148354198951938169188953030),(18, 4017111158661392740615592497540264470372510621257350085202641937408437944269653906650879447217851371625390954943979306260628929180498900441911608754962956920941793766530498271225873883519346298269464995607136743637730077598381683664539763823370935295990081982766003090897),(18, 410194140583224084852260730738552624902753585802686035406104215172075884323854684260367812098400598673447795202342611770058975052809743006111440330441771316237920682520759649759740542472392193695499529761701358513336867252252240642500735711886159171947795715118389883240993724655322949046606449042623334831949)],257203⟩,⟨#[(16, 4280287563675677543354414186102784),(15, 1154672251466668325577363248773038080),(15, 768158858857483656392477197670481920),(15, 835823041955578047971824422323376252),(13, 10852899431852709058153340465439),(16, 4280287563675677543354414186102784),(16, 291754419969742631602634961084233931645),(15, 778665467552370017429605128582867844)],#[(1, 0),(16, 4280287563675677543354414186102784),(17, 12573161699093933746801486298721237637808610855353357443265651808840839069696),(17, 13915341968538828532687804261034280022218070637734756298396381842832919619085135477207138262154380013610273341440),(17, 13268393424062548274032502983731979680590132196793689858647303889493467346619749054330810590840298310843092730309483394649524584346273509100747247740),(17, 9386718295981059139453771595695534217722039361684619005596338078519965895196719558768074959011270674694060834530534493034232652616010480568065514214645451582151498584696928345759572379),(18, 27437225538635355077610545491840549518723874506659585221817071386871495735224470587800220274502270333089270267803205150499303552383513213655214121937392908559167565241693220082958260777396874761916645884889533291949782658440122622363),(18, 4145896339594887103039971952099399278082460668515582022105614097269935885086998326908167202503952830922117869750256961242099466227456169786930952620025132331979100277646035011499007130444922894796445063007233455501871830630658932121723612766761831821990003373598792826136),(18, 405347131468108491767646923578042327823240530852702176964052472998228573707811610448357497150843866987438791102635301748731423365530435953780644659409655810692379132219839165137652952033550025519609800100310083173487842527383967115498315358226764215582027162547200657206366117699241715562762518798583519602844)],255435⟩⟩,
  ⟨8,256,(-30),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(11, 34773542556698075056008),(15, 907909024901476097359539299351003215),(14, 3469456086054367086562036931439124),(11, 186120232112612432433546272),(13, 17392728975610653274994430065345)],#[(1, 0),(11, 34773542556698075056008),(15, 36829185087181069410661551017152201706662122704628427925241876187095),(16, 4665460493286414408181761624933749417836508800001097838368155872702284709489672583522210645155086440608235),(16, 25119207985351188443052557475245909384675428992857671375227072824623133520264908347450852492434123747484084167264781537107188031091579303435),(16, 156935101274082788968776784458049853495654408198601965103265789887537179384057822517784197238977668879340919886536079439054516221866733277396117652452941339528771131708100812)],43082⟩,⟨#[(11, 201365638567817607440904192),(15, 30383366498934178046072069631099500),(14, 4218042975801292160820337933675777),(11, 309314986154186134290172162),(14, 2826711521918127120381704685509595)],#[(1, 0),(11, 201365638567817607440904192),(15, 3424386681731023764569722253241822505637749349022130152120189010540),(15, 1027307096552786415033943482403743007891545833690188623384591835616549979375011668153515213898510189),(16, 12673350548634727298682758406839031851690799641646877244662316017238959329309383943479122878262063393742537277571591147612940319764642099311),(16, 99464282726002557544972899091506110819079609177367886741796343288122363821561327554825957723397511195299816194703016215827307539584225164201629486912575644069570327702703178)],39562⟩⟩,
  ⟨9,384,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(13, 2421169505521009857269415936),(13, 8448734267558823469517870225122),(13, 11670326283439697434709887815128),(14, 5066474856771532083090700320963844),(16, 174027912015045812578577827288839458069),(13, 15212735657768218398918005863821)],#[(1, 0),(13, 2421169505521009857269415936),(14, 342749558868300981613974332041051955330135444558500128189257442),(15, 542373326934071452535464527437025318744062303440253964172346232957114364312065886986572678234776762),(16, 17525164730664463574422169021608802138894852233080200814418008145539029931533038282818532399983596915154759278872431069580016776504953823678),(17, 7472694114367098425863072382441727696538356331752338444696877457804187907605033920268239902179971686899520569614155733114071148999911283722153165399176504752118075184028072790430772947),(17, 5495963767449942092924749588092046120740340242106569974392745208628657340274071320044777606882634136528895195027563717799283341504065650815714839067967835002854640093325120375722413007393254779605273731055158821590991968)],76339⟩,⟨#[(14, 217968121631472602254204272640),(6, 212211),(14, 2238249586970445490965789461097242),(14, 4724506221154767508746254965127841),(16, 176639442125883122181460640009777743126),(15, 667879565455115644422362629313904771)],#[(1, 0),(14, 217968121631472602254204272640),(14, 69076855134553738726144853941979002917150132234497748222003),(15, 471422979242526686104583697597628874472187530660294433120757901900322942176829311130420466967685965),(16, 15968288561229038365180754026839955373314206145711898160398012190370369778791560567736467876519739852035049761347482028434498301223450600942),(17, 7260162715554575954308268948099341379406331890404067151147418792756765092758352059861371352367292420678155725022762402984372829466149189400230835682257583295098321734495524753750682372),(17, 6244118137859753821318612022105228114692803768778667840159541371376046352726724288694143742335403899858339437386355549262732491767142829588226316546941048574096404954521883888111149361061440603525742229106348187893312391)],87410⟩⟩,
  ⟨10,256,(-16),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(14, 2402979647165602876574196106272158),(15, 905873179112757705742331463952499505),(14, 3240254970448040980807040868443880)],#[(1, 0),(14, 2402979647165602876574196106272158),(16, 806465217461817368655449963465068116938400821126070354219140774217457871),(16, 5618625544237751977102354875932785494258929169017528087851048715252741492322313439197304530832406775154615)],39939⟩,⟨#[(14, 1539087677685293000841746551018232),(14, 2091945523247856060892424070768595),(14, 3688903491589814855232803977684967)],#[(1, 0),(14, 1539087677685293000841746551018232),(15, 18853292211417756298504998372629585990874109541237269064295461010123),(15, 1541769386157244447264406814918770279316331938676523761790836255850141683885994703816065650165113522)],29763⟩⟩,
  ⟨11,640,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(16, 4767075297825600225229221659148288),(13, 15391799332345894290111364272510),(12, 9673768177114319071215616),(9, 2951479054928938434880),(12, 41015259339227776733698885704)],#[(1, 0),(16, 4767075297825600225229221659148288),(17, 2745904054062522338485816531943745369404762316456626605590066297472174264702),(17, 1824966271199601256730980204999908663495671379589446278163156747625031702272087833179280663105764416596531220862),(17, 1275333576871839028876271240793041263348345905038092625418429273936845566013523816481889534427236527241765088521823902977049298157636349597835858622),(17, 1122512050987453264217518930470768723102691441822600049417499043720033388695520870540159549645044872895708301803327283616706916924367480706804151251022240967498003944660132984363162374)],72280⟩,⟨#[(16, 4767153927569852227348796401057792),(13, 11781675431123541040143506002582),(12, 13419519065060122473631744),(12, 69019656997680118632957349360),(12, 53221825841352682947474094783)],#[(1, 0),(16, 4767153927569852227348796401057792),(17, 2101883388820300609728958135763551692409883252892648146020975411395458634390),(17, 1396941122169634283521871031664384498016126977554187461544720959582235816891378413212326779049537221356001563286),(17, 1624581861988968831282215511894957592105527570949778678512386546778456253621193617016937648706643368149264108051854771829202094121405761886296612998),(17, 1436451234406802094141092946013539215925052544485871262764721231119323054638194023666701047759347025992330203914748243147751243690196540151100955470378793374911093987231606862232955717)],74999⟩⟩,
  ⟨12,256,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-2304)⟩,⟨#[],#[(1, 0)],(-6400)⟩⟩,
  ⟨13,768,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(17, 320672531815638150038053548750667776),(14, 2849852480864395949226844357123158),(13, 9823443684477948577984616140671),(12, 59421125428338017633624218624)],#[(1, 0),(17, 320672531815638150038053548750667776),(17, 3972115628286441292089079877391063532201495759634469514717950346868417240150),(17, 3804516086174719282730090817815662249822041352487498382283954146393765460319506029059827699580210617217577659349),(17, 3127914940648159233625303488644781150554709712067446171451228846874789296146589746365686801156729484306316558008571507193916766513744630497687648213)],83761⟩,⟨#[(17, 320667461174551315742622432000737280),(14, 2604547117407658999186990142234183),(12, 78028615241869210160142753729),(12, 45246289897988156722801281315)],#[(1, 0),(17, 320667461174551315742622432000737280),(17, 3630228109487064360322952712768938153399586008271878177721347163473674378823),(17, 3596668479608097242361565379275774028086862685658273458501732495456819529261042872868040893721711439052395261448),(17, 2846760315307198341182116157331309108596463847889962459070104765260675612331774301511570301477298141907218382931207246910095409873109082518187292459)],80902⟩⟩,
  ⟨14,384,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(15, 1901591964766120338666912997763),(15, 1901591964767290785822078427524),(15, 3700373734636927711541357209392)],#[(1, 0),(15, 1901591964766120338666912997763),(16, 631893033894776985804026224221765202350280858327881019851054236423),(17, 6694674357953441845503195062235041267252562888194696195365162485444606307456778042440838948180740935199287)],27953⟩,⟨#[(15, 1901591966075896629031937831937),(15, 1901591966076004719272459826177),(15, 1901591966075896629032038495233)],#[(1, 0),(15, 1901591966075896629031937831937),(16, 631893034003494536876849758834885611280878630889178198725888239618),(17, 3440300419003761260738900149833652129103324238590721319752284417689672224890545024219911294758060927966211)],29697⟩⟩,
  ⟨15,512,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(13, 619121169457544738996234977),(13, 11842961094390972938435035274640)],#[(1, 0),(13, 619121169457544738996234977),(14, 480415918836140886930129161097128559168821655488118372817463409)],7568⟩,⟨#[(13, 619061365117621086394385835),(13, 15148895090321212032661727624593)],#[(1, 0),(13, 619061365117621086394385835),(14, 614502995323213818365482237295754307917767859069781823997371196)],7569⟩⟩,
  ⟨16,512,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(15, 2535610697272772840178743010915),(16, 162269180538426917548932527589376),(16, 162269180538426917548932527589376)],#[(1, 0),(15, 2535610697272772840178743010915),(16, 842549756346694873262901260041553918116535832880289458521802600035),(17, 4587137217361537329925220332934534013906962647397946291008393421149410236936145552663545050563668638529123)],34816⟩,⟨#[(15, 713437388305634329453500261818433536),(15, 1092684587757966032660034820021157888),(15, 1092684587757966032660034820021157888)],#[(1, 0),(15, 713437388305634329453500261818433536),(16, 1200356732742218570410153595864065164828513713623181653086650331417280512),(17, 20978226976550799769644198907495924593831221637788350355795322329072010326721603818416684325828736929154446917632)],26936⟩⟩,
  ⟨17,1024,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(17, 320667461174551315742622432000737280),(14, 273794887816285235581367255040),(1, 0)],#[(1, 0),(17, 320667461174551315742622432000737280),(17, 213120368297418050718563283192967345678882762520774821504024157107519488),(17, 141642780006460059574596460192130131154991615198320852847022523692365709268983705789681520132768369111728128)],79442⟩,⟨#[(17, 320667461174551315742622432000737280),(14, 272518184231724929534943952896),(13, 1627412787741476934964543488)],#[(1, 0),(17, 320667461174551315742622432000737280),(17, 213120366600478529359965436941677018543879954443424061336178310444482560),(17, 141642778878951721597308459728743327461013233913933843465586029640333254973512684319055783010489927726006272)],84760⟩⟩,
  ⟨18,384,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(15, 747702156600474111256012641345224287),(15, 747702156600474111256012641345224287)],#[(1, 0),(15, 747702156600474111256012641345224287),(16, 993862847800325950746325357708287403415378392062596684241683758689778878)],15583⟩,⟨#[(15, 498468104439001700398344327433046016),(15, 498471907390802385086548817542662144)],#[(1, 0),(15, 498468104439001700398344327433046016),(16, 662576495620811742027493264094366792519684070460702684852763724934582272)],11904⟩⟩,
  ⟨19,1152,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(16, 4280287563675677543354414186102784),(13, 1492601126600221657295044608),(10, 897325725400981524177656)],#[(1, 0),(16, 4280287563675677543354414186102784),(16, 22224554667300254479224076651722047677756488768913679901937308794880),(16, 106504895113745093989338471235909069004224973601909549732417963880890230350013803858544868701063237075704)],58570⟩,⟨#[(16, 4280287563675677543354414186102784),(14, 183381060683553183465402925056),(9, 3040416159879051514697)],#[(1, 0),(16, 4280287563675677543354414186102784),(16, 22224583178331380415433138480782958547848781557447675887745126367232),(16, 46170850644908134061600901551578416734274987536438691156394674371412973073016385462008016525011014713673)],62681⟩⟩,
  ⟨20,512,(-9),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(16, 63803268316229620327262496332252749824)],#[(1, 0),(16, 63803268316229620327262496332252749824)],(-512)⟩,⟨#[(15, 996936208800632148341350188460302336)],#[(1, 0),(15, 996936208800632148341350188460302336)],(-512)⟩⟩,
  ⟨21,768,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(15, 527439875511852859271579206099683328),(15, 591363789644722670852718053695966760)],#[(1, 0),(15, 527439875511852859271579206099683328),(16, 743566675005549044390906859925654384834580052465421754831545597533132328)],13810⟩,⟨#[(16, 67505540295605439080797941690393464832),(16, 67506079450647556814017567047827886080)],#[(1, 0),(16, 67505540295605439080797941690393464832),(17, 11485476884030955384589249243625057730124076713552810028887873392167157309440)],12233⟩⟩,
  ⟨22,640,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(13, 195349827005776344382506888),(13, 8831768681784320521589827188087)],#[(1, 0),(13, 195349827005776344382506888),(14, 358272578289737281998343776805397233930448424590278364223233279)],5495⟩,⟨#[(13, 566187859070415385909002240),(13, 13608324367269712664314037728632)],#[(1, 0),(13, 566187859070415385909002240),(14, 552028393196562492788760100746886807987896760054005615973766520)],5496⟩⟩,
  ⟨23,1408,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(17, 359610083758001899407425043145239304),(15, 592271406981090475304531798488514560)],#[(1, 0),(17, 359610083758001899407425043145239304),(17, 6449279990614603494325278144064885066756047784902028343306125406269903809288)],91152⟩,⟨#[(17, 359615154399088733702856159895093248),(15, 25046554461698925272060936847360)],#[(1, 0),(17, 359615154399088733702856159895093248),(17, 239005640852186027316043048412699799738356249486173810210375868102082560)],91153⟩⟩,
  ⟨24,512,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-2048)⟩⟩,
  ⟨25,1280,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(14, 99047604667546279655719960840),(14, 3245284571787576705579251442657544)],#[(1, 0),(14, 99047604667546279655719960840),(15, 16850738029021343741770813132814191293772605415098902547622103886352)],10504⟩,⟨#[(14, 99047292991357284359229014280),(14, 3245284571787595152323396023494920)],#[(1, 0),(14, 99047292991357284359229014280),(15, 16850738028616764918616843064874861949053992608806463836561703709200)],10504⟩⟩,
  ⟨26,768,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(14, 40123070314778930522485819272),(14, 2095177987369593462342636146811227)],#[(1, 0),(14, 40123070314778930522485819272),(15, 10878866779497311430298515873978870768052619149435896764905601214691)],8539⟩,⟨#[(14, 59427197802382795754760880595),(14, 2456480459542657849162903635533850)],#[(1, 0),(14, 59427197802382795754760880595),(15, 12754849340138666605114800783227615489988444522018406627260392448493)],8218⟩⟩,
  ⟨27,1152,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(15, 5704775896547183421862485396559),(15, 747707861260294208316623055925793871)],#[(1, 0),(15, 5704775896547183421862485396559),(16, 496935215248723904349390994071425066175696834856921307276148927891398814)],21583⟩,⟨#[(15, 5704775893648974562243142124157),(15, 934636252421158399451362363889867901)],#[(1, 0),(15, 5704775893648974562243142124157),(16, 621168545141129171931122733640222755233806018015784000447866254929846010)],23677⟩⟩,
  ⟨28,768,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(15, 739559778754213552275774471046397952),(15, 988469570751196355764959828997314552)],#[(1, 0),(15, 739559778754213552275774471046397952),(16, 1148457328923686718812682864687888009987584307939288580147509782815119352)],24367⟩,⟨#[(15, 996955224565486646558123642314555608),(15, 1237427275430000274094784613049178112)],#[(1, 0),(15, 996955224565486646558123642314555608),(16, 1484977785156226737090217528663233297622964256907504212141747272801065176)],30720⟩⟩,
  ⟨29,1792,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(15, 8874037794947690843071592792064),(15, 810014155776706907170458567897533952)],#[(1, 0),(15, 8874037794947690843071592792064),(16, 538347378358272737314088987498948299937439720125389263141674763165912576)],19968⟩,⟨#[(16, 4036981591802886549940859512094720),(14, 3486286745284579938052886138727160)],#[(1, 0),(16, 4036981591802886549940859512094720),(17, 4859038211088397877921321052921364584651842426772728713239572298429066521336)],63753⟩⟩,
  ⟨31,1920,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(15, 135333744835376614326239857320394752),(15, 934632449585414593284031038577724664)],#[(1, 0),(15, 135333744835376614326239857320394752),(16, 711108191008810622379894026997035428981863389848307070529634326229306616)],23040⟩,⟨#[(16, 3550198190518955535964207212724224),(15, 799308212709850648215454977997425912)],#[(1, 0),(16, 3550198190518955535964207212724224),(17, 8703706051334408963309114182743743776845607132870824838326092495721628585208)],60169⟩⟩,
  ⟨32,1024,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(15, 1246630432512790136797307543736025088),(15, 1246630432512783570909338807742496768)],#[(1, 0),(15, 1246630432512790136797307543736025088),(16, 1657035841405819309669744442062347788859195059806864403313066630459686912)],30731⟩,⟨#[(15, 5070857081187552440676703140883),(15, 5070857081187341580734774770707)],#[(1, 0),(15, 5070857081187552440676703140883),(16, 1685048089752340244819515074441505107790711291626090097786757773350)],31763⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨4,128,(-62),(-68),#[3,7,15,19,27,31,43,51,55,63],{11,23,35,39,47,59},(4, 69957720577508464268654158424972848731672977489535195015723088443923266931370),⟨#[(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224),(11, 292077826408845972106420224)],#[(1, 0),(11, 292077826408845972106420224),(12, 1446021851240304650484323732273165598584253995533025280),(13, 87976703719519190561505151892619547586739010477298832942374875031258319253355450499072),(13, 290426779596765395667530496859759413781869976053080969027392610353323583042320710360518040422432573692373480144896),(14, 30881668193951776443606040020133849871563769363119642737915497304268844128406822531483481685060572445292446666373440368512761208540206572697329024172032),(14, 11744152980209821057356259281129175323337451990082860393936653550311535422337442363383507074146130396552194324927446391906764681297988342432929141251395445597741714809860398080393216),(14, 4342183319077318646044617137469741317155189926857509405475230402820119208623503417194126166383342089005672137485911918793363106297833291125442469338304160089622137890053995546751368220905743139127156552415641600),(14, 1572677756521136540585217114658219241436055914882542948696551703710517469327444194448281087001767467341457180483801839571613959111156716430314914894499624962019999056245726338116757947637665384442703995912494871158509294921098827075355475968),(15, 5171405314627056949032806698536516168290470168854651086413674203379989376486206309421760830198633725679136124361456160987863677835185526858753231089566011391291773960479502037123138617106462712499625431217696885499463010278492717013376146934243260582900723761277627818018975614157594427392),(15, 233085701997309933012080185490046883683222305735885529295537363503178692521771640873091512384283362639634832967793148339903761136537437895488907412600549715956980158702606465359495106393309887903076657698414743771687889041104336654234668649628642241389832611786404155326117276645490654175945009634786073897198982617759744)],8556⟩,⟨#[(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890),(11, 14033226472964848067890)],#[(1, 0),(11, 14033226472964848067890),(12, 17363809330865621769189677703895053223879172057700),(12, 335864918831181881200755125048867172538835862796838637599933024498734698390),(13, 871742288793479780256251071541842024621436163310120360547342824033102058851664346729375702652802430339732680),(13, 2158329366471455352266419759081419661567392779089096321415920432995274451288079878301712830782255845615159218103803779750497762977225210),(13, 5343764681440926718195853946642479127237931713086625022791147021725643078056006617912699321580872570749611951716654587053923457381801923528410527163037928559337260),(14, 3723605843957066191597611295717027806880744635670930380673918552220835273809217895732768317730012778423120656897270732505491746871190708279358128213178435635909342538346940606308218149029130316505680454750),(14, 1180057795776379416298593640614605561438231419171831164548512574919813000816610758311993027541534164027280556616137623424405103775136432561289501136427565474910424556241743507744798408412410377060811928998425994137973448290527863941520),(14, 373975243279982179340030975375727905760962744851125873795968320999451840386657688441188749113668029234938607670651371339232916687751627749443309064269317061918829993390308269199415466208391912944190377513543188819498471476277932261622369255643846886098120762011330),(14, 118517485403591880894518045025878275575106869914809344443588415966819158172709443818265274052790770617663099687648282265803765385036774252173491505798164317009434834989709941907358518430413021411459020361255981018161516586510763650327186955231720053772014331581945969476639263709905412491686900)],6840⟩⟩)
private noncomputable def test := oneRow pins free more 64 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (6,7)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m62 : ([15] : List ℕ).contains (ix (q 62)) = false) :
    siteScore q ≤ 137616 := by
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 64 * parityCharge 8 (bank j).d)) -
        64 * (∑ d ∈ range (64+1), parityCharge 8 d) < 64 * (4*((137616:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,59} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e62 : i = 62
    · subst i; unfold more; rw [m62]; decide +kernel
    simp [more,e62]
  apply account q 64 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D7f9c4747fdd9

namespace TileEight.Pack.Dab70eda80a23
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,2560,3360,6784,3840,13779,(-9120),14336,8506,16640,(-11744),97440,(-13056),12001,24199,18516,(-13056),34018,(-9120),36701,23809,14842,(-16192),152736,10368,15002,20992,33114,(-9344),217952,(-7296),31207,12736,6272,15482,211680,0,9824,11552,43991,0,161024,0,28870,39188,4864,0,227360,(-9120),31563,12192,29478,0,43257,14906,43296,14464,10368,0,277536,0,10880,38574,31355]
private noncomputable def cols : Array ℤ := #[0,90509,61760,49408,49408,61786,90381,0,0,49485,29056,19840,19840,29056,49408,90739,61760,29056,12288,5120,5120,12288,29056,62150,49408,19840,5120,1024,1024,5120,19840,49408,49408,19840,5120,1024,1024,5120,19840,49408,61760,29056,12288,5120,5120,12288,29056,0,90835,49690,29056,19840,19840,29056,49613,90707,0,0,61856,49408,49408,61882,91078,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (1,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 39 || !([15,55] : List ℕ).contains (ix s)) && (i != 62 || !([15] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(8, 958577326843514125),(11, 151871345079343902911104109),(8, 4633374160167403712)],#[(1, 0),(8, 958577326843514125),(11, 23259081364447298197252541547404752694407856510074),(11, 3735776775815560741697855222228292293158357147785588850467970372611069242)],1274⟩,⟨#[(7, 7659198134773389),(11, 180817975368308039525872684),(8, 10181808626647833101)],#[(1, 0),(7, 7659198134773389),(11, 27622880655296619561228119785616674406665334017081),(11, 4661062522583676395118892280423501000801788625998782306439001526394696774)],1286⟩⟩,
  ⟨7,48,(-61),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(13, 2089278855216835175217364992),(12, 55720905504537516495307849728),(11, 156742943643253899415022029),(12, 63401876462223275112199412941),(10, 967612432072767880089395),(13, 2089278855216835175217364992),(13, 17385276133278497851178537040749),(12, 60673873805192746999989931072)],#[(1, 0),(13, 2089278855216835175217364992),(14, 289308876415808660514273660098215274161909797021380084490043392),(14, 124694005934615315661061676315584995580301263094172058128118159741166067761718307338872635853),(14, 72573941318193887062622254246144344531037827282406528835883982549206214553152683280159787303934962606219931355222941011610),(14, 25617833024705600673153489207185888933752591452902401343917648290154658528509811810151971804311952635845794328495640762645976819421010728814272325046733),(15, 35704018397235498075084414136419183945892967837922924410217971417179576387588224957571977721560803500804121428825139467510436436146745690106553965720213676385041810322504949805158205680469316045),(15, 2717319506096256217441675801480943504463162089363846511051452570474791905082987344492122324295307810972144120891458195029103060995680198460270000571047793758564595972227646592705772245981798323859607572136643544513421281930554),(15, 133220046456047247079031651992247118422295743612465398443924852265259267783354326620442141651235500524061827720803554016083139989263411491535464432546215939263826910902300396612136712653685528989249154638473186719517032912003851494726574181923288437254601082)],31946⟩,⟨#[(13, 2089278855216835175217364992),(12, 71818055673414523806710915072),(12, 40978082589795327711094505472),(12, 48156017735887814127444007353),(10, 816585479435919032949427),(13, 2089278855216835175217364992),(13, 17003944056353089568108451625683),(11, 297087465711100076129085869)],#[(1, 0),(13, 2089278855216835175217364992),(14, 372874755173743313939954814947004600591509587951661040093102080),(14, 185586000967169500001907270534796858368277428234453523868230114127381008518299882203807481856),(14, 83922411758422014905827172782689351852757830766731993825434582175094429702100529562184030958631773983417612180749661653433),(14, 28805108064512672339542453502113183182434754299663004989271824198344216382397827954905553230960479957756979360835743733475358594025735648949123275230316),(15, 40146295855184608956627672259172627789680728764930525228883047807787763738722770181092124281583674594848062108308642869434329756726315439363313903894712757845912433715165110429604553390011321452),(15, 2869685357033241519390478321031208158988153228167906207274018107359855785124739515759192565277161486064954965752405504426762020712183324020662444324085734478460758832847308776869139275617911068054852763581892934630847889254207),(15, 130815221582389782751696916704547141005494442648266796523670595482354376249761032879586524187192434079975203282027875176529597049072563737841948141958853884618611389988591051434008557767353656365947951563660440405359279731143533440249828282815440201991989484)],31618⟩⟩,
  ⟨8,32,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(8, 9259401385777070208),(12, 76596897532048695024116645888),(11, 165401368204374635603702854),(13, 16196604653087024586243579058573),(8, 9259400833873772672),(11, 244322313538388025205229136)],#[(1, 0),(8, 9259401385777070208),(12, 1529501654583366975362775164826206015437528787126141056),(13, 78642158705869386918783891699691086941779493263370117325694172392974897150698894607558),(14, 118246018222536990736042715631449400733512782971789422762233003390810362645303692787689494060525278779565861685027324681811),(14, 37882857795099096536318181439206055011919387897806572916195571225723430861156460697422206525361132161130935439820874654419068048654070193985079688683219),(14, 13642770347445877111476062819377446391877824809467534711674668034331766040038142244868084019073844764422846301924623433346794385492643585740341733874425596047113670153425220087440675)],13466⟩,⟨#[(8, 9259401385777070208),(12, 4020490617960535623798672),(11, 266547177467320028429229795),(13, 14493095187272450902578414991069),(8, 9259400833882161280),(11, 165401368199873234999587910)],#[(1, 0),(8, 9259401385777070208),(13, 785370442539505138051160839492320772016022623635294523408),(13, 28704978265262837513751914565454270659632157678708141484830563405167581287523096098547),(14, 78118350726677614815660965319784694818876552073340454662768815618979051319771346954405283768925495758060367295389910707664),(14, 25165892348377859302034137832298509700951505004488296910724186514181855936536987890864719500540824998713338313574719866978818660611636844689233615793744),(14, 9083750749099436300553926775504173609022491137643956451185639569529907627436224914582172765420431176664958608573989791264229849928886699966419234053496350348608913626045594225455766)],12950⟩⟩,
  ⟨9,48,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(11, 103942813803938713436160),(10, 491606334763048067917683),(11, 192624484897723452090182029),(12, 39004633815715209037350910042),(13, 10920000951795078584535212994996),(12, 40725992624847491349224855609)],#[(1, 0),(11, 103942813803938713436160),(12, 155810730242998975467943331536902728137798690125329267),(12, 12236014507213850368498619232420723589566030556490477948398930129416219485799680),(13, 139282641824185362645598075075224310599108821359081286559195614399127478246106775487329068498489767600250643238234),(14, 25946036239690657474442972525492838254679971133277381813172244730894842589231395908275222285853566145873918910878666245946092514048264522472933566947086),(14, 10355259776698489692089238198622155948543903634095697352098132706402135312312600683710926942496200293056295653081862803550668838093508004423648209556265436938247480319773850932995911)],12414⟩,⟨#[(11, 94936407182731626688512),(7, 57873014484418560),(9, 2247962755167606728512),(11, 293156535561751494735365984),(13, 12234801490085882027817614659738),(9, 4380432078965737193472)],#[(1, 0),(11, 94936407182731626688512),(11, 2344752512346450882036874736731596215091206828032),(11, 1193300922313009303637220056854319675312603434223061746060217376270594368),(12, 319845600387908381858174880191891767066895083462336414748950190043710658750921893531338138297780718430368),(14, 23097605152661353347668098205455512066333589958524788937933092617448373531758488560990972645306152956049638745925917246786186412321138225434808103737658),(14, 7800145533124632479448453998567810507594276868833418862016631164825279658266128943680270255814929223454049671250072881020635173603726613911824005473787531489142417317208539287001402)],9014⟩⟩,
  ⟨10,32,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(11, 160095769875340628435508259),(11, 168855097689308176637520387),(6, 226585303384115),(10, 820223874889873155203862)],#[(1, 0),(11, 160095769875340628435508259),(12, 814319793506781897441381210359684637377911508137371174),(12, 16120715331658880657641400704143992895309430516312142787548959337449066311620185),(12, 408995986518504471425066886277088227503730634316526728808717488978298624106357138585594623079498567391599)],3017⟩,⟨#[(7, 52695013273895005),(11, 235967925425119912211815683),(8, 2558044739257499683),(11, 104884832017706891375414332)],#[(1, 0),(7, 52695013273895005),(11, 37788956069161785807995645480273438593059706641760),(11, 5831528907607389053314488421105852351520883543287781813850219864734238083),(12, 333666625026897011821979615251979787926637655346011813692192486447599040315824561216415408967630313867711)],2774⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2321430396126955971029237760),(10, 967848780981212283719475),(9, 4620710844295151616),(1, 0),(9, 2833412705100467693363)],#[(1, 0),(13, 2321430396126955971029237760),(14, 82307243134748672264167130151848939597875110505799091112166195),(14, 26084206540725594807603447443654297312893621624866459672078373628019475251883873151193236275),(14, 8266415019456976885130397080198227215662250769425901497375259461827162049996797674888731738996008120498347331501610025779),(14, 3601169240759759408033160481233061563066106860636342924450060223861117605382041372956330318520675698092757775212622572560859210055368633856918917055590)],9238⟩,⟨#[(13, 2321430396126955971029237760),(10, 816585479435919033028275),(9, 6931057453169836032),(9, 2600999941009117282586),(8, 12948694125422601907)],#[(1, 0),(13, 2321430396126955971029237760),(14, 69450954095066417890985414021265965500469861723457748103643827),(14, 22009885926438417741745478375711467580370634609459188496947372497322266072608693472136577715),(14, 9819894533418313847374045849277136159914268586936998700780610859859342344881094223583366776825317219955229034765763167181),(14, 3684287748838791540148977167122889987998503463037777343893679732864428802129115689344633151907114381721073995067086372750756503706511411672001070236800)],9392⟩⟩,
  ⟨12,32,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 155990419196749446725196840960),(11, 162528728029153580602727475),(10, 756317227598032667280000),(7, 36312471019987008)],#[(1, 0),(14, 155990419196749446725196840960),(14, 108022175318837586350819160506751679943294094604367220427244595),(14, 54605196992546894413529157201310281492801100453114740013605129264595140281487198524472608435),(14, 17950679559728672354440906425878487178086190033041361682249551210139337513148833069789843059279576073183538811138738013939)],10227⟩,⟨#[(14, 155990419196749446725196840960),(10, 1119112082526505534410675),(10, 756317227598032667280000),(9, 3191298003167653396826)],#[(1, 0),(14, 155990419196749446725196840960),(14, 95165886279155331977637444376168705845888845822025877418722227),(14, 50530876363081690233901224080526633590626009424387071145824805133212343087405222257109026355),(14, 19504159068879900521421846385547759291459417176673469778596922181149813186871471586195250164323160182725885247259314177933)],10381⟩⟩,
  ⟨14,48,(-26),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(12, 12131811440865826869071003059),(12, 968543004694461322681165),(12, 968543004694454880230221)],#[(1, 0),(12, 12131811440865826869071003059),(13, 3844121486354792105971263834890936278942502926757206169856),(14, 19958203254137375310509629592686222836026031577567565526885961787450375136772921096250025037)],3725⟩,⟨#[(13, 950912035494791028103404695552),(12, 907137356883244680482432),(12, 907137328172854836727424)],#[(1, 0),(13, 950912035494791028103404695552),(13, 2354344235307940985439944916259127495626689234946531794560),(14, 12223334926361170199256978483585154856898815347241237064865808712127675025759237546234096896)],4096⟩⟩,
  ⟨15,64,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(10, 295537213411773853900),(10, 695752675693965758457625)],#[(1, 0),(10, 295537213411773853900),(11, 13459809409762817206801172685402247227457172614117)],793⟩,⟨#[(10, 91289730731719203749888),(10, 938010306849479479211725)],#[(1, 0),(10, 91289730731719203749888),(11, 19902695862212511617860331753573783566999801981645)],794⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(12, 1257152846038802443513814),(12, 1257152846038802443513814),(12, 1257152846038802443513814)],#[(1, 0),(12, 1257152846038802443513814),(13, 199124312812315590456764055882881837251804698973446060),(14, 516853090410583114015187790263407812202691262137914071478991750025567988172649549901698)],4064⟩,⟨#[(12, 77078757498021957536050589696),(12, 77078757499175160584353624064),(12, 77078757499175160584353624064)],#[(1, 0),(12, 77078757498021957536050589696),(13, 48849371313364446757143390475589371222901449242128971489280),(14, 380438936871669715148955420272047914429262380120313030879099992359202234174375323545714606080)],4116⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 155990419196749446725196840960),(11, 141740203569863703920640),(10, 738590338889433088000)],#[(1, 0),(14, 155990419196749446725196840960),(14, 49435911860828688631859742850284410659895134392086515679232),(14, 15666865837655289195040563970452566433969339365412100550457222457481206841004530681774080)],10880⟩,⟨#[(14, 155990419196749446725196840960),(11, 141740203569863703920640),(1, 0)],#[(1, 0),(14, 155990419196749446725196840960),(14, 49435911860828688631859742850284410659895134392086515679232),(14, 15666865835802333054457721248008157107365073270919267410017641465410370250849166745927680)],10240⟩⟩,
  ⟨18,48,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(12, 44571282023183813503130482419),(12, 44571282023183813503131059955)],#[(1, 0),(12, 44571282023183813503130482419),(13, 28249544141023243291258913907191021575930006451258273983974)],1731⟩,⟨#[(12, 29714188163029828260579510528),(12, 29716001551759250204341569792)],#[(1, 0),(12, 29714188163029828260579510528),(13, 18833316781954754313668716912970751443658464805755141755392)],1488⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2089278855216835175217364992),(11, 85044115386518781296640),(8, 9259401385785458816)],#[(1, 0),(13, 2089278855216835175217364992),(13, 5172909137175171800558467241710965737712939176023818240),(14, 4087749313063976586473863770455156752940356183984251893058565701950957433329499731952402560)],8048⟩,⟨#[(13, 2089278855216835175217364992),(10, 886309251916883558400),(1, 0)],#[(1, 0),(13, 2089278855216835175217364992),(13, 5172874056853610043244226954802457535665334669423935488),(13, 12807415826319364909175962374402857736015342484481394889372333900707254381341310976)],7536⟩⟩,
  ⟨20,64,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(12, 45924145720770262055776160768),(12, 45927092477455572714389507072)],#[(1, 0),(12, 45924145720770262055776160768),(13, 29108081385127598729024961379455281445446320765859723745280)],2310⟩,⟨#[(12, 37335908227984301637184261120),(12, 37338883454913247057276832768)],#[(1, 0),(12, 37335908227984301637184261120),(13, 23664324943166128538855628741420127742586335320968087476224)],1866⟩⟩,
  ⟨21,96,(-19),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(12, 39234479435216890781057575590),(12, 31074136272864352406915254528)],#[(1, 0),(12, 39234479435216890781057575590),(13, 22279390567135428603875631590196977358193712301881347593126)],1932⟩,⟨#[(13, 5023814254230174982528355537408),(13, 5024152476942973413791094542848)],#[(1, 0),(13, 5023814254230174982528355537408),(14, 407584102760600415208511534631275770188441797740726993159201792)],1933⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 132946965374949457920),(10, 755947932428587950945920)],#[(1, 0),(10, 132946965374949457920),(11, 14623440134763116210861183141641267413426951291520)],640⟩,⟨#[(10, 369295873819353009152),(10, 756036707384442677953152)],#[(1, 0),(10, 369295873819353009152),(11, 14625725961145965648537738661543659924715499920000)],640⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 174561031053991889320463574528),(12, 38388837226835514808500486144)],#[(1, 0),(14, 174561031053991889320463574528),(14, 199327800714033187129725959967062468591946478131755958059148800)],11712⟩,⟨#[(14, 174561031053991889320463564800),(12, 12696008988726286627635200)],#[(1, 0),(14, 174561031053991889320463564800),(14, 55321341306081268542728674750841025512108589015997359325184)],11712⟩⟩,
  ⟨24,64,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47269799712080698540032),(11, 193475354807675163057063168)],#[(1, 0),(11, 47269799712080698540032),(12, 479080293819524917371958534664591853298354478512604416)],1280⟩,⟨#[(11, 47269799712080698540032),(11, 193475354807675163057063168)],#[(1, 0),(11, 47269799712080698540032),(12, 479080293819524917371958534664591853298354478512604416)],1280⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 206806140138820075520),(10, 907137518914305541093120)],#[(1, 0),(10, 206806140138820075520),(11, 17548585326992309330807821252192633006845436625664)],768⟩,⟨#[(10, 443155048583223626752),(10, 907226293870160268100352)],#[(1, 0),(10, 443155048583223626752),(11, 17550871153375158768484376772095025518133985254144)],768⟩⟩,
  ⟨27,144,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(12, 2721412070456224803009485),(12, 36897234880758023535176190784)],#[(1, 0),(12, 2721412070456224803009485),(13, 11691734266384760503821785858455332125964856387198437191437)],2880⟩,⟨#[(11, 11684138220470129453563904),(11, 272854595775619566011680448)],#[(1, 0),(11, 11684138220470129453563904),(12, 704364387722085447749118658740755510652447618671576768)],1805⟩⟩,
  ⟨28,96,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(12, 49413486193265032770388754790),(12, 49415298253243323289110577510)],#[(1, 0),(12, 49413486193265032770388754790),(13, 31316039537112506566489375204111268861097044249215296651980)],2912⟩,⟨#[(12, 74292727283662901975055335424),(12, 74294539343902412267280924672)],#[(1, 0),(12, 74292727283662901975055335424),(13, 47084010575284782478729514741160972158134368170220589154304)],3840⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(13, 1973240870612011255763834368),(12, 44572491096577380724130711808)],#[(1, 0),(13, 1973240870612011255763834368),(14, 231453222015673073891394147685720937084919028735837967302532864)],7936⟩,⟨#[(13, 1973240870612011255763828736),(11, 154846415420039742417011712)],#[(1, 0),(13, 1973240870612011255763828736),(14, 102890331618850530694871101041362093600050596765448584942322688)],7936⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(13, 1741101138212487700254036672),(12, 52001642784712085843642944128)],#[(1, 0),(13, 1741101138212487700254036672),(14, 270017381045010394778099696141250925873757897199354662501752128)],7488⟩,⟨#[(13, 1741101138212487700254031872),(12, 40860182431143663369550825536)],#[(1, 0),(13, 1741101138212487700254031872),(14, 212164080366440250098814643651797495872334041459291439636678720)],7488⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(12, 76575797049210822732828585984),(12, 76575797049429810264709476352)],#[(1, 0),(12, 76575797049210822732828585984),(13, 48530585300638348713457450611251882177718207683691325317120)],3958⟩,⟨#[(13, 154772874265247506355015690),(13, 154772837366746685357772810)],#[(1, 0),(13, 154772874265247506355015690),(14, 3138934022068431453828967290523030259280151586873176039444)],4106⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-16),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(8, 958577326843514125),(11, 151871345079343902911104109),(8, 4633374160167403712)],#[(1, 0),(8, 958577326843514125),(11, 23259081364447298197252541547404752694407856510074),(11, 3735776775815560741697855222228292293158357147785588850467970372611069242)],1274⟩,⟨#[(7, 7659198134773389),(11, 180817975368308039525872684),(8, 10181808626647833101)],#[(1, 0),(7, 7659198134773389),(11, 27622880655296619561228119785616674406665334017081),(11, 4661062522583676395118892280423501000801788625998782306439001526394696774)],1286⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (1,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m39 : ([15,55] : List ℕ).contains (ix (q 39)) = false) (m62 : ([15] : List ℕ).contains (ix (q 62)) = false) :
    siteScore q ≤ 137616 := by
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
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137616:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,59} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e39 : i = 39
    · subst i; unfold more; rw [m39]; rfl
    by_cases e62 : i = 62
    · subst i; unfold more; rw [m62]; rfl
    simp [more,e39,e62]
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dab70eda80a23

namespace TileEight.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem Frame47LeftTop (q : Layout) (h12 : q 11=47) (h24 : q 23=57) (h30 : q 29=63) (h36 : q 35=56) (h42 : q 41=8) (h48 : q 47=7) (h60 : q 59=0)  :
    objective q ≤ 550468 := by
  apply cap
  by_cases n63x15 : q 62 = 15
  · have h63 := n63x15
    by_cases n40x55 : q 39 = 55
    · have h40 := n40x55
      by_cases n54x6 : q 53 = 6
      · have h54 := n54x6
        by_cases n56x1 : q 55 = 1
        · have h56 := n56x1
          by_cases n18x5 : q 17 = 5
          · have h18 := n18x5
            exact (Pack.D54fb05307cc8.cap (physical q) (placed h12) (placed h18) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
          by_cases n18x23 : q 17 = 23
          · have h18 := n18x23
            exact (Pack.Dfe71f0dae012.cap (physical q) (placed h12) (placed h18) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
          have k18 : ([5, 23] : List ℕ).contains (q 17).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → i ≠ 23 → ([5, 23] : List ℕ).contains i.val = false) _ n18x5 n18x23
          rw [← indexed] at k18
          exact (Pack.Dc28947a144d1.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63) k18).trans (by decide)
        have k56 : ([1] : List ℕ).contains (q 55).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → ([1] : List ℕ).contains i.val = false) _ n56x1
        rw [← indexed] at k56
        exact (Pack.D4895311ac5d8.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63) k56).trans (by decide)
      by_cases n54x1 : q 53 = 1
      · have h54 := n54x1
        exact (Pack.D6a29c3376af4.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63)).trans (by decide)
      have k54 : ([1, 6] : List ℕ).contains (q 53).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 6 → ([1, 6] : List ℕ).contains i.val = false) _ n54x1 n54x6
      rw [← indexed] at k54
      exact (Pack.Dc31daabf506e.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) (placed h63) k54).trans (by decide)
    by_cases n40x62 : q 39 = 62
    · have h40 := n40x62
      by_cases n56x1 : q 55 = 1
      · have h56 := n56x1
        exact (Pack.D051c42d09cb4.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h56) (placed h60) (placed h63)).trans (by decide)
      have k56 : ([1] : List ℕ).contains (q 55).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → ([1] : List ℕ).contains i.val = false) _ n56x1
      rw [← indexed] at k56
      exact (Pack.Db4059d49ee6f.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) (placed h63) k56).trans (by decide)
    by_cases n40x6 : q 39 = 6
    · have h40 := n40x6
      by_cases n54x55 : q 53 = 55
      · have h54 := n54x55
        exact (Pack.D2ea1d90ad23b.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63)).trans (by decide)
      have k54 : ([55] : List ℕ).contains (q 53).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 55 → ([55] : List ℕ).contains i.val = false) _ n54x55
      rw [← indexed] at k54
      exact (Pack.D4dc88906d0e8.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) (placed h63) k54).trans (by decide)
    have k40 : ([6, 55, 62] : List ℕ).contains (q 39).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 6 → i ≠ 55 → i ≠ 62 → ([6, 55, 62] : List ℕ).contains i.val = false) _ n40x6 n40x55 n40x62
    rw [← indexed] at k40
    exact (Pack.Dc4ab9954f02f.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) (placed h63) k40).trans (by decide)
  by_cases n40x15 : q 39 = 15
  · have h40 := n40x15
    by_cases n56x62 : q 55 = 62
    · have h56 := n56x62
      have k63 : ([15] : List ℕ).contains (q 62).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
      rw [← indexed] at k63
      exact (Pack.D7c9e16bb2031.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h56) (placed h60) k63).trans (by decide)
    have k56 : ([62] : List ℕ).contains (q 55).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 62 → ([62] : List ℕ).contains i.val = false) _ n56x62
    rw [← indexed] at k56
    have k63 : ([15] : List ℕ).contains (q 62).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
    rw [← indexed] at k63
    exact (Pack.Daba8f7cafe26.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) k56 k63).trans (by decide)
  by_cases n40x55 : q 39 = 55
  · have h40 := n40x55
    have k63 : ([15] : List ℕ).contains (q 62).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
    rw [← indexed] at k63
    exact (Pack.D7f9c4747fdd9.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) k63).trans (by decide)
  have k40 : ([15, 55] : List ℕ).contains (q 39).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → i ≠ 55 → ([15, 55] : List ℕ).contains i.val = false) _ n40x15 n40x55
  rw [← indexed] at k40
  have k63 : ([15] : List ℕ).contains (q 62).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n63x15
  rw [← indexed] at k63
  exact (Pack.Dab70eda80a23.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) k40 k63).trans (by decide)

end TileEight.Eight

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  exact TileEight.Eight.Frame47LeftTop
