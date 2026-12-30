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

namespace TileEight.Pack.Df9a815f5d58f
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[245977,256217,259417,233398,193972,301824,209716,284587,279523,303418,199220,389760,193972,282522,265595,307781,193974,404608,209716,415744,328147,305053,181428,610944,278688,305993,151210,278717,207796,871808,216500,354104,296973,271796,307969,846720,245977,285492,293337,606208,245977,644096,245977,360073,539904,265653,245977,909440,209716,366331,291892,362865,245977,601472,304717,620416,302937,286425,245977,1110144,245977,288985,404516,355927]
private noncomputable def cols : Array ℤ := #[0,117760,512,(-48128),(-48128),0,0,0,0,(-48178),(-130265),(-166617),(-166617),(-130265),(-47138),0,(-964),(-130265),(-196825),(-225497),(-225497),(-196825),(-130265),0,(-48580),(-166617),(-225497),(-241881),(-241881),(-225497),(-166617),(-48883),(-48781),(-166617),(-225497),(-241881),(-241881),(-225497),(-166617),(-49084),261,(-130265),(-196825),(-225497),(-225497),(-196825),(-128729),580,0,(-45696),(-129920),(-166617),(-166617),(-130265),(-47833),116036,0,0,0,(-49536),(-49536),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,some (0,5),none,some (7,2),none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,some (1,0),none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (7,6),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[0,4,12],#[13],#[],#[15],#[],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[],#[],#[],#[],#[0,7,18],#[],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[],#[1,7],#[],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨4,64,(-50),(-52),#[3,7,15,27,31,43,51,63],{11,19,23,35,39,47,55,59},(4, 54518775349236323923247237861636286415907531761666924199056670792255049042056),⟨#[(15, 57140252698993213900619005496655872),(13, 812490962271341073901074009),(14, 2730365784189717979623353934872576),(16, 212991250876612332344768200228535),(13, 17749223078906240990509703519232),(12, 52560768206578430517629160093),(12, 56758466151494776208194800502),(13, 16209012271681396840711881005458)],#[(1, 0),(15, 57140252698993213900619005496655872),(15, 2317884027931974100706515246498117627251882585030982392092359693913),(16, 1403121612244913713469469709775979551654614566837453646991424048813758019220215154922646173638013742028377),(17, 1955623227049989576851932685935539978430285017397062514003394020018218141055427255854106991600478740699222995742262793489085218138253363765518062864),(17, 2229233150241760958832858805641438550604747292636149411161953221511026901264060990305426239098595269500169212316400026688745364782270167870666474510783223480564174120752011395573281040),(17, 1715738017685862018536315875570167667167549628133016573859393107478881815262117249011319783971288271458551481634729226038662428911219699453223170842088374468055172197240594316677579208551318818377521611491765075611155373),(17, 1308357873616986605447866231298950060331615701143616459556681522042798361298371637717598925010869457648838680707940366633545768111153640097747929833984110010255000580097697145776994141066079246483149508235400023211017528602433219280886825254089006486325027),(17, 1118745582929644269864779117431705417372491008076665399609445793459385712678017093345968602009925752731949269220940541435457227141453054493912647184552039389505599787811732973172429642598208797906790255084711262447462162921177348211679474506094461176689899505268703905456885380015873356144821)],104361⟩,⟨#[(15, 12315319157122803142725103291564032),(14, 80337117625390074217453726145),(15, 8450694486668338869684377214791),(15, 8450694451969725220290908546309),(13, 12910150759057438549018017520734),(12, 2475880373754720933782227072),(12, 2475880373754703341596182656),(13, 10141753809986035596035757185024)],#[(1, 0),(15, 12315319157122803142725103291564032),(15, 499568701757068076342289687272610915588794997430374188910243097025),(16, 42456884876849757144504323264767617314577475343982373794106955406359797324240517153559142530257622632712),(17, 59147186647775004520387273808661260220873185357587296035428637195403851842054565129267500469348935157192742543114015579448134359164770905433894413),(17, 715426899548824246721611661130982297150107036423547388602518397305950221400330409576579882160773484514311675435839063469468879609120460727148608320347900032996781095098466115238300267),(17, 486514120597970504421340170219980399032627200511550755676038327943207538193638659335334485524411774894825927364834859667266710236951649384097318329493248508028529118381048568280133147892490864408476013485954174376809195),(17, 330675710060666157174485737877184254474195853797956886852943798454485100915173423019684565033525182290652651833905079629580264761292532470524321769717913384042023703127416323113008990253351684254495410317404171071345562627276780090638560277471720773589867),(17, 375697919474349476730662050915864833873937017931782031150838898307513197966843687477466374356476448415820953636501065605374834695268205022120992971309747977242994039711932878620853603054750718000931036788939174602531072604741509836000230685555945419388688262111297390611459065020845671658347)],92484⟩⟩,
  ⟨5,128,(-52),(-52),#[4,9,14,24,34,49,54],{19,29,39,44,59},(3, 6277101729540317402589001245210855292116642220626151444479),⟨#[(16, 7313326794053348570971568927588024320),(13, 12717550545035897777987741945488),(16, 193405746218161892686504631970975776768),(12, 46712208527647377570158608384),(13, 10179220683165237286559837522575),(13, 14125562464269691396717675548873),(12, 39930466738918815747850736272)],#[(1, 0),(16, 7313326794053348570971568927588024320),(16, 176441362680778756960855471059187578084873580970077514117941389316132496),(17, 12856089759981534114142469938320497787587744120331503475794866897038315813702311771371519324612586214334435298960),(17, 9015334618599575917803882692667324950511409156220036991505237387717030871428172673209725408856514865107916687424544353635547612359604491411497553552),(17, 6524804728577573267040349083153702847072655427976121405574122480993826458194020077054126862519567645339272536378242331182535915645027280972807684426996652930300224464912751213394532639),(17, 4828148997306164338357217447626928318070891908490213941437109354777638687158707216071017207088224305244813966355625007633394945028959959684784136855737254245636223927363984293646542599723234768871017362330504362952108520),(17, 3327077704860125442234420338537287396920593761415432971485078241268248017469796535563423758417557404089454244497267173133022216027968798140663490116370414361365355709071024893729177711683418517819938610951022709104710004920808390088832602267121794710383736)],90542⟩,⟨#[(16, 1580979325451336448345413448060633088),(12, 32352408592351708221120736198),(16, 205805049833268615618515870984929411072),(12, 63540640385473039893982322688),(12, 62063833728236230106626235225),(11, 197151173807505553594731497),(10, 784503132530219520730473)],#[(1, 0),(16, 1580979325451336448345413448060633088),(16, 53286632643825856873249901701956634201135072045398444051532958085024710),(17, 12216108033627460027688119613276282423293194675835874105696032757863471059633140320862350514084663249009755032518),(17, 8759740177354755748914473292295542322913381267517355101849183276002047044863718937206739844607394188006503048816870458314386968467203448138704882630),(17, 6237838049319177922405145465820206100397525873804315391849199058515535970521212217823841765340196461855068332031780761436435196150313310718872455677962622493691536226156911585293375263),(17, 4258136756433106493973821867686997469057481075586530209565682094140879929543915085546492613370221064001666131759822580352526083097222301962487652281690522740610994113473323259733404547198697081086418298664448092631735048),(17, 2868050047836454790838192447802693306255818603978886334608303567806653770972505619855683371436063615167567929967341851988858277575669840663412576064167856960347456997947976960212204336332864452168535205948826893995512513122369462031643637747602469080931441)],85263⟩⟩,
  ⟨6,64,(-12),(-4),#[5],{11,17,23,29,35,41,47,53,59},(1, 18446744073709551583),⟨#[(14, 81129638716911933709939915105280)],#[(1, 0),(14, 81129638716911933709939915105280)],0⟩,⟨#[(13, 15846870527899361417393220879360)],#[(1, 0),(13, 15846870527899361417393220879360)],0⟩⟩,
  ⟨7,192,(-37),(-51),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(15, 57149761695819854534665153530331136),(15, 8133651766375294581917237434807),(14, 70397089791524047377455378286),(15, 4505047573541878480916461483105),(1, 0),(15, 57149761695819854534665153530331136),(14, 2190693365814146942801888698961664)],#[(1, 0),(15, 57149761695819854534665153530331136),(16, 37971068119626184775301335342890716846417126161698823380743112493128119),(16, 197157057712746983658514164414617589585494693639759150451305751319406330058264011560652586225377535232293),(17, 274755351702319433618713989150350821086169455764542542490827954187355236255017270908561696617912437415598067780230921231358026837460343851254218118),(17, 182606252737226867157478679828258538414015786552079876943288703759850306908486813743736779930167032388264956764742639422405501547260957133220078677847954201466129932305520791419551110),(17, 242707947350837700042493292279569949352745749925546077159931177362692019428017769713471849819132349587139756237640485303179380678909463533159454241802087672961239527209675030724119388399827147321499201404556647409319302),(18, 313679328760384072415018834375662914689559824883955328640257680637632831519705991929222375217624096600501504300671821747138396985721886841033416687707831135064641434403905220254861317105332939877143836608856764451026976810477246380364259500427554662702942118714961366150)],131738⟩,⟨#[(15, 12324828072233614157192588043878400),(15, 728850349190883545813687495380402176),(15, 776105469423350305801984880717234176),(15, 589511882101506365356374726331097456),(1, 0),(15, 12324828072233614157192588043878400),(15, 780038104076756269331261015292116992)],#[(1, 0),(15, 12324828072233614157192588043878400),(16, 492576811455038499398078584470620247125993016401273710547077656182784000),(16, 5235820672491749791980095531284811345927901020209140464013914094825713883459611316462548643882737127391232),(17, 10132922939692892425629759647393222358979922919549006179783226680920829811154104638283052304372721136703839732099736035073418559131955055385036480880),(17, 6734482425285490684473294696536439133436848027544593241506366564247494794755297915520061482856426148945310336260582893810626507633946303403343214304514006685901208204985103411622470000),(17, 4501944653928696758215622361348612299819152631495157405294106277596778741161476934468805291708499475773491535480822773553416194273207197457459234943705353211699937229632069489852893084554989986075099076578694641346961776),(18, 2304400342812434117696124057055142096421085973490480744491140352819128526058203810924536485127778832977090526779036528508913595767500491705888152189783917606665073379093123639542149607404684689931032079787388103285084897040415876249791005082940169970590785751743537897840)],135504⟩⟩,
  ⟨8,128,(-26),(-14),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(13, 17651982146932912190313495265280),(14, 2908465854966030222293509238423552),(13, 17652239648130008059983064727552),(13, 17652239648130008059983064727552)],#[(1, 0),(13, 17651982146932912190313495265280),(14, 1637764657353177712511477648578492468194244473009393146747944960),(15, 1564322488659196053964051543959267043275765416352762354547307207201762973397794131007861301603991552),(15, 82760136170024531814898040354320036644913381265220934669696502458880400271917024958113697061783441650355403783218012406704012001280)],16345⟩,⟨#[(14, 3483658774159149515779960110743552),(14, 3483666956169115186396280584585216),(14, 3483686764726803913040560138387456),(14, 3483686764726803913040560142581760)],#[(1, 0),(14, 3483658774159149515779960110743552),(15, 36175747626956316098784242010887520214702799024998512882128697262080),(16, 4616181070044032604293056111978493505852151924747204156106812583866139690195285020378103725320429010354176),(16, 31958115636476202424090573204024317504713327957482652485917532887423987500779832771264300400542986284016821688337480163932271630600636137472)],11755⟩⟩,
  ⟨9,192,(-33),(-27),#[8,26,62],{17,35,44,53},(2, 319014718988379809496904687268027760639),⟨#[(14, 446365768985698382669544410202112),(17, 65249649460794576430943232336824126144512),(14, 668092641645660490066798194928700)],#[(1, 0),(14, 446365768985698382669544410202112),(17, 43987781992792266096485177493027500220189669617623447949177339860971212242944),(17, 29853741340630381634261591315263336916560432739883432946283380476636491441911454208074238176557472772553791253564)],107989⟩,⟨#[(13, 1169476264272820086405046680),(17, 159254547162849826455556616061008337),(14, 1813499423398834332989725)],#[(1, 0),(13, 1169476264272820086405046680),(17, 105842801272454617603090072021712103259294250572450560051473625544211305),(17, 70344607301822997418200009532037945711350627713843287930712822905286347643750620030405325393918415208936582)],90547⟩⟩,
  ⟨10,128,(-12),(-10),#[9,49],{19,29,39,59},(2, 226854910963712992251859054580335815338),⟨#[(12, 59781469882494062366465235986),(10, 971986039462064700466999)],#[(1, 0),(12, 59781469882494062366465235986),(13, 23989165465037416163361227233832218772976040001501780471625)],3401⟩,⟨#[(13, 12536446919394958762246448819545),(12, 49522437864989515062487622546)],#[(1, 0),(13, 12536446919394958762246448819545),(13, 46733409375551354232168471542724093162687390589417493983467)],3929⟩⟩,
  ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 57153564802367766644144633870581760),(12, 67871154465939468322929855924),(11, 212874887068124241554309120),(1, 0),(10, 1119200857483461841048500)],#[(1, 0),(15, 57153564802367766644144633870581760),(16, 132549267889477696225653711493589137670203012093595428096327260771782068),(16, 885335692090910737869438990028275350285352410326115798578492615834172872023796744333918131351608944823732),(16, 4596925732792393263252337167222710586365882637344581692538899142224748878058032389179635080729908168365453545920457519999751858740821560756),(16, 27446374012479238420239585829692082991615117995747418493835094935481296977980146385341747853319187065400197098839873228979855908012987674264564239435061418834964294030922088)],37505⟩,⟨#[(15, 12328631178781526266672068384129024),(12, 51406402290764838796303669857),(11, 45907068115400746379403264),(9, 2363060415646692036352),(9, 4581001620942661870064)],#[(1, 0),(15, 12328631178781526266672068384129024),(16, 79814993489376586947012638449226136463435727157310516312591848077855329),(16, 456838953237097059908669215760606046309006892069038271393570528970253680951047948935552337879020914674273),(16, 2558117014426083855916708558896555057496140948327454957403691599194706286521672826814200571809603935605484248668109204364257913100378639201),(16, 15154416863620269765427454774003506129432404780568858863987827133719789773130060412035367243283467327881123741614349303492157879618323028371005475335372038576431536916991313)],36009⟩⟩,
  ⟨12,128,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-1152)⟩,⟨#[],#[(1, 0)],(-3200)⟩⟩,
  ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 7313326794053348570971568927588024320),(13, 11061106378904762048467967046003),(12, 27248586905923996658406260736),(1, 0)],#[(1, 0),(16, 7313326794053348570971568927588024320),(16, 158404883145618321827091436146728201898456809734479563199082270194143603),(16, 1019585721960855634677724376880400891178407602329953925279440050626331407366555893675214517697841067725171),(16, 5293991741144314924688622535436690596926962921118060677556842309719488861723063747126101827624490717909857126129427270860471695382374257011)],41420⟩,⟨#[(16, 1575787028592801620716882951731412992),(12, 67929197470139182849329954231),(11, 45901457574687703242375168),(1, 0)],#[(1, 0),(16, 1575787028592801620716882951731412992),(16, 102839771150312659948980671524154985628564693651907324176424622799130039),(16, 576390433945149386480258887600630551831165067882603043312823179797570712170506313452546489934755810971063),(16, 2992790239462925232656623838997701268607099547994906750343546953933662792292664650690940251509361487051149538040707030742218366891464002999)],38403⟩⟩,
  ⟨14,192,(-2),(-16),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(15, 1121559890356512530897409106967003904),(15, 1157258020679420516619486784256476784)],#[(1, 0),(15, 1121559890356512530897409106967003904),(16, 1514521598390441876691059100566267175240329417606107687183086314687826288)],1648⟩,⟨#[(15, 950795983038002357711539291392),(15, 2852445975782082827045975377152)],#[(1, 0),(15, 950795983038002357711539291392),(16, 947849192486372072839981594058409210562391377217323354180923984384)],16896⟩⟩,
  ⟨15,256,(-12),(-14),#[14],{29,44,59},(1, 18446744073709535231),⟨#[(16, 5316911984377679091358478186131263488)],#[(1, 0),(16, 5316911984377679091358478186131263488)],0⟩,⟨#[(16, 81134590344773628396167835468800)],#[(1, 0),(16, 81134590344773628396167835468800)],0⟩⟩,
  ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(15, 3803183925067811164004951284736),(15, 3803183925067811164004951284736),(15, 3803183925067811164004951284736)],#[(1, 0),(15, 3803183925067811164004951284736),(16, 1263786067418483847000719185364914863733301642203459006411808225280),(17, 6880600837206509049458305164669626440790981143555455745504719704572476683488452410585750241261912819045376)],25600⟩,⟨#[(14, 4540962146585431504478693083840512),(14, 4868016002662718028850498233171968),(14, 4868016002662718028850498233171968)],#[(1, 0),(14, 4540962146585431504478693083840512),(15, 48853127731442932140785582220237719077856130625837121805935842426880),(16, 6306093187466799150292363194482544117333402819469091521725084243197189455193912129972734732179309569507328)],15360⟩⟩,
  ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 7313326714823977112440591151888072704),(13, 3488426163808144079657595772928),(12, 27250216520525350234762350592)],#[(1, 0),(16, 7313326714823977112440591151888072704),(16, 75933147491701045995631942535687399504900532868542659306562925398327296),(16, 591367988007105632876182877846826353171451352791268183408891517524215279602332125401457683768504305057792)],44682⟩,⟨#[(16, 1575786949363430162185905176031461376),(13, 752381295753012614062039203840),(12, 5873323571383801994792976384)],#[(1, 0),(16, 1575786949363430162185905176031461376),(16, 16350942149847169421090033565098873229220448622829837817383193672351744),(16, 127314758827676307341581449362576394037801567371830819350198650483527590542904725256140989067873531658240)],42723⟩⟩,
  ⟨18,192,(-7),1,#[],{17,35,53},(1, 0),⟨#[],#[(1, 0)],(-9408)⟩,⟨#[],#[(1, 0)],(-192)⟩⟩,
  ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 57149761695819854534665153530331136),(12, 27250216520525350234762350592),(11, 212874844149871441225711616)],#[(1, 0),(15, 57149761695819854534665153530331136),(15, 4635210877954139145662425462323631672617685166785296687652559159296),(15, 282012789066641728720165956439581987431228960976870511986786520170187655826179103969562521227788288)],31986⟩,⟨#[(15, 12324828072233614157192588043878400),(13, 751607488762681723851886919680),(11, 180129947143559872000639865)],#[(1, 0),(15, 12324828072233614157192588043878400),(15, 998557526252613708498097407822442574107153295421700536064054525952),(16, 251752634260510527568755612853905361862061519433746002950883477621554944318514939234218555894750387700601)],32512⟩⟩,
  ⟨20,256,(-5),(-3),#[],{19,39,59},(1, 0),⟨#[],#[(1, 0)],(-6400)⟩,⟨#[],#[(1, 0)],(-2304)⟩⟩,
  ⟨21,384,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(15, 724299344788582784370660536058118144),(14, 3814270277320593489486434401255424)],#[(1, 0),(15, 724299344788582784370660536058118144),(15, 49185615969253148430909137530391846136122140339254791201770677731328)],8255⟩,⟨#[(15, 2856014829287051223614653845763),(15, 81176122443813123)],#[(1, 0),(15, 2856014829287051223614653845763),(16, 949059234929679194488237946968022824034842681063315626283449623046)],1923⟩⟩,
  ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 27237667571737241764899061760),(12, 61190211802677721630011963099)],#[(1, 0),(12, 27237667571737241764899061760),(13, 28022988686324935791849757112195411020184341237426491713243)],3163⟩,⟨#[(12, 5868349298434230253603782656),(12, 48556270781180205254336706719)],#[(1, 0),(12, 5868349298434230253603782656),(13, 17246702913720187701753688931352734770611751372564664150175)],2510⟩⟩,
  ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 7313570189158405925968550787928358912),(14, 446425192223259608858330217725952)],#[(1, 0),(16, 7313570189158405925968550787928358912),(16, 75934411689150782923093742163781746721761129426620302692629424987766784)],47282⟩,⟨#[(16, 1576030423697858975713864812071747584),(14, 96224062938280740722996048740352)],#[(1, 0),(16, 1576030423697858975713864812071747584),(16, 16352206347290629151034013684372914620253024464858870782050312854962176)],45975⟩⟩,
  ⟨24,256,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-1024)⟩⟩,
  ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(14, 49523646753958797118763926510),(14, 2793367135828360875069631679112796)],#[(1, 0),(14, 49523646753958797118763926510),(15, 14504048355624780645687486666565473520107498405802834783855272340042)],9820⟩,⟨#[(14, 49525221759302788094084171995),(14, 2186464304232054135953067744830414)],#[(1, 0),(14, 49525221759302788094084171995),(15, 11352810962265677865863184815658696976013087141799031646103088180393)],9166⟩⟩,
  ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 27238569764069327282443911168),(12, 69837351531707682773395191962)],#[(1, 0),(12, 27238569764069327282443911168),(13, 30763568179959336472647391693109753424059573493070155696282)],3610⟩,⟨#[(12, 5869558444587702296325648384),(12, 57203717585088310908377492062)],#[(1, 0),(12, 5869558444587702296325648384),(13, 19987331046129078755002102865893041117227867723998945323614)],2957⟩⟩,
  ⟨27,576,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(17, 11683024464554946326849750915201280)],#[(1, 0),(17, 11683024464554946326849750915201280)],0⟩,⟨#[(17, 55126035509316436710585263746774298790144)],#[(1, 0),(17, 55126035509316436710585263746774298790144)],0⟩⟩,
  ⟨28,384,0,(-2),#[27],{55},(1, 18446744073575333887),⟨#[(17, 50021788322893850310536510943103404736512)],#[(1, 0),(17, 50021788322893850310536510943103404736512)],0⟩,⟨#[(16, 287116289480693192250154507520647890432)],#[(1, 0),(16, 287116289480693192250154507520647890432)],0⟩⟩,
  ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(16, 7312840010652111864343001310166581248),(13, 15627290960650170093314095715111)],#[(1, 0),(16, 7312840010652111864343001310166581248),(16, 208117255865095150657452454508092731811501885244996034534251004971455271)],32985⟩,⟨#[(15, 12322926654367614292842314499227648),(13, 14510669026325291153876504810933)],#[(1, 0),(15, 12322926654367614292842314499227648),(16, 166167124684820908425069353819803960383112100355679108337243454133310901)],32332⟩⟩,
  ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(15, 57144057229436448000725624673828864),(14, 3217123916004986636412379883119143)],#[(1, 0),(15, 57144057229436448000725624673828864),(16, 311643767011863450483141374894790947654461034020873381032561639732290087)],30681⟩,⟨#[(15, 12319123615521614180170092585025536),(14, 3074196310829253771393557877236917)],#[(1, 0),(15, 12319123615521614180170092585025536),(16, 269693635833196146294358127243607901102302549874535678358094063176066229)],30028⟩⟩,
  ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 4790070539266090759155857435394048),(14, 4790070539166852896162176550567936)],#[(1, 0),(14, 4790070539266090759155857435394048),(15, 49741726908697675236773815570179121049130865711118738660744081965056)],15114⟩,⟨#[(15, 2535582362209143392853242175535),(15, 2535579226461973954013902594095)],#[(1, 0),(15, 2535582362209143392853242175535),(16, 842545048448555897531590390656566894534048152199489393427572834398)],24623⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨4,64,(-50),(-52),#[3,7,15,27,31,43,51,63],{11,19,23,35,39,47,55,59},(4, 54518775349236323923247237861636286415907531761666924199056670792255049042056),⟨#[(15, 57140252698993213900619005496655872),(13, 812490962271341073901074009),(14, 2730365784189717979623353934872576),(16, 212991250876612332344768200228535),(13, 17749223078906240990509703519232),(12, 52560768206578430517629160093),(12, 56758466151494776208194800502),(13, 16209012271681396840711881005458)],#[(1, 0),(15, 57140252698993213900619005496655872),(15, 2317884027931974100706515246498117627251882585030982392092359693913),(16, 1403121612244913713469469709775979551654614566837453646991424048813758019220215154922646173638013742028377),(17, 1955623227049989576851932685935539978430285017397062514003394020018218141055427255854106991600478740699222995742262793489085218138253363765518062864),(17, 2229233150241760958832858805641438550604747292636149411161953221511026901264060990305426239098595269500169212316400026688745364782270167870666474510783223480564174120752011395573281040),(17, 1715738017685862018536315875570167667167549628133016573859393107478881815262117249011319783971288271458551481634729226038662428911219699453223170842088374468055172197240594316677579208551318818377521611491765075611155373),(17, 1308357873616986605447866231298950060331615701143616459556681522042798361298371637717598925010869457648838680707940366633545768111153640097747929833984110010255000580097697145776994141066079246483149508235400023211017528602433219280886825254089006486325027),(17, 1118745582929644269864779117431705417372491008076665399609445793459385712678017093345968602009925752731949269220940541435457227141453054493912647184552039389505599787811732973172429642598208797906790255084711262447462162921177348211679474506094461176689899505268703905456885380015873356144821)],104361⟩,⟨#[(15, 12315319157122803142725103291564032),(14, 80337117625390074217453726145),(15, 8450694486668338869684377214791),(15, 8450694451969725220290908546309),(13, 12910150759057438549018017520734),(12, 2475880373754720933782227072),(12, 2475880373754703341596182656),(13, 10141753809986035596035757185024)],#[(1, 0),(15, 12315319157122803142725103291564032),(15, 499568701757068076342289687272610915588794997430374188910243097025),(16, 42456884876849757144504323264767617314577475343982373794106955406359797324240517153559142530257622632712),(17, 59147186647775004520387273808661260220873185357587296035428637195403851842054565129267500469348935157192742543114015579448134359164770905433894413),(17, 715426899548824246721611661130982297150107036423547388602518397305950221400330409576579882160773484514311675435839063469468879609120460727148608320347900032996781095098466115238300267),(17, 486514120597970504421340170219980399032627200511550755676038327943207538193638659335334485524411774894825927364834859667266710236951649384097318329493248508028529118381048568280133147892490864408476013485954174376809195),(17, 330675710060666157174485737877184254474195853797956886852943798454485100915173423019684565033525182290652651833905079629580264761292532470524321769717913384042023703127416323113008990253351684254495410317404171071345562627276780090638560277471720773589867),(17, 375697919474349476730662050915864833873937017931782031150838898307513197966843687477466374356476448415820953636501065605374834695268205022120992971309747977242994039711932878620853603054750718000931036788939174602531072604741509836000230685555945419388688262111297390611459065020845671658347)],92484⟩⟩)
private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h17 : q 17 = (0,5)) (h19 : q 19 = (7,2)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h44 : q 44 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (7,6)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137617 := by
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137617:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,17,19,23,29,35,39,41,44,47,53,55,59} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h17]; exact Option.some.inj ((show seat pins 17 = some (0,5) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,2) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h44]; exact Option.some.inj ((show seat pins 44 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Df9a815f5d58f

namespace TileEight.Pack.D37c755b2f196
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,2560,3360,6784,3840,13867,(-9055),13665,8881,16311,(-11530),97440,(-12991),7040,24277,21357,(-12992),101152,(-9056),20214,19030,14593,(-16128),152736,10315,14284,(-25002),10533,(-9290),217952,(-7242),29776,12982,6369,15638,211680,0,9430,11712,151552,0,161024,0,27601,134976,4928,0,227360,(-9055),31265,11712,28528,0,150368,14933,155104,14411,10294,0,277536,0,10806,36864,29003]
private noncomputable def cols : Array ℤ := #[0,91019,61707,49397,49397,0,0,0,0,49589,28981,19840,19840,29003,49632,0,62389,28981,12288,5120,5120,12288,29024,0,49355,19840,5120,1024,1024,5120,19840,49333,49355,19840,5120,1024,1024,5120,19840,49333,62235,28981,12288,5120,5120,12288,29232,61771,0,50123,29109,19840,19840,29024,49867,90779,0,0,61643,49333,49333,62779,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,some (0,5),none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,some (1,0),none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (7,6),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 19 || !([58] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-12),(-4),#[5],{11,17,23,29,35,41,47,53,59},(1, 18446744073709551583),⟨#[(12, 1237940113144453763380283648)],#[(1, 0),(12, 1237940113144453763380283648)],0⟩,⟨#[(11, 241860742543742981571215616)],#[(1, 0),(11, 241860742543742981571215616)],0⟩⟩,
  ⟨7,48,(-37),(-51),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(13, 160542278931863654866511372288),(13, 632078559892048186907302400),(13, 290229571153434352466178581),(15, 2588743175256802137961546663387),(10, 1058277026358290792710976),(13, 160542278931863654866511372288),(12, 49225574339447404738609569088)],#[(1, 0),(13, 160542278931863654866511372288),(14, 6470058548479921218774388475784669584832698527032146386573824),(15, 4286032216124703220508314556923129424668014778998642113897035477455023051312783097717604133186581),(16, 46594216650906673074245132825211725945808084252103507198537248589103788334884572930560541535419153517378991794935906979794256852475539952),(16, 3623452935312343712092662133595938532878430864563262695544644282801951653128506116558342743594858663858851532087783945854725719174223852785257534088130295066079914770134320),(16, 20068176578807871559880767967330948279299371501423001193602626016707530288603511888035232674248433214533038657491458670112549044124621737955993434908191149182668537035903281987253195933828334033432656311600),(16, 363045260446177253433467762212808126347961101769699498810381986435932740415661400690196253404571394502167313897909921706871822311731229477136591098769390501700443227283944005976769092294441445138264546951155126621678284583663175750113395312)],47514⟩,⟨#[(13, 54066740282499321150337277952),(13, 14369369819865807573073718329344),(13, 11343391296431258961271520403456),(14, 743916139549279389541172371269376),(10, 629820361667741663909397),(13, 54066740282499321150337277952),(12, 74290912123655574262614851584)],#[(1, 0),(13, 54066740282499321150337277952),(14, 585003070785776367866627303932385516798362739332728811445993472),(15, 694564660349169481127212227510396629051177460580755567221485482259734971036877706617895199011340288),(15, 34530021104810559565435984234223234844863779186961969158750028471845958315100030444299539820553275527466710858573566932985762391808),(15, 1459248844431533693392119592973555128192817751217929636025407151275237402675014805660926101987965186868520777484601403046242047985914339983896887987862726828370197),(16, 260744188588290248636005295547693183527128496257624929512049838101820981475393856513806440980089790677431051371218764431373306340726954590761055460163037748208859251683801465736968417568246736697460730636565),(16, 1744571163725189750765996223162485963212789547439735012123454256983816139039866514622506356348473611520538324090417534447713171601853424481164137758393185318987362679378898800283711961985699501698270494821856445722527312628302903252801825045)],39968⟩⟩,
  ⟨8,32,(-26),(-14),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(10, 76075046928897943230464),(12, 53648905105473390025908244480),(12, 43027107493297080048163684539),(12, 56647773283446864331877122939)],#[(1, 0),(10, 76075046928897943230464),(12, 1061742010892215922800021272117887532269213416813322240),(13, 76821395818843497058906467330139235051704649525465862731337065739640699928870487466171),(14, 80589507851645243611546829088976575380980048667934799178968516649108112011533122972052377636767453090746951061606632719414)],5963⟩,⟨#[(10, 25062641045057368773632),(12, 22592407875754330152368842405),(12, 49832075608428013940303351824),(12, 51172420244501456861103824981)],#[(1, 0),(10, 25062641045057368773632),(12, 444985820685080658139389337615196621179266717814859429),(13, 57149155158451468480202625628753502281434251299348381101253094384010197595240529479349),(14, 64661193847357781088631608772610039964175865543588741208555873817806052364743494661517356264203989405025652121894520342282)],4512⟩⟩,
  ⟨9,48,(-33),(-27),#[8,26,62],{17,35,44,53},(2, 319014718988379809496904687268027760639),⟨#[(12, 5384056235944239212074917888),(15, 1147532526514784228787817851723612160),(12, 3627220266290951743015472)],#[(1, 0),(12, 5384056235944239212074917888),(15, 47006975573134020605772323110778992013083746441004818668709451300864),(16, 3998847747322063072260505623392723839574937480003244057434643151716203010472171083827492849494800219834928)],29974⟩,⟨#[(12, 411385297041943231631826944),(15, 6873424532421877869874465230064),(13, 2443938747264650409624719422379)],#[(1, 0),(12, 411385297041943231631826944),(15, 34835469512512997340948243239082904781605474805488592025735744752),(15, 67296955277829956497874524017192084970474651770631148603492766134427494995688494408977527414120603)],21733⟩⟩,
  ⟨10,32,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(11, 128928426423970346588439317),(14, 4888349577029486791596996256514048),(10, 1039148477973169706528539)],#[(1, 0),(11, 128928426423970346588439317),(15, 26784670425779220692072304254380608784857115242080251473040007758613),(15, 1145256749521548331272178459348988990478014508328412528815660238732094883187661483201590939913913904)],16965⟩,⟨#[(10, 352578384863146482750741),(13, 5137909228471945531400925307888),(11, 234575302028102888072194885)],#[(1, 0),(10, 352578384863146482750741),(13, 14548495476894341710384127089730977845561653592940789892357),(13, 59578066142854045022261065287765052163891810293913515376987674350350763570493628393546)],6501⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 160774429697339406307018317824),(10, 1007880521501591126890325),(7, 36220129357340672),(10, 807132196377482496749227),(9, 2757792024334674286315)],#[(1, 0),(13, 160774429697339406307018317824),(14, 92149879646170158694983345727464597488093218142797109807711061),(14, 31240622875840051818807222950300938815822346004364442460947920585303997606195162477979927381),(14, 16790331083394146075204269567039615487711409003018924410972538972806464439286014282023450037440922159910655400635828880896),(14, 6276931144352271408286768400930074001335333383434723826199091605286788738137042027397366409782867769122586454062809701373807368928259934055448679286507)],9723⟩,⟨#[(13, 54298887100367336660436344832),(10, 1008004268034429744404331),(9, 200243551677808323072),(10, 1013224312680925163231088),(8, 16933653259918650326)],#[(1, 0),(13, 54298887100367336660436344832),(14, 87830976137224779235390729963072785586827085597817085052683115),(14, 28503190658394548743241710227700524195368113166955239759833623276153444554527712784430236523),(14, 17688121809047363225703803593865133078095181223738376006659869194401908186870852779611442122621894030932814225712429500123),(14, 6356852981665778702943823545569653134233398961576966084952457908770559314118821521130036492231090108957427274332357779300609629853239439486237450110897)],10049⟩⟩,
  ⟨12,32,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 20438187238916867186130293702656),(11, 206345353019516399410392426),(10, 655893080803163763202539),(9, 3542940582023727874453)],#[(1, 0),(14, 20438187238916867186130293702656),(14, 143577389917484017096466629692980955995579718280320612979688810),(14, 63167490731347222367017215389633464281216975137407562590832229831505588628946795989952530261),(14, 23892188128723723598533958086637822124253507991761816238020969697915220924977402489789978687317828911694258532348874705130)],10784⟩,⟨#[(14, 6810111494730967898648676040704),(11, 170995353917324290471277739),(10, 655893080803163786292758),(10, 963860825423038880640859)],#[(1, 0),(14, 6810111494730967898648676040704),(14, 115755576917546638492006730387868031694137677290413765657707691),(14, 54350406244145178947041734560025293296534964178985276030149562715427028262995251043475048129),(14, 25455755167155154545820157074290467097168452178596954703320973257955903865889984746582794938066811422849882005687561194012)],11003⟩⟩,
  ⟨14,48,(-2),(-16),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(13, 17114733927409212706468071997632),(13, 17114118281928561851941037015232)],#[(1, 0),(13, 17114733927409212706468071997632),(14, 1388466268326521277516097456436478827265279172255406197167882624)],192⟩,⟨#[(13, 58042610765462201839572630),(13, 174141999394897036096231062)],#[(1, 0),(13, 58042610765462201839572630),(14, 3531444477756057228424905878251396815996061743375143611692)],5590⟩⟩,
  ⟨15,64,(-12),(-14),#[14],{29,44,59},(1, 18446744073709535231),⟨#[(14, 81129638716911933709939915105280)],#[(1, 0),(14, 81129638716911933709939915105280)],0⟩,⟨#[(14, 4952969248999848508804575488)],#[(1, 0),(14, 4952969248999848508804575488)],0⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(12, 3628549053545003277179541),(13, 232178110924183669543933904),(13, 232178110924183669543933904)],#[(1, 0),(12, 3628549053545003277179541),(14, 4708478866775531183070518054157986449491979160642523849317),(14, 1492176515407575746862895217526775932315282274497606026875332537310658084360866644195893)],6816⟩,⟨#[(12, 19296217880413046331564335104),(12, 63049993930106043569103962112),(12, 63049993930106048310747856896)],#[(1, 0),(12, 19296217880413046331564335104),(13, 26093454817036206099525197718941630594090432424299999526912),(14, 239209950269780825792041735529456096533325871880528673039368667474024230288918749357509967872)],3259⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 20438187238916867186135930847232),(11, 9812334707237003212904448),(10, 655893080803163763202539)],#[(1, 0),(14, 20438187238916867186135930847232),(14, 12905265146755734818104654511757769849519548197337229988544512),(14, 21755841381669122815934899807390000895975553966693913077376798930230963347236739977817096683)],10816⟩,⟨#[(14, 7127043488781802765805048479744),(11, 3311184036269638131886080),(10, 655893080803163785244181)],#[(1, 0),(14, 7127043488781802765805048479744),(14, 4367885706341737773413671143792830931835301563016363822465024),(14, 19050237838664885665400725469369609717075247256279788101260340210412294948402393825458782741)],10752⟩⟩,
  ⟨18,48,(-7),1,#[],{17,35,53},(1, 0),⟨#[],#[(1, 0)],(-2352)⟩,⟨#[],#[(1, 0)],(-48)⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 160542278931863654866511372288),(11, 9759625826009088807796736),(7, 60613905963038123)],#[(1, 0),(13, 160542278931863654866511372288),(13, 789850288292535195219856416064886198592210735234774114304),(14, 7493481002707260426767434375367338299339493694516720403467939134779326431003990044392816683)],8080⟩,⟨#[(13, 56542620361070081700135526400),(11, 3256851085521449749096448),(8, 10778521925632491648)],#[(1, 0),(13, 56542620361070081700135526400),(13, 268738190071902087626953289166633433088764635229470679040),(13, 2927027620548860594332827205265274526261878386101521788055433890684514985795060850816)],8037⟩⟩,
  ⟨20,64,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(15, 1901611307118014937934709412864)],#[(1, 0),(15, 1901611307118014937934709412864)],(-1600)⟩,⟨#[(12, 59428376030911751337508080640)],#[(1, 0),(12, 59428376030911751337508080640)],(-64)⟩⟩,
  ⟨21,96,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(13, 13616062413205480622432480002048),(13, 13616062413198562049840927211520)],#[(1, 0),(13, 13616062413205480622432480002048),(14, 1104627043316764260376110073533471959927700858327201893214060544)],3099⟩,⟨#[(13, 1995338258042024891),(13, 16345810587564704756667)],#[(1, 0),(13, 1995338258042024891),(14, 165756094635623855427022666888368715549710567838951286)],347⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 75657472889698094743552),(10, 857577963059681511998102)],#[(1, 0),(10, 75657472889698094743552),(11, 18049471105410129622942763078142531023684767756950)],726⟩,⟨#[(10, 51184383317420519260160),(10, 856395953931003956144810)],#[(1, 0),(10, 51184383317420519260160),(11, 17550157295129971007624873684307270111702030439082)],725⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 20456757850774109628725557280768),(12, 69124515306001301848614981632)],#[(1, 0),(14, 20456757850774109628725557280768),(14, 365354261113819764747933970315236961737006017990230191768420352)],11690⟩,⟨#[(14, 7141900280521189067569980686336),(12, 437987550949722103977652224)],#[(1, 0),(14, 7141900280521189067569980686336),(14, 4473033865498394484883262677853991757375363455815677234036736)],11606⟩⟩,
  ⟨24,64,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 9723394293822850090838016),(11, 193475354806918330562424085)],#[(1, 0),(11, 9723394293822850090838016),(12, 503031379909809163432442230835978057288211266013144341)],1365⟩,⟨#[(11, 47270593472065831688443),(11, 193475354810966509126102523)],#[(1, 0),(11, 47270593472065831688443),(12, 479080294310489846035425063092867925905396637892044534)],1531⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 100891969443148883951616),(10, 1184847486336479561014166)],#[(1, 0),(10, 100891969443148883951616),(11, 24861951293452103916741105316540866131600540742550)],1003⟩,⟨#[(10, 100891657521549763040256),(10, 1109141736783701611097963)],#[(1, 0),(10, 100891657521549763040256),(11, 23399734175409660520654683544044052466215003095915)],960⟩⟩,
  ⟨27,144,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(15, 713140511264460646160101568064)],#[(1, 0),(15, 713140511264460646160101568064)],0⟩,⟨#[(15, 841169917767384398173057448700543552)],#[(1, 0),(15, 841169917767384398173057448700543552)],0⟩⟩,
  ⟨28,96,0,(-2),#[27],{55},(1, 18446744073575333887),⟨#[(15, 763284751850407572046615061987328000)],#[(1, 0),(15, 763284751850407572046615061987328000)],0⟩,⟨#[(14, 4381186172648457574102113793868160)],#[(1, 0),(14, 4381186172648457574102113793868160)],0⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(13, 1950570744482625888681637301),(12, 46023556491644216393617683542)],#[(1, 0),(13, 1950570744482625888681637301),(14, 238985744098138803609752196227798232672158184103621818199497227)],7936⟩,⟨#[(13, 53950388629791574927956590592),(11, 177368195535744101694463104)],#[(1, 0),(13, 53950388629791574927956590592),(14, 119964630607344807958271237261397803005179260507452983924130944)],7957⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(13, 1718431012083102341761774197),(12, 53452708032204968923453503638)],#[(1, 0),(13, 1718431012083102341761774197),(14, 277549903127476124496468633719069691492054577999914147599538955)],7488⟩,⟨#[(13, 53718260297479888924949692416),(12, 43742615823695994290862864576)],#[(1, 0),(13, 53718260297479888924949692416),(14, 229238379470545152984779470856621622314254258018209882473400512)],7509⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(13, 10209145036075474278887106543616),(13, 10209145036073046838687953846272)],#[(1, 0),(13, 10209145036075474278887106543616),(14, 828223106544253573496452609818124945955856215301886271939411968)],4123⟩,⟨#[(13, 113067258062112003799831787),(13, 112764989709216049636750571)],#[(1, 0),(13, 113067258062112003799831787),(14, 2292944853019508748069488366404887104338945144708442646998)],5355⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-12),(-4),#[5],{11,17,23,29,35,41,47,53,59},(1, 18446744073709551583),⟨#[(12, 1237940113144453763380283648)],#[(1, 0),(12, 1237940113144453763380283648)],0⟩,⟨#[(11, 241860742543742981571215616)],#[(1, 0),(11, 241860742543742981571215616)],0⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h17 : q 17 = (0,5)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h44 : q 44 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (7,6)) (h59 : q 59 = (0,0)) (m19 : ([58] : List ℕ).contains (ix (q 19)) = false) :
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
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,17,23,29,35,39,41,44,47,53,55,59} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h17]; exact Option.some.inj ((show seat pins 17 = some (0,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h44]; exact Option.some.inj ((show seat pins 44 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e19 : i = 19
    · subst i; unfold more; rw [m19]; decide +kernel
    simp [more,e19]
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D37c755b2f196

namespace TileEight.Pack.D946caabece73
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[247561,257801,261001,273561,195375,302208,211119,299696,283774,313116,201391,389760,195375,282519,264064,321545,195375,368430,211119,320378,344108,308105,182831,610944,280214,308749,148509,271455,208687,871808,217903,364191,299292,273199,305352,846720,247561,284847,296348,606208,247561,644096,247561,360426,539904,267055,247561,909440,211119,369473,296348,362735,247561,601472,307593,620416,305910,287498,247561,1110144,247561,290570,407351,362372]
private noncomputable def cols : Array ℤ := #[0,112868,(-2844),(-49948),(-49948),(-1991),0,0,0,(-49436),(-131849),(-168201),(-168201),(-131849),(-48905),0,(-2844),(-131584),(-198409),(-227081),(-227081),(-198409),(-131849),0,(-49948),(-168201),(-227081),(-243465),(-243465),(-227081),(-168201),(-49948),(-49948),(-168201),(-227081),(-243465),(-243465),(-227081),(-168201),(-49948),(-1552),(-131849),(-198409),(-227081),(-227081),(-198409),(-131849),1489,0,(-49395),(-131849),(-168201),(-168201),(-131849),(-48687),115484,0,0,(-853),(-49948),(-49948),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,some (1,0),none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (7,6),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 17 || !([5] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[0,4,12],#[13],#[2,5,14],#[15],#[0,1,6,16],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[],#[],#[],#[],#[0,7,18],#[],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[],#[1,7],#[],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨4,64,(-64),(-56),#[3,7,15,19,27,31,43,51,63],{11,23,35,39,47,55,59},(4, 62238247965057403618151970195548813606125530739376294681672174449125108550041),⟨#[(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004)],#[(1, 0),(11, 20975980622747457112004),(12, 25954325526135982012894044567927342713587815075720),(13, 526287733868342886187680846359285471156333996750122982309641260090148168583747404),(13, 1303025315880780303119870022725700710486778265158285170502344010660005182704593023532329997649452053770968848),(14, 55417801430000087135266867547607209507772187249657869125938883483499049336509595018958916985846250184526389348787906378485959258569511671450969812),(14, 17562602311517110027426347182211572655109051160912207993546095682106156521274880574352469351020212432787485222215630248440621590127466184773430082183541248904929944754257342104),(14, 5565810840441088412703797936755978406074376192266022253217857204372195882956936223095295801238545416169296139783288884376629769007464006059672149539698293266306596215213321748376494496443542157303227627100),(14, 1763875863160482916993687336497620944465566963393684477535671427774878380167986607161084314851556329388145674099910973960689734063888141302137991172344361025655581968277132401050119726258550247817213620187120959658865575339525859786272),(15, 2577750116671897314126456040379740080381758740279848107580296423821349218765941298625655575700704436083515481461582376216657238894951212533695198695174680877344850135539910708117821033634817687710150302618909766759435915801258925337590245756831821247421696410473319881027231401919972)],8832⟩,⟨#[(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004)],#[(1, 0),(11, 20975980622747457112004),(12, 25954325526135982012894044567927342713587815075720),(13, 526287733868342886187680846359285471156333996750122982309641260090148168583747404),(13, 1303025315880780303119870022725700710486778265158285170502344010660005182704593023532329997649452053770968848),(14, 55417801430000087135266867547607209507772187249657869125938883483499049336509595018958916985846250184526389348787906378485959258569511671450969812),(14, 17562602311517110027426347182211572655109051160912207993546095682106156521274880574352469351020212432787485222215630248440621590127466184773430082183541248904929944754257342104),(14, 5565810840441088412703797936755978406074376192266022253217857204372195882956936223095295801238545416169296139783288884376629769007464006059672149539698293266306596215213321748376494496443542157303227627100),(14, 1763875863160482916993687336497620944465566963393684477535671427774878380167986607161084314851556329388145674099910973960689734063888141302137991172344361025655581968277132401050119726258550247817213620187120959658865575339525859786272),(15, 2577750116671897314126456040379740080381758740279848107580296423821349218765941298625655575700704436083515481461582376216657238894951212533695198695174680877344850135539910708117821033634817687710150302618909766759435915801258925337590245756831821247421696410473319881027231401919972)],9968⟩⟩,
  ⟨5,128,(-66),(-56),#[4,9,14,19,24,34,49,54],{29,39,44,59},(4, 61755780926463325066702045952228514789978202051113094109316281303194543360136),⟨#[(16, 2554119104647056689875030857547776),(10, 763406974985852118106112),(16, 175756859893401506415145349508270718976),(17, 45654669885939775824633262224367460810752),(12, 12525111527980814566539919360),(12, 49529693781811160943488403968),(12, 34129054621529253125801642212),(1, 0)],#[(1, 0),(16, 2554119104647056689875030857547776),(16, 17429653044623772977755611295228408928978457180968774798531416736727040),(17, 10126771512910622762920548107020617486751195825532465487864808486534944268631577882120702628311668324174684356608),(18, 5404421137684813327252904509459236126886452997873552544438033924348690925022622638003016233791424493062880520655831955019009837959200316860028960177260855296),(18, 462640029083881186112699537586887790413320242568419873485567716936534887562396961989541390259706304052040064992702734926371975752423289141019452649822345343992597419367225661614583178161982537728),(18, 40327388541452364164779543167953533907842214198279447721766119847505629446845281004223648895815288880928119823997469920235464439152838687903372263231405691211451049411173005322362464349918007486838722486140514678935538434935140649472),(18, 3487554390378684684193748496494360913214622187439153155902614573672322690154858027922938469871725538564463934010755085429983572517920340761236458104843348972729084851316165363578406807314898977172294419221164459687729304906006106018463103572948293537992948238379510928100),(18, 296688315680892360456425887089434422495298088345267852734366531595095676061782606336541662383810335304903726444533715825017312090314448593818446208407248280681524980743295899744343814469242480697555246471184634111684941809925242145058307413728896851971511830913277046034039909817655562179455402873360342061796)],145516⟩,⟨#[(16, 2554119104647056689875030857547776),(11, 74192147152114805638656),(16, 235131600831153569936806742360275484672),(14, 634142228583515484078338474872180),(13, 8875715118041013474207136063488),(12, 49101540399271317497523907050),(13, 9577472275647646667345298985244),(10, 605053782641925842534912)],#[(1, 0),(16, 2554119104647056689875030857547776),(16, 13261744603478960458512862201960717385649262218881026197804557338112),(17, 13294098918394369606606326390116986371213612801774232626686248441595197555284505001525517186941700366696812512768),(17, 9225860887248483102638690149850426694518355518432823763252667038367681452773981060832144749444598065558103509739739744866824319873073195570811769716),(17, 6596385577759546894809842938111618177552773366711990442164260686912734267448050200325709940118203533052998801820693606297411557753447647952665994287318650971193855171706780681276363636),(17, 4602781944324408241232676056296615385500966838137075580024448797481675880288109808910243621724176610007634319644190800892634023459073126798204754384818983131758742197226148242759607948281588947329410018568417935413878110),(17, 3280625560467520341607021894382105556992932844102009056330224207196945811191659685588629176804518196923398612518727424652429326958794646478735351449992575102089044270232578969918228866724631255870020694524101897202322248674501038622220129668581460624158330),(17, 2199840446056129559342059243458874243135976383327651493761901885695032918980734855331799817398637336516103732311892563523843100551573909146100680007086111158532341415547303463079254243905341639125388371206080725522260985864359362685003238267713864570525315445416719546094709113348894428639354)],109102⟩⟩,
  ⟨6,64,(-12),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(11, 76268397136348637036544),(14, 3916313793996601881681381411711804)],#[(1, 0),(11, 76268397136348637036544),(14, 1241140423873809481392053668855445436009123615449526935214828348)],12101⟩,⟨#[(12, 13344237617296050402361344),(13, 17771403212598346410661196599808)],#[(1, 0),(12, 13344237617296050402361344),(14, 720873462397718106651583582025926796340263023750542838279967232)],7177⟩⟩,
  ⟨7,192,(-37),(-51),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(15, 34204089171379253648075112480768),(15, 10438676626672699986143470642694),(13, 7238262160456527802520157313536),(17, 140097624629640901222446945259058850),(12, 49527079361667082279108741632),(15, 34204089171379253648075112480768),(14, 2547271569682197947755195668722021)],#[(1, 0),(15, 34204089171379253648075112480768),(16, 11366137715697388722161373938782610874039031860832621518582386484742),(16, 409238627533138045548817440143435344980944367901000003878446604221677325532070614711702764969663004901382),(18, 153096036036778786293650904749590396124259284680299440821628022726968891715428264333320919582897344821785619318420968629035690899450698256878112364050118312),(18, 24430115432247935004251232291073858412497154724091206863705664566180450326619760637550502787267447945228124526563297505739370997507335753573215157467198817863267759928482352417183724063849578664),(18, 2078284375859268349173355500059988355601573134739565627142074982635175904157969343173128550778678632196008940682850720629466051620325560663352261967306355916625778680739593717546651637888397193716821134190118305157078995039549784232),(18, 435951232201663286281915060374060938889200519834893388822391869866322508193984942900432794831335090700029779113015571324412193595951579440437184536940657404306204150948096095152330275803075696030997197634818934547252618330895985508462432411959714616485088510951325053453)],198951⟩,⟨#[(15, 34204089171379253648075112480768),(15, 726172989465283707372297037723729920),(14, 2758576076218466683679999923322880),(16, 1595609172061954746549166494940188),(12, 49104045049758942629535328746),(15, 34204089171379253648075112480768),(14, 3624117351970726832879259162247168)],#[(1, 0),(15, 34204089171379253648075112480768),(16, 482628735530088114578431302597983117680341389125521195846879484381560832),(16, 3724391398991088916993315066778762590009238728637425355861817176750692172823912568728973914118735866429440),(17, 5190963243039534114740178612238409432594459286053992396932763159230186090638533890206870500114887592730427577989302820755325681417721267818029284380),(17, 3779097798343569829498337761957253065452466847021671058577117417564151295371469504507932469795409247002996573399131966537130344084522088616743459424189401943185629446926456314732643846),(17, 2511641296221279782592222882392558734695781529235668654635358293111056467992937430972300077368916306354695111421229045190111514682684304108919412848633886458993625510474818917673916084921803293570379337781267071783831046),(18, 1308427303565389497770841908820921136436866497536745107009014655646169131287694508714804078106811419329335144215633661744282794421366926859997816189378963397129114216530716555891001794216290684272087209352296120470313616193995784925753173036752434709265902644081529226758)],136367⟩⟩,
  ⟨8,128,(-26),(-14),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(13, 4930760930244538384320703758336),(15, 791320739236818936092883110888210432),(14, 3879543625957217212734825463551782),(14, 4023738882281347086311387295652077)],#[(1, 0),(13, 4930760930244538384320703758336),(15, 35376249858235620466434206769060305392246681167351416640677234081792),(16, 4722998627012371274191490598530372744801467832206129756634075778709500324488347038730900771362564722792230),(16, 33751296186963991792391316435691846938203794899198413005997553038649103694514313049561081698582762474357074974861757535423729906793378426899)],38072⟩,⟨#[(12, 50636262373866253603696656384),(14, 227815155649335540410184460744),(14, 3263419029427011567372862530519780),(14, 3191158534783273644712659811500544)],#[(1, 0),(12, 50636262373866253603696656384),(14, 262923044511364962486176567316790949691182891308677105396050376),(15, 862054566223645646964195316977895490263816013120399556213070174131128099190247441287127581998754988),(16, 16705319918497620370586408518674683101632867256662812631485412431154799032217421683012812965419917893839599702971128715998496441864632741548)],21790⟩⟩,
  ⟨9,192,(-33),(-37),#[8,17,26,62],{35,44,53},(3, 3488835562748400692399802603523903274129687244588459378980),⟨#[(13, 1387105848603493953464803328),(12, 66887451961009683659476584616),(17, 73709577298464217813433935907477193228288),(13, 6481394843394443853349662102544)],#[(1, 0),(13, 1387105848603493953464803328),(14, 347348815756205900605629614762889757065860509324107653071587496),(17, 33573563348368038073125002787220935049529680896569415347716959052855423942406239307487879148820334467443747457192),(17, 22824065053368980371154957660875538821391466369440931298086473710251412281319473257401443961118204358125543009203988019442196569457954540044399156408)],123994⟩,⟨#[(13, 1392848947222938237717954560),(14, 2022313341548229987370713638517899),(17, 121924384383716874157468917858122496),(14, 517837165788916873006173374130688)],#[(1, 0),(13, 1392848947222938237717954560),(15, 10500516429525223532923092173032818662817788505713694741607117798539),(17, 1873324424940385583482629882177677159371171089718008211183581286887893010896452454240197162862006694336638711691),(17, 1563848638445163171333215402683094011633959484888484317181864127215641739520784208639411216833745371502751776525929816107974749299322330153309413771)],92973⟩⟩,
  ⟨10,128,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(12, 56840447773333342912205819392),(14, 2729985460579895809541050355155456),(11, 77371270913446046838568070)],#[(1, 0),(12, 56840447773333342912205819392),(14, 1160276694851950759064451751709237251549055904834350138792087552),(14, 384003724680623644341555786380046610892411535390660793269550745807738467026691754224330577030)],12198⟩,⟨#[(12, 39616499108915548427571429888),(12, 29717816859382506959153397760),(12, 39616499108771433239493476864)],#[(1, 0),(12, 39616499108915548427571429888),(13, 21972538315234284950002932865792945373978047812116368327168),(13, 85487866904338004529283355730977101759738798876145725310524416448083223543698201510912)],2560⟩⟩,
  ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 38007186046999335473111354474496),(12, 44574303895659668976614508800),(10, 886308688417174323200),(11, 290986668400871757228017541),(1, 0)],#[(1, 0),(15, 38007186046999335473111354474496),(16, 62129294802593413416980808791392568680476715644478746603173859960883456),(16, 322593742226490610721483602342045049509388196866747786194040888799539882680893052426144633952028752414976),(16, 3074188368497062515457999603148098383124041092919125059147868087288175582630991544463511477280165868531599835071987404311036730534653988997),(16, 15962098608291604756021468658889403018669763404442273245448800620798273267372734684578409267538740550539550581322335053863546950825595929013247950657307425058848004577038469)],36146⟩,⟨#[(15, 38007176375592778555803078918144),(12, 49896085078643883239865924371),(11, 111989503230152344037376),(10, 1168746178630657569194973),(11, 157613703750614888000560147)],#[(1, 0),(15, 38007176375592778555803078918144),(16, 69543393264617446466571005035505638449306871376786895109082808254991123),(16, 361089942412481678227050208172981304036600262915405199037710000158082996874038994309492824547228876016403),(16, 2593740640813886940410715669134751829916644806357400875768990335771129858848805564204224753326279107517464087478250940398548139096592420592),(16, 17403774253456138110663518986667953305412909982709919440753057679714494074714189582047533829755966576882963757191297945157635550574602680111065674003718073747397669553181443)],37277⟩⟩,
  ⟨12,128,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-1152)⟩,⟨#[],#[(1, 0)],(-3200)⟩⟩,
  ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2554119104647056689875030857547776),(12, 63711434337610795102463974621),(1, 0),(11, 232138736914619145465628160)],#[(1, 0),(16, 2554119104647056689875030857547776),(16, 88793720801828065652005836128775449615563486792546475042844544424611037),(16, 461043357576950441065968329688758073296496514125623715503583955616597080084869208342444700932879392836829),(16, 3510315293255743606341579727931258637729592196595462445903640742737794894011652352509457768385104215541993839503268505190350377925976134365)],38602⟩,⟨#[(16, 2554119104647056689875030857547776),(12, 66052486130763211201034009942),(12, 14420904741554642774577152),(11, 232227149528862252962153984)],#[(1, 0),(16, 2554119104647056689875030857547776),(16, 92055924125825692933299480709379602212116863637315680718173976794434902),(16, 477981685697489649234241959118063240625801257567867353638798390412083895143705209019791823499762331749718),(16, 3598264121144851468039494232978003778959185915866752452519766602291501766222104201432748820779360215950689914417665331118833341762449380182)],41776⟩⟩,
  ⟨14,192,(-2),(-16),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(15, 1121557965359751442131082463462556416),(15, 1121559890356512530897409931600724736)],#[(1, 0),(15, 1121557965359751442131082463462556416),(16, 1490796483306822769190741702561572923373277976889036006574635378035131904)],768⟩,⟨#[(15, 950854013248285335832854810140),(15, 2852445976699836352327983189532)],#[(1, 0),(15, 950854013248285335832854810140),(16, 947849192562614889371115066889078521982402803606057528819331931192)],19228⟩⟩,
  ⟨15,256,(-12),(-14),#[14],{29,44,59},(1, 18446744073709535231),⟨#[(16, 5316911984377679091358478186131263488)],#[(1, 0),(16, 5316911984377679091358478186131263488)],0⟩,⟨#[(16, 81134590344773628396167835468800)],#[(1, 0),(16, 81134590344773628396167835468800)],0⟩⟩,
  ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(15, 2627104995570748342980282633513),(15, 2628342973390182582369091834079),(15, 2627087463093491861310460121311)],#[(1, 0),(15, 2627104995570748342980282633513),(16, 873384154042589991598928306766706684926512341163882053384598822408),(16, 4534869799329437987464073949060892896901584453361583767703146205504330527313596076341820830443695847)],21802⟩,⟨#[(14, 4020702322613131956512987344273408),(14, 4472516752988755128418837431582720),(14, 4472516752988873879333811936821248)],#[(1, 0),(14, 4020702322613131956512987344273408),(15, 44099150920621905483292608882143832618191739902491610512954679623680),(16, 5726971666675973319361355617631739918583596045972365418616839821379082437814564418486694046224749086900224)],14112⟩⟩,
  ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2554119104647056689875030857547776),(13, 2315677849229780359174791168),(12, 14420904741554642774577152)],#[(1, 0),(16, 2554119104647056689875030857547776),(16, 13261783051364617574824242684340131220655257016089727738116863492096),(16, 68859114476925386943410177843189486346322915963138561268741834645129100674452255372670401842168791040)],43975⟩,⟨#[(16, 2554119104647056689875030857547776),(13, 2315677849230061834151501824),(1, 0)],#[(1, 0),(16, 2554119104647056689875030857547776),(16, 13261783051364617574824242684340131220655257016089727738116863492096),(16, 68859114476170924425578763000461324838484271265773006448390766827908769713295651256205787607195254784)],40922⟩⟩,
  ⟨18,192,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(14, 2920756116422057817850553076556800)],#[(1, 0),(14, 2920756116422057817850553076556800)],(-192)⟩,⟨#[(14, 1460363202023863126407436214221824)],#[(1, 0),(14, 1460363202023863126407436214221824)],(-192)⟩⟩,
  ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 34204089171379253648075112480768),(13, 1541870868122262185877282816),(5, 673894204019)],#[(1, 0),(15, 34204089171379253648075112480768),(15, 1387490510885806433251999089198639465334608524933962698059055104),(15, 1324564309168701135780478685279968180590133672964180764570529615465111012347771960018327776002067)],32173⟩,⟨#[(15, 34205327149198623847997226024960),(13, 1541870868122262185877282816),(5, 673256689267)],#[(1, 0),(15, 34205327149198623847997226024960),(15, 1387540729232231837043684472943948994754603725466987801970409472),(15, 1324566346266844772013276159703269605758857734810438391005633861964645435528607271307648989954067)],32174⟩⟩,
  ⟨20,256,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(17, 31154335755600203550461857684869120)],#[(1, 0),(17, 31154335755600203550461857684869120)],(-6400)⟩,⟨#[(14, 3894341488562743757134070768742400)],#[(1, 0),(14, 3894341488562743757134070768742400)],(-256)⟩⟩,
  ⟨21,384,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(13, 19344979508902817899903587323888),(14, 2920726404047726239301599359668208)],#[(1, 0),(13, 19344979508902817899903587323888),(15, 28021914184955723080652277361206184394319260845855469935122545909728)],3696⟩,⟨#[(15, 214631205498620600488945054889003008),(15, 214632261493699539797422002826921984)],#[(1, 0),(15, 214631205498620600488945054889003008),(16, 285293596022937198216589962138427221018466016768147923463810868578390016)],4907⟩⟩,
  ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 6045810338370556485697536),(12, 44570678593291674331310459136)],#[(1, 0),(12, 6045810338370556485697536),(13, 14126161075860274778578028778310237363565575284564372228352)],2304⟩,⟨#[(12, 4956507611917065277039181824),(12, 49523647971472772833474590976)],#[(1, 0),(12, 4956507611917065277039181824),(13, 17264697772839448939366271938212148126561627760704587041024)],2560⟩⟩,
  ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2797514209704411686856891197921261),(14, 2509205066262114408484572468297728)],#[(1, 0),(16, 2797514209704411686856891197921261),(16, 213459680202666192401431958316530964839111352134143532861203763265443821)],46810⟩,⟨#[(16, 2797514209704411686856891248214016),(14, 207635104385143088999208550400)],#[(1, 0),(16, 2797514209704411686856891248214016),(16, 14525569124962214735113332036391708743625569409766705412949200928768)],46811⟩⟩,
  ⟨24,256,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-1024)⟩⟩,
  ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(14, 49523646753951636697995379334),(14, 2391519303460855616693636318633984)],#[(1, 0),(14, 49523646753951636697995379334),(15, 12417484900078223969903504359412270202954544469165468173995245511302)],8192⟩,⟨#[(14, 49523646753953136487469944320),(14, 1568446918135220329376392888541525)],#[(1, 0),(14, 49523646753953136487469944320),(15, 8143979147669385105266742933963979384929148056603127054073212874581)],8533⟩⟩,
  ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 7255581527894790307315712),(12, 63704182552653415025449876701)],#[(1, 0),(12, 7255581527894790307315712),(13, 20189645212445603160297296095276873140092760476629375626461)],3293⟩,⟨#[(12, 3373796278975941941657600),(12, 63704182552653415025456790749)],#[(1, 0),(12, 3373796278975941941657600),(13, 20189030119020509527171529219663436864682423259414111431901)],3293⟩⟩,
  ⟨27,576,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(17, 11683024464554946326849750915201280)],#[(1, 0),(17, 11683024464554946326849750915201280)],0⟩,⟨#[(17, 55126035509316436710585263746774298790144)],#[(1, 0),(17, 55126035509316436710585263746774298790144)],0⟩⟩,
  ⟨28,384,0,(-2),#[27],{55},(1, 18446744073575333887),⟨#[(17, 50021788322893850310536510943103404736512)],#[(1, 0),(17, 50021788322893850310536510943103404736512)],0⟩,⟨#[(16, 287116289480693192250154507520647890432)],#[(1, 0),(16, 287116289480693192250154507520647890432)],0⟩⟩,
  ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(16, 2067336322389814581080677275228141),(14, 3407583466929120962466091219555859)],#[(1, 0),(16, 2067336322389814581080677275228141),(16, 289888503972838465763579644097740751905698737130733268612315133471911424)],33261⟩,⟨#[(16, 2067335703419794938388340802387968),(13, 13990888971219808042431820076562)],#[(1, 0),(16, 2067335703419794938388340802387968),(16, 152336757200732900510667323173896457409594792552039943949219596249011730)],33261⟩⟩,
  ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(15, 28499632459379276625304775740141),(14, 3569847695820722922282426124215059)],#[(1, 0),(15, 28499632459379276625304775740141),(16, 303690943529040244685526022610955457630270477579434679443685245003525632)],30445⟩,⟨#[(15, 28499632459379276625579653627904),(14, 2845385377488058364423402948666130)],#[(1, 0),(15, 28499632459379276625579653627904),(16, 242059565027729699519928788374203053743224514740735685657635708102189842)],30445⟩⟩,
  ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 4701329580832681239599268963025342),(14, 4560026155406306557056359833010176)],#[(1, 0),(14, 4701329580832681239599268963025342),(15, 48086424048803289405138916146716845160817166777813903958757806637502)],14834⟩,⟨#[(15, 2535463128261467297915324555407),(15, 2535540124074321752085848285327)],#[(1, 0),(15, 2535463128261467297915324555407),(16, 842538030541731254563145662067296597297282706760450113552120004894)],24719⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨4,64,(-64),(-56),#[3,7,15,19,27,31,43,51,63],{11,23,35,39,47,55,59},(4, 62238247965057403618151970195548813606125530739376294681672174449125108550041),⟨#[(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004)],#[(1, 0),(11, 20975980622747457112004),(12, 25954325526135982012894044567927342713587815075720),(13, 526287733868342886187680846359285471156333996750122982309641260090148168583747404),(13, 1303025315880780303119870022725700710486778265158285170502344010660005182704593023532329997649452053770968848),(14, 55417801430000087135266867547607209507772187249657869125938883483499049336509595018958916985846250184526389348787906378485959258569511671450969812),(14, 17562602311517110027426347182211572655109051160912207993546095682106156521274880574352469351020212432787485222215630248440621590127466184773430082183541248904929944754257342104),(14, 5565810840441088412703797936755978406074376192266022253217857204372195882956936223095295801238545416169296139783288884376629769007464006059672149539698293266306596215213321748376494496443542157303227627100),(14, 1763875863160482916993687336497620944465566963393684477535671427774878380167986607161084314851556329388145674099910973960689734063888141302137991172344361025655581968277132401050119726258550247817213620187120959658865575339525859786272),(15, 2577750116671897314126456040379740080381758740279848107580296423821349218765941298625655575700704436083515481461582376216657238894951212533695198695174680877344850135539910708117821033634817687710150302618909766759435915801258925337590245756831821247421696410473319881027231401919972)],8832⟩,⟨#[(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004),(11, 20975980622747457112004)],#[(1, 0),(11, 20975980622747457112004),(12, 25954325526135982012894044567927342713587815075720),(13, 526287733868342886187680846359285471156333996750122982309641260090148168583747404),(13, 1303025315880780303119870022725700710486778265158285170502344010660005182704593023532329997649452053770968848),(14, 55417801430000087135266867547607209507772187249657869125938883483499049336509595018958916985846250184526389348787906378485959258569511671450969812),(14, 17562602311517110027426347182211572655109051160912207993546095682106156521274880574352469351020212432787485222215630248440621590127466184773430082183541248904929944754257342104),(14, 5565810840441088412703797936755978406074376192266022253217857204372195882956936223095295801238545416169296139783288884376629769007464006059672149539698293266306596215213321748376494496443542157303227627100),(14, 1763875863160482916993687336497620944465566963393684477535671427774878380167986607161084314851556329388145674099910973960689734063888141302137991172344361025655581968277132401050119726258550247817213620187120959658865575339525859786272),(15, 2577750116671897314126456040379740080381758740279848107580296423821349218765941298625655575700704436083515481461582376216657238894951212533695198695174680877344850135539910708117821033634817687710150302618909766759435915801258925337590245756831821247421696410473319881027231401919972)],9968⟩⟩)
private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h44 : q 44 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (7,6)) (h59 : q 59 = (0,0)) (m17 : ([5] : List ℕ).contains (ix (q 17)) = false) :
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137611:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,44,47,53,55,59} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h44]; exact Option.some.inj ((show seat pins 44 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e17 : i = 17
    · subst i; unfold more; rw [m17]; decide +kernel
    simp [more,e17]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D946caabece73

namespace TileEight.Pack.D760f487ddc2e
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[182315,187435,189035,177113,157725,210314,165391,210336,201201,206555,160604,194880,157726,204602,189143,214860,157726,202304,165295,207872,222136,211149,151525,305472,198203,212159,129905,192692,164536,435904,168736,230437,208535,196243,210720,423360,182315,203068,207202,303104,182315,322048,182315,230156,269952,194144,182315,454720,165391,232000,207236,231166,182315,300736,211448,310208,210539,202817,182315,555072,182315,203945,247721,231757]
private noncomputable def cols : Array ℤ := #[0,0,(-60658),(-84960),(-84926),0,0,0,0,(-84915),(-124884),(-142910),(-142910),(-124756),(-84589),0,(-59521),(-124859),(-158082),(-172075),(-172075),(-157980),(-124521),0,(-84788),(-142910),(-172075),(-180267),(-180267),(-172075),(-142740),(-84484),(-84708),(-142910),(-172075),(-180267),(-180267),(-172075),(-142740),(-84404),(-59792),(-124618),(-157841),(-172075),(-172075),(-157739),(-124105),(-59488),0,(-82753),(-124362),(-142740),(-142705),(-124273),(-83569),(-406),0,0,(-59653),(-84036),(-83915),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,some (0,5),none,some (7,5),none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,some (1,0),none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (0,1),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,false,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[0,4,12],#[13],#[],#[15],#[],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[],#[],#[],#[],#[0,7,18],#[],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[],#[1,7],#[],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨4,32,(-64),(-56),#[3,7,15,27,31,43,51,63],{11,19,23,35,39,47,55,59},(4, 54518775349236323923247237861636286415907531761666924199056670792255049042056),⟨#[(14, 184772493329498794331681489820),(10, 753924330590204399362048),(14, 2638141454193740453764841574318080),(14, 4901350037120840016638009183666176),(12, 58290302730273315185203182063),(10, 810649727159872868872707),(9, 4470542252612522202474),(12, 40511763158542182995580470860)],#[(1, 0),(14, 184772493329498794331681489820),(14, 64139122836488665643717230944794514829156750748113670470796188),(15, 598247584081139606941350650503768539758992039155759386140900270786142410032566245739213329172071324),(16, 17754866374289239736839468427085739766515342020903063023600578120129764903113597186898104949913373723258055722584731210211220781737629582236),(16, 103559659194471480234808400609934731626458103658694912009441424777609922496053304660415770018439092338420729987206782332364921386348799387440491414721720741547388149420330379),(16, 551155234030783579511989134667829338420115176013731080284860968747171724817374858087106583226963059676965324611689637044384257085903988802329154807073536459731618306703473868878785670875630219901870539542414),(16, 2911007321290645212966322639284170254476696636665319744571702234843497595820044965070967907468347941224189906743135098093880421356062116061911614069824820634275389989033769440881562748415318828317830257670597352097237376424284626675347886328),(16, 16221079797981255759775502197770071884767627171854745294441801269981206193987006749822174595369859794720627995063398116878103055531100098004619827811148642033021815980829027008699208117507694731725559495707370292871619345450560699643615140830403727678074550518356915387504452)],40213⟩,⟨#[(14, 176107719366294310082105475376),(10, 431337169379687171078321),(14, 1307719798535824264284439279283461),(15, 1288662065247419437536270502230032384),(15, 672301235392367306590803031623745834),(14, 3262805852848239643970928205064355),(14, 3240303217126937641298229439932508),(15, 660252987673842117342681478303662080)],#[(1, 0),(14, 176107719366294310082105475376),(14, 36716322478758805376374440369162362327635333306558149941707233),(15, 299800125109471043088917797780302947444883566544391008848743851841715634949622813916729599724105446),(16, 26354221569068431170433156075949775212043539228428109901781165962135046500676134907402034295101424092847215330944480628860885248267821002470),(17, 6850781805984924447483412012007523562463146105950317408193234695263689484279671774437209249909646604521041605249208812016880843933536456437786549980529382206259895098404522025966399504),(17, 5440376629713508109421390750603047872460788583931691866512448741797440068053256005080320586761198088056185944524960418800035652715712535271179298738938600057690698299847037629592262696427813680569266350463939854514952371),(17, 4201363237110471406264156825873466143691251158303556623037456856863098661700932758698774942788650571236769404054212516059202755179804700052273677320447318897293501156783723011861515599468212643619897564878504117148759770270835778474023670717569080048664847),(17, 3411878337118838968468586634300248247508119392942103559633944475850264534938779110448080156209313687433882183548206906194640654160351062235424644054602711359980628513940379528616880127206777765084828922949629970970640916031254545431887809587157533039959565617007154992226751236611683229303055)],106923⟩⟩,
  ⟨5,64,(-52),(-46),#[4,9,14,24,34,49,54],{19,29,39,44,59},(3, 6277101729540317402589001245210855292116642220626151444479),⟨#[(15, 19431324901033199246865319396252),(12, 46569508457134301987619511193),(15, 689461528697563785688906795262345216),(11, 70645704879955035978659),(12, 40318795285665111635507923565),(11, 105629924484825235880826094),(11, 146646823757446418983878082)],#[(1, 0),(15, 19431324901033199246865319396252),(15, 3961638573213557673603122635278857410982686551986189379176871071541),(16, 2716185424204313536259461099400972557603501494815599951019600206858593670228249576047337190601376425774901),(16, 14103241045343899809097285052783718685238111835753221209003199921717402393829858984704856715465233906978409758752952779761269619731157357272),(16, 81093271879483140295594671509750831247057611474299061293990700331913858023824096520826432263732317434498133372541143534737140769592812481087696475960927947695815014813474117),(16, 434757827571809823643786688892497352434286028006116352921648137910698659127274256789051282802465350873213679563597363577153384692646751666441285480310762670766097636920592569168881174122061544165186148049459),(16, 2356086659216171839561312981722972926113792965303329291698950911087269670434047690052829314041963500818250416266810389645880570105116560254124070362415495083596974488403590965186705440480267385322787775318197290908241180355541832586149177333)],42685⟩,⟨#[(14, 294957999899597445580184256816),(13, 826123883468194394743593519),(15, 1005389497686887672463437760023429120),(12, 71896726100068836738542678016),(12, 38655632042554547140086773810),(14, 2791866749479200686881469520391397),(11, 141657937052679974208484359)],#[(1, 0),(14, 294957999899597445580184256816),(15, 765733534763703041834323913230096968466835469419306902697057119),(16, 3469450114860283802575678305276809469858694054622920773212944439069353124846714151590697957865758055275359),(16, 20715388845306026586084185894611730076265923518175938756054316788466861186090576416569909718189146145587762215487571279017248324049999305567),(16, 115100940408379936570913159986440235396027030214246301881313198964338059310344042070733508701332203594264792992431106971782158742643744323597006936515605519046132412299551633),(16, 770257937598538975249313785378561150540125608223591365697275324692564204691279311999512611049584076774017341181346434490496782408493227974971845920801028111746450995569698303966801911097796011917586651435126),(17, 2305112348510536757910934848227697968834560848421316297319241029367695517584148502649291548389685350908087927790859570011766395063004005566116969028187870763287578895294361730004354809451551536459877117803356157597370460814227026498787179714371491495564413)],66276⟩⟩,
  ⟨6,32,(-12),(-4),#[5],{11,17,23,29,35,41,47,53,59},(1, 18446744073709551583),⟨#[(13, 316912654781730309709197480448)],#[(1, 0),(13, 316912654781730309709197480448)],0⟩,⟨#[(12, 61906674699135628069610979840)],#[(1, 0),(12, 61906674699135628069610979840)],0⟩⟩,
  ⟨7,96,(-51),(-61),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(14, 259054720993965028388159046557),(13, 445232478834401008563531745),(14, 28498558901343255779184027683),(15, 734367287386872130932414860543655936),(9, 1841071500154529689),(14, 259054720993965028387890594716),(12, 41914019673399693261364764380)],#[(1, 0),(14, 259054720993965028388159046557),(15, 672526352762104280079096007332873301531127864561995350846411646),(15, 27280909919815152854427815145855707316698880577954197033865972635183319038810315031004583082913),(16, 13158310732430718087640966475627676090493172159357281614313016011184536279568523414056202567093341370340145054394803138268674293663164087201),(16, 68321855479625124353635258468849567603513857368056587650142824519222138516534132419156565106717466454736432479113004409318864535088711317504894271034385929237056561102863674),(16, 354747355630508407855414212028539178351594211870433755347406219318494140542335854115056742940839179325513209940705887491685201193909692213329583151002347827253493291018890667604170457075813399025208614338774),(16, 2062338401479070106721029373550724566215710156113370525125697752794863084539929743192174804407451377277917477698033557733246545579251357869559252420317150511811033510595955034579293795358152284078333528591340636580630749774450671825559113650)],64042⟩,⟨#[(14, 250369351607415108433337008432),(14, 4406623097991721061749372675194880),(14, 2824498579307680332691093096005632),(14, 3141437080301330185086309171728530),(12, 37437481154977487950784473180),(14, 250369351607415112831651971376),(15, 823449443295976852292905261081273906)],#[(1, 0),(14, 250369351607415108433337008432),(15, 22880443576992639654480657253434088469073507111832181326355403407664),(16, 3193952384272570177167613014938959321284760749810149683408071610685966523059836899885535979299551890178352),(16, 23788484298928675591742414640560434178494059010135873849991382597918974457061804154033505610511401193899881520556962621737286364644250423746),(16, 130819601017459278476477193525800006477703607425861766712951218873780352425121369454556541272028628765202370580399821720997535071965126927699974395865670246680770275055180318),(16, 679254203455097816342880894743026083679174389331268038300151700886346226709136984799737262503829992087467336983157465759542697308765384020891751464007793644432115981000167209579561539251906721215162434984782),(17, 3148132548749050477388629462313531315789349497499315328565390607204206695974755422814746700803460078866507833714158171049142908690525854816656606773788579685611634561168095224565352280721508283579597524670258125389052629646370058579593086903696568796594560)],81936⟩⟩,
  ⟨8,64,(-40),(-24),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(11, 38685635462710391160555377),(11, 38685635462710388518143857),(11, 32498021942593447497329),(11, 32571808918888285703793)],#[(1, 0),(11, 38685635462710391160555377),(12, 191585338057419816857356911669147662077492975719587554),(13, 7772439629073471959886575377640479939005951636273048398382364990581576972595867841875),(13, 19243633026561801125529881414647258632820648789916761046745020857323278153598688289123610954870214768522075610052)],2786⟩,⟨#[(10, 604758057952441354886124),(10, 604758057952697234732012),(10, 604758057952441354925036),(10, 604758057994222836626412)],#[(1, 0),(10, 604758057952441354886124),(11, 23392592472985785853581370183584313712482629109720),(12, 11118302572867873679795439053655227112842915323602196990235998758061908903611332),(12, 286748582838626447179804162047275107105040945705382633425786924964633417429109960101619306594859207036848)],2520⟩⟩,
  ⟨9,96,(-33),(-27),#[8,26,62],{17,35,44,53},(2, 319014718988379809496904687268027760639),⟨#[(12, 10882631776131473450902516),(16, 287886075256396113387232840047580413952),(13, 3682302585259905785646899738681)],#[(1, 0),(12, 10882631776131473450902516),(16, 1494791039523343760363111362888874698299901121311611097562418644533904372),(16, 7969558271954171587672157865736332393507695015874659668202585359984009281822852027240565291248628411472941)],59245⟩,⟨#[(12, 6721404711274896933990704),(16, 1451800723222658245551710966881967),(14, 142293780238137850779244134703875)],#[(1, 0),(12, 6721404711274896933990704),(16, 7538180334407599180685975642182743470227030287733991505336641757151),(16, 62892936370247462496551512110012509258501074203913486440033094988217925858563738501448338589105380573922)],45539⟩⟩,
  ⟨10,64,(-12),(-4),#[9,49],{19,29,39,59},(2, 226854910963712992251859054580335815338),⟨#[(12, 47168085386918339163114728175),(11, 112163746925572767062064207)],#[(1, 0),(12, 47168085386918339163114728175),(13, 19495531566894812297540043582763689373871779409794649730878)],3285⟩,⟨#[(13, 15846870484549512844175774580736),(13, 16480773208711817482407317078272)],#[(1, 0),(13, 15846870484549512844175774580736),(14, 1311327357036067010465361120663451907947800780235883645407068416)],256⟩⟩,
  ⟨11,160,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(14, 288748014714601101929826714524),(12, 44653729377604033397404215923),(10, 452631565489408946076),(10, 82455987216549395),(10, 119239754068884892229216)],#[(1, 0),(14, 288748014714601101929826714524),(15, 3798690031783034461233908514695913028662027100079833885659560971791),(15, 154093174376671204151906054593695468609399801178551767491640002371961701197711925855186077342929323),(15, 6250761759669135069075232251665207743789629011266129130549693555662196348519478773906470433686937382608837227176923674377180943294),(15, 264654872265157010349650499325184318283436154123741498620946730022751778960979076188771119849139563322552257105269246777768029203299114828055387018760397725373982)],19009⟩,⟨#[(14, 281029927658340255536550428976),(12, 33568488799141518833342093318),(9, 617973333575997236595),(9, 608742558921783630100),(9, 608742563869576257300)],#[(1, 0),(14, 281029927658340255536550428976),(15, 2855767108421355257993967293394358962064070938065133586716305164598),(15, 120316035793310743163903878155006370572209497169200485776526541541274367828052707725926238245751465),(15, 5059310919952150203018066592053811351140514195923093153519944909611626997505730908813513166658526041204497881215874988446620322749),(15, 212479480346074859822907455250799822589141393534904744140240350187742395592108391905161331358788695289776929798332546680871675733618029265400057176834064559508689)],17321⟩⟩,
  ⟨12,64,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-576)⟩,⟨#[],#[(1, 0)],(-1600)⟩⟩,
  ⟨13,192,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(15, 19431324901030893403856105702300),(12, 47963050559673676051898227710),(10, 510210777892891030428),(10, 257352936744191325890)],#[(1, 0),(15, 19431324901030893403856105702300),(15, 4080118517061632095278978341435139876610351000659356350740107628442),(15, 165509269988976351101361760540279742986403467551573444556468607452162697955471491651981113234690870),(15, 6713853614235582287988242022238734284513182171086739374453000792719564046807980349332080729098110534184349112202149037911822767608)],20336⟩,⟨#[(14, 294938655905819928803624763696),(12, 39333539632123154432888424880),(10, 231746902913412342876659),(10, 787159463958701643118573)],#[(1, 0),(14, 294938655905819928803624763696),(15, 3346178539076318412980502083217529097981560823333398028218151504608),(15, 148820447339241205692284736601883614180163927449097757492892118104421217186760973958325920389270739),(15, 7840247950533046783448682474075635606700852280690392484373411303417309158622223287233372094375076718267175656226424189955495727296)],19591⟩⟩,
  ⟨14,96,(-16),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(12, 68194623809881717933067993472),(12, 68199740267361455396477731200)],#[(1, 0),(12, 68194623809881717933067993472),(13, 43221598659463009803023586211370992437065183743698262819584)],3525⟩,⟨#[(14, 7428547068444463425178941312),(14, 7428547068444463425210300288)],#[(1, 0),(14, 7428547068444463425178941312),(15, 19284433577483409822245203368926840146801047060538991296147200)],384⟩⟩,
  ⟨15,128,(-12),(-14),#[14],{29,44,59},(1, 18446744073709535231),⟨#[(15, 20769187453484484973335870032594944)],#[(1, 0),(15, 20769187453484484973335870032594944)],0⟩,⟨#[(15, 633902676679520574364534727168)],#[(1, 0),(15, 633902676679520574364534727168)],0⟩⟩,
  ⟨16,128,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 154818074305512179587096064),(13, 154818074305865672575426048),(13, 154818074305865672575426048)],#[(1, 0),(13, 154818074305512179587096064),(14, 3139317173929548289503490983416849601389218913999288024064),(15, 1043089739488687164264130636482402327579277125192460649059987707903458940045452395953998813696)],7680⟩,⟨#[(13, 18786345047627259785539471015936),(13, 18786331144980338720900502257664),(13, 18786331144980338695061979004928)],#[(1, 0),(13, 18786345047627259785539471015936),(14, 1524063755128373519670658543217502621384603819308168612126130176),(15, 1519330859943142048669117124950883523043787732818785082020484502486160525030286606333959229663084544)],7588⟩⟩,
  ⟨17,256,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(15, 19431324901030893403856105702300),(12, 16097794298512071738991516),(10, 508973381892318327708)],#[(1, 0),(15, 19431324901030893403856105702300),(15, 788232388428339785571966193232940550877277016737109059603990328),(15, 31974504329936528922405071004791717235383122901814325126130328924584489507044136618892507810516)],20469⟩,⟨#[(14, 294938655905819928803624763696),(12, 13976894750633597132890416),(10, 319156761426051677728318)],#[(1, 0),(14, 294938655905819928803624763696),(15, 765683662771836089414287099921014535092523955020472530293260896),(15, 18054000451431785957937813880142275058695658590720061757262459103917798641758257987236005439308958)],19296⟩⟩,
  ⟨18,96,(-7),1,#[],{17,35,53},(1, 0),⟨#[],#[(1, 0)],(-4704)⟩,⟨#[],#[(1, 0)],(-96)⟩⟩,
  ⟨19,288,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(14, 259054764678521543739889353628),(11, 87928482801698114653171),(11, 71390153961084828325989748)],#[(1, 0),(14, 259054764678521543739889353628),(14, 82098177617539927431714146795534123584628139422604870272911),(15, 31534051182538790844661666029838362590977015248298700747487563205927008964266820619425885479603459)],15837⟩,⟨#[(14, 251510647242954891957471346992),(11, 106237660310726898135344),(11, 133947047611964653150862502)],#[(1, 0),(14, 251510647242954891957471346992),(14, 79707431442723883965808710211141617082815967936652839027296),(14, 28227198400407215024991249611804357459195808920325366627967867192548782596327881634097563398)],15553⟩⟩,
  ⟨20,128,(-5),3,#[],{19,39,59},(1, 0),⟨#[],#[(1, 0)],(-3200)⟩,⟨#[],#[(1, 0)],(-1152)⟩⟩,
  ⟨21,192,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(14, 2963571649806963166177357165756416),(14, 2963571649806862200570259007717376)],#[(1, 0),(14, 2963571649806963166177357165756416),(15, 30775011141421833159075648970280560226995460253912455942780919742464)],4551⟩,⟨#[(14, 29710560942849126808376321024),(14, 486807541048582946057555785296384)],#[(1, 0),(14, 29710560942849126808376321024),(15, 2527649270805519483277359622820791277481201830156911756126357310976)],1344⟩⟩,
  ⟨22,160,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(11, 36638615333559287161476),(11, 176693341760078233660370709)],#[(1, 0),(11, 36638615333559287161476),(12, 437526964503768225664957050888200615813184100721858969)],1813⟩,⟨#[(11, 2163902254751745934884864),(11, 216758563083531249396508044)],#[(1, 0),(11, 2163902254751745934884864),(12, 541951892596711341826370849214132245049149458978227596)],1434⟩⟩,
  ⟨23,352,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(15, 21678282789859450799430372754332),(13, 14131062675228378414970647068672)],#[(1, 0),(15, 21678282789859450799430372754332),(15, 9392060480357268106120859187347785466266898351875795744750472856476)],21701⟩,⟨#[(15, 21122430748962231034401391411503),(13, 1358644292673535499506753839)],#[(1, 0),(15, 21122430748962231034401391411503),(15, 856832315553776553927384791053970992540072337302542287602188894)],21727⟩⟩,
  ⟨24,128,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-512)⟩⟩,
  ⟨25,320,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(12, 6047451329983660499992656),(12, 70805936704601445023952260764)],#[(1, 0),(12, 6047451329983660499992656),(13, 22439431823056518545393199857336829729597654954318120193772)],3740⟩,⟨#[(13, 386953125272475773730041779),(13, 6056389528452123001298079455553)],#[(1, 0),(13, 386953125272475773730041779),(14, 245683495727065594963066430615503615935870358532516671517665524)],6465⟩⟩,
  ⟨26,192,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(11, 20695764442340175194533),(11, 200874224992643076615698134)],#[(1, 0),(11, 20695764442340175194533),(12, 497384956871463082668040949671613048777887477453535355)],1750⟩,⟨#[(11, 21676792044229121394868224),(11, 231112126832923526567253354)],#[(1, 0),(11, 21676792044229121394868224),(12, 625792396216024950701396637346092244329744683736933738)],1529⟩⟩,
  ⟨27,288,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(16, 91276414137870331945688814902400)],#[(1, 0),(16, 91276414137870331945688814902400)],0⟩,⟨#[(16, 215337217110519894187615880640485917824)],#[(1, 0),(16, 215337217110519894187615880640485917824)],0⟩⟩,
  ⟨28,192,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(16, 60850942758580221297125876601600)],#[(1, 0),(16, 60850942758580221297125876601600)],0⟩,⟨#[(15, 31153781180226727460003805048892416)],#[(1, 0),(15, 31153781180226727460003805048892416)],0⟩⟩,
  ⟨29,448,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 244200387533932471286002254748),(13, 12249132339215597823666008600224)],#[(1, 0),(14, 244200387533932471286002254748),(15, 8141193433982518233231640087459608178953911772341748736328163201596)],15949⟩,⟨#[(14, 235514934327827438495631032623),(12, 63227214388298520303233916404)],#[(1, 0),(14, 235514934327827438495631032623),(15, 5378284417599020029184794780746347267969190178584912594715775766307)],15500⟩⟩,
  ⟨31,480,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 214469126025543693145335071644),(13, 13809088522703703173143669692054)],#[(1, 0),(14, 214469126025543693145335071644),(15, 9177815757647771088075886022515093067492466490721671050742826867250)],14949⟩,⟨#[(14, 205803016810766219028722499888),(13, 13895754906395400026436332082838)],#[(1, 0),(14, 205803016810766219028722499888),(15, 9235387676976938017671559110525879721473335971840430507894294157254)],14501⟩⟩,
  ⟨32,256,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(13, 19531966414786962806737612046336),(13, 19531816801649794963254284525568)],#[(1, 0),(13, 19531966414786962806737612046336),(14, 1584534380799174249252010989381999090814276625479053568240517120)],7888⟩,⟨#[(13, 309489811174277562491690106),(13, 309485014435283367516658810)],#[(1, 0),(13, 309489811174277562491690106),(14, 6277868009515694760548559256053377790677080532580256528628)],7290⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨4,32,(-64),(-56),#[3,7,15,27,31,43,51,63],{11,19,23,35,39,47,55,59},(4, 54518775349236323923247237861636286415907531761666924199056670792255049042056),⟨#[(14, 184772493329498794331681489820),(10, 753924330590204399362048),(14, 2638141454193740453764841574318080),(14, 4901350037120840016638009183666176),(12, 58290302730273315185203182063),(10, 810649727159872868872707),(9, 4470542252612522202474),(12, 40511763158542182995580470860)],#[(1, 0),(14, 184772493329498794331681489820),(14, 64139122836488665643717230944794514829156750748113670470796188),(15, 598247584081139606941350650503768539758992039155759386140900270786142410032566245739213329172071324),(16, 17754866374289239736839468427085739766515342020903063023600578120129764903113597186898104949913373723258055722584731210211220781737629582236),(16, 103559659194471480234808400609934731626458103658694912009441424777609922496053304660415770018439092338420729987206782332364921386348799387440491414721720741547388149420330379),(16, 551155234030783579511989134667829338420115176013731080284860968747171724817374858087106583226963059676965324611689637044384257085903988802329154807073536459731618306703473868878785670875630219901870539542414),(16, 2911007321290645212966322639284170254476696636665319744571702234843497595820044965070967907468347941224189906743135098093880421356062116061911614069824820634275389989033769440881562748415318828317830257670597352097237376424284626675347886328),(16, 16221079797981255759775502197770071884767627171854745294441801269981206193987006749822174595369859794720627995063398116878103055531100098004619827811148642033021815980829027008699208117507694731725559495707370292871619345450560699643615140830403727678074550518356915387504452)],40213⟩,⟨#[(14, 176107719366294310082105475376),(10, 431337169379687171078321),(14, 1307719798535824264284439279283461),(15, 1288662065247419437536270502230032384),(15, 672301235392367306590803031623745834),(14, 3262805852848239643970928205064355),(14, 3240303217126937641298229439932508),(15, 660252987673842117342681478303662080)],#[(1, 0),(14, 176107719366294310082105475376),(14, 36716322478758805376374440369162362327635333306558149941707233),(15, 299800125109471043088917797780302947444883566544391008848743851841715634949622813916729599724105446),(16, 26354221569068431170433156075949775212043539228428109901781165962135046500676134907402034295101424092847215330944480628860885248267821002470),(17, 6850781805984924447483412012007523562463146105950317408193234695263689484279671774437209249909646604521041605249208812016880843933536456437786549980529382206259895098404522025966399504),(17, 5440376629713508109421390750603047872460788583931691866512448741797440068053256005080320586761198088056185944524960418800035652715712535271179298738938600057690698299847037629592262696427813680569266350463939854514952371),(17, 4201363237110471406264156825873466143691251158303556623037456856863098661700932758698774942788650571236769404054212516059202755179804700052273677320447318897293501156783723011861515599468212643619897564878504117148759770270835778474023670717569080048664847),(17, 3411878337118838968468586634300248247508119392942103559633944475850264534938779110448080156209313687433882183548206906194640654160351062235424644054602711359980628513940379528616880127206777765084828922949629970970640916031254545431887809587157533039959565617007154992226751236611683229303055)],106923⟩⟩)
private noncomputable def test := oneRow pins free more 16 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h17 : q 17 = (0,5)) (h19 : q 19 = (7,5)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h44 : q 44 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137616 := by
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 16 * parityCharge 8 (bank j).d)) -
        16 * (∑ d ∈ range (64+1), parityCharge 8 d) < 16 * (4*((137616:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,17,19,23,29,35,39,41,44,47,53,55,59} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h17]; exact Option.some.inj ((show seat pins 17 = some (0,5) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h44]; exact Option.some.inj ((show seat pins 44 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 16 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D760f487ddc2e

namespace TileEight.Pack.De463cca47c6c
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,81920,107520,209716,(-414651),446669,(-289109),438684,279212,496299,(-368571),3118080,(-414651),299008,147525,672020,(-414651),3236864,(-289109),305428,678094,496094,(-514184),4887552,272521,503262,(-799812),258324,(-301602),6974464,(-236066),939762,415062,207531,496504,6773760,0,317099,371576,4849664,0,5152768,0,923173,4319232,162475,0,7275520,(-289109),968227,391919,952049,0,4811776,478481,4963328,464487,326451,0,8881152,0,342835,1120426,979766]
private noncomputable def cols : Array ℤ := #[0,0,1969220,1576004,1576004,0,0,0,0,1575185,923238,634470,635290,923238,1577643,0,1963076,923238,391987,163840,163840,391987,923238,0,1577233,634470,163840,32768,32768,163840,634470,1578052,1577643,634880,163840,32768,32768,163840,634880,1578462,1974955,924467,393216,163840,163840,393216,937984,1970859,0,1607202,928563,634880,634880,925696,1587473,2908843,0,0,1988471,1580919,1580919,1964715,2894575,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,some (0,5),none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,some (1,0),none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (0,1),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,false,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 19 || !([61] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[0,4,12],#[13],#[],#[15],#[0,1,6,16],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[],#[],#[],#[],#[0,7,18],#[],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[],#[1,7],#[],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨4,512,(-78),(-66),#[3,7,15,19,27,31,43,51,63],{11,23,35,39,47,55,59},(4, 62238247965057403618151970195548813606125530739376294681672174449125108550041),⟨#[(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248)],#[(1, 0),(14, 4543497447795365486956312682037248),(15, 47181243677630107152811792791573897930884669117494524343071763595264),(16, 6020521358271189674621413885726041075353638374444497359510797891559943067155401086954034578756145741037568),(16, 41680453085192214668997447504012758619191125786388587039721644003261767332639636173224649362890894007160948714655495998235548485350020087808),(17, 9294983763245608454956052812827130715640238697702778069891212325472721573235345753590573228116309778977541129379567202432918859108664249409315929665066060953934407394648586152897937408),(17, 7413091852406444755454119723695450916369059596412712016071533822570041766270016178217605520532522423638952527200038439192158923962301157339357942965631372747746295809188429880980094926426421742582074322007021831092961280),(17, 5747985530730396920974687823344542658429342939474663558603065019844149546915157677581635805604966742246975537035621202674185167445935023080146911410935218385818516964205353898043435606130111481146796621467074623148972302063373678964486853361683219173343232),(17, 4365933391724240769481283715608565535194142028478979983040091416403972025103027822861535022171527252578944549476149643010061452841711680817572787281019183597189024216244529341508102272385845526177160706659477368961217986406681521164331765363515912594545325285338715597748684030313910990012416),(17, 3264368051172146210327264974441230982300833624524801646975287242900640521889209301338084179294241104499106268182482814372727041908622525158804001891993060088916369041615096997659194326802408219392015847378216907429596739780055179220223812000022918177235541061417969896446871296246915489943071298137093164337549074980045913587712)],79872⟩,⟨#[(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602)],#[(1, 0),(14, 31687395852729506951895526602),(15, 82260161825726502531834473085841155319427273976284033825855892),(16, 3498853540560082368233749939095587663787830188805529580520542916782145443539410507434369411834218078),(16, 18167086247123574782474578422556650186969491128975162991440839142581482841045893582236982848841335828907570794504223561700860559012648),(16, 94328904849671008535628882898830932086949403950271699540588485625005562284158856005033874123643936549166315601665215124205937777335027130615868967636106079702119931890),(17, 1077029259941629711459857199543073166889793869438921815541522865674979205511070488715451750032886386097480634146523302050646936043921775375190851889274390469414379895035153034964688709434386736951328514342665391292),(17, 715808722296961820053120055835167850439581088566884106361463963712858390028544165559057731492531570171316323266334223702004246984766819641876887384450865604181724467140208461632961121297304077572360047548396337131375780189196785181656789069701659014),(17, 475736496652075991377319086136008314769358344806112648292962253313997829597003984777546977227879376380251474218045722762120955404597590297160214801794219029145861313111201089045871207556374655293430439289924347970578803229898625260557836197383529013921387756010910086248081489978025552),(17, 316181134983288155073987224614587156082931467167257886827658020945258232320913223184868171380917122956464464287978434601231401120890902480819568338466653980368868190526548215906151440785990310370808726303568751786738731746326945020096659078800034691680691322056050292379083726526409555645217753374974463184541174639203098)],49140⟩⟩,
  ⟨5,1024,(-66),(-56),#[4,9,14,19,24,34,49,54],{29,39,44,59},(4, 61755780926463325066702045952228514789978202051113094109316281303194543360136),⟨#[(19, 5356612604031861008023324710930523624243),(16, 180424684267491914408519123678557411874),(19, 3068590825209252351843618347766499832227692544),(20, 753397904891252016319048373507526508154933215232),(16, 2520445260505932963642970829230490),(15, 1035724711404673364266602423112133974),(16, 169076762644827680288140340385388136653),(14, 1990586461787597491584483858113059)],#[(1, 0),(19, 5356612604031861008023324710930523624243),(19, 4120174748066420168060338977437565612485694233511306350255861277456674025913227717973),(20, 857127371773369294287491565001576946320438473276094308673296596741777673187551505550738944303870499817876649062282122188362580274517),(21, 868287684473849145522963545579409896216282162839189677424602645721660450167597959451730797701533266356066600633344844426886534736024881302217184713682356262133794976532849927779298645),(21, 154907699283788514555406183196661755945262690846595797257323826400363716611701843149509391523989410436141679916176906969336725350144118554812670447737656819618965660434804971331632522856833906613644997100601242527376175093825263),(21, 28459725016941950313725575023777761136149506206444519656786082497406424901433119333517411897713376278523400095379155954698059660314498700560864448108978009832354823534503291600149813383383558595303341048143766563549747849655416811551324144207290340221304552208922736405573),(21, 5264707198468601161975555663749350677227452109693817966375772173935929229017371216387281916670070818126107143620171567221666687786046736546483018612668594693903847889611222806524060450918606114099943919133489229430106390216221519829221813219520652206895201891324258894525232910536886538755824503416576277224041329938),(21, 945701352086347341991950548823254877278652927583463051937652878183805513490433918613008675418180829231398660317416429014542623734751342971178753670049761464748909175571163077759364252555949187010314634153223001004651130763637378609250310583995635259014236870361773956423834286441282541452058335302915001078993353098214967634048394485032811208374674290441836341)],1245391⟩,⟨#[(19, 5376467833645110599868415822068077036339),(15, 312988681060334016378595557777501116),(19, 3713821664588440608722968491507487105969291264),(19, 2512553410336845190925072735183790090743943919),(15, 506813303131617625560618017118552064),(15, 886164504619144879217884365888706696),(15, 664633267079082031523790466261304934),(13, 8114201625374093109875399725056)],#[(1, 0),(19, 5376467833645110599868415822068077036339),(19, 914836321063478351280193583817852814511479872354331935601706637203404276550413086447),(20, 944374491513718126058828292869716339153394813176070388190809859410090424709984319039538580446853390810647920396870493918225789644527),(20, 2187074626036301134629268552848792096068700595653346397088253285897865583686285004113652229912906680874834308427944980639290165854629798233273639276602902046829891178804281822),(20, 3114052063326644822872233036490577457536269670455187672404010097529907303218208619119470298045166835851928743525500460814098456894889331943707927189342533673541560993847018030680570591780975751986599952960481391804894),(20, 4500513167850380224514429186265057435008575177305936464779114888499420692943872125311081149636572651619768581228801242804965270342454538391898124781921626567676876900506480594708244387015427338227455950382964787159833866670830328850882152542927593425155152486),(20, 6440223218219182002975043271768959362660791117228179897333347839905772888938026534248656168973261531507628416477924904333337721064966708637620837384556262630718215172383097391623402320613744473121745936536751293378441228624498389254001002789445339901237361581263927067172128793872298506024303654641868),(20, 9023034738351666974954551111824053485832026892794169309136081660647389514969949987904604623365774832011303438338987893766322285108399554832172702357454551849731873161134130593485000775884847892893831293444231357259746372118454205963933209999862882982581943659795208028834015041769325758179127385088059238706005102253381618118955389349717651660)],1034513⟩⟩,
  ⟨6,512,(-12),(-4),#[5],{11,17,23,29,35,41,47,53,59},(1, 18446744073709551583),⟨#[(17, 1361129467762984434260907733701477081088)],#[(1, 0),(17, 1361129467762984434260907733701477081088)],0⟩,⟨#[(16, 265848195327695513818016434833502248960)],#[(1, 0),(16, 265848195327695513818016434833502248960)],0⟩⟩,
  ⟨7,1536,(-51),(-61),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(18, 71734126374509985527751678129843999539),(17, 215654913423938335508444035161488179),(17, 33229850828835301852723377656375876),(19, 5343270443882815972392071995527001882531201024),(12, 2905672673511227182918042),(18, 71734126374509985527751678129843999539),(18, 12756217737558130382027461774933790250342673)],#[(1, 0),(18, 71734126374509985527751678129843999539),(19, 49991312816970959054327115944406568079019349233905607321187171708711339017997926),(19, 544357192027005622799158203209823598757807288954300474645900732038708568796204667562418239763423677458253951102909331626),(20, 1851889697499260499351194984893481064071623816152234733773203321519455889998776602497589514142599973651966016065987799485963381698272461006076026597327868007730953525441771690),(20, 2581157517482185107407620767259221279703583655038322208456445674426348471239920177314247137374920484058826175231127692369838072002192989449456396270215477598351318163991411713805714987451511527646910125316107327947332),(21, 15822438599834123704623141343392742932855754947725415644311591743427654973900982667504426418521487553778280640682927925962015400931201471031414667852539731310832096519046899806841512446306782179580143041378417944828892686197690337601487847464454732630379171923778196395383),(21, 3685411352987504050276763599980409516750400667904084702055132985434900191714008434970796586281082493058485129435663979443296457584677623539452172325850358970472889519021823329337202218770369072880748297079051865908262377162057358183958303887748707432637113961519615031671216113887003566568397785146155527180323679880)],1292255⟩,⟨#[(18, 70936781246540951626077232119978415514),(18, 19095102932378289964579787560981843467304960),(18, 12857867967206031512616108282456507595882496),(20, 826662930741773375887022167592459923941944721408),(1, 0),(18, 70936781246540951626077232119978415514),(18, 17564843303162040397582314782884934193341099)],#[(1, 0),(18, 70936781246540951626077232119978415514),(19, 26614687736733417372146927678663052557075596605951704651061468496870485521666510181786),(20, 1017018944310560760977391408985688848111319950521744127871103105709786647978756747711979432316380459774043177736668224236710986274202),(21, 981362018649212554239842007219320109986214771109625844963242278298561055744150067027328182980606453595748803832955685393992388152779991168960290942154667224453269976962971593701610906),(21, 175080834603293973702119603927646219110846641543467028854917732475227829479066430861971829451377210057257766185769765208036532478497330653603426536858153749907455675829853376326109770745372790098516258613448277485157305383146906),(21, 31235464653074740698332331381336044724049250206911361136209762547132793519299135949067881369263643448152929149565221681193993481134194416931108463780036053371365614589895780099339122766250982674787280774961463580879453729046087171865093457005348457213990434812133178911540),(21, 6760353976286119900866894632155199481179480665159192105108143939385932547047573858445884152544750469164688793138566194815828839291084587760577324084527226912405894514842914782934565406290139813440679289281919115066132340791843163193589133023410486413689305451727313293836405968120075247675225940427264725601294093791)],1610822⟩⟩,
  ⟨8,1024,(-40),(-24),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(15, 4479171385283523076096306204672),(17, 41651030751679856919003043189226798579712),(17, 32576297067911981206666268626906580209117),(16, 83653873529907130272131209352913800533)],#[(1, 0),(15, 4479171385283523076096306204672),(17, 27681858064215658305443613810556853701527274191512423417484314109726513188864),(18, 68759234230825272238138042076900655935592832008718921225190549242382466591488920309248066695188268963671463514523147741),(18, 6693193499134841389797455794994556746663337228529325864807635861047335055795726597587358359709319859776693316942049152484746927091516635739138258491822205746)],168209⟩,⟨#[(14, 3375246506625239981972779754160128),(17, 2722258936423912988107761886419031634739),(16, 305197157174503062612670671830089192312),(16, 268331286950368430884005199757317158844)],#[(1, 0),(14, 3375246506625239981972779754160128),(17, 6513517595710440543955500295175459733995970720326381533969276426540205421363),(18, 45265680298976520630193108670827136091303238799205538892996106747946167977068131399225633268626651828754338991116256939),(18, 6557385010348832722553035824298161112844385364244591216623492631921914864244098137968103556979725361948035673245077838835695662244836617084547470600009334375)],193537⟩⟩,
  ⟨9,1536,(-33),(-27),#[8,26,62],{17,35,44,53},(2, 319014718988379809496904687268027760639),⟨#[(16, 3883492015904206047281971618452275),(20, 1232001667929150690789913036707241454170304151552),(17, 1315998023389369132116305130562532487510)],#[(1, 0),(16, 3883492015904206047281971618452275),(20, 1717159787631324969165553218958550822475589821975127840542065788437291950581991179632513843),(20, 2398732652474811438444597103617644919246797314865012846824752167588773301825744353639552502479489262743578968371762132573190428378249)],935835⟩,⟨#[(17, 173765799404724497799056021985559347),(20, 265783617670543178167042509480734189275136),(18, 58029103428511003670349278)],#[(1, 0),(17, 173765799404724497799056021985559347),(20, 370448295975904041546087736735539804821681204742553459813786758490906447231894276915),(20, 516329566111780826050312273422331084455303746616164470927275748138108291898121215135181369746078097407761083079858009717592337)],673758⟩⟩,
  ⟨10,1024,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(14, 1298074219470207137178969863885005),(17, 75769876138670348079400346831426311553024),(14, 4738054073467299546016538307869491)],#[(1, 0),(14, 1298074219470207137178969863885005),(17, 52166985498474485862732131304647536581140030010313870846900323093367265693901),(18, 81913995458070796459177772961045137613607783074659886546017292138033808053481357199522361339362535478567900063429577728)],129160⟩,⟨#[(15, 772646478778845351400443223438524416),(15, 772616054444870933398610340827103232),(15, 938764482951913408170503283952062464)],#[(1, 0),(15, 772646478778845351400443223438524416),(16, 1026999234168785126887722635965682763838650171179791152394050573906739200),(16, 8572045130525932561934804890098772814175444805863294347791241534024479926991341136998473866765243936411648)],23143⟩⟩,
  ⟨11,2560,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(18, 79709854363361354370965234323135140659),(15, 753270607613611944508537507452079445),(13, 743020957204312420616934196),(14, 3894222658409057044771466511825306),(13, 6085713233143536230427366159155)],#[(1, 0),(18, 79709854363361354370965234323135140659),(19, 2201806493428801833157057851801482605746307569924139809721683462184722894467535757448),(19, 23975549602747021761176733888681550729914643230683949129119327596036747896892155360444897663042204995375608916868814601221052),(19, 433829235767074838802755815163807328798792361078826009895635539439698519557686549161242845604395338258590041282280895779155981884939830574833912724945905669134921046),(19, 5100278245990201099762708538804425162343186537793072288252154623185041997358826914575160701369689004031876996600753391228661051333692995212797476479713014715580256626641084133558214272983106291015844675721)],289078⟩,⟨#[(18, 78912189278647702090499025886802084659),(14, 4067505199881458001318653207294498),(14, 282596404102007717913220629299),(11, 247648483677251788025837158),(12, 42274367544241166664658884745)],#[(1, 0),(18, 78912189278647702090499025886802084659),(19, 1521799385588640890869126817974552664727119526574838456887966761698653230864749573461),(19, 16570927901053910745156989467410019820971265000696303515695575247986037393287992934559554979514547224060338725419328057391240),(19, 203470285093779536157886641419336197814774413530226032966241977864069416438259525932462066898515929216028264631385243166360975878079933775301025654905348445444783854),(19, 2550097720781996757766791859515191560836575521481457280686476311145494064509351143048607207664018318212323873713322863053874966226234204925793552121642845964131496734032215810438350411923597838605513410423)],279654⟩⟩,
  ⟨12,1024,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-9216)⟩,⟨#[],#[(1, 0)],(-25600)⟩⟩,
  ⟨13,3072,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(19, 5356612604031861008023324710930523624243),(15, 1152035456927417402054595720314681481),(15, 858499468255157841156536768210820164),(13, 10141204998294731922504009603482)],#[(1, 0),(19, 5356612604031861008023324710930523624243),(19, 3367365402239197818697174838924856230316569449111764819138307692134297848886741470140),(19, 63991491421189330774603256760412619648930925710634892503129298879650835704399144107870091146821511851528651508436492505638912),(19, 754391843642428454599369991990173642440077934861907117638320929172690422985400020700960714817015107366359577425584675314758502104375683942642806273552600440997216666)],328773⟩,⟨#[(19, 5305582596932393133083717486181564285747),(15, 1002500350614163247475512178376597641),(15, 891723069043342089959167720499926494),(13, 16228899101733954927567893961114)],#[(1, 0),(19, 5305582596932393133083717486181564285747),(19, 2930310940646419257071566140070532389794451099243016332842619150438815405584187679676),(19, 60289823109907252323358384032199363392176937167528222101629700554895029793828689162847762634354413573971958427071348348598682),(19, 748641592595055320290292167850992410554095955415539129630207015960438032509387744076340656581992767726154307309018875683175169499144754630840899352563168374009942836)],320581⟩⟩,
  ⟨14,1536,(-16),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(17, 65334557141671258459345082844720742275072),(17, 65334681758865052265607499685766075783168)],#[(1, 0),(17, 65334557141671258459345082844720742275072),(18, 1422858450704417413143562777540173539048492301254983995585731674268325954044571648)],98304⟩,⟨#[(18, 1993857205629648753274106128179099648),(18, 1993857205629648384339224653988067328)],#[(1, 0),(18, 1993857205629648753274106128179099648),(19, 1389510371414263726652889580345990120565748336538285643922393414727450812149760)],6144⟩⟩,
  ⟨15,2048,(-12),(-14),#[14],{29,44,59},(1, 18446744073709535231),⟨#[(19, 89202980794447013595692003748752512937918464)],#[(1, 0),(19, 89202980794447013595692003748752512937918464)],0⟩,⟨#[(19, 170142481540254614504900874205554679808)],#[(1, 0),(19, 170142481540254614504900874205554679808)],0⟩⟩,
  ⟨16,2048,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(17, 16272830767219186598435010676750336),(18, 1041420603702527981325275327225798656),(18, 2658496556582468360885741779886940160)],#[(1, 0),(17, 16272830767219186598435010676750336),(18, 88594266997032218064868648994552817090842167123679283000228010969740580864),(19, 20173981087007638921055545013096771984935252120776710680750073570056290757257013146717807096883125384210319856353785856)],139264⟩,⟨#[(17, 59890278119453209263895419932505735692288),(18, 11847308105235111493494775190057606101073920),(18, 11847308105235111493494775190057606101073920)],#[(1, 0),(17, 59890278119453209263895419932505735692288),(18, 1660002402181199655879370547452983000220514334150817961244461555725782952974483456),(19, 475961265874491767584132038121449734798090719586494088089860707690107391965198796324439883196413402379181715364940704663994368)],139264⟩⟩,
  ⟨17,4096,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(19, 5356612604031861008023324710930523624243),(16, 4856999644216597935730868559614771),(12, 1417286546405677705626)],#[(1, 0),(19, 5356612604031861008023324710930523624243),(19, 58328367241630799819093633896193594447973950240767555744269200740011585675732582),(19, 635139675635707493271950604458252550804821435588008189407382196817407063738606090157321971020493429109028086819081695232)],331093⟩,⟨#[(19, 5305582596972007289898857496355613442868),(16, 4662331592773154901541420422529843),(15, 28227132234116787443664933126964)],#[(1, 0),(19, 5305582596972007289898857496355613442868),(19, 57772698787443030782263879305864696892516757506736887463016532148716710738265703),(19, 629088981977747324157589611139284527274615181968953808088412865782562802703043809076179650494656600612946350107657767323)],344884⟩⟩,
  ⟨18,1536,(-7),1,#[],{17,35,53},(1, 0),⟨#[],#[(1, 0)],(-75264)⟩,⟨#[],#[(1, 0)],(-1536)⟩⟩,
  ⟨19,4608,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(18, 71734450894301588712455387203194327860),(15, 30254955417423091954089909064499),(13, 495065206125879118893839155)],#[(1, 0),(18, 71734450894301588712455387203194327860),(18, 6102494758758772703342384333428856126252147357263000919295985290142836598375),(18, 519142840158306104380370268890477698971533961507558760889255971304643658688022698910765681948238860790293218736538)],246204⟩,⟨#[(18, 70936781246540951626077232119978394419),(16, 3039714065075763426752828676309811),(12, 50187507980915169747621207381)],#[(1, 0),(18, 70936781246540951626077232119978394419),(18, 6034637996508243825772497933200359261352152162397873828065293169285837096550),(18, 1597532026015553844791159195782218674872647105517722356268001903272265889068079976473251979047470571670868247994438587)],255761⟩⟩,
  ⟨20,2048,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(20, 65334359833369908787695153620721475420160)],#[(1, 0),(20, 65334359833369908787695153620721475420160)],(-51200)⟩,⟨#[(17, 65334463679703219956808209072953070026752)],#[(1, 0),(17, 65334463679703219956808209072953070026752)],(-2048)⟩⟩,
  ⟨21,3072,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(17, 84504071473733171683106768930809963347968),(17, 84504071473733164429530639126952411136000)],#[(1, 0),(17, 84504071473733171683106768930809963347968),(18, 1840332759653342472476715344490101026281765376653128803378897636415338108501884928)],50347⟩,⟨#[(18, 7975401651758791704774382904245660228),(18, 1736467542470266363664129263382086677625344)],#[(1, 0),(18, 7975401651758791704774382904245660228),(19, 2420283454870144205628029299624752887108343980966945930804177001733204951289001518148)],44544⟩⟩,
  ⟨22,2560,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(15, 166153499751678855779155971895696999),(15, 415383749069642472573558070741022311)],#[(1, 0),(15, 166153499751678855779155971895696999),(16, 386502008022499575077880628830365590175424827356345325478015620503983310)],18023⟩,⟨#[(14, 198072825022797832525619135283),(14, 3634829651918677476265649913212928)],#[(1, 0),(14, 198072825022797832525619135283),(15, 18873381952977569084865864827921672165171676540407288822497699443507)],12288⟩⟩,
  ⟨23,5632,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(19, 5994643664605009885619653314226760979251),(17, 68782642408399692598234856381116769107968)],#[(1, 0),(19, 5994643664605009885619653314226760979251),(19, 12271248898247113917994073805558689677237221536112796779714652650350695141896791528243)],369595⟩,⟨#[(19, 5943613673747346304887450598659897426739),(17, 423002149227277652625924821387838260)],#[(1, 0),(19, 5943613673747346304887450598659897426739),(19, 64720247994171633529295814030560886120055380070524854008148993580794818048558695)],369596⟩⟩,
  ⟨24,2048,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-8192)⟩⟩,
  ⟨25,5120,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(16, 1622628917312449329994836028817818),(16, 329651788164954521536924431286760307098)],#[(1, 0),(16, 1622628917312449329994836028817818),(17, 28043679586163882221174919592647237913805486657568180445843276040177439013684)],63898⟩,⟨#[(16, 1622644267262690941704463892624384),(16, 254149609747565302282288169185935487795)],#[(1, 0),(16, 1622644267262690941704463892624384),(17, 21620699790807788084920988469087409502632255640038530115175449705550333814579)],62259⟩⟩,
  ⟨26,3072,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(14, 23774736201623819731415239066),(14, 3894222658408230558580030227839386)],#[(1, 0),(14, 23774736201623819731415239066),(15, 20220638803007338885177049469610660984903854714537648738822054888244)],14746⟩,⟨#[(14, 237685455391846910811295236915),(14, 3894222658408230556776720891704115)],#[(1, 0),(14, 237685455391846910811295236915),(15, 20221194148868577515597704691876690918096859540993596001221744997990)],13107⟩⟩,
  ⟨27,4608,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(20, 24500423879851569622635410310823215482880)],#[(1, 0),(20, 24500423879851569622635410310823215482880)],0⟩,⟨#[(20, 924857117382096306189364421233668983680099436544)],#[(1, 0),(20, 924857117382096306189364421233668983680099436544)],0⟩⟩,
  ⟨28,3072,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(20, 16333615919901046415090273540548810321920)],#[(1, 0),(20, 16333615919901046415090273540548810321920)],0⟩,⟨#[(19, 133804471191670520393538005623128769406877696)],#[(1, 0),(19, 133804471191670520393538005623128769406877696)],0⟩⟩,
  ⟨29,7168,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(18, 67746461655871839174946789491684414259),(17, 52539985838251863903811608133908191684745)],#[(1, 0),(18, 67746461655871839174946789491684414259),(19, 9373466209877972056360682146103900755280776907315599015557529186925635074450152012732)],259550⟩,⟨#[(18, 66949116527902805276964647770072286003),(16, 211262973904496843737891067292845711907)],#[(1, 0),(18, 66949116527902805276964647770072286003),(19, 4824358178701487681679218853031714020978750776463953831562434621750814297129558254934)],256683⟩⟩,
  ⟨31,7680,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(18, 59771065792781438812322729818000200499),(17, 60706814567639885025265941508346927329417)],#[(1, 0),(18, 59771065792781438812322729818000200499),(19, 10830465100032710044614642569090287996884144260467492670330785177306436220697558729660)],245214⟩,⟨#[(18, 58973720664812404914341235502578402099),(17, 50180658069050819755620230354430167034403)],#[(1, 0),(18, 58973720664812404914341235502578402099),(19, 8952531890528247261751302622601861106302692730727246428811977059891753294349195619670)],242347⟩⟩,
  ⟨32,4096,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(18, 13473438602817664292357355879351744964067328),(18, 13473438602817664109889731585217874383339520)],#[(1, 0),(18, 13473438602817664292357355879351744964067328),(19, 37558410329690189889889136925788538178387998719989171392950573194248469687929025855488)],158379⟩,⟨#[(17, 83078017401664758440682380300383573),(17, 83078017401664727696859524055692629)],#[(1, 0),(17, 83078017401664758440682380300383573),(18, 452316299476185959700420458583524667116471354424084951431108056971620379306)],128341⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨4,512,(-78),(-66),#[3,7,15,19,27,31,43,51,63],{11,23,35,39,47,55,59},(4, 62238247965057403618151970195548813606125530739376294681672174449125108550041),⟨#[(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248),(14, 4543497447795365486956312682037248)],#[(1, 0),(14, 4543497447795365486956312682037248),(15, 47181243677630107152811792791573897930884669117494524343071763595264),(16, 6020521358271189674621413885726041075353638374444497359510797891559943067155401086954034578756145741037568),(16, 41680453085192214668997447504012758619191125786388587039721644003261767332639636173224649362890894007160948714655495998235548485350020087808),(17, 9294983763245608454956052812827130715640238697702778069891212325472721573235345753590573228116309778977541129379567202432918859108664249409315929665066060953934407394648586152897937408),(17, 7413091852406444755454119723695450916369059596412712016071533822570041766270016178217605520532522423638952527200038439192158923962301157339357942965631372747746295809188429880980094926426421742582074322007021831092961280),(17, 5747985530730396920974687823344542658429342939474663558603065019844149546915157677581635805604966742246975537035621202674185167445935023080146911410935218385818516964205353898043435606130111481146796621467074623148972302063373678964486853361683219173343232),(17, 4365933391724240769481283715608565535194142028478979983040091416403972025103027822861535022171527252578944549476149643010061452841711680817572787281019183597189024216244529341508102272385845526177160706659477368961217986406681521164331765363515912594545325285338715597748684030313910990012416),(17, 3264368051172146210327264974441230982300833624524801646975287242900640521889209301338084179294241104499106268182482814372727041908622525158804001891993060088916369041615096997659194326802408219392015847378216907429596739780055179220223812000022918177235541061417969896446871296246915489943071298137093164337549074980045913587712)],79872⟩,⟨#[(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602),(14, 31687395852729506951895526602)],#[(1, 0),(14, 31687395852729506951895526602),(15, 82260161825726502531834473085841155319427273976284033825855892),(16, 3498853540560082368233749939095587663787830188805529580520542916782145443539410507434369411834218078),(16, 18167086247123574782474578422556650186969491128975162991440839142581482841045893582236982848841335828907570794504223561700860559012648),(16, 94328904849671008535628882898830932086949403950271699540588485625005562284158856005033874123643936549166315601665215124205937777335027130615868967636106079702119931890),(17, 1077029259941629711459857199543073166889793869438921815541522865674979205511070488715451750032886386097480634146523302050646936043921775375190851889274390469414379895035153034964688709434386736951328514342665391292),(17, 715808722296961820053120055835167850439581088566884106361463963712858390028544165559057731492531570171316323266334223702004246984766819641876887384450865604181724467140208461632961121297304077572360047548396337131375780189196785181656789069701659014),(17, 475736496652075991377319086136008314769358344806112648292962253313997829597003984777546977227879376380251474218045722762120955404597590297160214801794219029145861313111201089045871207556374655293430439289924347970578803229898625260557836197383529013921387756010910086248081489978025552),(17, 316181134983288155073987224614587156082931467167257886827658020945258232320913223184868171380917122956464464287978434601231401120890902480819568338466653980368868190526548215906151440785990310370808726303568751786738731746326945020096659078800034691680691322056050292379083726526409555645217753374974463184541174639203098)],49140⟩⟩)
private noncomputable def test := oneRow pins free more 256 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h17 : q 17 = (0,5)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h44 : q 44 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0)) (m19 : ([61] : List ℕ).contains (ix (q 19)) = false) :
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
        256 * (∑ d ∈ range (64+1), parityCharge 8 d) < 256 * (4*((137616:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,17,23,29,35,39,41,44,47,53,55,59} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h17]; exact Option.some.inj ((show seat pins 17 = some (0,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h44]; exact Option.some.inj ((show seat pins 44 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e19 : i = 19
    · subst i; unfold more; rw [m19]; decide +kernel
    simp [more,e19]
  apply account q 256 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.De463cca47c6c

namespace TileEight.Pack.D5d9b9e95d6b9
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[11368,11688,11788,12216,11848,13072,10248,13168,12532,13356,9936,12180,9756,12608,14388,14088,9756,15184,10248,13368,14304,13268,9364,19092,12680,13264,8164,12652,10188,27244,10460,15144,12988,12188,13372,26460,11368,12680,12844,18944,11368,20128,11368,14972,16872,12024,11368,28420,10248,15276,12844,15032,11368,18796,13232,19388,13164,12632,11368,34692,11368,12712,16404,15264]
private noncomputable def cols : Array ℤ := #[0,0,(-3700),(-5216),(-5216),(-3700),0,0,0,(-5216),(-7752),(-8888),(-8888),(-7752),(-5216),0,(-3672),(-7752),(-9832),(-10728),(-10728),(-9832),(-7752),0,(-5216),(-8888),(-10728),(-11240),(-11240),(-10728),(-8888),(-5216),(-5216),(-8888),(-10728),(-11240),(-11240),(-10728),(-8888),(-5216),(-3672),(-7752),(-9832),(-10728),(-10728),(-9832),(-7752),(-3620),0,(-5116),(-7752),(-8888),(-8888),(-7752),(-5120),(-20),0,0,(-3628),(-5188),(-5188),(-3628),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,some (1,0),none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (0,1),none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 17 || !([5] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,2,(-12),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(6, 2521895717148),(9, 2772281823762837547292)],#[(1, 0),(6, 2521895717148),(9, 25577116947738397668688772039326252040504)],320⟩,⟨#[(5, 9144123648),(9, 3363084287959230316908)],#[(1, 0),(5, 9144123648),(9, 31027628049984740767412585612284397807980)],364⟩⟩,
  ⟨7,6,(-51),(-61),#[6,13,20,27,34,48,62],{41,55},(3, 6179022020771219275410458137011946682763136498105864945663),⟨#[(10, 1001714102426894438456),(9, 1299593938286641600),(8, 2914027766233979116),(11, 281815544846644703803252736),(7, 51896981294955640),(10, 1001714102426894438456),(9, 1554001110178281292052)],#[(1, 0),(10, 1001714102426894438456),(11, 9683643763488688444355624620707189302995001848),(11, 139565710629276371093870201078257343977788195405036223928234465100333796),(12, 266624383351598391387318644095200343265887189501237988193624596781187290977992241717689576526273256162020),(12, 5406433493593077131110185632049358581159734916658123663632700352091004352723643904649125267911092194389299197287661903485472375644),(13, 459847938384329671437436831628803658625938366454057974461047763784226845547987265758568527826652535280815694298978873742916003186872754697807227573126147756111955493780),(13, 1234351299925135100811989108014212067635956366354971448766020333916029593130016163550505470525528020158869701754646645551613182992804406134176494456546040959427859445350562482806365962678296020136)],4646⟩,⟨#[(10, 969400744284091392000),(10, 987939185683035966386176),(9, 3289946121138136477696),(11, 307821920431754251241742336),(5, 850429477656),(10, 969400744284091392000),(9, 3992294149359264669696)],#[(1, 0),(10, 969400744284091392000),(11, 19109562291580988260178993644416957955334760710144),(11, 4116866408563257704076152946264969142235181007631392561997799221169373184),(12, 452007562809023698312817271850674970585452828485257967519981686121996372899879561725428424130304142508032),(12, 8808098128628087466260197710676108104432637039994387358816097171835400953162595468688998512853587761233487079830429261061315493912),(13, 749195020835502304222510154325771082980112920448871436510234423791236544276944310995932127410043305360235694135290578193060155317746586352347955976535113844692255244312),(13, 2101318898756104197751925401176791755956961098195966917874651404761302258835797211232723457394961246229661228977078604024693535635116765235322640070594712983327752507422964296422058914812995043352)],5358⟩⟩,
  ⟨8,4,(-40),(-24),#[7,15,31,63],{23,39,47,55},(3, 2802277560440482483855263135340758323702842490612790479140),⟨#[(6, 1121804471068),(9, 2329127622624878272512),(9, 1663745247841562460484),(8, 4923670381236372692)],#[(1, 0),(6, 1121804471068),(9, 21482410607686740257227382834735515457564),(10, 711578605886731300709544707112789687730193258214479976640440287584),(10, 972314355724068567650314073243567660732506316251700838071623285903221188280400371847732)],660⟩,⟨#[(5, 4585037952),(9, 72352301886624052),(8, 13599965151968676048),(8, 13021243770874626248)],#[(1, 0),(5, 4585037952),(9, 667332198023182216137231123692548404),(10, 309663703319032615959169951016002219117480576679017807087258837508),(10, 715608592552815718437471249764163301984941991441052558007791434475226523404895838225100)],708⟩⟩,
  ⟨9,6,(-33),(-37),#[8,17,26,62],{35,44,53},(3, 3488835562748400692399802603523903274129687244588459378980),⟨#[(8, 41786202096178204),(8, 10952930697807949968),(12, 66864935309736820720661348352),(8, 6953628399562661968)],#[(1, 0),(8, 41786202096178204),(9, 12980663159370489704695465102025170241708),(12, 26117754007368063337767525866352002428225449350003268157922976420980446479351980),(12, 518632585381952757806274019782477407609606655342281886528430405062290879058970004235684665353910684123388)],3806⟩,⟨#[(8, 38395187506481152),(8, 5773614723099553952),(12, 4062997436224352840714712),(8, 5773614723100606704)],#[(1, 0),(8, 38395187506481152),(9, 6841596292087881716241550373157966336160),(12, 580621976284733389619837641676355148207068988682213414229682987238921579006584),(12, 22432320819014544758145872253644904545704913505877651604426763643323305160660857270153742740946029579112)],2866⟩⟩,
  ⟨10,4,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(8, 8965541613573019800),(12, 50612437858136077375285772288),(8, 7785699010892557448)],#[(1, 0),(8, 8965541613573019800),(12, 1025404587496967674141173753455267869473858589985718424),(12, 20615996817041790665403540193342165098757349203370713590496743340005976604033312)],2860⟩,⟨#[(8, 11271384433069943916),(10, 222413037756112751923200),(8, 17048565505422275772)],#[(1, 0),(8, 11271384433069943916),(10, 480223778313837960241861446282951444618494060),(10, 955666852363985098476486737111135298037221921918908111302248771880)],852⟩⟩,
  ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(10, 1112520790924397056028),(7, 59005594517910632),(5, 31034602396),(1, 0),(6, 125100466638392)],#[(1, 0),(10, 1112520790924397056028),(11, 2386854663339278566307909750052918946548804575364),(11, 360691288656586046323587983214063402343491557659847698714825108574322848),(11, 54506126470877510608302515549470722210477971557962677519731031259239045443664529089702685458592),(11, 10444323224163588108269696431913341646065371968531658046821548078080747379822674487141410631574892188283817706001793240)],1158⟩,⟨#[(10, 1080225447180120268800),(5, 833249607960),(6, 2791728908800),(7, 45038759121780816),(5, 992167723932)],#[(1, 0),(10, 1080225447180120268800),(10, 34759121949103046753796336128280701564813336),(11, 84439376128587013751458933563462900264603566533921392790173226127720472),(11, 54498994855667394267854007368032296799630931016760243553462935005810397536477369361097407103080),(11, 10443245524943204825401155382551063875379172741910549722565891182386110632562742962138871978938331312386081672243798148)],1130⟩⟩,
  ⟨12,4,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩,
  ⟨13,12,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 74710629192043352530972),(8, 10995591922168404120),(7, 25088931201688648),(6, 211158453911600)],#[(1, 0),(11, 74710629192043352530972),(11, 3484052024345721280543123688132176539528793972916),(11, 678407651851786226147612845940388432292321721676402075478670767204770044),(11, 127561392082320018902452081592493775570965603291015639678096150547988221192901978177358910726444)],1332⟩,⟨#[(11, 72643584556649506848768),(6, 250139849526840),(7, 40851529897485384),(6, 211157976809520)],#[(1, 0),(11, 72643584556649506848768),(11, 1290416246697032450670903894180669548710951157816),(11, 443586437346845987094277285913854341810048716036178800373776150606037120),(11, 92076213431284077987666729016261745255294808681208514780770596789913140235427332951477930180784)],1208⟩⟩,
  ⟨14,6,(-16),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(9, 4100876638957646905368),(9, 4102683292423761690648)],#[(1, 0),(9, 4100876638957646905368),(10, 1238862978149732384058878497611269920463544368)],444⟩,⟨#[(10, 27724291505560077176),(10, 27724291505614603128)],#[(1, 0),(10, 27724291505560077176),(11, 267870598566678352305618426353341753816205040)],24⟩⟩,
  ⟨15,8,(-12),(-14),#[14],{29,44,59},(1, 18446744073709535231),⟨#[(11, 4835704433634297169642624)],#[(1, 0),(11, 4835704433634297169642624)],0⟩,⟨#[(11, 2365799998404235101728)],#[(1, 0),(11, 2365799998404235101728)],0⟩⟩,
  ⟨16,8,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(9, 580975370208215364),(9, 580975381499281888),(9, 580975381499281888)],#[(1, 0),(9, 580975370208215364),(10, 43726492166169707295193649938696997012260),(11, 54025269953742153890534559650803853394473711183199284856922644808964)],480⟩,⟨#[(9, 2846721964374864445440),(10, 642758819160343772692480),(10, 642758819160343772692480)],#[(1, 0),(9, 2846721964374864445440),(10, 1188702863899043508502178321621389071639150592),(11, 4819806143325195690410052182758794768274607119621320403881179646158503936)],544⟩⟩,
  ⟨17,16,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 74710629192043352530972),(8, 68949158248379420),(7, 25088931201688648)],#[(1, 0),(11, 74710629192043352530972),(11, 11291018853222267183878736548523295972446470200),(11, 153618846229194772482842195023299445446979970793494339113926556605661312)],1360⟩,⟨#[(11, 72643584556649506848768),(8, 61036951844214784),(7, 40851529897485384)],#[(1, 0),(11, 72643584556649506848768),(11, 10978503378495814103547474401787003398845808640),(11, 250243272035939306405839644902112244370938844228393480799754254565834824)],1304⟩⟩,
  ⟨18,6,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(9, 2658926908849413759264)],#[(1, 0),(9, 2658926908849413759264)],(-6)⟩,⟨#[(9, 1329030264442023199200)],#[(1, 0),(9, 1329030264442023199200)],(-6)⟩⟩,
  ⟨19,18,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(10, 1001714102426894438428),(7, 443267545641500),(5, 30229271452)],#[(1, 0),(10, 1001714102426894438428),(10, 1182748328413543187501171130140905492578360),(10, 1396342808894374282819973405199941658884586377698742631396175956)],978⟩,⟨#[(10, 969400744284091392000),(7, 319135415411712),(5, 850429477656)],#[(1, 0),(10, 969400744284091392000),(10, 1144562193787420278795799277811318991429632),(10, 40881974123572785351623202116469471161631081485394543663687499800)],918⟩⟩,
  ⟨20,8,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(12, 907211089797009551657600)],#[(1, 0),(12, 907211089797009551657600)],(-200)⟩,⟨#[(9, 3545235878465885012352)],#[(1, 0),(9, 3545235878465885012352)],(-8)⟩⟩,
  ⟨21,12,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(9, 2658060528884012658808),(9, 3545237004365789720792)],#[(1, 0),(9, 2658060528884012658808),(10, 937285151405394400074830285358487663385428304)],204⟩,⟨#[(10, 174787570331211685724736),(10, 174838348417010288067136)],#[(1, 0),(10, 174787570331211685724736),(11, 6762167092425650948583590106480160114122587571328)],136⟩⟩,
  ⟨22,10,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(7, 15764005550567480),(7, 36135724525435996)],#[(1, 0),(7, 15764005550567480),(8, 478997682097182028968155563188337812)],120⟩,⟨#[(7, 176763808650240),(7, 36135724525423680)],#[(1, 0),(7, 176763808650240),(8, 334423381392626808471268268225095744)],64⟩⟩,
  ⟨23,22,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(11, 83570834334296630797508),(9, 2071663723109744275456)],#[(1, 0),(11, 83570834334296630797508),(11, 5130383501861355076498906079212953824082187510980)],1444⟩,⟨#[(11, 81503789698902785163264),(9, 5628386854274494464)],#[(1, 0),(11, 81503789698902785163264),(11, 12317724787206492092000783158149953980410789888)],1416⟩⟩,
  ⟨24,8,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩,
  ⟨25,20,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(8, 22694506405056512),(8, 11551733147687211168)],#[(1, 0),(8, 22694506405056512),(9, 13651275550627750644053676614193487405216)],160⟩,⟨#[(8, 22694506405082212),(8, 5764629702984885428)],#[(1, 0),(8, 22694506405082212),(9, 6832309919961586996148017011110372888856)],180⟩⟩,
  ⟨26,12,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(8, 1441205278214217776),(8, 6931092603084509308)],#[(1, 0),(8, 1441205278214217776),(9, 9884186259744004016718116739614060427436)],144⟩,⟨#[(7, 212781471897600),(7, 54255951029212256)],#[(1, 0),(7, 212781471897600),(8, 501392633911589674071751943733153888)],96⟩⟩,
  ⟨27,18,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(12, 340342610634921182629320)],#[(1, 0),(12, 340342610634921182629320)],0⟩,⟨#[(12, 50145073179075055379212664904)],#[(1, 0),(12, 50145073179075055379212664904)],0⟩⟩,
  ⟨28,12,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(12, 226895073756614121752880)],#[(1, 0),(12, 226895073756614121752880)],0⟩,⟨#[(11, 7253556650451445754463936)],#[(1, 0),(11, 7253556650451445754463936)],0⟩⟩,
  ⟨29,28,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(11, 60538341033438250377924),(9, 2955229987333203927224)],#[(1, 0),(11, 60538341033438250377924),(11, 7320226344427114539126651688324170153511320773500)],1028⟩,⟨#[(10, 914114731352200601600),(8, 13317267243442163896)],#[(1, 0),(10, 914114731352200601600),(11, 4212705810655566995540408018771080196804203937976)],1000⟩⟩,
  ⟨31,30,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(10, 835657473817976721436),(9, 3250810238076786430256)],#[(1, 0),(10, 835657473817976721436),(11, 8050263277802965035003016473467672449890794873164)],956⟩,⟨#[(10, 803353122874428416000),(9, 2808088380307755094320)],#[(1, 0),(10, 803353122874428416000),(11, 6953289251057887140863826251387665733594027868464)],928⟩⟩,
  ⟨32,16,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(10, 652254294319454148947968),(10, 652254294161107294679040)],#[(1, 0),(10, 652254294319454148947968),(11, 25222549592836106544728426267520415534440551407616)],552⟩,⟨#[(10, 73931302967540417056),(10, 73931302864461201952)],#[(1, 0),(10, 73931302967540417056),(11, 714321255521170347420980034154649511746602048)],544⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,2,(-12),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(6, 2521895717148),(9, 2772281823762837547292)],#[(1, 0),(6, 2521895717148),(9, 25577116947738397668688772039326252040504)],320⟩,⟨#[(5, 9144123648),(9, 3363084287959230316908)],#[(1, 0),(5, 9144123648),(9, 31027628049984740767412585612284397807980)],364⟩⟩)
private noncomputable def test := oneRow pins free more 1 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h44 : q 44 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0)) (m17 : ([5] : List ℕ).contains (ix (q 17)) = false) :
    siteScore q ≤ 137615 := by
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
        1 * (∑ d ∈ range (64+1), parityCharge 8 d) < 1 * (4*((137615:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,44,47,53,55,59} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h44]; exact Option.some.inj ((show seat pins 44 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e17 : i = 17
    · subst i; unfold more; rw [m17]; decide +kernel
    simp [more,e17]
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D5d9b9e95d6b9

namespace TileEight.Pack.D915ccc780c1b
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,320,420,848,480,1716,(-1140),1760,1080,1984,(-1452),12180,(-1632),1884,2996,2584,(-1632),3956,(-1140),2368,2960,1916,(-2024),19092,1312,1904,(-3176),4548,(-1184),27244,(-928),3832,1608,800,1964,26460,0,1228,1476,18944,0,20128,0,3628,16872,608,0,28420,(-1140),3840,1524,3696,0,18796,1892,5756,1824,1280,0,34692,0,1344,4940,3960]
private noncomputable def cols : Array ℤ := #[0,11328,7728,6176,6176,7744,0,0,0,6176,3616,2480,2480,3616,6176,0,7728,3616,1536,640,640,1536,3616,0,6176,2480,640,128,128,640,2480,6176,6176,2480,640,128,128,640,2480,6176,7728,3616,1536,640,640,1536,3616,7824,0,6208,3616,2480,2480,3616,6272,11536,0,0,7728,6176,6176,7728,11296,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,some (1,0),none,none,some (0,7),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 55 || !([1,62] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,2,(-12),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(6, 1683763627520),(7, 45283936247219248)],#[(1, 0),(6, 1683763627520),(7, 25612683330921331939980980003888)],72⟩,⟨#[(5, 9135472896),(8, 17359371260465776880)],#[(1, 0),(5, 9135472896),(9, 20458231317371680458532387372242229653744)],240⟩⟩,
  ⟨7,6,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(10, 997097908406494003200),(8, 6782513308037360),(8, 599093856906006704),(9, 2437861816771129901320),(7, 54324696476299360),(10, 997097908406494003200),(10, 510624890157907675963920),(8, 15046755262318248144)],#[(1, 0),(10, 997097908406494003200),(11, 9638759019683675079314583814647143394229518576),(11, 29077079547756139708717051060107169136527830668445693988055882494640544),(11, 142132298479211254394426596766334309947799228791632926015807911598716751987043350466957889520296),(11, 29047306611436936459368104771012073205731510136328609063442007752545200891382802462187829551728948882816201042359960328),(12, 19289483636430684697802261100321491980686266489545326738499628529148143472356069497401866241345532873898705736090738459153810477730070238724243324498510600),(12, 810863970023045162838175879149312308789363604533954011361631020535305269962855382960751326789786202861105643542295063530751877830084558539975425866684940983376109884675364338763032),(12, 19761256476036862000175209923400690871986983071176811232312057490104605041465294724912487260337783864402174904949181931916539643191648804576975563480486284975719167983137742468714416956996076609968824157672)],3234⟩,⟨#[(10, 997097908406494003200),(9, 2809389937116342931456),(9, 3548705928418659745792),(9, 2439734744664800104712),(7, 36310289309769792),(10, 997097908406494003200),(10, 708355594032869363827272),(9, 4288019082929389084672)],#[(1, 0),(10, 997097908406494003200),(11, 6955162774821197253386026276616640044370144985088),(11, 2376817135658000585524868850306309443357406686130008649316661658360938496),(11, 496912744926107848651947011249561283072819423852931765968955793517073678256823236146990065860872),(11, 80137251551160754813497648072048999601656812718180291820512498188243117051925043008753747292920195484033161314938732872),(12, 53236285252406279942702130402861637648872271641113883143166714616635390561887335956462661208252516976684772192538084301627919338987379390684805625834799432),(12, 1637727145652127552666802136027556028160336261180556115475849759340306966931347855174014899745427967812045500004385166949185131822863195787162455861167507872146758338041903999550352),(12, 40772797882959466177157074817335800701472653441696030214008754741864886454140524118061753636498812580269822838616291253417415791545037420509247968719283521798603202604439754011617585820590717951872638845840)],3802⟩⟩,
  ⟨8,4,(-40),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(7, 106395064470528),(9, 3770499201752799129600),(9, 2879142801938575261888),(7, 36488959899339776),(9, 2584426119720995913888)],#[(1, 0),(7, 106395064470528),(9, 34780720229474281868737585053324997046272),(10, 1185960011919770788879565295291008587595224159888038197881429254336),(10, 1524617225482066931142105048558226787633493371132137107657162829412955513771920374063296),(11, 83889970677459706867723373996309681340146230575173615452082912751334725857691541475380522909065057875496026514209358176)],1008⟩,⟨#[(7, 283141558899712),(9, 1160822642505335096),(9, 3400119771969949347952),(9, 2365080553321113079808),(8, 17935796622510274576)],#[(1, 0),(7, 283141558899712),(9, 10706699100748011452477742659284418872),(10, 606240804346776302236185901763798860899966778745401960028577415592),(11, 325579565585462039880173922257091290713565500742979727223708248855865703245333879916121444745640),(11, 68753135305469548627734414026226792750771808144069799757372107265857868387118839317696921043578447848973000469442920888)],936⟩⟩,
  ⟨9,6,(-33),(-37),#[8,17,26,62],{35,44,53},(3, 3488835562748400692399802603523903274129687244588459378980),⟨#[(8, 54254922664820736),(8, 12682348483966963904),(12, 68258335584448339166376493056),(8, 16190634931431440560)],#[(1, 0),(8, 54254922664820736),(9, 15033688299020359238892180822463860637888),(12, 26812753996299003828577379983662396056252472084403341025558108532486408063942848),(13, 147620105004864574566128842273435014468313568203742720024473566838406411893200319240344210235911114031815047119216)],4130⟩,⟨#[(8, 617152099524853760),(8, 13889313184913879040),(12, 3401764644502000797321688),(9, 12656920)],#[(1, 0),(8, 617152099524853760),(9, 17070055173485981777841533013529639116800),(12, 1449027322429330093406109781615767433569885672161899409237432778287410647435736),(12, 28028264694589910721660270631538359961775594749647706449814245173576942911591483282080382706020045949680)],2850⟩⟩,
  ⟨10,4,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(8, 9254897786149699712),(12, 45814361934534099031167467520),(8, 12700326871055753392)],#[(1, 0),(8, 9254897786149699712),(12, 934091055790694778262044704449900364925657446233276544),(12, 19341972794407212751579047449220198148631546155513489012179802027305566959370544)],2656⟩,⟨#[(7, 63546304826980464),(9, 6357413653972516864),(8, 16190616582267895984)],#[(1, 0),(7, 63546304826980464),(10, 156737546846446541606089527262510528239616112),(10, 553996361281893412745183660630307541121519772856171374687553880352)],736⟩⟩,
  ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(10, 1107904596903996620800),(7, 45387861637212240),(5, 17734058496),(4, 2148040712),(6, 140738033616928)],#[(1, 0),(10, 1107904596903996620800),(11, 1838479186386437031079371556683036129360487678032),(11, 277823119662263390177739778239316921232076627740032321256000545146044496),(11, 46157330541341110181022768631830331036014955212241658185485129830509895114271255175693879787608),(11, 9498058892772766043852348750388236383542524372004632863270774317310027668110947258893425122091683672774635953586290808)],1102⟩,⟨#[(10, 1107922611302522880000),(7, 36310289309767744),(7, 283678329544704),(5, 842376429592),(1, 0)],#[(1, 0),(10, 1107922611302522880000),(11, 1472925371092102287355881505595630554698374709312),(11, 222582215288637323161207287907484107116977387657597313951158398214996032),(11, 46157336513107182947293244537690448011518741078979414218121619662754424686259455742616327471192),(11, 6975099484417043878378203847967051460221332709551491018457271039559901299933442815750839183765747427856152667174781016)],1134⟩⟩,
  ⟨12,4,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩,
  ⟨13,12,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 74415337101272803147776),(8, 9259401385777070208),(7, 27447108765757488),(1, 0)],#[(1, 0),(11, 74415337101272803147776),(11, 2935676547392879745314585494762293722340477075584),(11, 609349728716217451393813818510193833615462850685602613453022001728127152),(11, 92082327527525640234580003582052743886063421433048357146130675469056472449117445264556962414768)],1280⟩,⟨#[(11, 74415337101272803147776),(7, 54465433964654688),(6, 214456307223600),(6, 140772393484320)],#[(1, 0),(11, 74415337101272803147776),(11, 2204568742494567782324564357145550287006976868448),(11, 498867840914006751070232467700807985834664437925629537041311444779663504),(11, 92082327524610213347956926051097889475823142937100397297782765059048867308561551779383543660720)],1232⟩⟩,
  ⟨14,6,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(8, 17347954138280892416),(9, 2438868091459935928344),(9, 2070797901120648785920)],#[(1, 0),(8, 17347954138280892416),(9, 42951484663589017281316284779697593671704),(10, 1199162577093728794213638046939455610430961632529598502017439940632)],288⟩,⟨#[(9, 665379834371460219256),(9, 1155179372209156440),(9, 850493792465200)],#[(1, 0),(9, 665379834371460219256),(10, 100538647983976485743736354839577547770643152),(11, 248692139989764039120224825180633022490136420891400263070097861351834624)],416⟩⟩,
  ⟨15,8,(-12),(-14),#[14],{29,44,59},(1, 18446744073709535231),⟨#[(11, 4835704433634297169642624)],#[(1, 0),(11, 4835704433634297169642624)],0⟩,⟨#[(11, 2365799998404235101728)],#[(1, 0),(11, 2365799998404235101728)],0⟩⟩,
  ⟨16,8,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(9, 580975381516091800),(10, 37037779532669977120),(10, 37037779532669977120)],#[(1, 0),(9, 580975381516091800),(10, 43726492166249012904592092583604794655672),(11, 54025269953748286867315592069893311490503733820598793093839066236376)],544⟩,⟨#[(9, 2956962194246206496768),(9, 2956965011194996858880),(9, 2956965011194996858880)],#[(1, 0),(9, 2956962194246206496768),(10, 892879961647980760621185139397635867378991104),(10, 1581202782228695059051580003151637040776222679387843630600063827968)],320⟩⟩,
  ⟨17,16,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 74415337101272803147776),(8, 67818843047784448),(1, 0)],#[(1, 0),(11, 74415337101272803147776),(11, 11246373785404202458117127670418111319074897920),(11, 1699503955776531892610152404266334393684355446373167419440666863697920)],1280⟩,⟨#[(11, 74415337101272803147776),(8, 67818843047784448),(7, 425511001534464)],#[(1, 0),(11, 74415337101272803147776),(11, 11246373785404202458117127670418111319074897920),(11, 1699503975078628928389367301689765720740782447260283790290918645399552)],1376⟩⟩,
  ⟨18,6,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(9, 2658926908849413759264)],#[(1, 0),(9, 2658926908849413759264)],(-6)⟩,⟨#[(9, 1329030264442023199200)],#[(1, 0),(9, 1329030264442023199200)],(-6)⟩⟩,
  ⟨19,18,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(10, 997097908406494003200),(7, 425536972664832),(1, 0)],#[(1, 0),(10, 997097908406494003200),(10, 1177293166324097057686118008379535992389632),(10, 1389902447290098615335626003998451210083016538997865249311129600)],942⟩,⟨#[(10, 997097908406494003200),(8, 45212333145890816),(1, 0)],#[(1, 0),(10, 997097908406494003200),(11, 9639499835653674570396222813449747256607178752),(11, 1456680029936587719867983000808278061438991425218286466807533707919360)],1006⟩⟩,
  ⟨20,8,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(12, 907211089797009551657600)],#[(1, 0),(12, 907211089797009551657600)],(-200)⟩,⟨#[(9, 3545235878465885012352)],#[(1, 0),(9, 3545235878465885012352)],(-8)⟩⟩,
  ⟨21,12,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(9, 2731991620917741588584),(9, 3545237004365800194240)],#[(1, 0),(9, 2731991620917741588584),(10, 948446423684619813533623515779142087852040488)],188⟩,⟨#[(10, 113336795588871569310272),(10, 113447584139704900289088)],#[(1, 0),(10, 113336795588871569310272),(11, 4386646829134535387684311835109769258252346524800)],84⟩⟩,
  ⟨22,10,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(7, 36026320294912),(7, 36135724525427776)],#[(1, 0),(7, 36026320294912),(8, 333774344285309955017719548370511936)],64⟩,⟨#[(7, 106395064472576),(7, 36135724525425728)],#[(1, 0),(7, 106395064472576),(8, 334098862838968381744485112204519488)],64⟩⟩,
  ⟨23,22,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(11, 83275542243526081463488),(9, 6061578495927164928)],#[(1, 0),(11, 83275542243526081463488),(11, 12585595194114880446570436426781061900640748736)],1464⟩,⟨#[(11, 83275542243526081462272),(9, 6061578495927164928)],#[(1, 0),(11, 83275542243526081462272),(11, 12585595194114880446570436426781061900639879168)],1464⟩⟩,
  ⟨24,8,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩,
  ⟨25,20,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(8, 22694402923188224),(8, 11551733251169079456)],#[(1, 0),(8, 22694402923188224),(9, 13651275535386232880372074667982981292192)],160⟩,⟨#[(8, 22694402923200512),(8, 8079457938466427040)],#[(1, 0),(8, 22694402923200512),(9, 9559896156986534634849384051434286366880)],160⟩⟩,
  ⟨26,12,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(7, 72043983542272),(7, 54255951029217376)],#[(1, 0),(7, 72043983542272),(8, 500743596804272820618220816064090208)],96⟩,⟨#[(7, 212781471897600),(7, 54255951029213280)],#[(1, 0),(7, 212781471897600),(8, 501392633911589674071751943733153888)],96⟩⟩,
  ⟨27,18,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(12, 340342610634921182629320)],#[(1, 0),(12, 340342610634921182629320)],0⟩,⟨#[(12, 50145073179075055379212664904)],#[(1, 0),(12, 50145073179075055379212664904)],0⟩⟩,
  ⟨28,12,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(8, 1742893264514095304),(8, 13511006664300720)],#[(1, 0),(8, 1742893264514095304),(9, 2053688453092977498553018842954793664888)],200⟩,⟨#[(9, 2292737266580937793536),(9, 2734594147897168625712)],#[(1, 0),(9, 2292737266580937793536),(10, 759031849191326613734346449755522954956996656)],296⟩⟩,
  ⟨29,28,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(10, 941829892263730004672),(9, 2807367804367367405712)],#[(1, 0),(10, 941829892263730004672),(11, 6954627905768580851212109176912524795230082171728)],1008⟩,⟨#[(10, 941829892263746781184),(8, 10430442290111627408)],#[(1, 0),(10, 941829892263746781184),(11, 3299088881277083445280943956761051717556693237904)],1008⟩⟩,
  ⟨31,30,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(10, 831041279797567898200),(9, 3250810519551763140888)],#[(1, 0),(10, 831041279797567898200),(11, 8050218654523857466946391732397429180797032547184)],952⟩,⟨#[(10, 831050286996822638592),(9, 2586727732898217185560)],#[(1, 0),(10, 831050286996822638592),(11, 6405226137058798561756682910642735666924949029144)],952⟩⟩,
  ⟨32,16,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(9, 4065645693494922084352),(9, 4065069228894327947264)],#[(1, 0),(9, 4065645693494922084352),(10, 1227696266799553517528484302496538526872567808)],440⟩,⟨#[(10, 73922286998004433472),(10, 73922286877745349184)],#[(1, 0),(10, 73922286998004433472),(11, 714321234284701561409778057675703162687849600)],576⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,2,(-12),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(6, 1683763627520),(7, 45283936247219248)],#[(1, 0),(6, 1683763627520),(7, 25612683330921331939980980003888)],72⟩,⟨#[(5, 9135472896),(8, 17359371260465776880)],#[(1, 0),(5, 9135472896),(9, 20458231317371680458532387372242229653744)],240⟩⟩)
private noncomputable def test := oneRow pins free more 1 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h44 : q 44 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h59 : q 59 = (0,0)) (m55 : ([1,62] : List ℕ).contains (ix (q 55)) = false) :
    siteScore q ≤ 137558 := by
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
        1 * (∑ d ∈ range (64+1), parityCharge 8 d) < 1 * (4*((137558:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,44,47,53,59} : Finset I) := by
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
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h44]; exact Option.some.inj ((show seat pins 44 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e55 : i = 55
    · subst i; unfold more; rw [m55]; decide +kernel
    simp [more,e55]
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D915ccc780c1b

namespace TileEight.Pack.D5706a3234a8c
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[11388,11708,11808,12236,11868,13088,10248,13180,12500,13340,9936,12180,9756,13114,14400,14088,9756,15016,10248,13420,14354,13280,9364,19092,12684,13340,8228,15572,10172,27244,10452,15216,12980,12172,13368,26460,11388,12568,12880,18944,11388,20128,11388,14984,16872,11996,11388,28420,10248,15260,12832,15100,11388,18796,13264,16342,13196,12636,11388,34692,11388,12724,16258,15292]
private noncomputable def cols : Array ℤ := #[0,0,(-3660),(-5212),(-5212),(-3660),0,0,(-88),(-5212),(-7756),(-8908),(-8908),(-7756),(-5212),0,(-3660),(-7756),(-9852),(-10748),(-10748),(-9852),(-7756),0,(-5212),(-8908),(-10748),(-11260),(-11260),(-10748),(-8908),(-5212),(-5212),(-8908),(-10748),(-11260),(-11260),(-10748),(-8908),(-5212),(-3660),(-7756),(-9852),(-10748),(-10748),(-9852),(-7756),(-3580),0,(-5132),(-7756),(-8908),(-8908),(-7756),(-5132),132,0,0,(-3644),(-5212),(-5212),(-3644),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,some (0,1),none,none,some (0,7),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,2,(-12),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(6, 1684036257280),(9, 3696135197366222508400)],#[(1, 0),(6, 1684036257280),(9, 34098826237153487670876927530664609386864)],392⟩,⟨#[(5, 576088457472),(9, 2883178875475789349160)],#[(1, 0),(5, 576088457472),(9, 27959088318807563695545899484002893586728)],312⟩⟩,
  ⟨7,6,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(10, 997097908406494003200),(9, 1768873590296035616),(8, 605866883027064518),(9, 2606333595324070908200),(7, 63191162571208816),(10, 997097908406494003200),(10, 959577149323397804372732),(9, 2255664965287780935966)],#[(1, 0),(10, 997097908406494003200),(11, 9639162110786393524227440642293692542977573152),(11, 29077100978693611989026351221363477296310364049612450661092471582896614),(11, 151523549066706873898462008529422315771298494614809101332084506544691498688694127047031437619982),(11, 31727952431040498366952564577384595060898620490682330161679527852060282819653444568877963849038683906906282158521250686),(12, 21070642980501501095493067361170910814225520274061800927118114699198517828056534146948271247322177294731635448342317640368702241584555847249827598600889214),(12, 1230375434129724578076744013597448528951375084131261421852310696265219013390713489487991028966546945361792885398905366163778655487334514630077766813733168748408075781033181906314874),(12, 28581399790522038345386281511322877622573073045564588614609754282567320519624709659502970724517060099274441580686809010610302251228539948409163461741239842443697589109004645966395410011317871300474026559384)],3714⟩,⟨#[(10, 997097908406494003200),(9, 4251048345452050695168),(9, 3326911808030196155392),(9, 2957250696194285397312),(6, 142937056872480),(10, 997097908406494003200),(10, 1153383754336818903909328),(9, 4343468178214210765014)],#[(1, 0),(10, 997097908406494003200),(11, 10519313323700468072962379325303539012034887352320),(11, 2832554922762537825138451268424237507518621632368067196290957173916893184),(11, 594999106126188781315326495611068284166626654713438373455741016742933741832509844384230381257024),(11, 92436683066230308842385845359592457667744645593989014645436211951076680420452115184143146525542318684480234476836094304),(12, 61408663419228434365390508381460207285538877472087575986240481097759060858817176307153251089507376730593765925382752515398311669408225851191611716960780640),(12, 2176809510156324928475300120290063194595285774529829375981803657944631841726128891267011991361773169070612469668604518650399806750612328719395616999144755314648132977134662532531504),(13, 3697234535314301742014071488270019025315506877307765395100267447686799033934148927236591448112869759886571384487803400555918097714490001554386725764677482696804296344967451670512505383923862221381608650236173322703518615046)],4342⟩⟩,
  ⟨8,4,(-40),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(5, 567489856016),(9, 2698495131678333206528),(8, 10109609196785011852),(5, 566944080400),(7, 65306207364790900)],#[(1, 0),(5, 567489856016),(9, 26253017678064731866105832725400629813264),(9, 352205598741696498748923198321350707402126683567441270880412),(9, 3364541958895637709685287642679056860675837049540961046688583576025017300900012),(10, 1331529519070208477200292029460230181698822950505205791798855096274370708276122089158304417461528078219247904)],580⟩,⟨#[(5, 566952985104),(9, 147573965822546297120),(8, 10142317741961380032),(9, 2864829815205983309110),(8, 10127623645964271756)],#[(1, 0),(5, 566952985104),(9, 2727581171860238567011982657659882070320),(9, 135301638818257670137968674922668781997751943483829946409456),(10, 937380468045327144715545905117996805242467980026732637402846157505226577355062565968678),(10, 1428067203015425224401265149304338865510429432580425121145516075874062637999252009052720844311592012694342578)],946⟩⟩,
  ⟨9,6,(-35),(-35),#[8,17,26,62],{35,44,53},(3, 3488835562748400692399802603523903274129687244588459378980),⟨#[(8, 40691209245593600),(8, 10376505475022741696),(12, 67948548324720841667240984576),(8, 9259542121126330496)],#[(1, 0),(8, 40691209245593600),(9, 12298111091727557811401073202800489570496),(12, 26465208049143006535959589073337901876267504930941085074154805581483627781226688),(12, 529833906820436568447122528590170556425387146662797817338098904604713744861541859168401561988679085785408)],3970⟩,⟨#[(8, 40691209245597696),(9, 1330764723156966023472),(12, 3401746197757926819334616),(8, 2314885392843694272)],#[(1, 0),(8, 40691209245597696),(9, 12298111061244406227308781822867738435888),(12, 1043656035599338330892291786482052688569204965921322882618467929774671049427720),(12, 24667827028504535612576948070337401562914809520757731865943300353978020827610884546360540661816278551496)],2834⟩⟩,
  ⟨10,4,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(8, 10412463696860188816),(12, 51695937550162946030218166272),(8, 11551891373889200288)],#[(1, 0),(8, 10412463696860188816),(12, 1053846509589253560315156692407417187843942791876427920),(12, 21542559742589116437206395028540376219917921910240642888765362233497189039063344)],2960⟩,⟨#[(8, 9259524531079381120),(9, 5277114896679436288),(8, 15010655887709708448)],#[(1, 0),(8, 9259524531079381120),(10, 178978444925273924035654248116403151189442688),(10, 553899970132188712178938932417370666144060171229083899321429295392)],752⟩⟩,
  ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(10, 1107904596903996620800),(7, 54465983720468576),(6, 2233928386560),(4, 2148040840),(6, 211107050425392)],#[(1, 0),(10, 1107904596903996620800),(11, 2204033088835593012574382125491407847027237781600),(11, 333064076724189752778604866033436057545017342462642988505807715632742496),(11, 54505107952889343365259381326626517521397445823765844551605713189014368253014647421349526585448),(11, 12021019504316568680870216867567535510754726272360946066340594981586226830481775333589666699965736381836000502462202008)],1150⟩,⟨#[(10, 1107922611302522880000),(6, 177571809461800),(6, 3350619950080),(6, 246343098630200),(1, 0)],#[(1, 0),(10, 1107922611302522880000),(11, 924594517375833019248248344450151152269278527528),(11, 139720786280981453142812208820620522554883839873578388016714988572852264),(11, 50331222233484167521588069950001429744593821525342714839651666828578433286938639039743957991520),(11, 7605839261352611770984076781108968593792845749142934914594410996364121802947130122869015477508863540773174991738962016)],1126⟩⟩,
  ⟨12,4,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩,
  ⟨13,12,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 74415337101272803147776),(7, 63546854582794352),(7, 18368991010760736),(1, 0)],#[(1, 0),(11, 74415337101272803147776),(11, 2570122644943723763819574925953922004673726972016),(11, 498867840933299427853676016802771474052239627041206313189433533840752784),(11, 75386776684958683068815300456154925696692013344281164024903188549097744743943899196961753137296)],1248⟩,⟨#[(11, 74415337101272803147776),(7, 36169551821410368),(6, 142970871482400),(6, 211158590226480)],#[(1, 0),(11, 74415337101272803147776),(11, 1473460937596255819334543219528806851673476661312),(11, 333145009239629715760025765139674446489829602459035086645928742948601952),(11, 75386776682043256182192222925200071286451734848333204176555278139090139603388005711788334383248)],1200⟩⟩,
  ⟨14,6,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(9, 2658747899568906579968),(9, 2808958429364943335424),(9, 3178611633885567549440)],#[(1, 0),(9, 2658747899568906579968),(10, 825901428178416849535409008468829409730650112),(10, 1541659200557264395935024469112046115297126901652549428159484854272)],368⟩,⟨#[(9, 470138822465882572),(9, 471834151053125068),(9, 470138822465882572)],#[(1, 0),(9, 470138822465882572),(10, 35519851544107766803493723515700890172312),(11, 43890611409220934846089167470166063416574027816888976730078606677348)],462⟩⟩,
  ⟨15,8,(-14),(-12),#[14],{29,44,59},(1, 18446744073709535231),⟨#[(11, 2365799998404235101728)],#[(1, 0),(11, 2365799998404235101728)],0⟩,⟨#[(11, 4835704433634297169642624)],#[(1, 0),(11, 4835704433634297169642624)],0⟩⟩,
  ⟨16,8,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(9, 580975656931895604),(10, 37037779532669981220),(10, 37015261504468357668)],#[(1, 0),(9, 580975656931895604),(10, 43726497363621430440920041376598576784216),(11, 54025271561471352154278017233517334816602891731783232144051299870076)],548⟩,⟨#[(9, 2514535891808399933440),(10, 604961422521305009258496),(10, 604961422521305009258496)],#[(1, 0),(9, 2514535891808399933440),(10, 1093870187782058232980244874517137724606021632),(11, 4474597440379759462799649498333771393094423859905020819291354852411637760)],512⟩⟩,
  ⟨17,16,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 74415337101272803147776),(8, 67818912035696640),(7, 354614143887360)],#[(1, 0),(11, 74415337101272803147776),(11, 11246373785404202458117127670418111319074897920),(11, 1699503968647736667241517601035269648215719408734691740916888958369792)],1360⟩,⟨#[(11, 74415337101272803147776),(8, 67818912035696640),(7, 354614143887360)],#[(1, 0),(11, 74415337101272803147776),(11, 11246373785404202458117127670418111319074897920),(11, 1699503968647736667241517601035269648215719408734691740916888958369792)],1360⟩⟩,
  ⟨18,6,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(9, 2658926908849413759264)],#[(1, 0),(9, 2658926908849413759264)],(-6)⟩,⟨#[(9, 1329030264442023199200)],#[(1, 0),(9, 1329030264442023199200)],(-6)⟩⟩,
  ⟨19,18,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(10, 997097908406494003200),(8, 40691347221417984),(5, 549773132304)],#[(1, 0),(10, 997097908406494003200),(10, 1177357031636363744083952776634303245025280),(11, 56697610750928248659140696914111501311721500347003919480588831108595728)],1006⟩,⟨#[(10, 997097908406494003200),(8, 40691347221417984),(1, 0)],#[(1, 0),(10, 997097908406494003200),(10, 1177357031636363744083952776634303245025280),(10, 1389977846142615166198994541809235546158208196616341861291622400)],990⟩⟩,
  ⟨20,8,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(12, 907211089797009551657600)],#[(1, 0),(12, 907211089797009551657600)],(-200)⟩,⟨#[(9, 3545235878465885012352)],#[(1, 0),(9, 3545235878465885012352)],(-8)⟩⟩,
  ⟨21,12,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(9, 2658060528883996394594),(9, 3545237004365800195266)],#[(1, 0),(9, 2658060528883996394594),(10, 937285151405394323295925483228665882480087332)],182⟩,⟨#[(10, 134608217615066235961920),(10, 134698233312618303750720)],#[(1, 0),(10, 134608217615066235961920),(11, 5208942304889152312610985082891827631438199194752)],102⟩⟩,
  ⟨22,10,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(7, 18015798871073824),(7, 36135724525432896)],#[(1, 0),(7, 18015798871073824),(8, 499766862074553102845607518459693152)],96⟩,⟨#[(7, 176763808650240),(7, 36135724525423680)],#[(1, 0),(7, 176763808650240),(8, 334423381392626808471268268225095744)],64⟩⟩,
  ⟨23,22,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(11, 83275542243526081463488),(9, 2293457843635911565312)],#[(1, 0),(11, 83275542243526081463488),(11, 5678669732255981485755399592268186159894120924352)],1464⟩,⟨#[(11, 81504654812449964457984),(9, 6061578495927164928)],#[(1, 0),(11, 81504654812449964457984),(11, 12317855583303615328502037871660027763474202624)],1464⟩⟩,
  ⟨24,8,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩,
  ⟨25,20,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(8, 22694471911100416),(8, 11551733182181167264)],#[(1, 0),(8, 22694471911100416),(9, 13651275545547244722826475965456652034208)],160⟩,⟨#[(8, 22694471911112752),(8, 8079457869478514848)],#[(1, 0),(8, 22694471911112752),(9, 9559896167147546477303785348907957108944)],160⟩⟩,
  ⟨26,12,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(7, 18016073748850720),(7, 36100815031382080)],#[(1, 0),(7, 18016073748850720),(8, 499767495899891143468375613463629920)],96⟩,⟨#[(7, 211673302702080),(7, 36100815031371840)],#[(1, 0),(7, 211673302702080),(8, 334585006844193834228035240628088896)],64⟩⟩,
  ⟨27,18,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(12, 340342610634921182629320)],#[(1, 0),(12, 340342610634921182629320)],0⟩,⟨#[(12, 50145073179075055379212664904)],#[(1, 0),(12, 50145073179075055379212664904)],0⟩⟩,
  ⟨28,12,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(9, 442723559858240686434),(9, 757181201469022628228)],#[(1, 0),(9, 442723559858240686434),(10, 181324396322801260033117959942623034153392870)],436⟩,⟨#[(9, 3882263905595572617264),(9, 3993155466355418339388)],#[(1, 0),(9, 3882263905595572617264),(10, 1188740959697997546328224051314302543642816620)],480⟩⟩,
  ⟨29,28,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(11, 60243625685032487191232),(9, 3103092170299032060080)],#[(1, 0),(11, 60243625685032487191232),(11, 7685735710752004964589642812668964035068981871472)],1040⟩,⟨#[(11, 60243049224280116658176),(8, 12745310090768212144)],#[(1, 0),(11, 60243049224280116658176),(11, 4030196599148221626903182706050732975962393084080)],1040⟩⟩,
  ⟨31,30,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(10, 831050295801513984600),(9, 3324741611034670915872)],#[(1, 0),(10, 831050295801513984600),(11, 8232995649325856461170898464648488742023088538488)],960⟩,⟨#[(10, 831050295801513984000),(9, 2660657979956203217184)],#[(1, 0),(10, 831050295801513984000),(11, 6588003088304654590101066319581845476884673954080)],960⟩⟩,
  ⟨32,16,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(10, 628614800800596958969856),(10, 628614764582636661833728)],#[(1, 0),(10, 628614800800596958969856),(11, 24308620365955077345349654107487646844944637886464)],532⟩,⟨#[(10, 73962858981351748184),(10, 73962858878272533080)],#[(1, 0),(10, 73962858981351748184),(11, 714473776494682534265674662025206028891759792)],600⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,2,(-12),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(6, 1684036257280),(9, 3696135197366222508400)],#[(1, 0),(6, 1684036257280),(9, 34098826237153487670876927530664609386864)],392⟩,⟨#[(5, 576088457472),(9, 2883178875475789349160)],#[(1, 0),(5, 576088457472),(9, 27959088318807563695545899484002893586728)],312⟩⟩)
private noncomputable def test := oneRow pins free more 1 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h44 : q 44 = (0,1)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137613 := by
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
        1 * (∑ d ∈ range (64+1), parityCharge 8 d) < 1 * (4*((137613:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,44,47,53,59} : Finset I) := by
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
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h44]; exact Option.some.inj ((show seat pins 44 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D5706a3234a8c

namespace TileEight.Pack.Dd0fa992d1d74
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[45594,46874,47274,48986,47514,52381,40906,52801,49812,53453,39594,48720,38938,52191,57694,55949,38938,61637,40906,55156,57082,52964,37370,76368,50778,53530,32302,62378,40602,108976,41818,61736,51770,48602,53258,105840,45594,50186,51626,75776,45594,80512,45594,60042,65249,47898,45594,113680,40906,60864,51626,60404,45594,75184,52970,67210,52826,50586,45594,138768,45594,51034,66557,62261]
private noncomputable def cols : Array ℤ := #[0,(-371),(-14579),(-20826),(-20826),(-14643),0,0,(-768),(-20826),(-31066),(-35674),(-35674),(-31066),(-20826),0,(-14707),(-31053),(-39450),(-43034),(-43034),(-39450),(-31066),0,(-20826),(-35674),(-43034),(-45082),(-45082),(-43034),(-35674),(-20826),(-20826),(-35674),(-43034),(-45082),(-45082),(-43034),(-35674),(-20762),(-14643),(-31066),(-39450),(-43034),(-43034),(-39450),(-31066),(-14438),0,(-20531),(-31066),(-35674),(-35674),(-31066),(-20826),397,0,0,(-14554),(-20826),(-20826),(-14618),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 44 || !([1,8] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,8,(-12),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(8, 30836272515801088),(10, 695937373944362199056832)],#[(1, 0),(8, 30836272515801088),(10, 821897222232649128303051074573439485883220416)],557⟩,⟨#[(8, 949570321618116608),(11, 154814776483113661350663155)],#[(1, 0),(8, 949570321618116608),(11, 23692819811528104084353550048722031807258297408499)],1024⟩⟩,
  ⟨7,24,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(12, 16626789294431236903403520),(11, 12771397447679262143654),(10, 782502420409976409869),(11, 184753630659922562711434438),(9, 3548692417619693863296),(12, 16626789294431236903403520),(12, 68722448298495732687608614368),(10, 847533221356467959576461)],#[(1, 0),(12, 16626789294431236903403520),(13, 2634314084894389280558669126080107758051829269463352486),(13, 6522359991200185297349664194790655340975298637200470573306180250695207134421739443),(13, 45940459154504501075948912835360186406090214215423376307179509301220459017110593636132407311595182986522469543033),(13, 149473006162372437076696600105598075771711842352563571452626432161618623914353707478703292451027784281515457235315135340110136719998209961465),(14, 1627299897582055664500707733138502611643499462017885280592398430417284050229860521576937017294212974179765841866856634831113180749559451300371417849538419428648749620245632897666553),(14, 1656162556093889810141387335908954681385524163728836618861298025207979421823296657721584361788299557048087876038476660155074569641752375619698549799727608049646608633062784446178138784368922458623454084984101849),(14, 597815074495419105236200019037821192900668659542331490223745835048038258410031689796573320799957908640176964567627075890463967478540987828688939094012779108912301427113363188834549226462407965340915749533857330757210340301257425764016037734)],15054⟩,⟨#[(12, 16626789294431236903403520),(11, 286354917615968275122421760),(11, 270931674450342140047720448),(11, 231319999048578288520779258),(9, 3548692417619693863296),(12, 16626789294431236903403520),(12, 67600291099979238797097987494),(11, 166459695053069478246116237)],#[(1, 0),(12, 16626789294431236903403520),(13, 11614237950341824984118489380260234077613739792405462777856),(13, 55956145256296436017379875981679719287769158688120884359247159788472732305607831846912),(14, 52618719969133548986369443187654082731501866761178523826473175750035498985071571176874211974538203106755658922033001956858),(14, 17903134392527729715871540899183960471776278293312174214414169170215317626635854865525577162060604296755040439695988292630972479737001796867914560604026),(14, 5673729777850644008628254476012161762314690828854188546244998346146307332205476098838308945273081919219165188923020887345010585571101008151099021051844792849342312434242541906200442),(14, 2919905149544028265195806917434480989205053387748908945976008957992441269750787232764079361151428678812627185970441932651746012967680329802420060369558544690134184328343538304053078228937305168724320823455257888),(15, 74748316846397731085241514528405866352819646096096935289802049178134568216144807170711125719352901366433977063869993615320241291088171531047738407841434472176957476259879624432044891424947300102673215426452519959817816540575006022479472528010888600802990253)],17237⟩⟩,
  ⟨8,16,(-40),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(5, 851968),(11, 224514563991693069355399168),(10, 665205183886257894772275),(7, 51062220327497050),(8, 16609499728476694246)],#[(1, 0),(5, 851968),(11, 33927971571062323282443295504161938878586363656192),(12, 14825006808804404445344186790991530162536030782360549822444167243151009072390707),(12, 299358976861219359198759255979344456825776943675274679186846508042656305088589620048747150060926983160461),(12, 6413364430454788614011941455056436818856134757799085499007865221679425952948989401581670369676291580344513192649790358289632568179)],2368⟩,⟨#[(5, 27709466425),(11, 24584016157240403219879),(10, 907580673328745433268992),(7, 36312471018938432),(10, 680685504838366839505472)],#[(1, 0),(5, 27709466425),(11, 3715031485288908497532203856413695537216095680),(12, 5559966068344140453532173531426070303368348528572165877698620956179658210805952),(12, 116506551332802638215216621085742502326679555039970831107225031384718285136562256130312802302431926946048),(12, 3813572013132394994075653640479470268745085983947050171004931264853404195850299734170884691080521049105738320705168718132793314112)],2880⟩⟩,
  ⟨9,24,(-35),(-37),#[8,17,26,44,62],{35,53},(3, 4385564382089355076344451065369253057656293429095328832365),⟨#[(10, 782444745707487926362),(8, 183232973524134),(14, 4464304318976485545376304518807552),(10, 1089274343536975118599066),(8, 13892971531740430541)],#[(1, 0),(10, 782444745707487926362),(10, 923748092316307371518420976926284263010560),(14, 448367570232126308331477287011656342237756921663776743997855624196648194748600461662776344832),(14, 151394056878253892500473350029236999847904693068286973748818540470706480018144814616338756186987209405897543658935540303002),(14, 48592489970426019073599049582679909016272650186855703693325593954744651774117979301347615872233655253123870680902016044374263520417996007908456726005095)],16046⟩,⟨#[(10, 827438042391333503040),(10, 1134003043192369540235264),(14, 72310885575692788131650922336),(10, 1012844956651533488777190),(8, 14807962018644004224)],#[(1, 0),(10, 827438042391333503040),(11, 21941232798711262486260778293251478097099266326592),(14, 30564667165554383809658708561175814359249243499247066125768041722165505780445023808248096672),(14, 18331342262681550137217020341418409410023787733502440927706132468247913005846740893354163082399672527230183393639832595334),(14, 6464791711096374762365689915178964155989999051158055965942438320854049201149666388116313503710899471416955590065293385468554595562621768258089891507206)],13409⟩⟩,
  ⟨10,16,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(10, 620342112834333335631373),(14, 2884389159595291182295333244977152),(10, 862409093725352398449370)],#[(1, 0),(10, 620342112834333335631373),(14, 966832719176932670041512425093416316703422931250474111458509325),(14, 329637879089271059654478668828637276025579596172620734337480435314998586227424236650757948647)],10292⟩,⟨#[(10, 831727301691636774797824),(12, 1243987058811194621571366976),(10, 1089347856849154808611546)],#[(1, 0),(10, 831727301691636774797824),(12, 287524202058630039783833794986600256047561345844904512),(12, 12235675479228671427827074609484690949831846180625446936045534001321021589529882)],3187⟩⟩,
  ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(12, 18440768463813920410566656),(9, 3548695126816344703360),(9, 4620710844295151616),(3, 16547391),(8, 9259542123265425536)],#[(1, 0),(12, 18440768463813920410566656),(13, 2357122216732391201444722586090418710215132478537018638720),(13, 5835951968119368565735100099384149104887587160187235479955180381744411767335579812224),(13, 14712186099533891912607962703135567206803713172045671532288317283639351305793004314314371850421872690866968650119),(13, 48335587989841962557940869991380927175991919953645099037806661511418434445530273888577521982695907855273701401588541442480112173664562635271)],4767⟩,⟨#[(12, 18440768463813920410566656),(9, 3428554393064860477299),(9, 4620710844295151616),(7, 39716577955816262),(8, 9259401385777070208)],#[(1, 0),(12, 18440768463813920410566656),(13, 2277422719664851853448272567775976357965755727685564653939),(13, 5638625571057739144784667636134586447052587466609970178809836965201527093267610886515),(13, 16591249543614784775786634420766943002507445701959670446299708091969651033175631331172349845271637087422955594169),(13, 52987923737412407502786723740495639925438897388781622187469241581593248400925185015727345613468923021440482758295977431937040378018892030521)],4817⟩⟩,
  ⟨12,16,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-144)⟩,⟨#[],#[(1, 0)],(-400)⟩⟩,
  ⟨13,48,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 1238098257876349250904784896),(9, 4611454574801409271795),(8, 54254301772759040),(4, 3503295965)],#[(1, 0),(13, 1238098257876349250904784896),(13, 3062299924096768805819178977686835403990538190738012660211),(13, 7581887376685243207136210981788323461556827337505697149612424252870441564600981676531),(13, 19260400409363149685185095893252059850715873569114618135432433320840255858635502362642255649049348465243333853696)],4992⟩,⟨#[(13, 1238098257876349250904784896),(5, 907762106368),(8, 994662198963912704),(7, 36312484816099763)],#[(1, 0),(13, 1238098257876349250904784896),(13, 162464376947067913332958816850148446473740963795722829824),(13, 599568711427586773505523820570252994943144986003853139266087608502587637607990034432),(13, 3889661436781446064383561243027405838918949024001580508166639799836567971817781159452001580672729756695035011123)],4557⟩⟩,
  ⟨14,24,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(11, 179909858556733564133769216),(11, 182932266279968780146862080),(11, 182933654394082627070132224)],#[(1, 0),(11, 179909858556733564133769216),(12, 898158847420544224220899775411571581998797065522905088),(12, 26131833895980473257887913187930790705489825299836833115703327739552765275668480)],1306⟩,⟨#[(12, 2593023101717712612831291494),(11, 7090475705834596468704),(11, 7090475704183718414304)],#[(1, 0),(12, 2593023101717712612831291494),(13, 821589746121872193969923923672379593490380274492740784198),(13, 2034157685181152140317409507868644000230899471296021473053664032769572232443228379174)],2150⟩⟩,
  ⟨15,32,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(9, 353478543398012013606),(9, 2363493588052304003328)],#[(1, 0),(9, 353478543398012013606),(10, 410350981082955304180629571678750371037485350)],294⟩,⟨#[(9, 353484388401808493670),(9, 1773197777684991639808)],#[(1, 0),(9, 353484388401808493670),(10, 321060973073411651964041333778623235967326566)],294⟩⟩,
  ⟨16,32,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(11, 9455801466065246592486),(11, 9455801466065246592486),(11, 9455801466065246592486)],#[(1, 0),(11, 9455801466065246592486),(12, 11698861796877474246515432711443679452035355352012),(13, 237211640792080262526062670571899491148111869035952458454146016679816494491627954)],1510⟩,⟨#[(11, 218764635921925332246122496),(11, 239931167905816222353246208),(11, 239931167905816222353246208)],#[(1, 0),(11, 218764635921925332246122496),(12, 1135423149981647132544655027052839455159610376955731968),(13, 70141777920572038839258671335126746755757655597200691890324640375108327663085302792192)],1587⟩⟩,
  ⟨17,64,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 1238098257876349250904784896),(11, 75594775237260642091008),(1, 0)],#[(1, 0),(13, 1238098257876349250904784896),(13, 3065458821493734055395332912316989233499771368290385920),(13, 7589708427815337311923107567966073340678458340870891317870153961603945387941429248)],5248⟩,⟨#[(13, 1238098257876349250904784896),(11, 75594775237260642091008),(9, 6931044233260498944)],#[(1, 0),(13, 1238098257876349250904784896),(13, 3065458821493734055395332912316989233499771368290385920),(13, 7589708433117172741686006900993526554054138257916884078376299532556221547737513984)],5632⟩⟩,
  ⟨18,24,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(11, 174127826240381456412181632)],#[(1, 0),(11, 174127826240381456412181632)],(-24)⟩,⟨#[(11, 87056826111703561200207744)],#[(1, 0),(11, 87056826111703561200207744)],(-24)⟩⟩,
  ⟨19,72,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(12, 16626789294431236903403520),(10, 738591043264069632000),(1, 0)],#[(1, 0),(12, 16626789294431236903403520),(13, 2634356747680165512874345394423432764860423354447298560),(13, 6522351391429781414738901209197077145262190887385766450225931548465402133261844480)],4088⟩,⟨#[(12, 16626789294431236903403520),(10, 738591043264069632000),(1, 0)],#[(1, 0),(12, 16626789294431236903403520),(13, 2634356747680165512874345394423432764860423354447298560),(13, 6522351391429781414738901209197077145262190887385766450225931548465402133261844480)],4088⟩⟩,
  ⟨20,32,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(14, 14857396312990085700808354304)],#[(1, 0),(14, 14857396312990085700808354304)],(-800)⟩,⟨#[(11, 232170434987175275216242176)],#[(1, 0),(11, 232170434987175275216242176)],(-32)⟩⟩,
  ⟨21,48,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(11, 174113652223406794209730932),(11, 232170439598861292678206196)],#[(1, 0),(11, 174113652223406794209730932),(12, 1005875613152029178382964545485877769376967833841206376)],708⟩,⟨#[(12, 5938668742693452194114963712),(12, 5939268629657807725301074176)],#[(1, 0),(12, 5938668742693452194114963712),(13, 3764201199585501474366852596249715018317683047782098670080)],259⟩⟩,
  ⟨22,40,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(9, 2651053623853531136),(9, 2834228961403492974899)],#[(1, 0),(9, 2651053623853531136),(10, 428514020388772830001844620866790024978844979)],307⟩,⟨#[(9, 2887497002336986688),(9, 2244167338216803870515)],#[(1, 0),(9, 2887497002336986688),(10, 339241621991717352443961123312541057629493619)],307⟩⟩,
  ⟨23,88,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 1383192971521705869334025024),(11, 159682138314497359822454784)],#[(1, 0),(13, 1383192971521705869334025024),(13, 6477476074027165654027803571842035571716359774717127168832)],5984⟩,⟨#[(13, 1354178751850954769141071872),(11, 103930125366308761239552)],#[(1, 0),(13, 1354178751850954769141071872),(13, 3352871898904229853901649734248534897322063915310383104)],5984⟩⟩,
  ⟨24,32,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-128)⟩⟩,
  ⟨25,80,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(10, 369655880108743131136),(10, 755947572351998535991936)],#[(1, 0),(10, 369655880108743131136),(11, 14625727702710870473671132923110128288329359032960)],640⟩,⟨#[(10, 369655950477487571200),(10, 453420969543093170012800)],#[(1, 0),(10, 369655950477487571200),(11, 8776865263694515953290699920947055050319443919744)],640⟩⟩,
  ⟨26,48,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(9, 3462831863331920397),(9, 3304964334754681939827)],#[(1, 0),(9, 3462831863331920397),(10, 499728424613334899150535458449505209939460480)],371⟩,⟨#[(9, 3465546353130700890),(9, 2715136898748616107904)],#[(1, 0),(9, 3465546353130700890),(10, 410438348830054954446671789708696671419433434)],384⟩⟩,
  ⟨27,72,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(14, 5572090405124829572405147424)],#[(1, 0),(14, 5572090405124829572405147424)],0⟩,⟨#[(14, 3285889629486343180576585345401120)],#[(1, 0),(14, 3285889629486343180576585345401120)],0⟩⟩,
  ⟨28,48,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(11, 29014226601801326420678010),(11, 29014226595040479350478202)],#[(1, 0),(11, 29014226601801326420678010),(12, 143689003544539808792852576484564795744370032434170612)],1594⟩,⟨#[(11, 217713919298211243475599392),(11, 243871086479263226459979981)],#[(1, 0),(11, 217713919298211243475599392),(12, 1142544780143631291146710336211761364671889905042718957)],1645⟩⟩,
  ⟨29,112,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(13, 1005963249572901941067909952),(11, 203165666966918942760370816)],#[(1, 0),(13, 1005963249572901941067909952),(13, 8242192495044229062310311754627193733675795808078361791936)],4224⟩,⟨#[(13, 1005965610756143375890513920),(10, 756612159330429705257600)],#[(1, 0),(13, 1005965610756143375890513920),(13, 3926158198155797422546144814566399745972967971220045693568)],4224⟩⟩,
  ⟨31,120,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(12, 13906484920454019634694560),(11, 203163303477834498858222560)],#[(1, 0),(12, 13906484920454019634694560),(13, 8241905117049638290918052780326218146313963620472462249344)],3808⟩,⟨#[(12, 13906484920454019634692096),(11, 149970567414790815171151168)],#[(1, 0),(12, 13906484920454019634692096),(13, 6083887965682419022133640874418539203308924433549256820032)],3808⟩⟩,
  ⟨32,64,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(11, 224497592512466516301053952),(11, 224497592506608095009964032)],#[(1, 0),(11, 224497592512466516301053952),(12, 1111456898068677470061608465093245175505009082027212800)],1485⟩,⟨#[(12, 1209692771756548753824115),(12, 1209693924937606841084275)],#[(1, 0),(12, 1209692771756548753824115),(13, 191622787896571444941618372320138132423225020858872550)],2419⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,8,(-12),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(8, 30836272515801088),(10, 695937373944362199056832)],#[(1, 0),(8, 30836272515801088),(10, 821897222232649128303051074573439485883220416)],557⟩,⟨#[(8, 949570321618116608),(11, 154814776483113661350663155)],#[(1, 0),(8, 949570321618116608),(11, 23692819811528104084353550048722031807258297408499)],1024⟩⟩)
private noncomputable def test := oneRow pins free more 4 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h59 : q 59 = (0,0)) (m44 : ([1,8] : List ℕ).contains (ix (q 44)) = false) :
    siteScore q ≤ 137614 := by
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
        4 * (∑ d ∈ range (64+1), parityCharge 8 d) < 4 * (4*((137614:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,53,59} : Finset I) := by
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
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e44 : i = 44
    · subst i; unfold more; rw [m44]; decide +kernel
    simp [more,e44]
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dd0fa992d1d74

namespace TileEight.Pack.D73f6386a34d9
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[46005,47285,47685,49397,47925,52677,41573,53269,50453,53877,40261,48720,39605,52406,58080,56923,39605,52454,41573,54694,58245,53381,38037,76368,51253,53429,33418,62972,41269,108976,44757,62086,52437,49333,53701,105840,46005,50789,51845,75776,46005,80512,46005,60549,67488,48565,46005,113680,41573,61558,51845,60853,46005,75184,53413,66678,53237,50997,46005,138768,46005,51381,66161,62304]
private noncomputable def cols : Array ℤ := #[0,(-1061),(-15125),(-21365),(-21365),(-15189),0,0,(-1803),(-21333),(-31541),(-36085),(-36085),(-31541),(-21365),0,(-15189),(-31541),(-39861),(-43445),(-43445),(-39861),(-31541),0,(-21365),(-36085),(-43445),(-45493),(-45493),(-43445),(-36085),(-21365),(-21365),(-36085),(-43445),(-45493),(-45493),(-43445),(-36085),(-21365),(-15189),(-31541),(-39861),(-43445),(-43445),(-39861),(-31541),(-14005),0,(-21008),(-31541),(-36085),(-36085),(-31541),(-21365),0,0,0,(-15056),(-21365),(-21365),(-15120),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,some (0,6),none,none,some (0,7),none,none,none,none,none,some (6,7),none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,8,0,(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(11, 85031428738942477860864),(13, 10300792681429306983654982421024)],#[(1, 0),(11, 85031428738942477860864),(13, 25504701163435119670689357170423449672411561693594532710944)],2592⟩,⟨#[(9, 5199425599747244032),(10, 738482252498275402272)],#[(1, 0),(9, 5199425599747244032),(10, 872357630226466643712956487544508554936864)],832⟩⟩,
  ⟨7,24,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(12, 16022178774633737379643392),(11, 14174035089661574196325),(11, 23478429617271743476401312),(11, 186995131981374068724509909),(9, 3844416785754668351904),(12, 16022178774633737379643392),(12, 54879894263671007735016676117),(11, 203916112998146008068795717)],#[(1, 0),(12, 16022178774633737379643392),(13, 2538523155894844243660180383693601881682086345949095013),(13, 2359022981639931541923713656869025126514297314747630663156754104121016960599116523781),(13, 52328687611694192962960593414099987522808734857121086127481169630690025583361860498298370494901187821442840088026),(13, 168266988615332304637870798393225614628862877894841946067892767270756348958952559308345327870889428962788554436092184015238230882380074667898),(14, 1831943668526292754516588046449607655977793340134884689174077353639028012436137519091946712645398051355733182566084497283814168646997952824420064263893243052124055821665806880509818),(14, 1491449694297248682943504731256035227069829747490054967464688998425708046607383291537511917884573413475396245312651139300087471552862235501948949648389892786435807609360477868095136836069328113008450454804486799),(14, 609922771810780545831872394598313873539419561302813244231464405283419032508589867288969530711208928755688249715052830381743904029902303141604628697730426000908557349100982382059607224074419819796232041930492497625401239227903908591557746644)],14908⟩,⟨#[(12, 16022178774633737379643392),(12, 44054340392124000202876911616),(11, 164494230916279155713638400),(11, 185358386950659123339220170),(9, 4140141153889642824128),(12, 16022178774633737379643392),(12, 61507630808966667446012263915),(11, 218468897925107562607805861)],#[(1, 0),(12, 16022178774633737379643392),(13, 13962211953522432569168959368283983061535253748231023624192),(13, 51083463967205102494639809790507124280983367188258395145017102385882830858881570701312),(13, 172551166429653877591088835488074560392324892431716730588032560851019606262831704846143374662856569175594217063626),(14, 16109667794506940004754185729591594669505357135259328159642070845635079634043280949604579060969573724205191377205087634710194201686055585439889931536010),(14, 5105357525098086680904749183399090595574428712012819261563689085521358707530664396247955557370813739726342163681319298021612921676765037510585357401354716371365757496120075684578954),(14, 2638642856491723673839853638165017732242144892648398388476656892927785028135099464314311220425818005535822424346832484160898351047323794744579386702601531145879562022259827137685367629022071270502461276590789749),(15, 70847779569203869066128207911506477702142860497967130602852545040990368296459072687741246793455647878170186171739141497003977703456243737885162272692308444133169398021013769592377764406675919359633087695542481706648059634379208599264307369797094345209092634)],16807⟩⟩,
  ⟨8,16,(-40),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(6, 142937056872480),(11, 199105643709280025035057152),(10, 743317852453389401183861),(11, 228033643306680081988922853),(10, 712592494355616929246811)],#[(1, 0),(6, 142937056872480),(11, 30820763400244463689798078582655834249202525513760),(11, 6829161688581620330074767868040044600501735511519246310036865595945734805),(12, 488243569838667848656100882900999826773969604226483289284064241937863252070851436247872592871634346244218),(12, 11077137044155441050721088169128412549015900012978842288104773123041564003833952428066906296425817703949528745135080969648986041045)],4090⟩,⟨#[(7, 36310289309765696),(11, 21630155420675885860048),(10, 863856083608234169691867),(7, 36312471018938432),(10, 636960915117855575928347)],#[(1, 0),(7, 36310289309765696),(11, 1465484266467915477167681559830426719722085516560),(11, 2745278345037542142832744887083908373757065166717851774625188368393134059),(12, 120285675974136879981471597900057518795994396689676533986830555943374714705075452804369689569773576435755),(12, 3786462095577752361721507726282449336871623013112438501966569721885023546739231814566116924414819468038127442851724762374488746566)],2630⟩⟩,
  ⟨9,24,(-23),(-23),#[8,17,26,62],{35,44,53},(3, 3488835562748400692399802603523903274129687244588459378980),⟨#[(10, 812449936278085632000),(14, 13624632211043598716556025952),(14, 59427897880610488641108060000),(11, 29014219670752751160700245)],#[(1, 0),(10, 812449936278085632000),(14, 4317818316132070792013832658564395767157972826925931438176),(15, 6258158470383467901713298865484615653007185281553748801946519482403218192519531198265216223168),(15, 520145294542012139876371803187089292475585264883659975647295196003632081813701813404918590605640203796004210468718492082944789781)],19240⟩,⟨#[(10, 590872834611255705600),(11, 37840065427174569837941),(14, 79449069619501470584742803232),(7, 60615354485495211)],#[(1, 0),(10, 590872834611255705600),(12, 46805886482876712028918070705102607335003226854773),(14, 7979358284534878364304834537331437128497295294421424232426862566699364809393242127039637),(15, 290070550433015626209670240509901075713212498593326634185436846223611770758006424862748087279314722057427874236667946488330992832)],16382⟩⟩,
  ⟨10,16,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(10, 680611069942306058043968),(14, 2957908774257185725427087255355392),(10, 755690002270729489569408)],#[(1, 0),(10, 680611069942306058043968),(14, 995257170701660642289105179271216536776687520887677822552851008),(14, 335781190667181069610014677103314579620157875617100908842776451342137498357735685986048885952)],10485⟩,⟨#[(10, 642906501481177306104352),(12, 7129285586018277618353312),(10, 756354085057382966636160)],#[(1, 0),(10, 642906501481177306104352),(12, 203722167653698880407374886779984254684623600995665600),(12, 8573374443822047691129290960347301726090197684506171347525482423935957766113600)],3893⟩⟩,
  ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(12, 17836157944016420886806528),(9, 3844416785754668351904),(8, 36170086419038208),(6, 140772393486368),(8, 11574251732221337760)],#[(1, 0),(12, 17836157944016420886806528),(13, 2553209801464666496335026897977033487924837056653516603808),(13, 6321441283861508554765568942723712760619997307427230719214194525307640313741266649504),(13, 16853731146779252676899134161561013338290497343953661124907722508623569609935863623757796453053419192368705307072),(13, 56615291588123714245457059653827695183607842710012524553358077904184105305987320671296391787804069243702839503223047888575900866490805781088)],4600⟩,⟨#[(12, 17836157944016420886806528),(9, 4140141153889642840512),(8, 54254853676908544),(7, 36312488333021248),(8, 13889102078665597120)],#[(1, 0),(12, 17836157944016420886806528),(13, 2749393178861686429864750019981814662692533674134018720192),(13, 6807167814181297654540302442773920961047303722776668643416324838035004738134296494528),(13, 19258932391043086452124219442510455592130931730132765257188778611728713344189890414751959383148014799559450952192),(13, 65547776312195230814693181692968354831878786834338201764392084926856532275737967092364344127779852882797212505166704259028622129281419444928)],4760⟩⟩,
  ⟨12,16,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-144)⟩,⟨#[],#[(1, 0)],(-400)⟩⟩,
  ⟨13,48,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 1199407908705667118030389248),(10, 642869031567496315437600),(9, 2957254918315714969920),(7, 36031004700319808)],#[(1, 0),(13, 1199407908705667118030389248),(13, 3338087005896583448705933307887892533949619519705964610080),(13, 13121968276875376687070738769385288303564118680195716784903777062976200153809997792096),(13, 34893621056776777921277346908646732427301125907754918275570326356393142968443369260357736536297425831468000871328)],5088⟩,⟨#[(13, 1199407908705667118030389248),(10, 718500682304958602248800),(9, 2957254918315714969920),(7, 36312479743606848)],#[(1, 0),(13, 1199407908705667118030389248),(13, 3730453760690623315765379551897454883485012754666968842848),(13, 14093421308563398451749790896152366003674886402422253652080852344418093933836921734048),(13, 37298822265200320786146046707214893445801903546044836885504906591055926619493131841935948369705124259059664159712)],5152⟩⟩,
  ⟨14,24,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(11, 170081136330788008393637888),(11, 180659328552782960223518720),(11, 180659321631876232861908992)],#[(1, 0),(11, 170081136330788008393637888),(12, 868218247099083035947071172056761652131481880199823360),(12, 25444116858412695443791244275456991981257072982545170466499765026413315342336000)],1292⟩,⟨#[(12, 1232771923450560047397328),(12, 1233139705137794361633232),(12, 1535446118226391861344784)],#[(1, 0),(12, 1232771923450560047397328),(13, 195351077335429500529388541255209063583678669543134112),(13, 602251642015563717290861072522887617172887625272678143764623166376329980958571952)],2742⟩⟩,
  ⟨15,32,(-14),(-2),#[14],{29,44,59},(1, 18446744073709535231),⟨#[(13, 38704520882872497595226240)],#[(1, 0),(13, 38704520882872497595226240)],0⟩,⟨#[(13, 11409822618272808470978714665088)],#[(1, 0),(13, 11409822618272808470978714665088)],0⟩⟩,
  ⟨16,32,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(11, 8641914353757033311595),(11, 8641914353757033311595),(11, 8715737376449670657387)],#[(1, 0),(11, 8641914353757033311595),(12, 10692697831164121176655360773300055414434844510934),(13, 218671116355384332127448509721994448125585487910645320827365418539984794487984193)],1387⟩,⟨#[(11, 188685735538544667629977616),(11, 213621386039068481762437120),(11, 213621386039068481762437120)],#[(1, 0),(11, 188685735538544667629977616),(12, 995842883727272228385186767651735394050642916439445520),(12, 29490788836010550283562167455052625057314186030665100257971461431048088985489424)],1466⟩⟩,
  ⟨17,64,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 1199407908705667118030389248),(10, 1034027390132233830400),(9, 2957254940348897198080)],#[(1, 0),(13, 1199407908705667118030389248),(13, 2969654463308574830205109365181089441491863835419607040),(13, 4864617666766053267398126521359379379571543355600282032873723064013354396340192280576)],5312⟩,⟨#[(13, 1199407908705667118030389248),(10, 1034027390132233830400),(9, 5775888555368939520)],#[(1, 0),(13, 1199407908705667118030389248),(13, 2969654463308574830205109365181089441491863835419607040),(13, 7352508329479216661945778136722107945146351807222282340330635300618344553830678528)],5312⟩⟩,
  ⟨18,24,5,(-7),#[17],{35,53},(1, 18446744073709420543),⟨#[(13, 19967412069197191460837292244992)],#[(1, 0),(13, 19967412069197191460837292244992)],(-600)⟩,⟨#[(11, 174127826240381456412181632)],#[(1, 0),(11, 174127826240381456412181632)],(-24)⟩⟩,
  ⟨19,72,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(12, 16022178774633737379643392),(10, 664731938937662668800),(7, 36310289310818368)],#[(1, 0),(12, 16022178774633737379643392),(12, 309926858080221763939697549331581826342607067021312),(12, 469276320069941121269586790521012196985087614686616703578841988337118005952576)],3960⟩,⟨#[(12, 16022178774633737379643392),(10, 664731938937662668800),(7, 36310289309769792)],#[(1, 0),(12, 16022178774633737379643392),(12, 309926858080221763939697549331581826342607067021312),(12, 469276320069941121269586790521012196985087614686616703578841988337118005952576)],3960⟩⟩,
  ⟨20,32,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(14, 14857396312990085700808354304)],#[(1, 0),(14, 14857396312990085700808354304)],(-800)⟩,⟨#[(11, 232170434987175275216242176)],#[(1, 0),(11, 232170434987175275216242176)],(-32)⟩⟩,
  ⟨21,48,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(11, 174113652223403819498962992),(11, 183789783452646731285758064)],#[(1, 0),(11, 174113652223403819498962992),(12, 886120161851153398446600015574690247042402828015239328)],64⟩,⟨#[(12, 928908487326855140819339520),(12, 1856910058928073718136244528)],#[(1, 0),(12, 928908487326855140819339520),(13, 882861120534798373983451366804887559414890328964925362736)],48⟩⟩,
  ⟨22,40,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(9, 2887955294275584000),(9, 2954366985054621614400)],#[(1, 0),(9, 2887955294275584000),(10, 446668884976118029981783119568104531144704320)],320⟩,⟨#[(9, 2887955294275567616),(9, 2954943445806925037888)],#[(1, 0),(9, 2887955294275567616),(10, 446668884976118069595864376700273327916646720)],320⟩⟩,
  ⟨23,88,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 1344502622351023736460415680),(11, 140329875853758635446894592)],#[(1, 0),(13, 1344502622351023736460415680),(13, 5692646771774341281269492273704744475587581265431114552000)],5728⟩,⟨#[(13, 1344502622351023736460410880),(11, 94480778461651180978176)],#[(1, 0),(13, 1344502622351023736460410880),(13, 3328912038206983154364482926119302145994402720830455808)],5728⟩⟩,
  ⟨24,32,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-128)⟩⟩,
  ⟨25,80,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(10, 369656020914950963200),(10, 755947572281492352860800)],#[(1, 0),(10, 369656020914950963200),(11, 14625727703051235917341807943815561636051964265088)],640⟩,⟨#[(10, 369656020914950963200),(10, 755947572281492352860800)],#[(1, 0),(10, 369656020914950963200),(11, 14625727703051235917341807943815561636051964265088)],640⟩⟩,
  ⟨26,48,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(9, 3465546353130700800),(9, 3545240382065545937280)],#[(1, 0),(9, 3465546353130700800),(10, 536002661971341635978139743481725437373645184)],384⟩,⟨#[(9, 3466674452060782592),(9, 3841542336848435724704)],#[(1, 0),(9, 3466674452060782592),(10, 580647793665077886441800859607245949319578016)],416⟩⟩,
  ⟨27,72,(-2),0,#[26],{53},(1, 18446744073642442751),⟨#[(14, 3285889629486343180576585345401120)],#[(1, 0),(14, 3285889629486343180576585345401120)],0⟩,⟨#[(14, 4472471872392149282043636522418176)],#[(1, 0),(14, 4472471872392149282043636522418176)],0⟩⟩,
  ⟨28,48,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(11, 29014226601802477698516400),(11, 29014226593632417498760624)],#[(1, 0),(11, 29014226601802477698516400),(12, 143689003544539986926932292926389556622837122179664736)],1648⟩,⟨#[(11, 121721769069219467887640768),(11, 150750148912406311024853376)],#[(1, 0),(11, 121721769069219467887640768),(12, 674390431724324824590700478260425505680241433280774720)],1189⟩⟩,
  ⟨29,112,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(13, 967275261585461243016121024),(11, 203165666966918942760370944)],#[(1, 0),(13, 967275261585461243016121024),(13, 8242096708225490972994504617323766667482935917715422973376)],4096⟩,⟨#[(13, 967272900402219803898544128),(10, 907727886782258352096000)],#[(1, 0),(13, 967272900402219803898544128),(13, 4710795909233125794456164711734186162086328177742335443712)],4096⟩⟩,
  ⟨31,120,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(11, 33885375310258174042243072),(11, 212839434707077410980693152)],#[(1, 0),(11, 33885375310258174042243072),(12, 610776202080457774865653006407527416053168376918836384)],1408⟩,⟨#[(12, 13301985099139758924234752),(11, 178989511757867794088920224)],#[(1, 0),(12, 13301985099139758924234752),(13, 7260892446169517519605980796820284708320624290385735451808)],3744⟩⟩,
  ⟨32,64,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(11, 199097737942911046669303808),(11, 199097736969658306092597248)],#[(1, 0),(11, 199097737942911046669303808),(12, 985713667957024483265986181476705546036368825320996864)],1317⟩,⟨#[(12, 1210106771650895567653952),(12, 1210106771628905335098432)],#[(1, 0),(12, 1210106771650895567653952),(13, 191655492988290188167057443798171346201657882065246336)],3136⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,8,0,(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(11, 85031428738942477860864),(13, 10300792681429306983654982421024)],#[(1, 0),(11, 85031428738942477860864),(13, 25504701163435119670689357170423449672411561693594532710944)],2592⟩,⟨#[(9, 5199425599747244032),(10, 738482252498275402272)],#[(1, 0),(9, 5199425599747244032),(10, 872357630226466643712956487544508554936864)],832⟩⟩)
private noncomputable def test := oneRow pins free more 4 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h44 : q 44 = (0,6)) (h47 : q 47 = (0,7)) (h53 : q 53 = (6,7)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137569 := by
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
        4 * (∑ d ∈ range (64+1), parityCharge 8 d) < 4 * (4*((137569:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,44,47,53,59} : Finset I) := by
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
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h44]; exact Option.some.inj ((show seat pins 44 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D73f6386a34d9

namespace TileEight.Pack.D6f10a028900b
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[45109,46389,46789,48501,47029,51717,40549,52331,49526,52907,39237,48720,38581,51861,57253,53771,38581,51568,40549,54752,56629,52512,37013,76368,50294,52592,32501,61371,43125,108976,43861,60288,51477,48245,52832,105840,45109,50021,51109,75776,45109,80512,45109,59520,67488,47541,45109,113680,40549,60587,50885,59856,45109,75184,52464,64762,52278,50165,45109,138768,45109,50549,63718,60928]
private noncomputable def cols : Array ℤ := #[0,32,(-14229),(-20405),(-20405),(-14133),(-576),0,0,(-20405),(-30581),(-35189),(-35189),(-30581),(-20325),0,(-14229),(-30581),(-38965),(-42549),(-42549),(-38965),(-30581),0,(-20405),(-35189),(-42549),(-44597),(-44597),(-42549),(-35189),(-20405),(-20405),(-35189),(-42549),(-44597),(-44597),(-42549),(-35189),(-20405),(-14229),(-30581),(-38965),(-42549),(-42549),(-38965),(-30581),(-14229),0,(-20352),(-30581),(-35189),(-35189),(-30571),(-20181),0,0,0,(-14208),(-20405),(-20405),(-14197),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,some (1,0),none,none,some (0,7),none,none,none,none,none,some (6,7),none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,8,0,(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(11, 237034492073206260586053632),(12, 45812999513110754249980248864)],#[(1, 0),(11, 237034492073206260586053632),(12, 1472954034825472405112820578200953082751303646239261472)],800⟩,⟨#[(9, 5199425599747260416),(10, 1033916599327332792009419)],#[(1, 0),(9, 5199425599747260416),(11, 19994442090508534156794978994996788045829508061899)],1003⟩⟩,
  ⟨7,24,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(12, 16324484034532487141523456),(11, 15771122731713600),(10, 869875601098188624446272),(11, 262843070392314479696152267),(9, 3399875470431204073840),(12, 16324484034532487141523456),(12, 76966620406891226914967523211),(11, 240148111447042116902979178)],#[(1, 0),(12, 16324484034532487141523456),(13, 2586401948106463001155312155688557450449005743347074112),(13, 11178113507184410694168563531073641096117125000866409304827979371347319630539817748352),(13, 93029495133574072302284101010404725221325918775207463579014246764887552949782187265933672446984197106973535727179),(13, 264571064822830035134514499129301439083482863129336061441565232425586768012555739281657930274361641227472313810915174914519909890585122009019),(14, 2880534237732388722161887000741245511644171046816988426244014269599656777945728968571497495056884073507179698315315123257515811138063639615041219515512364756216441849224389404315579),(14, 2190426463285235587532379688700647810210189982576111175609287722584324847041404202790431444647736750189207983869361986492581478989802025804314154497339043646414721011397617456473230904729624380230728078719033158),(15, 61668401383983610139829494258532890055617374787994683279323957925312174866806555313954232219314742862060859557735104076088189685961839244997765070862874314263851294023760074795662562959131592369123540778103322686401783531978924381813886162259930025318426032)],16536⟩,⟨#[(12, 16324484034532487141523456),(11, 297545730602086822784882688),(11, 164498955589731484773210112),(11, 62959357218881355404301024),(9, 3750561768831733149078),(12, 16324484034532487141523456),(12, 62126751826722228716504661216),(12, 50148814645875350832424943616)],#[(1, 0),(12, 16324484034532487141523456),(13, 12067864117711551415635165583198921482928943655671213064192),(13, 46393285898639074921473972859702111081583487708908091258341218304560559271440683106304),(13, 130498020644234981266787893561785286345085485936965932538654390114029496861952713695327499758354629422237182853856),(14, 12398119288443370382870085442740347901132060670718278553810308806744089406842367855498544708409286377724181410494277640692627407579616920601245754688630),(14, 3929120849169259075927349544396409266793342082225736758406682472403930597215861196802248441750630697584828710078678863526594538871785957716783318862628825879188724511482561603404918),(14, 2276152904456837019214414792267543324620783842627425491254266916055794085056800346289919572116951721671024389328714995927851772020866851487711137236860520381434636572075518450615963638167280183460346596152414550),(15, 70979765986255051823426821230337632206929637612700192183370310154780600567433577554152534793619882149545172757980404812349543325979595216360713952278412164103131650013831331719725416481530434677774025790186355522847080544060655114157831287156608743011717462)],17955⟩⟩,
  ⟨8,16,(-40),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(6, 233097368178037),(12, 41693941445208512556060246016),(10, 1108749527382172531426219),(10, 888598421406139741291248),(10, 869088047096145763107552)],#[(1, 0),(6, 233097368178037),(12, 826312613976039706777834001452474402275796675155284021),(12, 22780418177396220061412048789870392327141783708461377017884320441678748092204000),(12, 545931080814730697421891982343274541035763546566979737573434608349793180333882922262820628536141145900752),(13, 431271523799780246387210642542933871873734808237155695973721172505205253665108261486788650572658505903660631766779316222656811934121994095024)],4635⟩,⟨#[(5, 733388396213),(12, 8261423242643552792127776),(10, 781478947259939858351040),(7, 36310271995682816),(10, 265117254345724244066880)],#[(1, 0),(5, 733388396213),(12, 8018750679757427334447837523024655561291782054738229),(12, 4939934186853122269702251829888573586334146443313358518144524497387306355784949),(12, 104513390524502961692931458230906374858914292133468460656469726238508323888694019604437332194122525793525),(12, 2628252597662456361667455769670164018162238240240453321111737891684104111117403042554235230057385736249517798754188302201245884213)],3967⟩⟩,
  ⟨9,24,(-21),(-35),#[8,17,26,62],{35,44,53},(3, 3488835562748400692399802603523903274129687244588459378980),⟨#[(10, 799659678117520932864),(14, 13412137535970956537094119957),(14, 57164737977753546306197399392),(10, 100595955742953502540544)],#[(1, 0),(10, 799659678117520932864),(14, 4250476067220666534850559587938654047070614185552827998741),(15, 6019839808078974172398684076797552852936359954397808740441243308381035833130014679664361654645),(15, 230404463741506455087758771614004797309104645797962054201039736647240496318949297273443543074445529739944622729798221180218035317)],19602⟩,⟨#[(10, 664623746947295543296),(12, 12545729378531482845362976),(14, 85426212555660881421943191328),(11, 14507109836310043131490037)],#[(1, 0),(10, 664623746947295543296),(12, 242681365694892683996492735975837837630231731899168),(15, 8995990523690148294557541476280660677395891961436332412082215087909117563356108520950014689856),(15, 260310637466729295208389078776178024878276388166422480013835227369548060951223902785688793153530463633793134982738939019959912757)],17469⟩⟩,
  ⟨10,16,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(10, 680611069965418350827072),(14, 2988340841666718162798680774885376),(10, 780543531145539289858709)],#[(1, 0),(10, 680611069965418350827072),(14, 1004899387481422812653485943753783486432304855226916174733591104),(14, 339505374365061766704889092198411009026644888096569682720205287890311919153467718410223387861)],10602⟩,⟨#[(10, 844725987335464623298069),(11, 100043628663956435894272),(10, 982990746718181543980683)],#[(1, 0),(10, 844725987335464623298069),(12, 267702395964356782537105793360789280086010325050151445),(12, 11200776431340957312415246253406558647322638434189066167249203654396692226770080)],2849⟩⟩,
  ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(12, 18138463203915170648686592),(9, 3400830233552206618992),(8, 36170086419038208),(8, 9583806815561646213),(8, 13874183904899940544)],#[(1, 0),(12, 18138463203915170648686592),(13, 2258982631701508915360151620028944924302288150114765504880),(13, 5592970095670649460475601021003722732326485818457795175382557140798661616145393385840),(13, 18845832001168136751378397849706151584204532533870299036090111045267488930293851797098637186655864728405013340661),(13, 64524989286454028533717643191971006031534805439968853989526598801617253844839200042314709120060503309806081369212674607526031458925096116917)],4749⟩,⟨#[(12, 18138463203915170648686592),(9, 3742761534208273492885),(8, 54254853676908544),(6, 142937057003552),(8, 10778521925631776149)],#[(1, 0),(12, 18138463203915170648686592),(13, 2485819661816813213503893979846973157627437364076596076949),(13, 6154591394091065260615885468457608878074945962106181292332896459888673992103026663829),(13, 16440630828584884796866083533519271801043411643469565948502006679047065362448353424936376449935063480412432409013),(13, 54568990875389538626879599009705931917051021177640247212930530739379936155686507287154377519097845374263322062924140860783624212037132436042)],4706⟩⟩,
  ⟨12,16,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-144)⟩,⟨#[],#[(1, 0)],(-400)⟩⟩,
  ⟨13,48,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 1218753083291008184467587072),(9, 4583727706092104573424),(9, 890641995408026517600),(6, 142970871482400)],#[(1, 0),(13, 1218753083291008184467587072),(13, 3043859836133425867731058029939803970327070613167213511152),(13, 8993411477781742604716137430141414997740722381165666428177942694643251826278285836880),(13, 23469208920441212059195448873290461730624155727914176640487634451686325638640183344932742298451125437841782735472)],5040⟩,⟨#[(13, 1267110116075593351457144832),(10, 629869841590947687192085),(8, 6953698562156822624),(8, 11889649824777437349)],#[(1, 0),(13, 1267110116075593351457144832),(13, 3270816592462860313441859635619328321557190041122965987861),(13, 9555329189470410059954791260849513473446529160295073575837324935456358092002901533301),(13, 29858758549862427028107852892268124238226530485561162881605750953331612357602477841055009960395176408229153293082)],5050⟩⟩,
  ⟨14,24,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(11, 188673918090501993277685856),(11, 188663292765914299625373792),(11, 188663292765914299625373792)],#[(1, 0),(11, 188673918090501993277685856),(12, 934079356995032399606452014916302953173596377111199936),(12, 27101710959960389103237859410654961934721684870917490629814549988293610184638752)],1344⟩,⟨#[(11, 10633980795078323810224),(11, 10635710177750617229232),(12, 2267400197295360684001536)],#[(1, 0),(11, 10633980795078323810224),(12, 13159940226704964511348855582792896419781078224736),(13, 889424388157070561235735388822158560684912501709138559695388906517374383653787744)],2352⟩⟩,
  ⟨15,32,(-12),(-14),#[14],{29,44,59},(1, 18446744073709535231),⟨#[(13, 316912654781730309709197480448)],#[(1, 0),(13, 316912654781730309709197480448)],0⟩,⟨#[(13, 38704520882872497595226240)],#[(1, 0),(13, 38704520882872497595226240)],0⟩⟩,
  ⟨16,32,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(12, 605053385832055056631936),(12, 605053385832055056631936),(12, 605053385832055056631936)],#[(1, 0),(12, 605053385832055056631936),(13, 95827746494145179161261365833053858822901203983143168),(13, 237258008519183090000033242675201650008168110911001473845907220579435657427949952)],2176⟩,⟨#[(12, 45188916412419777772167495680),(12, 45195240559266192315841511424),(12, 45195240559275199515096252416)],#[(1, 0),(12, 45188916412419777772167495680),(13, 28642677275135710085607565839093272122927603950034103304192),(13, 106373869769726792307241581987906703674318308458985443071729022370588770306529268858880)],2560⟩⟩,
  ⟨17,64,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 1218753083291008184467587072),(10, 1107886564896104448000),(9, 2957254940348897198080)],#[(1, 0),(13, 1218753083291008184467587072),(13, 3017556642401154442800221138749039337495817601854996480),(13, 4864736266816988714052655131381366976733030212536918630038484812592213568144079847424)],5440⟩,⟨#[(13, 1218753083291008184467587072),(10, 1107886564896104448000),(9, 5775888555368939520)],#[(1, 0),(13, 1218753083291008184467587072),(13, 3017556642401154442800221138749039337495817601854996480),(13, 7471108380414663316474388158709705106633208743858879505092383879477516357718245376)],5440⟩⟩,
  ⟨18,24,5,(-7),#[17],{35,53},(1, 18446744073709420543),⟨#[(13, 19967412069197191460837292244992)],#[(1, 0),(13, 19967412069197191460837292244992)],(-600)⟩,⟨#[(11, 174127826240381456412181632)],#[(1, 0),(11, 174127826240381456412181632)],(-24)⟩⟩,
  ⟨19,72,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(12, 16324484034532487141523456),(10, 664731727831430135808),(7, 36261910798147648)],#[(1, 0),(12, 16324484034532487141523456),(12, 315774292225772316665423842933345826585352561229824),(13, 977856783028516099439262417954287180094543056177286036462539464411500010356298219584)],4024⟩,⟨#[(12, 16324484034532487141523456),(9, 6931066266442727424),(7, 36310289309950016)],#[(1, 0),(12, 16324484034532487141523456),(12, 315770009437091493506689180120649222092987269906432),(12, 469389343054632898395814630312688536177043180269462701658773092363403966283840)],3832⟩⟩,
  ⟨20,32,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(14, 14857396312990085700808354304)],#[(1, 0),(14, 14857396312990085700808354304)],(-800)⟩,⟨#[(11, 232170434987175275216242176)],#[(1, 0),(11, 232170434987175275216242176)],(-32)⟩⟩,
  ⟨21,48,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(11, 174113652223407120787440608),(11, 198303980296511101282550912)],#[(1, 0),(11, 174113652223407120787440608),(12, 922046797241416505029979331624640809319474243749021792)],1104⟩,⟨#[(12, 22284734095866266898393467136),(12, 22288361316046968554946083072)],#[(1, 0),(12, 22284734095866266898393467136),(13, 14125203102420509824873618415210618511455234150713726603776)],1104⟩⟩,
  ⟨22,40,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(9, 1933192173273038848),(9, 2954366985054621641536)],#[(1, 0),(9, 1933192173273038848),(10, 446596745114330791027528884211001691346534720)],320⟩,⟨#[(9, 1446803413517025280),(9, 2954366985054621655360)],#[(1, 0),(9, 1446803413517025280),(10, 446559994618703329673474839783798357864448320)],320⟩⟩,
  ⟨23,88,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 1334833577265613702704665344),(11, 150006007084127997634674688)],#[(1, 0),(13, 1334833577265613702704665344),(13, 6084989587172275379108412375256492352908988391677768504064)],5856⟩,⟨#[(13, 1363847796936364802897608704),(11, 99205451913979971108864)],#[(1, 0),(13, 1363847796936364802897608704),(13, 3376814217299562766959594699687252041998356487265845248)],5856⟩⟩,
  ⟨24,32,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-128)⟩⟩,
  ⟨25,80,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(10, 369656020914950974475),(10, 742948382317050153206400)],#[(1, 0),(10, 369656020914950974475),(11, 14374409395117441180067394175952896095646172207755)],640⟩,⟨#[(10, 369643636015975879680),(10, 542051810139307079172736)],#[(1, 0),(10, 369643636015975879680),(11, 10490399121705462298650375466702828700980062956160)],640⟩⟩,
  ⟨26,48,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(9, 2510783232128155648),(9, 3545240382065545964416)],#[(1, 0),(9, 2510783232128155648),(10, 535930522109554397023885508124622597575475584)],384⟩,⟨#[(9, 2024394472372142080),(9, 3545240382065545978240)],#[(1, 0),(9, 2024394472372142080),(10, 535893771613926935669831463697419264093389184)],384⟩⟩,
  ⟨27,72,(-2),0,#[26],{53},(1, 18446744073642442751),⟨#[(14, 3285889629486343180576585345401120)],#[(1, 0),(14, 3285889629486343180576585345401120)],0⟩,⟨#[(14, 4472471872392149282043636522418176)],#[(1, 0),(14, 4472471872392149282043636522418176)],0⟩⟩,
  ⟨28,48,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(11, 14194786466419493832384),(11, 29014226595040479912003456)],#[(1, 0),(11, 14194786466419493832384),(12, 71870825932374254611289065352718132201585634440121920)],1920⟩,⟨#[(12, 47980983713772659800920817856),(12, 44268069865902520270437744640)],#[(1, 0),(12, 47980983713772659800920817856),(13, 29231466903610784355870130316006532728185451628974945861824)],2480⟩⟩,
  ⟨29,112,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(11, 96747152133038538283155456),(11, 193489535737676030503682688)],#[(1, 0),(11, 96747152133038538283155456),(12, 718515174070832368446357394502696914697564085767373440)],1280⟩,⟨#[(13, 986618074699295309811941376),(10, 756538372354134866985600)],#[(1, 0),(13, 986618074699295309811941376),(13, 3926110295976704755810629947066305820108362586627731096192)],4096⟩⟩,
  ⟨31,120,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(11, 35448901157593667272704),(11, 203163303477834498858222912)],#[(1, 0),(11, 35448901157593667272704),(12, 503016759787959340686347411958788148221899044042179904)],1344⟩,⟨#[(12, 13604179660555269872812032),(11, 159641973971707848568800288)],#[(1, 0),(12, 13604179660555269872812032),(13, 6476206824144086569862742591170048723420772848426722001952)],3744⟩⟩,
  ⟨32,64,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(11, 267752698214762654250565632),(11, 267737793274842095290527744)],#[(1, 0),(11, 267752698214762654250565632),(12, 1325538212125630255082850554985039199941078093080297472)],1771⟩,⟨#[(11, 22812868519531839467509),(11, 18900248313334546696128)],#[(1, 0),(11, 22812868519531839467509),(12, 28237853604086679710239674366804601706082894307253)],2037⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,8,0,(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(11, 237034492073206260586053632),(12, 45812999513110754249980248864)],#[(1, 0),(11, 237034492073206260586053632),(12, 1472954034825472405112820578200953082751303646239261472)],800⟩,⟨#[(9, 5199425599747260416),(10, 1033916599327332792009419)],#[(1, 0),(9, 5199425599747260416),(11, 19994442090508534156794978994996788045829508061899)],1003⟩⟩)
private noncomputable def test := oneRow pins free more 4 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h44 : q 44 = (1,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (6,7)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137607 := by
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
        4 * (∑ d ∈ range (64+1), parityCharge 8 d) < 4 * (4*((137607:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,44,47,53,59} : Finset I) := by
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
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h44]; exact Option.some.inj ((show seat pins 44 = some (1,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D6f10a028900b

namespace TileEight.Pack.D0f2116027e35
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[361785,372025,375225,388921,377145,415047,326273,419697,398336,424306,315777,389760,310528,415217,460103,444131,310528,407282,326272,444316,455737,420594,297984,610944,403741,425841,270109,493071,346396,871808,351801,489813,413212,388324,423153,846720,361785,403983,408476,606208,361785,644096,361785,478791,517860,382209,361785,909440,326272,483443,408476,481224,361785,601472,420849,511473,419697,402233,361785,1110144,361785,404821,523108,494080]
private noncomputable def cols : Array ℤ := #[0,(-6258),(-115228),(-164636),(-164636),(-115228),(-7282),0,(-10496),(-163868),(-246044),(-282425),(-282425),(-246044),(-164636),0,(-115228),(-246044),(-312633),(-341305),(-341305),(-312633),(-246044),0,(-164636),(-282425),(-341305),(-357689),(-357689),(-341305),(-282425),(-164551),(-164636),(-282425),(-341305),(-357689),(-357689),(-341305),(-282425),(-164636),(-115314),(-246044),(-312633),(-341305),(-341305),(-312633),(-246044),(-115228),0,(-164551),(-246044),(-282425),(-282425),(-246044),(-164551),0,0,0,(-115228),(-164636),(-164636),(-115228),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (6,7),none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 44 || !([6,8] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,64,0,(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(14, 3975530553237466028483232464371712),(16, 185133905735545487583281421334904003143)],#[(1, 0),(14, 3975530553237466028483232464371712),(16, 1299460928532728898348789972237368419405278108643857323108549578038139463)],23111⟩,⟨#[(12, 11284783677563202100875349),(13, 15847334849856811265959749751552)],#[(1, 0),(12, 11284783677563202100875349),(14, 642829097501167780208328294394935613555597664080374384498660181)],7253⟩⟩,
  ⟨7,192,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(15, 33628429485372110684292314431488),(14, 13211948254264722932430987435),(13, 10917694108326958439135010886627),(14, 4678371832812029279429267886602666),(12, 67697026646614081998327299499),(15, 33628429485372110684292314431488),(16, 170437144419231972656893267930814971961),(14, 3677800469045784392239042075652949)],#[(1, 0),(15, 33628429485372110684292314431488),(16, 11174796249887599178434743515939689430289853426510585952281033121963),(16, 617257101086378804038728434826490920213454686991791559387307735622860789236580969552702989885252714509454),(16, 13934739078029182788383134589094318663222882930352493771833228141764233333584094468728253509600641442602965302077516916844681441111497272888),(16, 85558597960630495808535070828342204960767043359095077268835926985619865383289212068649121744779016554986278053132640946510187778856901601192992237988235709942963204310137827),(17, 1953780217158481875113890153759322326486401585342052921910465107034066300411504619391940672034515222367343402420172206244815649335913361142161620239441066455435367841624474486627783043799250508270183333267916513297202147),(17, 3178668067846887995518901788439759659998318210818525732447288706640101834738241732157785436728164713247320502130133168916090346321785565686539412495188021900398259189904963986579496090344920528588604682201420415644055730389340160542669081669036097403943964),(18, 184060448886775172780263803178043719876407825492298151094736117352126947179398239003899546071804948492950759888953187696004378620803210103087920865044408898374765633045879306588762928590666453717678707597408602576776994686052392427354596040980955790947820778125839369103416763413415160574034010388843126402929)],131817⟩,⟨#[(15, 33628429485372110684292314431488),(14, 4597732431952897733619960779309056),(14, 2902780132033495839094767067250688),(14, 3723317060701251815495175241280996),(12, 69341567162464952809946791424),(15, 33629667463191480884214427975680),(15, 1026974106708366488727736131966365412),(14, 3164249026789427117281201694446848)],#[(1, 0),(15, 33628429485372110684292314431488),(16, 391125089017033462260536799848559437099946052024122199749832091434221568),(16, 3312971015651486410959414406508103963375893936953827640554507042777853574415846982940475195881408203325440),(16, 25740960625291354252050272682286389444599485606968216554331029995169965670440695605697090003954552065010260603778976093205257637362971717092),(17, 5057028210846133774238295315916463441566823955368439280301859327104199693535700441190974902748757153094311103720346305887991745222031071355033196189356051757527260222861027834108853220),(17, 3360971737459182749795878145999008251305063879701169325577194682178811023192524243797928990112341860266911515956452483935039195341418601064106443919302362797329673630352876711180249289993562300499750162636974470463634404),(17, 3683804909486201551759347450040863736160127591960664556144834144331534740184102526111298793513009450629441050281540846918087297627579356299212285631170540150766522612820740275672351514427532708332451518726945742885884330331336400062218024204973111142689480),(18, 203805084740636012441411268287485858156624760268431292102859689385826774690229552602395071953135210186737991690543244961025151296515538976823674745724938790350044540497859295461738367302128078042414990814374128525626897855364544728224112328360777199708085218814523328095518707564236451474050333276561141448648)],131507⟩⟩,
  ⟨8,128,(-40),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(10, 604955592911049560949248),(14, 5030347917297221416341500491464704),(14, 2929931195293773519199840560260125),(13, 14510273594267390045486706013924),(13, 15987067372711021411751680923961)],#[(1, 0),(10, 604955592911049560949248),(15, 26960778031745442282895858981737911028190177646327561648337401676288),(15, 1710777924114852823584118399488497840823221651347105985174670912022406512992629866126089114567124509),(15, 85264916988085706772454151339521355457931179646951392150079625625273245900489706498313705162300071919228416253611441592271643557121),(16, 143208973214940175494746588592044845626695931459833067510752843844319406540929987536060313208894358154291392100766965894468361704757204170417349403935706705421190739186898490)],38117⟩,⟨#[(9, 3946072037301065832363),(14, 369935151470875071374649),(13, 16340421917321756394794125949696),(14, 4291259183463056663218921980638436),(13, 12044150935414757615618047873792)],#[(1, 0),(9, 3946072037301065832363),(14, 42887776835552149649929817395843497392456557295878144574170852),(15, 468997603837671165779163871945874723783892535467154135553669112554939692517107985060024126455038436),(15, 55687980139858209220123261263206560183260771782083802996560705302986765524559657116217117083017184012712400381955613346724487395016),(16, 95973346924716441507617236203203231671441767085025210032864164102552689721140615934027837504394756310013702797110286567929610524840715661938831031179943949023514759277349320)],35272⟩⟩,
  ⟨9,192,(-23),(-35),#[8,17,26,44,62],{35,53},(3, 4385564382089355076344451065369253057656293429095328832365),⟨#[(13, 1392852563356803664965533696),(17, 23366458848327153061443621180874667),(17, 93462769576872802902502082845546183),(14, 3019543739213173949410983398096213),(13, 3733627158484707753726897561088)],#[(1, 0),(13, 1392852563356803664965533696),(17, 15529675631776312203284903614544670781869296698004891735064071246389163),(18, 43288667151637356999727929338528832844282269317866190939747716650507125359879106561710084039281554576360470099570),(18, 499027437609634584429062182896377459022322554521143960653099443021085283568877290000004607848070368109714802729374172297118350479324188235449369691804300231),(18, 49171491728562291227740066327737304795713897413642952701672999943969935698445194959372956536104808202504928652806825483057042924635634515178637811121976806312243856764936841065049919166506504647)],166636⟩,⟨#[(13, 1246554687342352018593513472),(14, 178545264459969591013795928732),(17, 167884716280432111705693664895023445),(14, 2965849598648237046014114116379790),(11, 232227094161597679474312704)],#[(1, 0),(13, 1246554687342352018593513472),(14, 56584732002217288322143347827574470797001576770232164162204),(17, 74156654545308327386937786105646943616630300871582197340935260466825390250458257194241066226536180134695921),(18, 490126713551316912919548416966488027285141365844450036754655309121692273552026058515436768382015082331362344425767841699493451745604246254826550634990139519),(18, 48539056577633235517348093367634503832258417682671184314519152583107261758905989375025893245644370373558459470159616978312680897251238840269437709962287314276037415132675837989346149843166166655)],137208⟩⟩,
  ⟨10,128,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(13, 12464947006185997450142757688021),(17, 47158021562004249687170022970082938322944),(13, 13521245522311474761220487591040)],#[(1, 0),(13, 12464947006185997450142757688021),(17, 33565489760172325758457932562146490213882738213765928155743988570182481220309),(17, 23911280452710555150431393321908456918807205055159616849664293990340408222807899484151593329825057072648488626005)],80725⟩,⟨#[(13, 15002724536930920522477345272021),(14, 174430266205064490020121182208),(13, 14579297355603707875949724135467)],#[(1, 0),(13, 15002724536930920522477345272021),(15, 9970869211706223651401355629198011487452213570347254408603359350997),(15, 797500115955847327636123062985578864205622588424328191724022644833129169756838113040359537400029440)],21804⟩⟩,
  ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 37431536033284220163772654682112),(12, 69341567162464952811373202944),(11, 75594775237260642091008),(7, 47853689615237205),(11, 219375985460745902748425643)],#[(1, 0),(15, 37431536033284220163772654682112),(16, 96638361814822714132075967671053073884388984639910866930030849390546432),(16, 501775062465056531556268825363438807509970494070341610849348060043942530040866043168092023133799410568704),(16, 2667147314815637314455129767391464022869501454755013490400839720631065496088892595961035445898090126826038437541386424978238099676877360725),(16, 19324723661084018939264435424322197706778080568324922558346315285664650382697331942162281371368683236839453735561103790907624784005270109522540023275981224545845521789228032)],37084⟩,⟨#[(15, 37431536033284220163772654682112),(12, 67697030680686426617684868523),(11, 113392153844293661884416),(1, 0),(11, 232227094188632464935443968)],#[(1, 0),(15, 37431536033284220163772654682112),(16, 94346731380609504884886217345835280738049835616725887736617611775380907),(16, 489876236977256135560904926039162337740961240791320769060621822351432139033540059569341457078322362518955),(16, 2543582846327869796230098049528938458992901082255694502724122794683918753058646232443190441504372907754717087289237999858074728870544084395),(16, 19003931960531187567459683421998510120160009095626142374350100760278106514331019743477788639495900849051777792175223724318519367210631883224745654148922786853259977576354731)],37511⟩⟩,
  ⟨12,128,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-1152)⟩,⟨#[],#[(1, 0)],(-3200)⟩⟩,
  ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2517356676290298316187106079997952),(13, 11199772755135698367113560682923),(12, 49529693781090409124200450560),(9, 3145181868291014263125)],#[(1, 0),(16, 2517356676290298316187106079997952),(16, 121954770321354412909053081118762317661022747119425230817071207971033515),(16, 991589997781603847027636729886415836897501468853200156047191717963767643166232837939973734574478546443179),(16, 5396485417399951504991352275121765818090005460740563832014987642610935153484001441392065806574702540914344094247748706726074795683642940672)],40733⟩,⟨#[(16, 2517277446918839785209330380046336),(1, 0),(12, 49529693781090409124200450560),(9, 2365803934652571975936)],#[(1, 0),(16, 2517277446918839785209330380046336),(16, 13070451779697263125036706963499714775088018096643495417170745884672),(16, 358432492624414251022818925695594146679767110622706745383789669997985580384057525566999983919511929358848),(16, 2047161458127319658426532777614238332609684391696966597985804244348187773207751219707363796994435051238004784638586811882062226468955228928)],36124⟩⟩,
  ⟨14,192,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(14, 3732191157408716819751971688123734),(14, 2893891181591031723914737280352256),(14, 2893891176957037463254978655158272)],#[(1, 0),(14, 3732191157408716819751971688123734),(15, 34403613693836444236959780741225200841094343650523513321001356823894),(15, 2005085521092587560991471416583393033127451944335226043543638843295162650027640120555960130207419734)],13313⟩,⟨#[(14, 14857094136882170626245146880),(14, 14857094136888926850319923456),(14, 44569468468460719167611354880)],#[(1, 0),(14, 14857094136882170626245146880),(15, 38568867154966819644482239400264304835305149457012179525988864),(16, 4921414257063865131890398411694052400554023336097450558304675995981161818215988420510905769176117504)],16128⟩⟩,
  ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(12, 4836982468933992803815509),(12, 39618918239024501312668915797)],#[(1, 0),(12, 4836982468933992803815509),(13, 12556502502503827460375459997494750012030534415370385967274)],2133⟩,⟨#[(12, 4836098178427345646387286),(12, 39619324264519774837554899030)],#[(1, 0),(12, 4836098178427345646387286),(13, 12556502432443103988255367169503842557957436512571237255340)],2134⟩⟩,
  ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(15, 1267727977383931080248844631552),(15, 1267727977383931086021280678912),(15, 1267727977383931086021280678912)],#[(1, 0),(15, 1267727977383931080248844631552),(16, 421262022668993364709246991222325683839420911807966965524139639296),(16, 2187317476924241590176689143130554553878668484007532048347707026700577223727310084294269021626353152)],17408⟩,⟨#[(14, 3020079635679587958315749394612224),(14, 4218978895345716992323847505051648),(14, 4399313199960642031732615861502521)],#[(1, 0),(14, 3020079635679587958315749394612224),(15, 37586206622213761375363571841103986284383008344762520799614599168000),(16, 5140576418048965643933892533743404989636331188779331134201107437601295064476523042199685564330152692351545)],13881⟩⟩,
  ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2517356676290298316187106079997952),(13, 2175123065263782005454372864),(12, 49529693781811160986440171520)],#[(1, 0),(16, 2517356676290298316187106079997952),(16, 13070898691198863619610572195051284330832050496594752449570450243584),(16, 358432494944911436826149491386080474989352381090881570661755540802881741890099166368911622712190687838208)],42553⟩,⟨#[(16, 2517277446918839785209330380046336),(13, 2175425335791916029881589760),(12, 12092210395949990475202560)],#[(1, 0),(16, 2517277446918839785209330380046336),(16, 13070487315059533318100033452755644993205804812628344054604613025792),(16, 67865850226012207086037318702004202542321013577349984809076722967108438331724956228932246292129382400)],42553⟩⟩,
  ⟨18,192,5,(-7),#[17],{35,53},(1, 18446744073709420543),⟨#[(16, 334969470901323584496473423927322869760)],#[(1, 0),(16, 334969470901323584496473423927322869760)],(-4800)⟩,⟨#[(14, 2920756116422057817850553076556800)],#[(1, 0),(14, 2920756116422057817850553076556800)],(-192)⟩⟩,
  ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 33629667463191480884214427975680),(12, 12224468402644343914086400),(10, 604955207853281420771840)],#[(1, 0),(15, 33629667463191480884214427975680),(15, 1364185346865593175480766389976337307638218291973733303886708736),(15, 34232173500944958253944647982488863094396202934490700934566039702081904041667157456278330931053056)],29689⟩,⟨#[(15, 33628429485372110684292314431488),(12, 12630691071426372190019669),(9, 3946072037301177767851)],#[(1, 0),(15, 33628429485372110684292314431488),(15, 1364135260317806461408504985204480433843531916735075880606924885),(15, 28558282751686076081779452489146787083460918620698986743876655723225488418270551348323106115420672)],29689⟩⟩,
  ⟨20,256,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(17, 31154335755600203550461857684869120)],#[(1, 0),(17, 31154335755600203550461857684869120)],(-6400)⟩,⟨#[(14, 3894341488562743757134070768742400)],#[(1, 0),(14, 3894341488562743757134070768742400)],(-256)⟩⟩,
  ⟨21,384,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(14, 2920726404047726240929800642256953),(14, 2920726404047726239302424105967673)],#[(1, 0),(14, 2920726404047726240929800642256953),(15, 30330557078877375153939248075365151956991589353581235302835869532274)],7865⟩,⟨#[(15, 372715862543696579229991241462597632),(15, 372718432546961571999272866162952192)],#[(1, 0),(15, 372715862543696579229991241462597632),(16, 495422708500653190603141039766559070966252994283891991382271042196115456)],8804⟩⟩,
  ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 5639982040818225551245312),(12, 49523647775428266304269019648)],#[(1, 0),(12, 5639982040818225551245312),(13, 15695563765583220216584676727911849497635096014307287108096)],2560⟩,⟨#[(12, 6046105558350926357463125),(12, 47879508561576914382482311680)],#[(1, 0),(12, 6046105558350926357463125),(13, 15174516022212481089520613821255853789156732249751966190165)],2560⟩⟩,
  ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2821519780787149793463032524609052),(14, 2361831689028476195259480556371968)],#[(1, 0),(16, 2821519780787149793463032524609052),(16, 200923238353668779696494945821930524983115362251651916596082340468921884)],45880⟩,⟨#[(16, 2821599010158608324440808224522240),(14, 198620803284820271122484756480)],#[(1, 0),(16, 2821599010158608324440808224522240),(16, 14650626454339067599144733435734324346226139694471937407163819687936)],45881⟩⟩,
  ⟨24,256,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-1024)⟩⟩,
  ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773901437661626395762098176),(13, 12677279714811846936175199654912)],#[(1, 0),(13, 773901437661626395762098176),(14, 514267256257341609405888325535252036282858265115852493522211840)],5120⟩,⟨#[(13, 773901442275330018026455125),(14, 2217557471371977690774927284281898)],#[(1, 0),(13, 773901442275330018026455125),(15, 11514075328236574579133958080171473728591969587869153832241905083007)],8746⟩⟩,
  ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 6853925518971349204205568),(12, 59428377309525625336702000128)],#[(1, 0),(12, 6853925518971349204205568),(13, 18834690137556721588956897380864874036425159364704890522624)],3072⟩,⟨#[(12, 7255326670021111628955734),(12, 57764895283713642327703555072)],#[(1, 0),(12, 7255326670021111628955734),(13, 18307510915353487274186939365959672726648614107102647946326)],3072⟩⟩,
  ⟨27,576,(-2),0,#[26],{53},(1, 18446744073642442751),⟨#[(17, 55126035509316436710585263746774298790144)],#[(1, 0),(17, 55126035509316436710585263746774298790144)],0⟩,⟨#[(17, 75032682484340775465804766414655107104768)],#[(1, 0),(17, 75032682484340775465804766414655107104768)],0⟩⟩,
  ⟨28,384,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(15, 43850569621130434801169880087970901),(15, 62307562360449912928959480975771164)],#[(1, 0),(15, 43850569621130434801169880087970901),(16, 70554812320967227835808004403879372114387781114163647090898471104907889)],19029⟩,⟨#[(14, 3975624647259032271246682562233856),(14, 4381297592692353137405356893276928)],#[(1, 0),(14, 3975624647259032271246682562233856),(15, 43390065462538260233993058163186809052505026538237431204826008523008)],15360⟩⟩,
  ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 1469276378165473599926031861415936),(14, 3245314285975130406224999420532196)],#[(1, 0),(14, 1469276378165473599926031861415936),(15, 24479220017839383464310246009036614451844851355894040473628472120804)],10240⟩,⟨#[(15, 31728249597191616533391127511040),(13, 13876843745100642384606734063076)],#[(1, 0),(15, 31728249597191616533391127511040),(16, 151096389849011492850967638102926338477437613519483275890479587198572004)],32285⟩⟩,
  ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 74285470110458471335162019840),(14, 3560973599685070108834326606588900)],#[(1, 0),(14, 74285470110458471335162019840),(15, 18489646303736909261213297366952298917350817305457852457024947891172)],11236⟩,⟨#[(15, 27923962044123201794671519858688),(14, 2983875663931168673803028708009159)],#[(1, 0),(15, 27923962044123201794671519858688),(16, 253841050200784166756499085742972043127287527901459065015577343177204935)],29952⟩⟩,
  ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 3209213757677357337682541440663552),(14, 3209213757677053974710264461787136)],#[(1, 0),(14, 3209213757677357337682541440663552),(15, 33325672472785949018520598207949348861201812231515775423137938669568)],10126⟩,⟨#[(15, 2535437702264347641289019015225),(15, 2535437664484154735250747736121)],#[(1, 0),(15, 2535437702264347641289019015225),(16, 842524044899397472715618581643204793236093905317538627238229082226)],16441⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,64,0,(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(14, 3975530553237466028483232464371712),(16, 185133905735545487583281421334904003143)],#[(1, 0),(14, 3975530553237466028483232464371712),(16, 1299460928532728898348789972237368419405278108643857323108549578038139463)],23111⟩,⟨#[(12, 11284783677563202100875349),(13, 15847334849856811265959749751552)],#[(1, 0),(12, 11284783677563202100875349),(14, 642829097501167780208328294394935613555597664080374384498660181)],7253⟩⟩)
private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (6,7)) (h59 : q 59 = (0,0)) (m44 : ([6,8] : List ℕ).contains (ix (q 44)) = false) :
    siteScore q ≤ 137604 := by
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137604:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,53,59} : Finset I) := by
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
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e44 : i = 44
    · subst i; unfold more; rw [m44]; decide +kernel
    simp [more,e44]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D0f2116027e35

namespace TileEight.Pack.D3640b67417ad
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[361270,371510,374710,388406,376630,416182,324790,418685,395318,424217,314806,389760,309046,411290,456630,441864,309046,439656,324790,427512,453241,420504,296502,610944,402742,421144,267738,494342,322870,871808,351286,492975,411702,386358,423064,846720,361270,399030,409014,606208,361270,644096,361270,476628,515950,380726,361270,909440,324790,485338,407478,478577,361270,601472,420760,513158,418614,401718,361270,1110144,361270,404790,517897,491812]
private noncomputable def cols : Array ℤ := #[0,0,(-113974),(-163638),(-163638),(-113974),(-95),0,(-377),(-163638),(-245046),(-281910),(-281910),(-244534),(-163221),0,(-113974),(-245046),(-312118),(-340790),(-340790),(-312118),(-245046),0,(-163638),(-281910),(-340790),(-357174),(-357174),(-340790),(-281910),(-163638),(-163638),(-281910),(-340790),(-357174),(-357174),(-340790),(-281910),(-163638),(-113974),(-245046),(-312118),(-340790),(-340790),(-312118),(-245046),(-111847),0,(-163061),(-245046),(-281910),(-281910),(-245046),(-161078),4959,0,0,(-113810),(-163638),(-163638),(-113810),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,1),none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,64,(-12),(-24),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(11, 154799191764220444240510976),(14, 2702408453370627377310618406067535)],#[(1, 0),(11, 154799191764220444240510976),(14, 959298560361158232981201964138035101423794162190350447650528591)],8271⟩,⟨#[(13, 77371253608820876393847040),(14, 1054744724441039728464540926486016)],#[(1, 0),(13, 77371253608820876393847040),(14, 334265084307178307806908618573168587074051717488637554678841088)],3328⟩⟩,
  ⟨7,192,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(15, 34227610749947287446595269820416),(14, 34664437384301672728365115136),(13, 18457463163203494236612826471710),(14, 3565801864845662759682862617521139),(12, 61270920061594770807653268575),(15, 34227610749947287446595269820416),(15, 1207286427397392508757642024709059579),(14, 2224585281010665591590025076335467)],#[(1, 0),(15, 34227610749947287446595269820416),(16, 11373912300899111620085662830274096990492821072023450923252915906304),(16, 1043516060381508265933111825396393653841574485060753129644951311067552957621448820081181727687723083252766),(16, 13596032432330371682915859239768334912692004358415687343057930301915233223803823985762810345132825439404925058502603265334770387924599009297),(16, 82546957864287146106658604696540421638248786729005915165045839161210732098460024687986711927841975429065653651620895685654911627820195668161639702142268989630671257974373488),(17, 1885006721543447681766660301126100208646067425409087467915038903534889112018027115359248732656047519505730701428164831830643004890250323025679481803526528939104396740076646092549310163317392667767043587042666182615268464),(17, 2957459697801849429169710327933008726604783431453991171005171590923548727005831063076795594490877759484152994169003295852326367629027568981168540522404912469111804856949530001229368673233560890595960338842491517221717781299598430672843624062673188411601003),(17, 2232767866950119347734437065397021786054118453092764997287000432891102216215490230097731453227630275111148162197478377765112800651060491544695124534264414643900828548587576939264415381786364270590565084451153786828589553945716652637658372826169555386647633895574046689677965151303922967450582)],125788⟩,⟨#[(15, 34227610749947287446595269820416),(14, 4958084109380068335500072618278912),(13, 18145464238256554860873975062528),(14, 2625464634959931881043681940070492),(12, 58176069963336273129014819775),(15, 34227610749947287446595269820416),(15, 1239860971775532312407296556805420900),(14, 3632674514856151373719913120147010)],#[(1, 0),(15, 34227610749947287446595269820416),(16, 421779215228480931302207203101477732209512214883505896666873366382116864),(16, 3215821638895402064615410905436468865302927564326149956090559944184076931256110824992758338306839574216704),(16, 22718724461894634289210335075451533737645589648359681008386575677319557833670428077754513251409641672528341016321934628298213468972483616860),(16, 129310839828886886648207898866212357302693240028881106961478694381059385287891099152941379824415475126088197186041410433249097550973730316850602519300285315606063321609612315),(17, 2952896856275112832938891857797980706014474473377692258699505931193010956180908686098258497475291504753460217323323127286081732755607960410030530322790327963368736539692448301979426313727992290010836606224869948432722971),(17, 3713188860158505049861537820921250051530435371734374223389460260738301889019498241812097355955395909580033907114728535236429439224386585306372413308805192388294703863692975900452371181183862114184405274196937423721823459974324511226885185048411562714243967),(18, 209266547139053576261037048430667133344853336903397111037295907760628258017326619956464000451122585821557036666508465012918665623865853242934493347165481246957901689827668577722930367399637283418395553749009232343322216026487041426343876666079986812703027118000002926524472407481688948495015630456413764241857)],131393⟩⟩,
  ⟨8,128,(-40),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(10, 554205909063497230567893),(14, 4235164151523594811527061539848192),(13, 11352971159707364407396010078697),(10, 688924851037159608127047),(13, 10862132158070779694763204931875)],#[(1, 0),(10, 554205909063497230567893),(14, 1389283341245463031998407376661161115866614755037642189561676245),(15, 1229365007674843111780238181802476754896775417601964859210314794947566394640306023569166655949181886),(15, 51447597951719145373488615576985860509432461761243902060676948728916070611076410882673580729887915316299700354161587123032189081093),(15, 2568831092383526815738410987039131932461708161627891475871403286700504450462160408849151433933818258123237835599553063551516372294553627903271899192172014067132200)],23487⟩,⟨#[(9, 4075451451320826040761),(14, 35498396697949559508073574985),(13, 8263575455806677468347877037052),(14, 4949210000661680559509668409507015),(13, 16179375454262582123573309061453)],#[(1, 0),(9, 4075451451320826040761),(14, 44305183223000590909030784042527390361901158924282704121066498),(15, 252191405811478815441815383207970649024796447705539209549572707461379680157233312454512236279810046),(16, 14096545678002796818041090849710405772080699333168591700441356331903637263955420370852732958906627788849404831044825616064068071140715955397),(16, 97852896597167039164249001566984046349602482159804531057805940246717980537785319786884327480517755750376678342188337807254728944079449227009377863778472787701374696053382674)],40595⟩⟩,
  ⟨9,192,(-35),(-47),#[8,17,26,44,62],{35,53},(3, 4385564382089355076344451065369253057656293429095328832365),⟨#[(13, 1547613966827285314971631616),(14, 99047292997121115852476777472),(17, 74923836833708976273208392720801303232512),(14, 3176830384254381259768451260096296),(13, 17748810759660030360582071784448)],#[(1, 0),(13, 1547613966827285314971631616),(14, 31389340266567371522896180274922758819079639441127807910912),(17, 33094751765656175551156760871366723538493400465550909557870607753568792644820496929439755894827541941713425007616),(18, 6429278948097671079005472786585719956979325448219574773603315104512286466243049381331464051031081650382928486292604947491336723733079422091900998778109043496),(18, 578879770667537601758905430397653028074906948073120598578801547822799894300960251122195646871535747926556238885138389793848986402443613628189883808223363232856970271741605069444061933397739321128)],140996⟩,⟨#[(13, 1751941321812191026985566208),(16, 278726626696401541899250539767579803648),(17, 44468362026871807085518223229149358456832),(14, 3126217186626156006469339806392292),(12, 44092722463982287370179314176)],#[(1, 0),(13, 1751941321812191026985566208),(16, 1447234404472222285949203524461726878319156802951522280255785317685002240),(18, 74241064369559006440777570937751508959657067489018896998647762293718681013010307715512708265317138020137567288972541952),(18, 6832352846656313557213041134960777008218619320160841961279784971590811175046947226753132049701401861141026758159879719461849454124380733152638513498578231268),(18, 591386441989043599358709581429751979625751109921000290261404712744763578180408177407374347038321812335104948134887546517447033589850565673968811141869649744245553944234679691611923743119374033380)],142201⟩⟩,
  ⟨10,128,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(13, 10377505371555501268071472689411),(17, 57058855020449952416415117338652419686400),(13, 12271804955987474521429725156352)],#[(1, 0),(13, 10377505371555501268071472689411),(17, 39773354062120946308695676836551411236270593086572200611536177606485663551747),(17, 27888861230995275862858996274248485996693414070993577865400100153549405449421732734346773187519163512097121772803)],94651⟩,⟨#[(12, 77987950352599891500494225343),(14, 211317587007361316431220178944),(13, 16074011750085293154503149220700)],#[(1, 0),(12, 77987950352599891500494225343),(15, 6633779890864275121314795702895266167311080588220366854786985725887),(15, 702449676687556927077294182369320608216085650938419873529217626848602883773122982867329888761520923)],22617⟩⟩,
  ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 38030717297269083101318394937344),(12, 61273644867055386592941571167),(11, 113392162855890963136512),(10, 1174689495748938621256675),(11, 169138511107051310721203295)],#[(1, 0),(15, 38030717297269083101318394937344),(16, 85396091617242804700846646728146761107004363647602168354988144954641503),(16, 443401858252050305258901404465466079833912715181506380044445927729695213348922608966634706990795461692511),(16, 3025489641738523939076498712939606309721961682306099253074593672597224299304173239135090572248070703591643757518286202650409783608377217090),(16, 19932368755529239432949850585853708213862389742132113140750144185664572315174865583470803735954293693398836878792962110939124651217687985784471762547324303794320027812959393)],38241⟩,⟨#[(15, 38030697954455969266701843824640),(12, 58178039190159629771068931007),(11, 113392162855890963136512),(9, 2365794945079795908864),(10, 1132812248778955721473983)],#[(1, 0),(15, 38030697954455969266701843824640),(16, 81082434326098132754231817026524227901348578250086775681077097283914687),(16, 421004069067131369501983063043274054912620565296809725541948975436151368808460392009948668460229164207039),(16, 2372051657924411577530983532398459560544574478159377698622667750925955352202307423412080048120190472882881722328917750730287687580396752063),(16, 15935681563036401232576742718615672732042677110769189123984986535644865723836275387131090058184500200638440992179140388920902954057081258811369802866499191019847447618654334)],36670⟩⟩,
  ⟨12,128,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-1152)⟩,⟨#[],#[(1, 0)],(-3200)⟩⟩,
  ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2555624462704768778452769156628480),(13, 10377680061336435581987217731679),(12, 19819132838241282526621467648),(10, 1174689783979315042422755)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 113004130146605296197942469291824621517387906392760862052291092219367519),(16, 730096840745159812845973601320332174298904544263068733376905820650441836316788054213479236058128727348319),(16, 4514095098695193839569162762193741120968649919473660046140098408257661964331274971261216515270711131436024373725487846562935877281563940930)],41538⟩,⟨#[(16, 2555624462704768778452769156628480),(12, 77989915522292473431053828031),(11, 154818099667886600401978368),(10, 1174689783979315042422755)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 108690472858674549379702939267885246183102449407942077688219115531997119),(16, 707699051560240367822290382134807007968988622359576158110570280995952994102943335964610160643143970526143),(16, 4397799128272211267715492182531075249259276274118691717922305547133616760177942766649261867382796071653999600983539753660603276631337998242)],39842⟩⟩,
  ⟨14,192,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(14, 4056678743525598200967819335568128),(14, 3164234171509287744242885628788736),(14, 3164234167882399604934555847360512)],#[(1, 0),(14, 4056678743525598200967819335568128),(15, 37492281439944144887276567662194040859060182063826386396941341690624),(16, 4587065584583238964816671777621475956762031426868912505551762407106766311286745115336303638555606011349760)],13568⟩,⟨#[(14, 21646835867325036268123815196),(14, 21646835867410610296309398812),(14, 21646835867397098260476706076)],#[(1, 0),(14, 21646835867325036268123815196),(15, 56196044600798753344682658244903051813605454381451105767619128),(16, 2390242437049316680927673669078158960079843334778661883345390716016372840326282905590657283251418964)],15996⟩⟩,
  ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(13, 309560588440191379576711263),(13, 6103479946982372788438780875264)],#[(1, 0),(13, 309560588440191379576711263),(14, 247590281640094305950554134271963799089585569952180726243252831)],4608⟩,⟨#[(13, 309617256837985937321879487),(13, 6499669116586479061573476291072)],#[(1, 0),(13, 309617256837985937321879487),(14, 263660643514382951741739600488754445408087520643511113411975615)],4608⟩⟩,
  ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(14, 19809586213270999817405543640),(14, 19809586213270999817405543640),(14, 19809586213270999817405543640)],#[(1, 0),(14, 19809586213270999817405543640),(15, 51425321625405125936425821635694485983957738169920962894653872),(16, 2187320995957586895521317531709053057781281004718227619684469022939484049136281936883968566366084744)],13528⟩,⟨#[(14, 4218966709373455276861766466797568),(14, 4218978895345716992323847505051648),(14, 4218978895345716992323847505051648)],#[(1, 0),(14, 4218966709373455276861766466797568),(15, 43811198922218908784198209292385421179240093092276071796433378869248),(16, 5590485993238226902742042915531552753042476503440490721525947851006921395946121676660536896785676545032192)],13312⟩⟩,
  ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2555624462704768778452769156628480),(13, 2321420950240927972463738880),(12, 49529693781090409124200450560)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 13269599436545398980665813959578660100341134858647500418923230134272),(16, 358433526658167288170474305343020051791026433439110101367538019387994330318466689042084691239505363995136)],43520⟩,⟨#[(16, 2555624462704768778452769156628480),(13, 2321420950240927972463738880),(12, 49529693781090409124200450560)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 13269599436545398980665813959578660100341134858647500418923230134272),(16, 358433526658167288170474305343020051791026433439110101367538019387994330318466689042084691239505363995136)],43520⟩⟩,
  ⟨18,192,(-7),(-19),#[17],{35,53},(1, 18446744073709420543),⟨#[(14, 2920756116422057817850553076556800)],#[(1, 0),(14, 2920756116422057817850553076556800)],(-192)⟩,⟨#[(16, 365096371576160733275637581675520)],#[(1, 0),(16, 365096371576160733275637581675520)],(-4800)⟩⟩,
  ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 34227610749947287446595269820416),(13, 1392852570144556783478243328),(10, 605053206181173002764800)],#[(1, 0),(15, 34227610749947287446595269820416),(15, 1388443903924530104925695547407053556601991162153029596212101120),(16, 71731982212631082062689526413607329648176629973680074079962540446278343044593037330254181850670637777408)],32192⟩,⟨#[(15, 34227610749947287446595269820416),(13, 1392852570144556783478243328),(10, 605053206181173002764800)],#[(1, 0),(15, 34227610749947287446595269820416),(15, 1388443903924530104925695547407053556601991162153029596212101120),(16, 71731982212631082062689526413607329648176629973680074079962540446278343044593037330254181850670637777408)],32192⟩⟩,
  ⟨20,256,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(17, 31154335755600203550461857684869120)],#[(1, 0),(17, 31154335755600203550461857684869120)],(-6400)⟩,⟨#[(14, 3894341488562743757134070768742400)],#[(1, 0),(14, 3894341488562743757134070768742400)],(-256)⟩⟩,
  ⟨21,384,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(14, 2920726404047726252519360542286848),(14, 2920726404047726239302424078640128)],#[(1, 0),(14, 2920726404047726252519360542286848),(15, 30330557078877375157700160517367474037006441472827814238154674685952)],8832⟩,⟨#[(15, 373849810610951201170938339797256192),(15, 373856148960666407887116157289777152)],#[(1, 0),(15, 373849810610951201170938339797256192),(16, 496933108906471300553703821451351113331328178705859889125288028978319360)],8832⟩⟩,
  ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 3321300097735141069160448),(12, 49523647676252810060085074432)],#[(1, 0),(12, 3321300097735141069160448),(13, 15695196355763608443281108687022526889696070428411245365760)],2560⟩,⟨#[(12, 4076878734994284303351808),(12, 49523647676252810060084419072)],#[(1, 0),(12, 4076878734994284303351808),(13, 15695316081977738590848167932884023001698082538818109442560)],2560⟩⟩,
  ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2859866796573078786706471301191680),(14, 2515226774149080270960436438892544)],#[(1, 0),(16, 2859866796573078786706471301191680),(16, 213972250758748888286225267164646244509501999109295924917863652066891776)],46848⟩,⟨#[(16, 2859866796573078786706471301152768),(14, 207983296273138390977279426560)],#[(1, 0),(16, 2859866796573078786706471301152768),(16, 14849327199685602960199975200261700115735224056524685376516599578624)],46848⟩⟩,
  ⟨24,256,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-1024)⟩⟩,
  ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773901437661673674762092544),(13, 12677279714811459626607245792256)],#[(1, 0),(13, 773901437661673674762092544),(14, 514267256257341609525754830977354135668612750831715668616811520)],5120⟩,⟨#[(13, 773901437661673674774676992),(13, 8873863686612039404514049004544)],#[(1, 0),(13, 773901437661673674774676992),(14, 359991787781154557047574245386213228752107085222405443634076160)],5120⟩⟩,
  ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 4530521209405326340653056),(12, 59428377211503372072101616640)],#[(1, 0),(12, 4530521209405326340653056),(13, 18834321979448271500870071905504636338416735748724445154304)],3072⟩,⟨#[(12, 5286099846664469574844416),(12, 59428377211503372072100961280)],#[(1, 0),(12, 5286099846664469574844416),(13, 18834441705662401648437131151366132450418747859131309231104)],3072⟩⟩,
  ⟨27,576,(-14),(-12),#[26],{53},(1, 18446744073642442751),⟨#[(17, 11683024464554946326849750915201280)],#[(1, 0),(17, 11683024464554946326849750915201280)],0⟩,⟨#[(17, 1531270651233357488543521200414161716224)],#[(1, 0),(17, 1531270651233357488543521200414161716224)],0⟩⟩,
  ⟨28,384,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(14, 486777832301471585965806614359460),(14, 477904278099652594983588174376328)],#[(1, 0),(14, 486777832301471585965806614359460),(15, 5008993010220059811126495736402321821598509564698764449027087293228)],13192⟩,⟨#[(15, 672952224119894265945992769593935360),(15, 672952224003833845380039825531340288)],#[(1, 0),(15, 672952224119894265945992769593935360),(16, 894491391261572902086504606817309584899341375290741366643896943644773376)],18125⟩⟩,
  ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(16, 2068841061468062149887350758463488),(14, 3245314284766204586610370245825536)],#[(1, 0),(16, 2068841061468062149887350758463488),(16, 276084808464512064844656841826983364728225085783963635194976882722368512)],32768⟩,⟨#[(16, 2068841061468062149885151735185408),(13, 12678517787072394278504381813760)],#[(1, 0),(16, 2068841061468062149885151735185408),(16, 138047775250728166663236850339439768046163533382522161298916204248830976)],32768⟩⟩,
  ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 730241031201535715729267339821056),(14, 3407578514564500911137539592560896)],#[(1, 0),(14, 730241031201535715729267339821056),(15, 21484440292381811726072018689179865303077190367413905578486403178752)],10752⟩,⟨#[(15, 28523154037356996598517962113024),(14, 2677411769739735140586410427293952)],#[(1, 0),(15, 28523154037356996598517962113024),(16, 227770583077724965672472008510274408127265589244228677871581884009423104)],29952⟩⟩,
  ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 4235122619964121132111484732571648),(14, 4235122619962720116306206984765440)],#[(1, 0),(14, 4235122619964121132111484732571648),(15, 43978994087270501659532273460611806323279100535663684683236976361472)],13363⟩,⟨#[(14, 39616689490799244135634531677),(14, 39616688310149195370054776157)],#[(1, 0),(14, 39616689490799244135634531677),(15, 102850312133415785695382987524929436351158233585965063179430586)],13661⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,64,(-12),(-24),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(11, 154799191764220444240510976),(14, 2702408453370627377310618406067535)],#[(1, 0),(11, 154799191764220444240510976),(14, 959298560361158232981201964138035101423794162190350447650528591)],8271⟩,⟨#[(13, 77371253608820876393847040),(14, 1054744724441039728464540926486016)],#[(1, 0),(13, 77371253608820876393847040),(14, 334265084307178307806908618573168587074051717488637554678841088)],3328⟩⟩)
private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,1)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137608 := by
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137608:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,53,59} : Finset I) := by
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
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D3640b67417ad

namespace TileEight.Pack.D19b70e36708c
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,2560,3360,6784,3840,13487,(-9282),14464,8679,15744,(-11906),97440,(-13218),12775,23975,17740,(-13218),32889,(-9282),19269,22959,14971,(-16354),152736,10368,15131,21810,33659,(-9506),217952,(-7458),29911,12655,6110,15705,211680,0,9278,12064,151552,0,161024,0,28553,38893,4702,0,227360,(-9282),30669,11552,29312,0,44717,15008,40648,14417,10368,0,277536,0,10880,39724,31399]
private noncomputable def cols : Array ℤ := #[0,90299,61841,49489,49489,61841,90420,0,90500,49536,29056,19840,19840,29056,49657,0,61841,29056,12288,5120,5120,12288,29056,0,49489,19840,5120,1024,1024,5120,19840,49489,49489,19840,5120,1024,1024,5120,19840,49489,61841,29056,12288,5120,5120,12288,29056,61841,0,49792,29056,19840,19840,29056,49913,91436,0,0,61921,49489,49489,61921,91674,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (1,7),none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 53 || !([1,6,55] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-12),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(9, 3467791534416560128),(11, 187685769024058421411093338),(9, 3702342303382656819712)],#[(1, 0),(9, 3467791534416560128),(11, 28378263943717293168050616618198293227284868420442),(11, 5672878155954529919358562782237118972950936116998461867045225406597747546)],1195⟩,⟨#[(8, 50087019026690304),(11, 154774417167207317382104047),(7, 45674881284849728)],#[(1, 0),(8, 50087019026690304),(11, 23397424685420644686519132277255109658627126133743),(11, 3815376130287225004811991399112452960757407627747849086203915422073816111)],1265⟩⟩,
  ⟨7,48,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(13, 2113762591801407462426943488),(12, 2305078111267480756029888),(11, 254160855443733605841456937),(12, 52219001330481167186520488587),(10, 764293571624545125277319),(13, 2113762591801407462426943488),(13, 18858604663049989091121461468608),(12, 41366011090380499403006449961)],#[(1, 0),(13, 2113762591801407462426943488),(14, 42869764414349119809104836126835663971614924496735702370752),(14, 53520874862297474902870238990726652869595036168785936747376397686647579048077084702622519529),(14, 44187683813250141212514358563574761996408906658825997073781102477864450062813187768620167711289242188935534840606467644276),(14, 16072008044096483020737657205495634860780132195953063250376377374076227852640465877231862106815963367664078688511967878845927772760693368689600087924219),(15, 22399475259693500707335640089034394893984608764884975854031744611623268785149035937468801118195583630478924555222422390068633935283480110767544644890962952906641365922897657227894814885087157755),(15, 2285164852546958260504731821061176164451536241896431697134143772201789427672621712010331935657765186692495692664964164859806582241921885174763900660396937863887134004770857787339304622435531278361275216956078810149999073442747),(15, 108372651480133245537015765347419952137764945452971161088288813660161310366033428911149707136880990917984686754805645983858466968680600672297222297630491292877055728938581427414430226092798377500206656988009601850837173559108865780503488999870458043871970532)],31574⟩,⟨#[(13, 2113762591801407462426943488),(12, 70579813611403991630574227456),(11, 297389845783383363571630080),(12, 40552436480083475231020353584),(10, 660401508904561417912879),(13, 2113762591801407462426943488),(13, 15807948088564769499539853678832),(12, 39623754582150469523888543128)],#[(1, 0),(13, 2113762591801407462426943488),(14, 366447107212764975078961828528120520902831045393815996913172480),(14, 178742572900649780423425776474583357735607115128020815798628386334143252906999313369266405376),(14, 77789243827266713764108917212720134891521082327673382279334081027203466519006305643622756415014544707900128683133442738224),(14, 26439443298158612501216351671237388395285942860157081659960035579877307697627160673993734721867560912259302350578534666396943634452765612536759587703391),(15, 36849130020103636088263220630437780046663389449588294833568824315898576197358148194335919800476548000163613116325494868431371245240721727985135807406823319823374864376904356431738650703093566047),(15, 2648637837403749872504674382457272111753948569006869661995290599083377237229386538891183444859256058891053330785174359251796953895400909455071981521703616503018714460851863383220221732370223533260322073946768441502622660174671),(15, 122457006913962378518576937410833869118804375274558719363189938778251693523469866843110389930255263605583464335135181901382591194632003970024702640776172730582135708918000253604140704261368841531960010147774716434903146208708505234019976351930203466591119591)],30640⟩⟩,
  ⟨8,32,(-40),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(6, 162728351367205),(13, 10424738863111560115083106238464),(11, 268780634684421173220374258),(8, 9269856639704081792),(10, 1177663128319591858504677)],#[(1, 0),(6, 162728351367205),(13, 26037240305597756950140761032956931527020348054187884634149),(13, 91453264110172030163366943840660100752515301402388101409123535075941569621961576916759),(13, 231237717188930066064135064202551111463352989317847255876210836501670262092417716130969277074534999823011936315287),(13, 665284432208806151500487809612192972343477426431877430205292858682668129695931696014197007056575809949517724902407529625599833619055053261692)],7188⟩,⟨#[(4, 2685050890),(13, 551941649822420434937409745),(11, 278642341504542172155322163),(12, 47188639037143655499081218439),(11, 171751329319063896344200304)],#[(1, 0),(4, 2685050890),(13, 62673846771897538740149300597677966522137651989880549595),(13, 28129984452822503483323879444917969041799987836520314919365608000643957541853355776014),(14, 43296799927742075544278970152944857938926654010373111639296871290352924598915800400264133343280868509225682768025390408085),(14, 17352942967401716070943718257220553997744607954691866960857325766739750146196038950644964248030316357618878626697687645497084293709772090486770320532997)],9743⟩⟩,
  ⟨9,48,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(11, 91020144533766536595456),(12, 4937499942973360948390144),(8, 18136000097467550309),(12, 41380909740429283029950728309),(13, 12592326259844608558507672892207),(11, 210916875389803398684503437)],#[(1, 0),(11, 91020144533766536595456),(12, 112677790144612274158633106930985884029295106267392),(12, 1819111492258090537903541511732961048332670205598692162660556072125792082159973),(13, 89824889670428352134376983327757292050631862826753426310546873947300143348408602165111799227712583082754184671706),(14, 23900008096975793923145655006424486795957478263856236584623221896397917508559066218260797965486223049690195702223096131717732307595194299420964977812745),(14, 8987527291725441113571131520709210400767285642197073289211636610723356597010154008069291232377672506506705258140726940162613713701161848250361522488793635186135603063415357128174230)],12237⟩,⟨#[(11, 102536533328096909813760),(10, 1161539547121223427162213),(10, 673571330724901636577729),(11, 302983855476760199103948655),(12, 63421772896714382770747800798),(10, 691204544473479939330148)],#[(1, 0),(11, 102536533328096909813760),(12, 368000682306691125584121224095265951087428685631660133),(12, 11244268986402911715118800639137461108573620356610815953511055748361836962591270),(13, 133682945528916252368998019165286122753752815955193107063581314697925084823562662838539763285397105766513271392661),(14, 21850847651681670886990159509486043985347608443315798307327811949533662173774544925611619619201793288453876147935091223223650870731638591258926878561907),(14, 7517489424360379127742814306329868608307997216397098764340324477387829892632807609777405373967226211696716675128485529716082586417369960057591386364092635728427505587943572551833303)],8757⟩⟩,
  ⟨10,32,(-26),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(11, 154808618059455903999984640),(15, 750105695670035341759559940773773312),(11, 215435660056459965937520017)],#[(1, 0),(11, 154808618059455903999984640),(15, 32112995017832375197841146901098696788402946923258961029959992476672),(15, 1397778912717311135285245588606673984015850940009091610036842754626586195243916996894021065682749841)],20812⟩,⟨#[(10, 1114386021961639197017007),(12, 916851768696242654200987695),(11, 273409201887598806695482769)],#[(1, 0),(10, 1114386021961639197017007),(13, 6070614103410155706135332161982258064928766586354471920606),(13, 42488839622130643611230205571878575502542839154774859822992637477236951791885173131631)],5983⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2345914132711528258238816256),(10, 820130713065886843591350),(9, 4620710844295151616),(1, 0),(8, 9727775777205815175)],#[(1, 0),(13, 2345914132711528258238816256),(14, 69752769928296759053454732139483906576623403580843865724273334),(14, 22105535166798596917922843858991799111440169398007872931567521951642499883905220790523642550),(14, 7005523730639618630761453201919000064550623826304356253455149086650872570850849082391757769636547621329910683174443270838),(14, 2651715951471429507731442986017037440075969584736184304157228403115346462509459500395401049152227669251705608802979007677451350501614581186353042785085)],9022⟩,⟨#[(13, 2345914132711528258238816256),(10, 660595199717335368252975),(9, 8393073666598347264),(9, 4344224833628066808279),(8, 12105676522745002408)],#[(1, 0),(13, 2345914132711528258238816256),(14, 56193402581756881394239640908009676083266305255718230519972399),(14, 17808400152692386781424027575694443882249954162896371530109434056381642648698609000383513135),(14, 10394933576641758580530213932697948222556940264149265365035703507579196572077125601305355528278786354517130023320390321158),(14, 3831359373909118700129692420949116986487511396899971019390734958406643033288902637205754161397459715585447832837914852578372591679585437738727748125870)],9600⟩⟩,
  ⟨12,32,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 157557282692728305626515783680),(10, 1122657316156473344973750),(9, 6931043062747693056),(9, 3541788394984398913920)],#[(1, 0),(14, 157557282692728305626515783680),(14, 95467702112385673140106762494386646922042387679411995039351734),(14, 30254922471296654805478255071577109848252280748147591721856105904021589634263485304329585590),(14, 13461778901247305159674925239946844094759114090930235693094049825705473859359912263793215016740564709023267886746180896054)],10247⟩,⟨#[(14, 157557282692728305626515783680),(10, 962982299305864441151279),(9, 6931043062747693056),(7, 36312471019987008)],#[(1, 0),(14, 157557282692728305626515783680),(14, 81908334765845795480891671262912416428685289354286359835050799),(14, 25957787432407572272276919358250606201426989428786378462869045296703795718630150959844557615),(14, 8871953078755040120867602631833085577974579348380825408431362865901795732452116647140875842748157112648153416389933138799)],9792⟩⟩,
  ⟨14,48,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(12, 48288843362315243873939226624),(12, 48290544299800878875331526656),(12, 48290543414249076946216157184)],#[(1, 0),(12, 48288843362315243873939226624),(13, 30604463167391675317815928279207919917529524787804678651904),(13, 113659648907340437078463151843193049940617393126610089035160089495174831797047840473088)],2688⟩,⟨#[(13, 1584814706861243957180546158784),(12, 907137356916714722823744),(12, 907137248777527780445760)],#[(1, 0),(13, 1584814706861243957180546158784),(13, 3923811254484101115222871351254198520191647647204385496832),(14, 20371976185291578773190640258780865732017853329449368419696661259514542450275488201338531136)],4288⟩⟩,
  ⟨15,64,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(10, 295698374482183323904),(10, 803291429036169410290600)],#[(1, 0),(10, 295698374482183323904),(11, 15538898008888792288721547258130063420635944404136)],936⟩,⟨#[(10, 295608302489678767225),(10, 962826942236141860594600)],#[(1, 0),(10, 295608302489678767225),(11, 18623258625242116223742664812416006631134799137825)],936⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 77407893315154532977881282),(13, 77407930213163964569505987),(13, 77407930213163964569505987)],#[(1, 0),(13, 77407893315154532977881282),(14, 1569647361947078778027753743577769809376148946023881449861),(14, 497441105129717814798052427324636950074035634420595851694478004877414142972361333928520)],4292⟩,⟨#[(13, 10659515854239701637151311028224),(13, 10659828663795526922450333360128),(13, 10659828663795526922450333360128)],#[(1, 0),(13, 10659515854239701637151311028224),(14, 864783552475037586847566785785335640868712158587032308833894400),(14, 411091709136424237196345870371674466217752194531717992558274740499620285896161695513942474752)],4501⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 157557282692728305626515783680),(11, 147719868407967328929792),(10, 756317227598032667280000)],#[(1, 0),(14, 157557282692728305626515783680),(14, 49932501031164791837494931228292951975615341016483814981632),(14, 20387427388551784081113978555957360868980202393721855159372159117927282523147684057529467520)],11042⟩,⟨#[(14, 157557282692728305626515783680),(11, 147719868407967328929792),(10, 756317227598032667280000)],#[(1, 0),(14, 157557282692728305626515783680),(14, 49932501031164791837494931228292951975615341016483814981632),(14, 20387427388551784081113978555957360868980202393721855159372159117927282523147684057529467520)],11042⟩⟩,
  ⟨18,48,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(12, 59430190157619022612114441344),(12, 44571282023183813503131058560)],#[(1, 0),(12, 59430190157619022612114441344),(13, 32957945198551721695972268831851495396396224447764269893120)],1104⟩,⟨#[(12, 562098814469872988797203),(12, 1934281311383414865591761271)],#[(1, 0),(12, 562098814469872988797203),(13, 613162111607576900189805068167021239749082794445439586954)],71⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2113762591801407462426943488),(11, 91023786980021847361536),(6, 209938802473967)],#[(1, 0),(13, 2113762591801407462426943488),(14, 42870043168952724645541612058316381937969477726395786608640),(14, 1509625665120487916472917573250367765842563569180115490726850157108167266436452679227015215)],8129⟩,⟨#[(13, 2113762591801407462426943488),(11, 91023786980021847361536),(6, 209989268147183)],#[(1, 0),(13, 2113762591801407462426943488),(14, 42870043168952724645541612058316381937969477726395786608640),(14, 1509625665120487916472917573250367765842563569180115490726850157108167266436452679227015215)],8129⟩⟩,
  ⟨20,64,(-19),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(15, 1901611307118014937934709412864)],#[(1, 0),(15, 1901611307118014937934709412864)],(-1600)⟩,⟨#[(12, 59428376030911751337508080640)],#[(1, 0),(12, 59428376030911751337508080640)],(-64)⟩⟩,
  ⟨21,96,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(12, 44569468191732586586229966953),(12, 47490946223351538394935068928)],#[(1, 0),(12, 44569468191732586586229966953),(13, 29174997075125480498038546040972883254815290015734013366633)],2208⟩,⟨#[(13, 5803753053450119964085050151424),(13, 5804113334004718486133810401792)],#[(1, 0),(13, 5803753053450119964085050151424),(14, 470860408532082046059499878941642013042486201447770553856304128)],2248⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 74200937663183519744),(10, 811489925913022804115119)],#[(1, 0),(10, 74200937663183519744),(11, 15696686310222297771040051032802127271059594902191)],687⟩,⟨#[(10, 229845340785107861504),(10, 811489925913022803976879)],#[(1, 0),(10, 229845340785107861504),(11, 15698191610523198588102104693780667147863688444591)],687⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 176127894549970748221782517329),(12, 39955987694150633574087069696)],#[(1, 0),(14, 176127894549970748221782517329),(14, 207463917680819902050852886352354409508706343465881331575596625)],11874⟩,⟨#[(14, 176127894549970748221782507520),(12, 13078614083285641795014656)],#[(1, 0),(14, 176127894549970748221782507520),(14, 55817930476417371748363863128849566827828795640394658627584)],11874⟩⟩,
  ⟨24,64,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47269798286417844240384),(11, 193475354809100825911362816)],#[(1, 0),(11, 47269798286417844240384),(12, 479080293819083803756961339837757614575945984811468032)],1280⟩,⟨#[(11, 47269798286417845027200),(11, 135418581268701407654184192)],#[(1, 0),(11, 47269798286417845027200),(12, 335373752258033419969542379324665089387542787986032256)],1280⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 148060112427054137344),(10, 962679512398740394262319)],#[(1, 0),(10, 148060112427054137344),(11, 18621831502451490890986689143353492864478080236335)],815⟩,⟨#[(10, 443208017606406963200),(10, 962679512398740393969455)],#[(1, 0),(10, 443208017606406963200),(11, 18624685997836902810748805715283168482713990953775)],815⟩⟩,
  ⟨27,144,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(11, 42542833986940719149286),(11, 226892980610854609586757315)],#[(1, 0),(11, 42542833986940719149286),(12, 561780553516997439959289667463563982622239810872317865)],1731⟩,⟨#[(11, 42551593205632335202425),(11, 279658134447387322515457971)],#[(1, 0),(11, 42551593205632335202425),(12, 692388848012402181673727742937100736417711541314832428)],1971⟩⟩,
  ⟨28,96,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(12, 1814274713748033233907366),(12, 1813388837613925093764774)],#[(1, 0),(12, 1814274713748033233907366),(13, 287413087403198272388184244129980234133981490648292684)],3750⟩,⟨#[(12, 69301752466088911444233719808),(12, 72126665813579427645312467090)],#[(1, 0),(12, 69301752466088911444233719808),(13, 44815489881410827594743254615597551561031455870246787743890)],3728⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(13, 1997724607196583542973412945),(12, 44572491096577380724130710447)],#[(1, 0),(13, 1997724607196583542973412945),(14, 231453718574535862216992019332128339705211223322942109107886592)],8017⟩,⟨#[(13, 1997724607196583542973407232),(11, 142606041496441622023111599)],#[(1, 0),(13, 1997724607196583542973407232),(14, 94755207769789392537844331654978103615530806735359168357598127)],8017⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(13, 1765584874797059987463615249),(12, 52001642784712085843642943471)],#[(1, 0),(13, 1765584874797059987463615249),(14, 270017877603873183103697567787658328494276782602497936076053248)],7569⟩,⟨#[(13, 1765584874797059987463610368),(11, 307043574019817575938394095)],#[(1, 0),(13, 1765584874797059987463610368),(14, 204028956517379111828890351697852226233789671837254575855765487)],7569⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(12, 78490537399742451532584452096),(12, 78490537399450561088382304256)],#[(1, 0),(12, 78490537399742451532584452096),(13, 49744364438368057288984998889036621596950929764908531712000)],4057⟩,⟨#[(13, 154780290761720620201316804),(13, 154780290761190655596728772)],#[(1, 0),(13, 154780290761720620201316804),(14, 3138934026658794565167500533939898555752037226294898992008)],4548⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-12),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(9, 3467791534416560128),(11, 187685769024058421411093338),(9, 3702342303382656819712)],#[(1, 0),(9, 3467791534416560128),(11, 28378263943717293168050616618198293227284868420442),(11, 5672878155954529919358562782237118972950936116998461867045225406597747546)],1195⟩,⟨#[(8, 50087019026690304),(11, 154774417167207317382104047),(7, 45674881284849728)],#[(1, 0),(8, 50087019026690304),(11, 23397424685420644686519132277255109658627126133743),(11, 3815376130287225004811991399112452960757407627747849086203915422073816111)],1265⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (1,7)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m53 : ([1,6,55] : List ℕ).contains (ix (q 53)) = false) :
    siteScore q ≤ 137601 := by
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
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137601:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,59} : Finset I) := by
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
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e53 : i = 53
    · subst i; unfold more; rw [m53]; decide +kernel
    simp [more,e53]
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D19b70e36708c

namespace TileEight.Pack.D9e9621294fe7
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[31001,32281,32681,34393,32921,37753,26313,38109,35289,39010,25001,48720,24345,37517,42928,40214,24345,47936,26313,48494,42841,38546,22777,76368,36185,38804,41401,48013,28889,108976,29737,46834,37177,34009,38866,105840,31001,35593,37033,75776,31001,80512,31001,45264,50702,34233,31001,113680,26313,46473,36697,45746,31001,52561,38457,51445,38233,35993,31001,138768,31001,36489,50828,47051]
private noncomputable def cols : Array ℤ := #[0,14233,(-57),(-6233),(-6233),(-57),14368,0,14185,(-6233),(-16473),(-21081),(-21081),(-16473),(-6137),14494,(-57),(-16473),(-24857),(-28441),(-28441),(-24857),(-16473),0,(-6233),(-21081),(-28441),(-30489),(-30489),(-28441),(-21081),(-6233),(-6233),(-21081),(-28441),(-30489),(-30489),(-28441),(-21081),(-6233),(-57),(-16425),(-24857),(-28441),(-28441),(-24857),(-16425),343,0,(-5993),(-16473),(-21081),(-21081),(-16473),(-5984),15006,0,0,39,(-6233),(-6233),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (7,6),none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,8,(-12),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(7, 424437427744768),(8, 16394056208833773667),(8, 10389821933067710480)],#[(1, 0),(7, 424437427744768),(9, 19364786543098629090139450860353518143075),(9, 291817573153965715716206897864124810282567490056143596529267)],211⟩,⟨#[(7, 426082400219136),(10, 696011232987978199466509),(7, 45247652329685008)],#[(1, 0),(7, 426082400219136),(10, 821879488964357557480056155744400340653028877),(10, 1102073083204820043325873232948066946910254260546228159414628120093)],701⟩⟩,
  ⟨7,24,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(12, 16626789294431236903403520),(11, 2879114588978279474236),(10, 766997604943536408698544),(11, 224516482433593499201873357),(9, 3102349662445293969744),(12, 16626789294431236903403520),(12, 61042544014999957692507970869),(10, 1123879214581947018605529)],#[(1, 0),(12, 16626789294431236903403520),(13, 2634301843324013085510942316173375857935222101250114620),(13, 9857663114917250536744472265226264236916480733119459729802264455816830829689465833196),(13, 80214576016687928478063080160061461471145501078824499291618666821654147621746739348805326197568464910335406451897),(13, 229865366994390943200407573421775272484993949731388528078759964136916196480694740872542344453152172438074901646728604655353781721043096382985),(14, 2502641764520363671079112143109210092824980186917947951609092015322175041816027157032956453260777049934192908238580443603469738005336176627923088175452588134025942585413516091608585),(14, 1806103559940715777221555780663371179904910398661148025071563944729149914078178829790851952146525351451130330478072690309095135346505655321156021039306700865609878362639240385147412486052687883133011284453202750),(14, 669143251835468127710498033633757032355582348295590940066397166055355586479796022666449075918800620249375631737999126510202987668915512732471367374211336518944816557158281770419510742904646761503281133855346224701720480139826914743937261335)],14975⟩,⟨#[(12, 16626789294431236903403520),(11, 267756675443278625301575680),(10, 934760824355006224400384),(10, 990830909061286946143027),(8, 16683304340630333415),(12, 16626789294431236903403520),(12, 57887919197873715360483183555),(10, 1113204267374366725945710)],#[(1, 0),(12, 16626789294431236903403520),(13, 10860158091096799508869631311701678014776135043864352784384),(13, 38895001381394768874370969984187082755985207028903421348096188484916946138718382063616),(13, 127830043667854902726456191943359576259512215636179154559222088172385852935167262525611710427379223910367664956211),(13, 337985649713847804304847585391349188682519000850650246087307229094976550527315519293662132336178554234758021916518278771490669734901187298330),(14, 3679895525379712268871633584658198577233259928823447710212675491554599054551431093974320903694509294673505152145134304263672281887513843016012720674364161360406466138980763225719834),(14, 2126855300503895753750999624973813127872674388429283545094960892330155393331529861346519550746355302021276151181830703770709255128439643364393790709227111131132075734944447519960105970657579694587489962189869021),(14, 769877767622423231913322093864921629138674129119684618613296490212858064715868859516122724404219172914805064027434082508378874933362185827178417910630674192184994329163993635865712929143075235039778422217718404751602002685222466145648562507)],14601⟩⟩,
  ⟨8,16,(-28),(-28),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(8, 4331913749225807360),(12, 41113373606004982276187099136),(10, 1072599332418714085898480),(10, 789249003022050933110784),(10, 1072599332515471109142768)],#[(1, 0),(8, 4331913749225807360),(12, 817702449528295397954598122827609382612769194044166144),(12, 22389471417072416305435178240335402328448171628265672248495660338232892687978736),(12, 526607539328276833515736800038258743253020499814813250384405560991422188690001463368630424702218082259184),(13, 434434771335947971698106967584238399663272175329962255195208763308755838666056915124839954048622619931578232520582645432351546856036106772960)],3273⟩,⟨#[(7, 284738339712768),(11, 48134930599327588495141),(10, 906400081735515812660993),(11, 191859567617491538255789303),(10, 651141863135318689489449)],#[(1, 0),(7, 284738339712768),(11, 7273945053360715398878066299185901699535216421),(12, 5553291073737397715282162726317271853496558733495264127696281328393185055492646),(12, 285099405941519953309134645402286867437356619169717969094384871799397689411040781166669711356593410916125),(13, 240719257241658909049002992755610423786587850753147932613099620510670157483082443665595525798855367686895157920746704478581174389378221642054)],4545⟩⟩,
  ⟨9,24,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(10, 738536894412345704448),(9, 442733373457832229244),(9, 3809196791658054828080),(10, 920170480246453798978272),(11, 288617283674882626931117897),(10, 1067227072822551689179115)],#[(1, 0),(10, 738536894412345704448),(10, 67839544631679410238585826254035729574261116),(11, 1589256140661202918337464704374927771581309458359788792889094810747625900),(12, 173504466269844918822631851273310322845199781935113427769307391276974184402840917149045794837048190878860),(13, 292918328074776160874609587009382201277320418842868094979055295846406548040818501824017082607051740207635711954703466845849987177919720106965),(13, 933257027784547435766633389819069596272815202840180307294992140864472512910347400758896895677944902867567864748915081023513017273325127443729440145247693771921500409792)],5104⟩,⟨#[(10, 775520454552345804800),(9, 4574810013470204074957),(9, 5414875729436498220),(10, 854601812163229946650535),(12, 49665125190910778407368292679),(8, 13889312357055774720)],#[(1, 0),(10, 775520454552345804800),(11, 11339667686813906007997080779488902393777239583181),(11, 1713602378501141254714380297728484756996495727753949772472371134008707833),(12, 170705197254292325468652254084682523739447785166933791202489738416949814972948383397063888260890293962400),(13, 352282495960350459626423569381172640626789400676476499078006532035794643181065698484558933877945695784473073686346043875548876497193687642087),(13, 916440735298948053564563304141792641000630547456059336581583765822718681450802735326562198409067381196601747630451679251005131070299256340976599457777787741010152976359)],5138⟩⟩,
  ⟨10,16,(-14),(-16),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(9, 4137673181293856399760),(10, 528905668942876086873593),(10, 623722067225005412369008)],#[(1, 0),(9, 4137673181293856399760),(10, 1249876160105122197440710035131554982919088009),(11, 4916213280275703696384257241683451666480403590798645063809275699829788153)],1577⟩,⟨#[(10, 650809750149807473007991),(11, 234927308464804775285752224),(10, 623527159314432114459152)],#[(1, 0),(10, 650809750149807473007991),(12, 787740019631153745760398406686801546093941168953914135),(12, 19059180115043506270941864466138105968334296286932245590232166798834049710388519)],2441⟩⟩,
  ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(12, 18440768463813920410566656),(9, 3169795570946770382679),(9, 4619021994434887680),(1, 0),(7, 45247124150167632)],#[(1, 0),(12, 18440768463813920410566656),(13, 2105762264442459411609764836021792830044021187390125302103),(13, 5213614869694229622737582330673989953254126588135860299419866529570698564505831661911),(13, 12908285193216234763956437854209446442928129943328232574837382107642263567505682378130712975366098870173221183831),(13, 39403103354506708263836830793080678697053723278182974590454507776682791651172044524449860611611718736233481196710264342722810021304250196391)],4671⟩,⟨#[(12, 18440768463813920410566656),(8, 16203952425109872864),(9, 4620710844295151616),(8, 17942615767480074489),(7, 54043221499588704)],#[(1, 0),(12, 18440768463813920410566656),(13, 1376205329747291533796106976066512836376649391134508056800),(13, 3407319388899314154037469782466454854610667854620893312012492178139677317268269957344),(13, 17793850147826556208220984320051023511757834521104629751266998209301042858700512621961455761975486301218787238361),(13, 52987923737412407502786723740495639925438897388781622187469241581593248400925185015727345613468923021440482758295977431937040378018892030521)],4817⟩⟩,
  ⟨12,16,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-144)⟩,⟨#[],#[(1, 0)],(-400)⟩⟩,
  ⟨13,48,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 1238098257876349250904784896),(9, 3465519939081744871287),(8, 54201525215477760),(6, 142970871482400)],#[(1, 0),(13, 1238098257876349250904784896),(13, 2302089336683316563391501879918308351765713798001066959223),(13, 5699697127789701038070547486177110417592214875691781969456840895076772365798816538999),(13, 15314367176793274672509885286226170679738035256295220416008512623346626431131985627240501859864843232475761271191)],4887⟩,⟨#[(13, 1238098257876349250904784896),(9, 3316054473546901101927),(8, 54254301773611008),(8, 13835269851406401728)],#[(1, 0),(13, 1238098257876349250904784896),(13, 2203997647984806596626640318915917764381865489260815901031),(13, 5456833869867695596900784454485340992564522945135147752662572074716298920792085553511),(13, 20726069895746246118464459833004532971364784942447537288361318151337889645993951435791478485032164694557003670055)],5031⟩⟩,
  ⟨14,24,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(11, 220276076635467460843055477),(11, 163882382238184068104781824),(11, 163882374308471024212180992)],#[(1, 0),(11, 220276076635467460843055477),(12, 950924357192877198643093918619524092461020461915787637),(12, 26240381902328514442244006533263123320646152076085340767452148003040148003311989)],1553⟩,⟨#[(11, 7090472676849527924512),(11, 7090475705834596075296),(11, 8566932778686671660852)],#[(1, 0),(11, 7090472676849527924512),(12, 8773294181708701968847328323057653602245303733824),(13, 214958076040997535834905552045902074650818997248207311667204510203054731666036084)],1844⟩⟩,
  ⟨15,32,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(9, 2312386889214472857),(9, 3250666685838666167289)],#[(1, 0),(9, 2312386889214472857),(10, 491270451421132529193077255018876519500761746)],505⟩,⟨#[(9, 2314884979632750688),(9, 3777425712654428861433)],#[(1, 0),(9, 2314884979632750688),(10, 570794610785801865454616174512105020426249817)],505⟩⟩,
  ⟨16,32,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(12, 605032639438933818861740),(12, 605032639438933818861740),(12, 605032639438933818861740)],#[(1, 0),(12, 605032639438933818861740),(13, 95826102550141327584238890585263049661752374586069336),(13, 237253938310973668026830937790982734909431296012126657543007077400123078436116996)],2220⟩,⟨#[(11, 276486420915513920942505984),(11, 276661296085379085290962944),(11, 276661296085379085290962944)],#[(1, 0),(11, 276486420915513920942505984),(12, 1369309457352655925042229817547022552418034529566457856),(13, 83316885430092512519778243504961470528969482756311043899645648310393390634958962294784)],1830⟩⟩,
  ⟨17,64,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 1238098257876349250904784896),(11, 75593045855003731820544),(9, 6929374118047580544)],#[(1, 0),(13, 1238098257876349250904784896),(13, 3065458821493734055395332912316989233499771368290385920),(13, 7589708433117172741686006900993526554054138257916884078376299532556327126626730368)],5632⟩,⟨#[(13, 1238098257876349250904784896),(11, 75594775237260642091008),(9, 6064682983137386496)],#[(1, 0),(13, 1238098257876349250904784896),(13, 3065458821493734055395332912316989233499771368290385920),(13, 7589708431791875663673750360771358339603583824850828521984674226891571508138737664)],5584⟩⟩,
  ⟨18,24,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(11, 174127826240381456412181485),(11, 174127826240381456412181485)],#[(1, 0),(11, 174127826240381456412181485),(12, 862186613892369383460921469051295636592392026907138010)],981⟩,⟨#[(11, 89791083222812462540784768),(11, 89792411388385769628501120)],#[(1, 0),(11, 89791083222812462540784768),(12, 444574565966717250890988638734590190897976193552484608)],570⟩⟩,
  ⟨19,72,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(12, 16626789294431236903403520),(10, 738537000068541186048),(1, 0)],#[(1, 0),(12, 16626789294431236903403520),(13, 2634356747680165512874345394423432764860423354447298560),(13, 6522351391429781414738901209197077145262190887385766450225931548465402133261844480)],4088⟩,⟨#[(12, 16626789294431236903403520),(10, 738591043264069632000),(1, 0)],#[(1, 0),(12, 16626789294431236903403520),(13, 2634356747680165512874345394423432764860423354447298560),(13, 6522351391429781414738901209197077145262190887385766450225931548465402133261844480)],4088⟩⟩,
  ⟨20,32,(-7),(-9),#[19],{39,59},(1, 18446744073709027327),⟨#[(11, 232170434987175275216242176)],#[(1, 0),(11, 232170434987175275216242176)],(-32)⟩,⟨#[(12, 14856489397244195533041437184)],#[(1, 0),(12, 14856489397244195533041437184)],(-32)⟩⟩,
  ⟨21,48,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(11, 174113652223403820641864793),(11, 174113652223403820641864793)],#[(1, 0),(11, 174113652223403820641864793),(12, 862169071590978334570373491572760265033869337073232050)],1065⟩,⟨#[(12, 21530817842289558221574637824),(12, 21533354085132252547826321664)],#[(1, 0),(12, 21530817842289558221574637824),(13, 13646934287849640806970659985336176859799612925519066042880)],1065⟩⟩,
  ⟨22,40,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(9, 5651532758466560),(9, 2954366985054621696320)],#[(1, 0),(9, 5651532758466560),(10, 446451104261288629365166559999492184584192320)],320⟩,⟨#[(9, 1284673826931687424),(9, 2954366985054621659968)],#[(1, 0),(9, 1284673826931687424),(10, 446547744453494175888790158308063913370419520)],320⟩⟩,
  ⟨23,88,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 1383192971521705869334811456),(10, 151669273889228143952704)],#[(1, 0),(13, 1383192971521705869334811456),(13, 788158129513587581665833033703381511718884743803314640512)],5056⟩,⟨#[(13, 1354178751850954769141858304),(11, 103930125366308761239552)],#[(1, 0),(13, 1354178751850954769141858304),(13, 3352871898904229853901649734248534897322063921753620480)],5984⟩⟩,
  ⟨24,32,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-128)⟩⟩,
  ⟨25,80,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(10, 369601907281958862848),(10, 755947572351929866846848)],#[(1, 0),(10, 369601907281958862848),(11, 14625727441544153861850862214968388828090253312640)],640⟩,⟨#[(10, 369655950477487308800),(10, 755947572351929816515200)],#[(1, 0),(10, 369655950477487308800),(11, 14625727702881011657131602154841816717945149981312)],640⟩⟩,
  ⟨26,48,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(9, 706205844061913088),(9, 2722756989318127026471)],#[(1, 0),(9, 706205844061913088),(10, 411625136639469364309685863152247120958299431)],295⟩,⟨#[(9, 1733026559102386176),(9, 2722756989318126997287)],#[(1, 0),(9, 1733026559102386176),(10, 411702721019127338279355512498565269368053031)],295⟩⟩,
  ⟨27,72,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(11, 21271427105118083310028),(11, 148144483866681644612322720)],#[(1, 0),(11, 21271427105118083310028),(12, 366777389491473877759796728412550326318173575413548908)],1440⟩,⟨#[(11, 21271423036863038441481),(11, 181406187422228902364105913)],#[(1, 0),(11, 21271423036863038441481),(12, 449109262259567286472092471417332087586948286374618306)],1209⟩⟩,
  ⟨28,48,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(12, 907137356890310113966323),(12, 906694418806969527908595)],#[(1, 0),(12, 907137356890310113966323),(13, 143706543701921793006227465030954204203997071940047334)],2291⟩,⟨#[(11, 235402063176572323298961408),(11, 264273638059400790953820351)],#[(1, 0),(11, 235402063176572323298961408),(12, 1236849183383063303939089629116879461247669824813842623)],1748⟩⟩,
  ⟨29,112,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(11, 33088870837663183011840),(11, 203165658320007658209019200)],#[(1, 0),(11, 33088870837663183011840),(12, 503013837498308525212719222382774854573718639343568192)],1344⟩,⟨#[(13, 1005963249572901941067907072),(11, 96780194840831575386228032)],#[(1, 0),(13, 1005963249572901941067907072),(13, 3926158192309790873222533141751660415109853892304720889152)],4224⟩⟩,
  ⟨31,120,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(11, 35450629695013330550784),(11, 195906205055902314263053584)],#[(1, 0),(11, 35450629695013330550784),(12, 485053443163002411581647070391981900808777870389216528)],1296⟩,⟨#[(12, 13906540247172142541045760),(11, 142713470722240887486252304)],#[(1, 0),(12, 13906540247172142541045760),(13, 5789612903970858750604809420716469628352828418793420227856)],3760⟩⟩,
  ⟨32,64,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(11, 220113085206543414269050880),(11, 220113085204995301897142272)],#[(1, 0),(11, 220113085206543414269050880),(12, 1089751216118516606631470561138168468230368925475405824)],1456⟩,⟨#[(12, 1209516331691874228475992),(12, 1204792811982248043972696)],#[(1, 0),(12, 1209516331691874228475992),(13, 191608719225980508702787387162478204827722637043445936)],2136⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,8,(-12),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(7, 424437427744768),(8, 16394056208833773667),(8, 10389821933067710480)],#[(1, 0),(7, 424437427744768),(9, 19364786543098629090139450860353518143075),(9, 291817573153965715716206897864124810282567490056143596529267)],211⟩,⟨#[(7, 426082400219136),(10, 696011232987978199466509),(7, 45247652329685008)],#[(1, 0),(7, 426082400219136),(10, 821879488964357557480056155744400340653028877),(10, 1102073083204820043325873232948066946910254260546228159414628120093)],701⟩⟩)
private noncomputable def test := oneRow pins free more 4 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (7,6)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137616 := by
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
        4 * (∑ d ∈ range (64+1), parityCharge 8 d) < 4 * (4*((137616:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,59} : Finset I) := by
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
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D9e9621294fe7

namespace TileEight.Pack.D85c4a0b2e0ef
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[1449404,1490364,1503164,1555000,1509540,1669945,1306926,1673874,1591417,1703578,1267823,1559040,1243819,1682173,1838052,1763778,1244347,1961544,1307014,2012700,1825014,1689089,1195724,2443776,1611688,1690206,1047477,1976244,1385927,3487232,1414731,1956049,1656881,1553550,1691808,3386880,1449404,1615674,1643534,2424832,1449404,2576384,1449404,1911364,2075140,1530846,1449404,3637760,1306927,1949658,1644631,1916427,1449404,2405888,1682592,2093506,1681750,1609017,1449404,4440576,1449404,1626732,2097827,1967740]
private noncomputable def cols : Array ℤ := #[0,(-13221),(-464036),(-660391),(-660215),(-461133),(-14347),0,(-15953),(-661284),(-987799),(-1132183),(-1131832),(-987404),(-659903),0,(-468214),(-987799),(-1253059),(-1367484),(-1367484),(-1252664),(-986878),0,(-662280),(-1132183),(-1367484),(-1433020),(-1433020),(-1367484),(-1131832),(-659820),(-662690),(-1132183),(-1367484),(-1433020),(-1433020),(-1367484),(-1131832),(-660935),(-469856),(-985298),(-1252927),(-1367484),(-1367484),(-1252533),(-984376),(-463525),0,(-658272),(-985824),(-1132008),(-1131832),(-984376),(-658700),0,0,0,(-461173),(-662295),(-662295),(-459345),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (6,7),none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (1,7),none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[0,4,12],#[13],#[2,5,14],#[15],#[0,1,6,16],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[],#[],#[],#[],#[0,7,18],#[1,5,11],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[],#[1,7],#[0,3,4,10,24],#[15],#[25],#[],#[],#[],#[26],#[3,5,17],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨4,256,(-68),(-68),#[3,7,15,19,27,31,43,51,55,63],{11,23,35,39,47,59},(4, 69957720577508464268654158424972848731672977489535195015723088443923266931370),⟨#[(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112)],#[(1, 0),(13, 12202413782739982614458950746112),(14, 989929940021246932740055164734574154352213206544360633325846528),(14, 470582664897367562108377190812034600108690390794139387740269212686968303568023685184011370496),(15, 53375462326966602732004210918572227721437047160026336850209217434473190726939257526563923658483277644309566512895266127287102210048),(15, 2706458064229096260698643655276451775295416237731264767484829318746131670895676253082878023557692962519193494732415464387674996977423389824944946500682368031916032),(15, 131744397627053036071910592190578975601809022861990849014284120265169971987654476951476315181616625438651095012114121525298832588035387697167277129328663872795377848181558067914970982876629172224),(16, 3509876466719602852253366252762194182993203005702760906091270308555994569157132860558079037338994533486876305431444551851050821168323271517365123641176693257785762577590540787017712335298764053097420044320631250827732618356818838596511334400),(16, 20827795727308602286051542839335124018176639823345942331468883728125222480734185601384206639117127975668212408259874374022797337664309319464123096527940817061747147419846213391396745277184630366122619204765941773625172890451125735905588113011106896578749073642965996954189824),(16, 121662114299171501674757149416930615088736779980623822481528423900858732462686172424855543564544892897465970277835565437399851090102711109906107594922953608120726750205472699550874235212702756845601288245446435119213167259865002030779271717728938156769699135718104805794655897614119199824238658677551686221824),(16, 701895365754038752489238557990862718986485315353193609104052006968667656949267887433874310926646601419674462855822087724504725236298774284376948875873239217483295017742954080527395576065593508744439647339020699674121121086727007634739823180984795906915378773087308107853414908670364232872048933702825650758678650106653092200263375963019018240)],23936⟩,⟨#[(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008)],#[(1, 0),(13, 212822899796637062481843008),(14, 4316034286653994936977320314851147990949695922778330375808),(14, 1367805863520638649084638476732592532623023906366488358224487744772348444573696482359744),(15, 58176476009664135515413728895688959068570857145999985667412428060135906402833055425558106388166737670573657606905110359723264),(15, 2359918231450045743534991380934505281708249977966719769632861416850183347426220351750436871586452004386990292256327333436522314261942679060922799003772411968),(15, 95729656402790146635666566287761397110628240586297941535419386581270466118002429094534287338963245833785246187991336751868230127193528688631249035816885811131981639601978812810931870921600),(16, 1093006092624036533302784010272188083071761335651489096052542841603205071090600894415034014344417573380932041723611242306196603891339310154155133741063875922870840304504944481126985724183677591433464118031570381428248823764725377566400),(16, 5675212101091211723632755254032844513569944466231350903775460087735373196467368055442637544211564209754989744642889572886998829595728268207934501864446119714620012763043459992712928203607895991786997948687149304290640001823215391753855591577755200147671697052464617984),(16, 29467385964014737233465307616368384628381395222477518970003280424282954763210482617512794224179038482164371744216966253187404834568598550515151387680723444480574715505270588434257877341825124020903723842989576176740489814688822940753144744144636708460984157672263452597874756246541093724383888667618624),(16, 153003415570186993357144364545712163554621602409791064511900188311339844203013022582675973275484174629445354674421903703889618224921688346699211015942245726869834415105858197121623712016328357818133705102557150973039944659161771092112375130706585709599251953119763970750064994438164703928490307729377623764030651917144603068124218048640)],25344⟩⟩,
  ⟨5,512,(-58),(-56),#[4,9,14,19,24,34,44,49,54],{29,39,59},(4, 69475253542284404761606490943227129538922972906915399477612092099766722271641),⟨#[(12, 61484326419707068815433818112),(12, 61484326419707068815433818112),(12, 61484326419707068815433818112),(12, 61484326419707068815433818112),(12, 61484326419707068815433818112),(12, 61484326419707068815433818112),(12, 61484326419707068815433818112),(12, 61484326419707068815433818112),(12, 61484326419707068815433818112)],#[(1, 0),(12, 61484326419707068815433818112),(13, 38966583529395082805422447520994991953736485526107523170304),(14, 303472343555972831246027336120260949501911132699629661980230429772561945766878910615825514496),(14, 128232392667833536922842479806908194467879565234231394086625586106605853051900385458600597945168157046163459760834097545216),(14, 50798106377007632265931674525872347252499823517595354358745057159920489979335860251063408279048912645517285458454862055452150683613238347842707887587328),(15, 84960165515173406785010523941083600743212068720658871381370725284640862617038540534048646438144812427766473203834959051826235788306911952434579285106837213422019237321629776751984128161917108224),(15, 4020793130313002167443993018350713611514475148827623962145692533536948054525361939562621897348458156851486888525818580257206189683444305582875596026096691448466517845239192377938818954603556567965681767444176558321894359760896),(15, 186403153256246578066335025898748146788204303791195680928080974451712980257518603837446441788691061300521234058020643975180671430222579447254229285005758288949523209096067057013967792860512772825018494179220780677177521476870805170496470845252164107725111296),(15, 8506587003045955995872805221505718624651715422681201424752927856284475278712817624918403684457172867602636958188772090900326484554979091282152054038633946274081396297310485234977916420892514751720398354249399949336073212559549614217654966333863914147235248505869721120944256988505608224768)],13166⟩,⟨#[(10, 152483312157743408028),(10, 152483312157743408028),(10, 152483312157743408028),(10, 152483312157743408028),(10, 152483312157743408028),(10, 152483312157743408028),(10, 152483312157743408028),(10, 152483312157743408028),(10, 152483312157743408028)],#[(1, 0),(10, 152483312157743408028),(11, 1473287589255269588340907275363491290058958648),(12, 233337733082715833255261455297107719869085967837803685069427153862278843092),(12, 4513408163424668988397184066752173668193985317724392269874988659136023406901713049286444039091965552),(13, 1499470928285432139469302148414459975404714983367161654878428932396716987210666020714874177175040903269479035735274204879293182699966988),(13, 3712510199737906983167645899772669709449510453302286857939112667725183612123120387181454265519343049152361987508412660479567875654725546872369418871163192472802728),(13, 9191730045021839083775868768354191251373874680052051565905399954719355598152086594908171943740558012235074802203895379086833453658970745221775532868790651032828039495870309115157061173778756),(13, 22757621306069891356536190336029763992986087699285052872401965411942277088382674585265503367096127998638912916854098822159923988547512520671804396553146009390473298854071935279040376043014045072225892780207970297027808),(14, 259814379541882356173074151313663597686563591159729554426672728273303383847572709864404815173706209784273137960663057983046026330437972962771141034123946590385713469092214165970120218628988065834911209640987899600914727551940458202811330219710462047183957582028924)],4620⟩⟩,
  ⟨6,256,(-10),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(13, 10141514286840268580778720003519),(15, 1076630867370171081218619935427976556)],#[(1, 0),(13, 10141514286840268580778720003519),(15, 50414707389799730334587821040428694797985761564631862912302882775851)],23916⟩,⟨#[(12, 59430794472846861356213316459),(15, 764019853333517960839828605941762301)],#[(1, 0),(12, 59430794472846861356213316459),(15, 36047471492116317460958543395222444575962231100589859027875806860392)],20733⟩⟩,
  ⟨7,768,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(17, 1382950429044051146498929448611863330816),(16, 240628043603038193293187154416783),(15, 780256189935736907459058232284867209),(16, 285971381323259425944335422416014465904),(15, 659438831648206547713050823514637259),(17, 1383615043041943604435381352159183503360),(17, 84863896781265337207024056472235118032660),(16, 244879104509764933886509863252444831283)],#[(1, 0),(17, 1382950429044051146498929448611863330816),(18, 15055984114515201809739788662541714525876213287730933291253848550863818605761679),(18, 13122400824488714824305198894415879723195649591337981161598996788563714912355436207720790367505355175621867639704452888),(18, 4000905584769438276911513082486227633646031178593272932306780523422724938514743861539957269969070998196142880475227852835192716658721330722113953545133873800),(18, 412788426652677555175256715568494957681771296951740357439395708833922779079217150707354225353992583462699846479110245836956580993129336617355926049156606812837488626467716462216808047210505576019),(19, 157910892330592742203736635424519695129206001892662152321432925817696007961588574138232408583991263814881000407722295370864261706025016335151457182748920086575429843731796372323532399201773296893960842006900715227686467967360834424250521643785811),(19, 4037320399706508341165855130057183915536531329242327502580313310088331873934690002313348174230961979132237548840304530877091903299191831503031986719648598233544236902399192753991244593599206905985665095944946645478865407792858659080592264786108014899483807903232710413420963297562465639),(20, 3839548600901088942722640166315427593978373190654532062729446286147392500246067346099385539593997233265749224287921847958878448831988936376619167391851947057966138014493333971130279053074438629022636770741427199423867333494166204144440116979523847797539772016601721507752866161907882424865586339150511927370872534858448603705959335207028192154)],539871⟩,⟨#[(17, 549667631690701863749101398953952988),(16, 243937842529309936504542751668146536492),(16, 183394737289884857473834560994534227968),(16, 213941485803866446897396978272314688510),(14, 3971476098625534724798437010863157),(17, 549662561049615324601575461556848347),(17, 76624628181953969731899840843214623200624),(15, 1313245023343850337009257129162393730)],#[(1, 0),(17, 549667631690701863749101398953952988),(18, 339998811668055338783270361744752839639294799961689527352780904705321032643512072),(18, 50668965216653724264586557927924126657935255614113004159462093944730271956496252441734396711736670268831114210296727304),(18, 6468423296871079453920196362277041804058276125577509029072642333389015937737045927740290197608520771967610252124490950212172750591340489119408397972147047174),(18, 606104786365824746915924994972884428344403673275279266042717212489144973684742327578223616188544380205299719948041957337609907239076461693299233231808273319691078644567536357891241855580700196667),(19, 226769946040942131440493971261996908581450470551042235394693542493890223144809367481861462080997969663405073023338119064190111472480337071961594575168169867891157642397670421905725107964283037758871559761824180653864343176841451373929849184372246),(19, 4562079404356599613751827679740973380870313371133897192477424673671433822906094397820172585181910595553786358241868220970208301833644652876963252209111865730627430000350959678462760815635283243900071204880318124935809738368467070289001521903119637387629989797491764375973190755493256070),(19, 56075454912111593401913853553542384815262290214641976513712281621892009166828516171099337116004407064318963273153065065954672380342614080988868919109333450049036192745408390801568858977153246731553899036919658730664301387155900820697635403342199078367326286379851634112875947901822182028035795082055567785179648509114533471240)],508159⟩⟩,
  ⟨8,512,(-30),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(13, 9183431810103021753378874128799),(16, 315992474049303820532542119094941515776),(15, 1108152042127490656252328639186268109),(15, 745076264069844548796542749071330518),(15, 1032455779420069740258315508984965251)],#[(1, 0),(13, 9183431810103021753378874128799),(17, 28519781291113913440254080366758335475110190923783588749568383356998768531871),(17, 26974392833246368293418835727305367432518494790967789401861224450164606063478672358594159089508312929754528123244),(17, 21511158628798838596211796970301239604768678551907605989558133079529903304605340679177399204076521493147183945459002447549901434555548451277248190018),(18, 604628174112056850224830957167082041740381419430316973099656929345445454284541580265303404827863123596783617476166395483468324693020187678751347118909421008781686289616088622580808263023097364165)],140624⟩,⟨#[(12, 55835643502937208651668832671),(16, 714014751516967853306519520915616),(15, 1004253255964178747847958635180709646),(13, 11078100320266871218428476129490),(14, 4732110732639096090339669012885676)],#[(1, 0),(12, 55835643502937208651668832671),(16, 77811300707602094811730241552573749710846358313073066009340326682866239),(17, 8114883855358645987607656808473486987671329745400005857750872505909580227685705341222239861342643321414241028429),(17, 6266190999818767080380017343459492146049667076102064960458560155507780890000972023443045295706787547282231627371889478488375546298279390053018569247),(17, 6100751053588451267700810415308447785968830628326365695226384308059056802397784298097221611779688590756572810455973648426602470599823430850967495735835073651774736293141138719443729099)],87277⟩⟩,
  ⟨9,768,(-33),(-35),#[8,17,26,44,62],{35,53},(3, 4385564382089355076344451065369253057656293429095328832365),⟨#[(15, 84400592459496417289202954377723904),(16, 1484290472684829149543953732179649),(19, 3481198826906455088625875145882234973420257280),(16, 189347489584275548416967069304942476871),(15, 147782146419882944715236482149402580)],#[(1, 0),(15, 84400592459496417289202954377723904),(16, 56085252110270964120510206930612824789678075349933144327754655818094273),(19, 415455148065768876625072958534918725447713995050651620031993121038732912083420367907925495472579110897978067255641280384898753),(19, 5036600338357830848650248851970946985947991582172889651072412203498106468859666940334038897790763888717692355631990293645699528535336668343520904295363332233407059208),(19, 55401429410520301438692770600177997403618216113612336703293476041292249588687834694100041645692353248534738010534134697286292817253963288698483923527038467803306016983329387986131039554783114017300313382108)],439336⟩,⟨#[(15, 20105997764112407575133092677339),(14, 163853855867924419372312919292190),(19, 2725092203411399381062776747143246834395),(15, 1175565598275597265240127424891387039),(13, 15213664339471272066528124607912)],#[(1, 0),(15, 20105997764112407575133092677339),(15, 851567415185052401839555852639398101796511521678182763509683896313),(19, 667835983843687152316683679125562054550557174439789250973470969655567782350558778486883416871303659947645956984014840998612),(19, 414691688401438173868718653735524502444048002543238251353919475939355261562365398553026002683804757075345281964089366017538286060568927540257459472755637470277642099),(20, 187472080518135999674395033080602981833867404511941070812807254913326770461421075996194655929531786947988216773453532046834178534735203602714633190529622130157659536479475222731319840976357572936766666539633886086427)],520033⟩⟩,
  ⟨10,512,(-16),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(15, 526139040208852021315416144278107893),(16, 244922786225063318263000451901498658073),(15, 743126155231039397519707913925146407)],#[(1, 0),(15, 526139040208852021315416144278107893),(17, 26564740884461588509548095457766887536869180769201085199067164893418692035598),(17, 23033208619283045910153355900695092586343233549593461959905369839911616009431499953432345337524286686303422675765)],75534⟩,⟨#[(15, 384737411533100745057846372367378510),(15, 807458442722162330054490717233761050),(15, 601295066430536923060014763994139371)],#[(1, 0),(15, 384737411533100745057846372367378510),(16, 792340928740694816109327545151215557963470607458292464629743685359334248),(16, 6189084497039152317807541604124802604647250744850836297882562301507402824220983904027200486587755138039379)],54454⟩⟩,
  ⟨11,1280,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(17, 1266040673528477755519322295127764893696),(14, 4070344025120580778486865268649260),(12, 36857056478812166782095872000),(12, 1598951905584599170190740),(14, 2541748662981058228608731256972235)],#[(1, 0),(17, 1266040673528477755519322295127764893696),(18, 106727827556270554247461258653947398173802373818843839802988095565575872113028396),(18, 10252229258974617511931371612870380414949152286712392939477919980400975357288693458085819541745824534625123315108293932),(18, 872163209614995461647245686743311923686403405577494205959956054584319060393295735905601007397901163486653581246017376965158139889449997399697241849664125632),(18, 109928754132549111024605744001683146765228411664118449403271185717014635813711059299816817754593294389385648663812550469265681891448875914871318533068980201897291659720967092465505794871295499915)],150771⟩,⟨#[(17, 611970728399264815477072520529708764),(14, 4134026401370354235001268336768566),(13, 1573022276295164511335065307),(12, 54991620556622246594410315357),(13, 11779093165573528822897684067799)],#[(1, 0),(17, 611970728399264815477072520529708764),(18, 94403192730126332030185437160127851960425155777725725146016813737951847432076562),(18, 8030935466792610408317999154499047407610736322485974884286254233784295994511797463638343020573749042861127642575815661),(18, 832096992289914034309945857097563511531221587892037172188423430950934422907284020490612078080356589776957248678201407213865684480629262876787121997670535754),(18, 91981917896540936255491592791301753448244646218668083326690778459791981808871932333822131497305354990890148454931574196727004668782351276654424026999659516260202125650200513099129172532829644833)],150671⟩⟩,
  ⟨12,512,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-4608)⟩,⟨#[],#[(1, 0)],(-12800)⟩⟩,
  ⟨13,1536,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(18, 162100870726626769002164803980526115356672),(15, 580540844386228494185537331033976733),(13, 5150538744202082959546807730176),(13, 4238706781958947299800717840633)],#[(1, 0),(18, 162100870726626769002164803980526115356672),(18, 117359198894977415920528681139267535865055473931067984790246848251847960704593821),(18, 11264386581352052718722216194247171855970204540746432099242239084812097345171982615658585092652209166278084312945667997),(18, 1047933089530274789485675729360377159825355742975090983965274660143906363770053084515097534418542178546227260169894767938911634553809022708526654118065356950)],156233⟩,⟨#[(18, 41159826497749760140949861791709529819),(15, 705403493990239562393039482437192217),(14, 186263471392364290144897713883),(13, 11310059135179919431730232038901)],#[(1, 0),(18, 41159826497749760140949861791709529819),(18, 125848271534726564791204534945759293610247279511896283932098205506352334873317620),(18, 10705986927716469888302783453507862350641273717604498231105376067873456757666040181751637341477689436516341752141993935),(18, 1150011128399823519008153293442589189307561402731132021206535502161438393892703096119607677905471103584812372874007462028141928261477082609454915580152016324)],166802⟩⟩,
  ⟨14,768,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(16, 207362488028927584308464966654396203008),(16, 207362488050282163322933365267891224576),(16, 207362001257596281874623038363585740800)],#[(1, 0),(16, 207362488028927584308464966654396203008),(17, 35280661006878418049218729677884177349438745574974186216536009521008836870144),(17, 35172035180405442350645826086279174331304701654487726651197058285297927975766656823194211002875356542277485854720)],43008⟩,⟨#[(16, 243396343152037895041871639077888),(16, 243396343167406393476783670354944),(16, 664183534870324162010975970523327)],#[(1, 0),(16, 243396343152037895041871639077888),(17, 10352777491636403325380310898794757159416990368759446197710951819626496),(18, 19687935097022074715336031122124656437522257238916697563855180496389195455349287571287642822431105603636119388351)],63679⟩⟩,
  ⟨15,1024,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(14, 79236865481432603557135701155),(14, 1959828221362746310068856012598475)],#[(1, 0),(14, 79236865481432603557135701155),(15, 10176316432094858948891932618486286190783517087102209768495468986734)],11467⟩,⟨#[(14, 79236395577289210186599254453),(14, 2720534096155028682187022810442557)],#[(1, 0),(14, 79236395577289210186599254453),(15, 14125647893087222580401412456072995496084640551392302708122495956210)],11069⟩⟩,
  ⟨16,1024,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(17, 20769802270696729897006032615050282),(17, 20769802270696731002648176450276394),(17, 20769802270696731002648176450276394)],#[(1, 0),(17, 20769802270696729897006032615050282),(18, 113079885882098406079039460776900285558272700384858856754349997519053658196),(18, 9619772804777514754569445939688695542808883802305780018046014118229013363590059388239775889916584226262809519230)],68650⟩,⟨#[(16, 251263946747287228190250841176532844544),(16, 276483317400376217763911153690521632768),(16, 276483317400376217763911153690521632768)],#[(1, 0),(16, 251263946747287228190250841176532844544),(17, 44895470926039783932954121931880238628859719363703288007983797858664133427200),(18, 95357518730144725609075868935784036392953819077419749923887136668541369517504612719028392235501609009972952658444550144)],53248⟩⟩,
  ⟨17,2048,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(18, 162015799810377978239175603421835270553600),(15, 84411033554493545642831422389682176),(13, 4717206857762205446668210913280)],#[(1, 0),(18, 162015799810377978239175603421835270553600),(18, 28835808985334579367454747630242934403442798135944060692214413260013175752884224),(18, 3625909148082670421608310000059731457118753955427325526905919992947583318118488513056145209020513267654232838376521728)],165261⟩,⟨#[(18, 41159826497747271444319774329991595739),(15, 35318279182147223948004063282907),(14, 155700117109397739189242611419)],#[(1, 0),(18, 41159826497747271444319774329991595739),(18, 3501493139203144328803010988281277004197567066625086120371564083803039993270),(18, 297874093291428849267637523179110181968138198339780665671635883992370654558248418412744006815923145333810675586193)],168825⟩⟩,
  ⟨18,768,(-5),(-7),#[17],{35,53},(1, 18446744073709420543),⟨#[(16, 319017639677645769381387176691539920896)],#[(1, 0),(16, 319017639677645769381387176691539920896)],(-768)⟩,⟨#[(16, 191410291733946988854131048921344020480)],#[(1, 0),(16, 191410291733946988854131048921344020480)],(-768)⟩⟩,
  ⟨19,2304,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(17, 1382950429037281135935873708060355723264),(14, 603927841717356151726160006217728),(11, 298453561752119596478740550)],#[(1, 0),(17, 1382950429037281135935873708060355723264),(17, 1760595548249049235606638406612296430172015148838799269562517128678176063488),(17, 1749917319645369165792470512360079467928065795956234031484183682343797379447509664168754931093069882066197151814)],121584⟩,⟨#[(17, 549662564453924459818875329913554651),(14, 216885479937259578519874800028),(12, 23428637652102112771242027926)],#[(1, 0),(17, 549662564453924459818875329913554651),(17, 365313722727675943885379848561797762280593077536245215398824833237651575),(17, 355756138432712400059041244032429677590977065777733747911393936339238268335299190093006205029618643767990164493)],120802⟩⟩,
  ⟨20,1024,(-9),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(17, 16333595150579914524881456566988125061120)],#[(1, 0),(17, 16333595150579914524881456566988125061120)],(-1024)⟩,⟨#[(16, 255213722311929318472174731895125360640)],#[(1, 0),(16, 255213722311929318472174731895125360640)],(-1024)⟩⟩,
  ⟨21,1536,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(16, 191409804948688860981787436217120942201),(16, 191409804948688860978328575465162893433)],#[(1, 0),(16, 191409804948688860981787436217120942201),(17, 32566690740855320792722012301059560672031555886328914259105838709927127077106)],25209⟩,⟨#[(17, 21318894629900708156343309707738265755648),(17, 21318976748712441845798405053670869770240)],#[(1, 0),(17, 21318894629900708156343309707738265755648),(18, 464284577301633930058342792172330342120465016149229235216901195520478566504611840)],30541⟩⟩,
  ⟨22,1280,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(13, 1550956118473025045588353220608),(13, 19337436621122915049237049506832)],#[(1, 0),(13, 1550956118473025045588353220608),(14, 847327362692855044447736582044251456151576189257040575577988112)],7810⟩,⟨#[(14, 99039429107108046184427635610),(14, 2464756999986228569607835951751675)],#[(1, 0),(14, 99039429107108046184427635610),(15, 12797736606469703039110767291138449473526008303015623982938964632981)],8699⟩⟩,
  ⟨23,2816,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(18, 44705864401859803820513228416185684644),(16, 157189693735209484397937677115588673536)],#[(1, 0),(18, 44705864401859803820513228416185684644),(18, 219090508746374811423024101627731545086769498106000204967799733481213889722340004)],182501⟩,⟨#[(18, 46187293284153342464134309133717341916),(16, 3233891637197457228762461525509851)],#[(1, 0),(18, 46187293284153342464134309133717341916),(18, 3929183482409688630784397504766375835091453675960910771460403371137161760183)],183493⟩⟩,
  ⟨24,1024,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-4096)⟩⟩,
  ⟨25,2560,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(15, 12677301876586362650351770375347),(15, 796339591353486991862857259606106466)],#[(1, 0),(15, 12677301876586362650351770375347),(16, 529263001494955172648934128686195735305386795623071561513833894019167765)],24930⟩,⟨#[(15, 13277698979511101650391531619843),(15, 830780173871577373101942849900860446)],#[(1, 0),(15, 13277698979511101650391531619843),(16, 552152544995831247945104408275219696690456936156048939082656183572584993)],22019⟩⟩,
  ⟨26,1536,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(14, 108095632035318186038303031514),(14, 4023332815495448179512648286040689)],#[(1, 0),(14, 108095632035318186038303031514),(15, 20890598499030626181674331111968417001723947593181601058773310747467)],12913⟩,⟨#[(14, 118852464038982921475912008028),(14, 4580215170066164768969366898489808)],#[(1, 0),(14, 118852464038982921475912008028),(15, 23781866163319080972988246563481522688247131178499050052272592861996)],14800⟩⟩,
  ⟨27,2304,(-12),0,#[26],{53},(1, 18446744073642442751),⟨#[(19, 100353353393752890295153504217346577055158272)],#[(1, 0),(19, 100353353393752890295153504217346577055158272)],0⟩,⟨#[(19, 4917321207003059647175626571214255810328657920)],#[(1, 0),(19, 4917321207003059647175626571214255810328657920)],0⟩⟩,
  ⟨28,1536,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(16, 486792686334810121186531839501058),(16, 31901471906265847864183133943307107074)],#[(1, 0),(16, 486792686334810121186531839501058),(17, 2713918502451591617439348924075450837328526469650397248570196675720349605380)],64258⟩,⟨#[(16, 265221864971995338363766310792171886592),(16, 265221864957140022342007152941255890944)],#[(1, 0),(16, 265221864971995338363766310792171886592),(17, 45124755590868083151171740118344892418029814915412887851565265966913806151680)],57223⟩⟩,
  ⟨29,3584,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(16, 1135849600918963209309788257124352),(16, 223312574939072636184922453642359908352)],#[(1, 0),(16, 1135849600918963209309788257124352),(17, 18997332891237880424643608831642109278872193434729622711529457419098876061696)],43008⟩,⟨#[(18, 33184438077211039287181488970021209819),(15, 1002716695924529136701217578134005610)],#[(1, 0),(18, 33184438077211039287181488970021209819),(18, 178887809272350240109328380637934954537572495203027416679484404689215914705972805)],131280⟩⟩,
  ⟨31,3840,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(16, 1216974129145044557128200646295728),(16, 205767455010698319886668679278640339837)],#[(1, 0),(16, 1216974129145044557128200646295728),(17, 17504780896736480896393172902310164909968643765174080693958368092605998865453)],39805⟩,⟨#[(17, 456200859407523949988720103041009372),(16, 169286377285390180763203640089599837751)],#[(1, 0),(17, 456200859407523949988720103041009372),(18, 235951476695041779660341433956972876322863951631015970453617766342141623746202899)],114589⟩⟩,
  ⟨32,2048,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(16, 267406719483261121959555678682132512768),(16, 267406719483262041898682916056743280640)],#[(1, 0),(16, 267406719483261121959555678682132512768),(17, 45496631422874898722566699946218805022817492133860256977805947932631069884416)],51500⟩,⟨#[(16, 649050885805784410995801360886954),(16, 649050885805780691022509152857258)],#[(1, 0),(16, 649050885805784410995801360886954),(17, 27607406640171557793445270680985726446891890843702948797703960719382868)],60586⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨4,256,(-68),(-68),#[3,7,15,19,27,31,43,51,55,63],{11,23,35,39,47,59},(4, 69957720577508464268654158424972848731672977489535195015723088443923266931370),⟨#[(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112),(13, 12202413782739982614458950746112)],#[(1, 0),(13, 12202413782739982614458950746112),(14, 989929940021246932740055164734574154352213206544360633325846528),(14, 470582664897367562108377190812034600108690390794139387740269212686968303568023685184011370496),(15, 53375462326966602732004210918572227721437047160026336850209217434473190726939257526563923658483277644309566512895266127287102210048),(15, 2706458064229096260698643655276451775295416237731264767484829318746131670895676253082878023557692962519193494732415464387674996977423389824944946500682368031916032),(15, 131744397627053036071910592190578975601809022861990849014284120265169971987654476951476315181616625438651095012114121525298832588035387697167277129328663872795377848181558067914970982876629172224),(16, 3509876466719602852253366252762194182993203005702760906091270308555994569157132860558079037338994533486876305431444551851050821168323271517365123641176693257785762577590540787017712335298764053097420044320631250827732618356818838596511334400),(16, 20827795727308602286051542839335124018176639823345942331468883728125222480734185601384206639117127975668212408259874374022797337664309319464123096527940817061747147419846213391396745277184630366122619204765941773625172890451125735905588113011106896578749073642965996954189824),(16, 121662114299171501674757149416930615088736779980623822481528423900858732462686172424855543564544892897465970277835565437399851090102711109906107594922953608120726750205472699550874235212702756845601288245446435119213167259865002030779271717728938156769699135718104805794655897614119199824238658677551686221824),(16, 701895365754038752489238557990862718986485315353193609104052006968667656949267887433874310926646601419674462855822087724504725236298774284376948875873239217483295017742954080527395576065593508744439647339020699674121121086727007634739823180984795906915378773087308107853414908670364232872048933702825650758678650106653092200263375963019018240)],23936⟩,⟨#[(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008),(13, 212822899796637062481843008)],#[(1, 0),(13, 212822899796637062481843008),(14, 4316034286653994936977320314851147990949695922778330375808),(14, 1367805863520638649084638476732592532623023906366488358224487744772348444573696482359744),(15, 58176476009664135515413728895688959068570857145999985667412428060135906402833055425558106388166737670573657606905110359723264),(15, 2359918231450045743534991380934505281708249977966719769632861416850183347426220351750436871586452004386990292256327333436522314261942679060922799003772411968),(15, 95729656402790146635666566287761397110628240586297941535419386581270466118002429094534287338963245833785246187991336751868230127193528688631249035816885811131981639601978812810931870921600),(16, 1093006092624036533302784010272188083071761335651489096052542841603205071090600894415034014344417573380932041723611242306196603891339310154155133741063875922870840304504944481126985724183677591433464118031570381428248823764725377566400),(16, 5675212101091211723632755254032844513569944466231350903775460087735373196467368055442637544211564209754989744642889572886998829595728268207934501864446119714620012763043459992712928203607895991786997948687149304290640001823215391753855591577755200147671697052464617984),(16, 29467385964014737233465307616368384628381395222477518970003280424282954763210482617512794224179038482164371744216966253187404834568598550515151387680723444480574715505270588434257877341825124020903723842989576176740489814688822940753144744144636708460984157672263452597874756246541093724383888667618624),(16, 153003415570186993357144364545712163554621602409791064511900188311339844203013022582675973275484174629445354674421903703889618224921688346699211015942245726869834415105858197121623712016328357818133705102557150973039944659161771092112375130706585709599251953119763970750064994438164703928490307729377623764030651917144603068124218048640)],25344⟩⟩)
private noncomputable def test := oneRow pins free more 128 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (6,7)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (1,7)) (h59 : q 59 = (0,0))  :
    siteScore q ≤ 137617 := by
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
        128 * (∑ d ∈ range (64+1), parityCharge 8 d) < 128 * (4*((137617:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,53,59} : Finset I) := by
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
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 128 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D85c4a0b2e0ef

namespace TileEight.Pack.D1cb97ea4642e
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[181772,186892,188492,195340,189452,208688,163532,210583,199592,212957,158540,194880,155660,206644,230067,219966,155660,249938,163532,252266,229364,212253,149388,305472,202536,212701,222559,247502,174320,435904,176752,243193,207500,194344,212381,423360,181772,202216,205928,303104,181772,322048,181772,239387,259038,191500,181772,454720,163532,243821,204848,240499,181772,263427,211816,257344,210728,202480,181772,555072,181772,203504,260919,244162]
private noncomputable def cols : Array ℤ := #[0,(-371),(-58227),(-82956),(-82956),(-58227),(-338),0,(-1177),(-82956),(-123688),(-142092),(-142092),(-123688),(-82803),(-1024),(-58227),(-123688),(-157196),(-171532),(-171532),(-157196),(-123688),0,(-82956),(-142092),(-171532),(-179724),(-179724),(-171532),(-142092),(-82956),(-82956),(-142092),(-171532),(-179724),(-179724),(-171532),(-142092),(-82956),(-58124),(-123688),(-157196),(-171532),(-171532),(-157196),(-123688),(-57018),0,(-81932),(-123688),(-142092),(-142092),(-123688),(-81779),0,0,0,(-58030),(-82956),(-82956),(-58030),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,some (6,7),none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 53 || !([15] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,32,(-12),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(10, 475612381039309516800),(11, 308578370596041417856574970),(10, 907137374939854550466816)],#[(1, 0),(10, 475612381039309516800),(12, 764227119326912138613622935681996495023924149569021434),(12, 20341679898965879729193623016723945588819000727858502767372148782230642610497274)],2198⟩,⟨#[(10, 475612381039309516800),(11, 256658456701712478494969506),(10, 605201067941376744096256)],#[(1, 0),(10, 475612381039309516800),(12, 635490009178471169804032860699738864900350446764549794),(12, 15998416185448967852808724307309221592048172165820198485908939375365906778810530)],2622⟩⟩,
  ⟨7,96,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(14, 267411369980391919158432890880),(13, 20755331798998308174),(12, 44170424777337514247260936427),(13, 14474264745466960093261701379798),(11, 243566307772061784512552523),(14, 267411369980391919158432890880),(15, 677554175618913785965546364871885119),(13, 16246725324957938393262098020967)],#[(1, 0),(14, 267411369980391919158432890880),(15, 694218420984788593233551785635142428413069446830583190720550222),(15, 152422136633781977759332544358151009199884473177556355072107010898737387781506098105016078531599929),(15, 22012587457903682337340525256879211334873977344805100834280721697372878289594995663873521988076440533655165629211466324731482322191),(15, 1069889055161786082278633030533233798397142487523798098233504532942635515804043759558512485275726850193201017489750692144071238237343018940417144444554162073320282),(16, 190867539686601563774797850062902520966792755074591502406552980725284771732273240399236567585778082594873755468194207666433588299442427137917437370270820521423416664791232218713139199713637978737420191546202),(16, 2690527385433713775413435345333589140042217193079965339897332847405859452381537349646558521809700640426119592603357315597996364802912948674655988315398487343206842467236578051509824307568214440819897149269825751089423921412555327094889479321),(17, 1256435823267199683470333924165552745327211064236250529334758597734834237767449335952372571318889798974174359357782189498748940552121062465842666542401797825317774795634219547386286688979923247893385322198781273083238722560654107512376966733492144037672581645777185022935688048857425790408448)],66208⟩,⟨#[(14, 267411369980391919158432890880),(13, 17749274977741672933925012578304),(12, 61428428811425951597271085056),(13, 12207578896413764559868107707202),(11, 266687014074884486203909860),(14, 267411369980391919158432890880),(14, 4419616657037887323125641442653817),(12, 65936404846076607146591847504)],#[(1, 0),(14, 267411369980391919158432890880),(15, 11796030850406566986561878676152626060064050091748003001961719791616),(15, 690440290317398912532132486478915464594297304973972420499970765029802235632277672756927960017010688),(15, 41356881211789336900281385030452592196804922707949847810488732864943566908149834298165060737197449431809327305577963282613040911170),(15, 1871392371517429357217130472765379874951255603698392585203824874339306557960862688206324338863892052668076117492537467697609272117635597451387542084745174583548454),(16, 333858327624339097430841179447229798669446055851035453153645566696203695858703566501419390897321675487586608542272223131304550924115375718571469177583915393168880239025411301018084343746923286349136274004518),(16, 3152358735259633643423634809160946162889465520535916265169690349616110872851802202892783597713365827465138734843538671655997915060946685088170173655391117606054052161351453625944323588220378854975272712360182654912324499376064192009805451423),(16, 18168437592940410749128255652853075500983104936332732053569067464612815228401649450138726628404245003400909465299963347158002190207781357316945413328501141747572061351955893094920016423879335989652217536494304957718132021685543349122486471000506329558428319032138261758694639)],61942⟩⟩,
  ⟨8,64,(-30),(-26),#[7,15,31,55,63],{23,39,47},(3, 3699006286245332089511160573610406426132496933030116907885),⟨#[(9, 2677389996098305729314),(13, 18940362605879273488230526476288),(12, 72458181945118863419978280126),(10, 440958183137533088646434),(12, 72458181944747597925696924862)],#[(1, 0),(9, 2677389996098305729314),(14, 797392128690586219114502204099113433574197683014642734088601890),(14, 371941192309664406894789935517215760823037439917360411777370084347958556763799066026497265120),(14, 121635517341753648921354652724403356917798447774683125626750824213735636247592285284378713365389470470109602281375893311234),(14, 50523292816979023475896222075314773507711336600305260497656540903513805215658683992851300590416713642444867486850791410715493592253723936967662979505088)],15493⟩,⟨#[(8, 8471552731935466613),(13, 8537138483638410301643384),(12, 62685593607500425271477312702),(13, 17568521952144002558825135921958),(12, 43937835331986426156886268149)],#[(1, 0),(8, 8471552731935466613),(13, 717316610538953772098926218901270083416672171122032876269),(14, 106855479268342538362553217818313898296170415478015208154798483936829407632950944999728916395),(15, 28301592228597959543900103708469041498920655281081839615760144861651608648943965852550099338087605814888155838314630476388478010065),(15, 1397495872325671061895328669832794762699985910002020973504432826353197296046267823441537800459012210592635450762821108317773768333133832667996065967651115342449606)],19571⟩⟩,
  ⟨9,96,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(12, 10882989204321395486490624),(11, 43822915302458729664),(11, 254754380558357422993459726),(13, 12728499664605141465513383343125),(14, 3738618546651068878857259656244757),(11, 165401368205608884356920390)],#[(1, 0),(12, 10882989204321395486490624),(12, 210507635861970189610923810069027606211199250465984),(13, 25580805930650432467729192009534343532061759513181672222182062054994813592913885906638),(14, 68858893425471995942943345055554997171760374112997465175519632844204305360932334703892865219304552679315388639341612423907),(15, 2045560177633699283831420638114290290959573241875666477913652710866516946708944832039495974044675632626929678102714394761435394108365940695726001411034119860406520),(15, 87852253747258309756172645634648121171815437040117689664412984221926814758377357350673695157443741160049950102084790940955282525195128429200376321082722143443531246800741716020190753976668343614)],23141⟩,⟨#[(12, 10882989204321395486490624),(12, 44576724402981368173116260352),(12, 35563577529740724369278634368),(12, 72475872228111200226270949026),(14, 2542439944182618861146581120983464),(10, 907580673309141055045632)],#[(1, 0),(12, 10882989204321395486490624),(13, 14126927440550838709649603366471239645305038915161118736384),(13, 62875495109618135415288486091560791696607469626569946793215834529472050512366253640064),(14, 79571849543366470690396761942387679825303114068613462585909194109884159452161370367437787693492441986952450849016690284578),(15, 1747563946740252902466466321605225967230456918681894840378825615304621472842778180106905508181872601325839472402190128267870503470103995646130031314193198191294922),(15, 74311550445101906854429683868431238807250072117210599054455454194551094206350551138866234222235428291645823196233813763238715874130413081324854532683081708098088744417863323435058554369994996170)],20074⟩⟩,
  ⟨10,64,(-16),(-14),#[9,19,49],{29,39,59},(2, 340282366604025813406317256507835809791),⟨#[(12, 46026577982740395174714980683),(13, 16881788495189268843991473848576),(12, 47105206954086615870803032451)],#[(1, 0),(12, 46026577982740395174714980683),(14, 923742885446299977623142705424433139340770371783016131494857291),(14, 370253389867206755160544010278875290547937636515693716419161504656635567638543444064068670414)],11376⟩,⟨#[(12, 24227227603132102150810649828),(12, 52653600787046240487467526818),(12, 47102789221198301586953193859)],#[(1, 0),(12, 24227227603132102150810649828),(13, 24364174940080297006049686907911475774559796847139670249350),(13, 97283527429962964039848085682061015887638316981603006714636116929455521213355021908233)],7177⟩⟩,
  ⟨11,160,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(14, 297124348904015365379457024000),(11, 243547418306130305931173451),(10, 590872552861401088000),(10, 1086145183785284098196376),(10, 693007282007164047666763)],#[(1, 0),(14, 297124348904015365379457024000),(15, 2651760098186298151570493821636218669044535325286692777166794753611),(15, 107568168964069597325785789968104556829697574926574227829831334543034385883162698187859360699745867),(15, 6854629778556282920541497573711953753815299612807114853770998129479127359855349277329024338617509565362313739270180581803434281443),(15, 342532964979941848359890370756235162137572651381345050500054231884991433131087230718332183625918909464938533733142347769577708057258008180500738893950375479938094)],19342⟩,⟨#[(14, 297124046672560461653443870720),(10, 723227660513433354867300),(10, 623185880187813785600),(5, 885864039225),(8, 11024812547499923865)],#[(1, 0),(14, 297124046672560461653443870720),(14, 61563294340007456650798487108142182808385049665346470032245348),(15, 40883288627108391861314999028670775615227329176062909378294542727900626803705534698107800554439268),(15, 1726117408825721786442194070215047509335762378062598982007501528139581328891521443975614428040933633522378767481671719724525716093),(15, 86825178155898741729390181169328173414657691066899827563506935506497618070330364547358727779157081124407233064768953032080674599220803115436320499691871988810518)],16786⟩⟩,
  ⟨12,64,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-576)⟩,⟨#[],#[(1, 0)],(-1600)⟩⟩,
  ⟨13,192,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(15, 19966135285907725832907890098176),(11, 282270823470167195335155531),(10, 886308657600783974400),(7, 58436871859598311)],#[(1, 0),(15, 19966135285907725832907890098176),(15, 3073060688839609316280107311957599905407677275867192842532522657611),(15, 124658151255851276416533994651335848529751018190407200595992389202769701159488963683750097522624331),(15, 5335635460326605465045137512515834887035344682090555829148887197006174348293250505826144230103922716081490624693193045720195205042)],19634⟩,⟨#[(15, 19966135285907725832907890098176),(11, 189259093212742185977638013),(10, 886308657600783974400),(11, 177863253635599646988225689)],#[(1, 0),(15, 19966135285907725832907890098176),(15, 2061044501804015977022914753681463984249997670055976248592215999613),(15, 83605897593887949487334224465559392348464992615916839915983571705222745544537212933640085248574589),(15, 6578500918477993405884632966377757352811106508413380434883437326101531194176273948656160529333562357278254277111084499587063023894)],20093⟩⟩,
  ⟨14,96,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(13, 18382991777674860672085582555057),(13, 13504912610907113918415070298112),(13, 13504680440477891350663963607040)],#[(1, 0),(13, 18382991777674860672085582555057),(14, 1293459434788944144082191022325660099224682037377725774483441585),(15, 1223689664447128755862484058772306292254579474355650903130991732766467766107205227010800349540288433)],7808⟩,⟨#[(13, 116085221530417975479246720),(13, 116085221530924403669344128),(13, 116085221530502088125063040)],#[(1, 0),(13, 116085221530417975479246720),(14, 2354200537534319494754800330027128471104576639921131896576),(15, 782269561585864501913699473038100974171126185822833391744438125998480821884503775833766256256)],8064⟩⟩,
  ⟨15,128,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(11, 26294155053089971469550080),(11, 177912297996782460596440555)],#[(1, 0),(11, 26294155053089971469550080),(12, 505576659676479353091450029050765466497276980328577003)],1689⟩,⟨#[(11, 37793261960550965102745),(11, 205882358165985305328311787)],#[(1, 0),(11, 37793261960550965102745),(12, 509755916513391471386271427294857204332110082155759236)],1515⟩⟩,
  ⟨16,128,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 154802245067170384328687271),(13, 154802281965162681198091943),(13, 154802245067170384328687271)],#[(1, 0),(13, 154802245067170384328687271),(14, 3139157030343760523253242615496080964310020192536021105998),(15, 1043063131883539573677278827394588936136720120510453039686978163897357168014709257800657230837)],7847⟩,⟨#[(13, 16778703453430673317755241889792),(14, 2702451102563794776898089787588608),(14, 2702451102563794776898089787588608)],#[(1, 0),(13, 16778703453430673317755241889792),(14, 1537031481985604855240485140068728279507207250103115487486410752),(15, 1590692009107118838162848155060799442837429079723644675393546095171832027308002434232327409590337536)],8527⟩⟩,
  ⟨17,256,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(15, 19966135285907725832907890098176),(12, 18138315586041762219556864),(11, 96560513681969648295936)],#[(1, 0),(15, 19966135285907725832907890098176),(15, 809927376147303039707431582230757786819828002512185875769589760),(15, 32854557585485446092359126439103547622313206637836519538224648397103215482008481852917475704832)],21788⟩,⟨#[(15, 19966135285907725832907890098176),(12, 18138315593923061567455232),(11, 96560513681969648295936)],#[(1, 0),(15, 19966135285907725832907890098176),(15, 809927376147303039707431582230757786819828002512185875769589760),(15, 32854557585485446092359126439103547622313206637836519538224648397103215482008481852917475704832)],21788⟩⟩,
  ⟨18,96,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(13, 11409551771660361537144389373958),(13, 11409551771660361537144389373958)],#[(1, 0),(13, 11409551771660361537144389373958),(14, 925638685941397890734765000942434974591551751127033760859660300)],4006⟩,⟨#[(13, 4625176100527547138191787309089),(13, 740852740184616333483693838848)],#[(1, 0),(13, 4625176100527547138191787309089),(14, 217662573968977044366780247071458924296786011666797247588756001)],1772⟩⟩,
  ⟨19,288,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(14, 267411369980391919158432890880),(11, 113392148845673283846144),(8, 16429132423725376740)],#[(1, 0),(14, 267411369980391919158432890880),(14, 84746620636780240376573338305981767690826316313343056412672),(14, 7284240897364277076034332853693981509367287125511940065394247496048399891612787625577480420)],15300⟩,⟨#[(14, 267411369980391919158432890880),(11, 113392148852510871781376),(1, 0)],#[(1, 0),(14, 267411369980391919158432890880),(14, 84746620636780240376573338305981767690826316313343056412672),(14, 26857276129382131072076982298108683617906230590779894660545137022792389654267399336099840)],15072⟩⟩,
  ⟨20,128,(-9),(-7),#[19],{39,59},(1, 18446744073709027327),⟨#[(14, 973575468015908750938290809481216)],#[(1, 0),(14, 973575468015908750938290809481216)],(-128)⟩,⟨#[(13, 15212735695547148716192519165952)],#[(1, 0),(13, 15212735695547148716192519165952)],(-128)⟩⟩,
  ⟨21,192,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(13, 12219031257011359451101639217991),(13, 11409319629568796810968631407104)],#[(1, 0),(13, 12219031257011359451101639217991),(14, 958477778733816696486690274539533797787965062250606085810660679)],4743⟩,⟨#[(14, 1563683670436204074140675763872768),(14, 1563735510564905487024128050340864)],#[(1, 0),(14, 1563683670436204074140675763872768),(15, 16238316493244352469579440161567654488406384281547730032155424737280)],4742⟩⟩,
  ⟨22,160,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(11, 38685649308627221666857216),(11, 154770862167999847057589248)],#[(1, 0),(11, 38685649308627221666857216),(12, 478998429746366688717408919156563064087159571358418176)],1280⟩,⟨#[(11, 35948110536837703139328),(11, 154770862167999847056067584)],#[(1, 0),(11, 35948110536837703139328),(12, 383261937187949986663373408399680208560922115602646016)],1024⟩⟩,
  ⟨23,352,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(15, 22343076878943108082340317907968),(13, 9825917094479267232703873810432)],#[(1, 0),(15, 22343076878943108082340317907968),(15, 6530467692723332690273403079729007276251718862447396673933537201152)],23424⟩,⟨#[(15, 22343076878943108082340317888512),(13, 1624942710489371104423968768)],#[(1, 0),(15, 22343076878943108082340317888512),(15, 906348955299000208318160041990168317510194442122709854456905728)],23424⟩⟩,
  ⟨24,128,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-512)⟩⟩,
  ⟨25,320,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(12, 6047581145843248655237120),(12, 49523646200665317737784936960)],#[(1, 0),(12, 6047581145843248655237120),(13, 15695628235337424338416210210555624722969042781574937971200)],2560⟩,⟨#[(12, 6047581145843248655237120),(12, 49523646200665317737784936960)],#[(1, 0),(12, 6047581145843248655237120),(13, 15695628235337424338416210210555624722969042781574937971200)],2560⟩⟩,
  ⟨26,192,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(11, 38685653924819039282004224),(11, 193465937740319738903397632)],#[(1, 0),(11, 38685653924819039282004224),(12, 574802793642956466886451876602931033723183602171119104)],1536⟩,⟨#[(11, 56686867067504853989479),(11, 177912307220154498522336512)],#[(1, 0),(11, 56686867067504853989479),(12, 440545682819576145280363164158447516081343601690703207)],1280⟩⟩,
  ⟨27,288,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(13, 348255664589158047477761356),(13, 10904758795253239782830505989760)],#[(1, 0),(13, 348255664589158047477761356),(14, 442343757373180158321605630313693787608026672005137777005108172)],5760⟩,⟨#[(13, 348266728137037778595815653),(13, 14074295091641697997162665588505)],#[(1, 0),(13, 348266728137037778595815653),(14, 570906647882223216021205934386121116985087374294196051795286014)],5913⟩⟩,
  ⟨28,192,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(13, 1901475928690381013451395734004),(13, 1901475928683462070348722117108)],#[(1, 0),(13, 1901475928690381013451395734004),(14, 154270760649938132949666155703292574799488360561516439787942888)],7412⟩,⟨#[(14, 2461287502531383095662830356430848),(14, 2600425267507213595567617631846839)],#[(1, 0),(14, 2461287502531383095662830356430848),(15, 26281150803347274206503807335917017585277380665457961755082382901687)],8205⟩⟩,
  ⟨29,448,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(13, 6338794732155477118484826030080),(13, 11479039629323741441363414321180)],#[(1, 0),(13, 6338794732155477118484826030080),(14, 722759792006506493601178660433924972370095004856000352172312604)],4636⟩,⟨#[(14, 252557298584387666063617163264),(12, 40169112500632140211159156764)],#[(1, 0),(14, 252557298584387666063617163264),(15, 3416827367763297976417558289059195876677908462301391331516866234396)],15900⟩⟩,
  ⟨31,480,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(13, 2852794276602266084985239764992),(13, 13380708976686689815789367955612)],#[(1, 0),(13, 2852794276602266084985239764992),(14, 658487763083324309321895345313060393530231394452583474985898140)],5404⟩,⟨#[(14, 222844655013352048934220988416),(13, 10528495126173173662445676499100)],#[(1, 0),(14, 222844655013352048934220988416),(15, 6997477423886575530626833020244974742887766485911435925327509852316)],15004⟩⟩,
  ⟨32,256,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(13, 17741536979510108404806869581824),(13, 17741536979516048652715371266048)],#[(1, 0),(13, 17741536979510108404806869581824),(14, 1439295456274948626697778463020654277712719219159911997177331712)],7165⟩,⟨#[(14, 19809464604909181369215836626),(14, 19809464604902672260379402706)],#[(1, 0),(14, 19809464604909181369215836626),(15, 51425163773546349462390485508847980018967210111408073388049316)],8658⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,32,(-12),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(10, 475612381039309516800),(11, 308578370596041417856574970),(10, 907137374939854550466816)],#[(1, 0),(10, 475612381039309516800),(12, 764227119326912138613622935681996495023924149569021434),(12, 20341679898965879729193623016723945588819000727858502767372148782230642610497274)],2198⟩,⟨#[(10, 475612381039309516800),(11, 256658456701712478494969506),(10, 605201067941376744096256)],#[(1, 0),(10, 475612381039309516800),(12, 635490009178471169804032860699738864900350446764549794),(12, 15998416185448967852808724307309221592048172165820198485908939375365906778810530)],2622⟩⟩)
private noncomputable def test := oneRow pins free more 16 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h39 : q 39 = (6,7)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m53 : ([15] : List ℕ).contains (ix (q 53)) = false) :
    siteScore q ≤ 137606 := by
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
        16 * (∑ d ∈ range (64+1), parityCharge 8 d) < 16 * (4*((137606:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,39,41,47,59} : Finset I) := by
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
    · rw [h39]; exact Option.some.inj ((show seat pins 39 = some (6,7) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e53 : i = 53
    · subst i; unfold more; rw [m53]; decide +kernel
    simp [more,e53]
  apply account q 16 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D1cb97ea4642e

namespace TileEight.Pack.D0bd5d0c7fd28
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,5120,6720,13568,7680,27642,(-17926),29090,17907,31715,(-23174),194880,(-25798),25693,48833,38730,(-25798),68794,(-17926),74398,47773,29603,(-32070),305472,20992,29866,41126,65218,(-18630),435904,(-14534),62881,25629,13114,30884,423360,0,19962,24058,95513,0,322048,0,58148,78466,13341,0,454720,(-17926),62295,23163,59549,0,86790,29731,85667,29027,20480,0,555072,0,21504,80477,64868]
private noncomputable def cols : Array ℤ := #[0,181603,123363,98659,98659,123676,182271,0,180678,98659,57856,39680,39680,57856,98722,180678,123363,57856,24576,10240,10240,24576,57856,0,98659,39680,10240,2048,2048,10240,39680,98659,98659,39680,10240,2048,2048,10240,39680,98659,123619,57856,24576,10240,10240,24576,57856,123363,0,99199,57856,39680,39680,57856,98787,181987,0,0,123363,98659,98659,123676,180844,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (2,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 39 || !([15,55,62] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,32,(-12),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(8, 64004098233721600),(11, 305234939938687231640733312),(9, 3276602924888785747968)],#[(1, 0),(8, 64004098233721600),(12, 755602787814252766742052130673404955305589118038587008),(12, 17185247876813949695578243116216243579258865218451669008009924338494519394055808)],1891⟩,⟨#[(9, 6403105139905709568),(12, 45556256219785402783507560419),(10, 849435815221503350800768)],#[(1, 0),(9, 6403105139905709568),(12, 881357706547765885232884258798140165325657226140215267),(12, 22252615087555279801068839872365150946206446747689582178151130508752020212312419)],3094⟩⟩,
  ⟨7,96,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(14, 264374362957321785238592471040),(13, 116071063655129160511664705),(12, 33086101474878566403593972079),(13, 17501656804422356116431900482460),(11, 246282996665601951565803101),(14, 264374362957321785238592471040),(14, 4606289594842214344764957861722310),(13, 11994672024191936221330838229740)],#[(1, 0),(14, 264374362957321785238592471040),(15, 686334729092245909093390168235605065179287567204435800781623873),(15, 114173131714051299458788859371436648894785131895467660883597678065668594825793541953993352864701360),(15, 23769915841113886990139322183605851122703121903576805775120529279972580675137157478851448138299388958649257874799404496584734914380),(15, 1143151885377665356528410594261968361036090335291408595958258368893023658524897407372178379374536345942086800922080361303615589223809833339257822944198042164018601),(16, 203937912853141187652725038427682073191813128124664460499706225767703385702492032087526100131116738127757676415050596893518289345635410367369418234571455990675504424686849824637172427250202224294914419342761),(16, 2537702579566254985526220956748133071934445355126623978320247124182164479006108721922513509083822248415721357115791783018233609661113529692962780975448207608060855417973870315725106445237913058236736458636926907738532002101112514694540850799),(16, 15735602889331629503840901657218301709614044660195659234213089028980820613228191915293655780245116122301511140291864897531514122641912667429114810969699597447630781686130666972246909240340074075376065594041384101968614893402914244434322412311512121693966184380639822544275803)],62549⟩,⟨#[(14, 264374362957321785238592471040),(13, 19967934346639125218769846657024),(12, 73075644894045075542515118080),(13, 12361102170157459167781923590980),(11, 246131880938132522142983772),(14, 264374362957321785238592471040),(14, 4415179599880686027711054278751851),(12, 78164047735417198847557896192)],#[(1, 0),(14, 264374362957321785238592471040),(15, 13270440045124375973734786562311795854658539876702488160485304795136),(15, 790433915185057131952430853300624834110395377362624705338671272347104724581355548517888857555959808),(15, 45580986135155135292181998784117614054936848556239422084186602454671397377310143425706172645303870796479985353589526496160657937220),(15, 2027804168458616743038419007981330778029492768417410788531721610367236972640768760991609785128113224056709431449426105113255493860150669940722159865834409509886368),(16, 361762745805112943304191470750223930096071970526057605265914766829196514445935215160672685145485516827396807089567624734221094248872903564968453085669662602876322575908135737159312564463752291852527188777376),(16, 3295822294823564592594878239634830072881842188069155337622245964967280571112801047576286237324942873069409243421882747607194641854449610435425160773977497596872602644916927581255498068349538433222793058304491670729900472973936332074885468171),(16, 19247230220971115272257926150917213427467408020441806792367390140566731413127236999074576318658295081833117183775382168858359119652072192161882249191334425229487222817993161261667010160089988425064032426698255390599782488279130694327573454596865029659177478998079799338883083)],63670⟩⟩,
  ⟨8,64,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(8, 15968076239403507421),(13, 18180168873530758275158566125568),(12, 59644762693799744681248201676),(14, 2764429056487520778983124181049814),(8, 15878566927939936413),(12, 46449737987708713327251679522)],#[(1, 0),(8, 15968076239403507421),(13, 46366809391459476858336979818350237189609559786909305790685),(14, 338869130894904903311408791907998131447673573474709620183348507893644292873651601363098324137),(15, 52446766531629168706144642914219435855762999966488093408688417626152929395328742708678421508231876585189958244080211268596615655039),(15, 2151658427578786062635992418745379734439343669332534471242406030949009398772477318672816367767277679181258430029400933038347333658202284226021631974450401739484956),(15, 97979637293689115709315664223859775596037545442162107437686643819178232219241636327063874914736680898600693417987408353127328974747883526865706010960417982404342469125213232890503088032575928382)],22085⟩,⟨#[(8, 4566087205868379455),(13, 557094756734082574559837101),(12, 67464416265386324297864220063),(14, 2629592181188548049139750063055306),(9, 1691736386170378922679),(12, 42215880958642869048925157510)],#[(1, 0),(8, 4566087205868379455),(13, 387615324060457133236245313498059089287256770350221450220),(14, 113002316810688070558194806556000599160044129360391413880803030194819448259865787243389675915),(15, 32079078402527787673160425954939624544585619584113854160445641909646494000095256773945480331700304058438627720751759244739751824213),(15, 1321382756710244467553342583186349724118338485457981535640908688247559301379424831996494523996741949127090688566490581678776199325307666837002084007367019010018316),(15, 63323868691028409963474130956245019080508457626221348951812130037551688491869699602963432128991927590641559058963245328462291861791731081331354517822807842982181417871776609077191034673919710354)],21806⟩⟩,
  ⟨9,96,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(12, 13027287177860650988494848),(12, 3017481780443594032992016269),(12, 39627381802331240230311989869),(13, 12021597182267461150637133139840),(14, 3042547138656082565291121827799561),(12, 52764359176851588137211689027)],#[(1, 0),(12, 13027287177860650988494848),(13, 958457983160642127450014704704712140081496062226015610765),(13, 33459524249639778952172808659018548860683970771495968417415638103844806178115037956602),(14, 71209567301663135863284934203258113009777333620918716820355854348358000781461200338877983822858517819964194496619136162170),(15, 1829835714438358654108632901675312502272856086486309178054312433877315678207779252972619776440109020602310892343077400799477987331687626549223449066880107773475715),(15, 86377497189849760635941698545881710732293848131820115224393539138970128926080067930866487346806389948981213722466976951073004382358865377334785242968438311618750855698215941731571786923049894854)],24199⟩,⟨#[(12, 10141216881742142765412352),(10, 604873862366597841158300),(11, 122163806943222500351607),(13, 9825491541027534752823901163548),(14, 3105614670619487095620099221087758),(10, 907465205890292757823488)],#[(1, 0),(12, 10141216881742142765412352),(12, 191804881744525156249472932464479910182671828374253724),(13, 7775602803301047254360660774168525139907885054014374883115474816251133616594090903315),(14, 45193453132360338239211140312197859717442539321690216751531149153081051766061493541006471973144223755570939682838567753519),(15, 1568414193636968360169231366020259075700477334820137516246496126634307621298020598371133963836501597876601354300823802368714581695711597992172051579862497639808317),(15, 67044373099434138760258162312654145551238494878501087019270946651873512657753509629289442114065407825698502519406551733014153742886904776156006944293572260016248163076729772036326278521389333821)],18853⟩⟩,
  ⟨10,64,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(12, 37707744140672737771241723805),(13, 12078353251319718164819219922944),(10, 453642474376128515801600),(12, 44014436914797838796041107683)],#[(1, 0),(12, 37707744140672737771241723805),(13, 41854401617190141128591243118691120754000993326087154493341),(13, 109455197354629024624918607870876255628794664269805203122280795783933790550977397975453),(14, 95690223947991181184947635926295348775802972382232840857524467352909585349210416891975588721621425201908313880761916363392)],9614⟩,⟨#[(12, 40184833587821008312354330653),(12, 61910908300543396771767779584),(10, 302822039226142274093312),(12, 48960152377124760987167238371)],#[(1, 0),(12, 40184833587821008312354330653),(13, 32351865078877318413635903588100868230272507810704032770333),(13, 83985624722454135541395963090331287256162946400631807614276862942413248465758496991773),(14, 81345993733200223548535122804934286718301786642359993121001305054574948482206488194538485075862585888957120967814821188352)],8064⟩⟩,
  ⟨11,160,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(14, 294087341899393101433232998400),(11, 255963908953364527022665373),(10, 590872834611255705600),(1, 0),(10, 716062253355698288687710)],#[(1, 0),(14, 294087341899393101433232998400),(15, 2786687705510667114729613314914465234477407916148651192852670318237),(15, 113041482961256156694463674821265010502101073950804018757327862011491342360037626938698674309432989),(15, 4585507319248817081215301114964271657352494432654489498013904958689865011012723691027082280908319842491118744535510639006787307165),(15, 252573384836613972200673577311228620147586255729318174433475663776984748095265081884832387038583505491945082229717809908785568170690594669583192762452934717802747)],18366⟩,⟨#[(14, 294087341899393101433232998400),(11, 236611590107558468505366045),(10, 1000559663213988121600),(9, 2890248132811087508281),(10, 713701070112062295339612)],#[(1, 0),(14, 294087341899393101433232998400),(15, 2576056694225210289648441530427724750073858339679325757043395003933),(15, 104497274091079523047167989392456840227743444629198137470939383705737256713603264416752046411089437),(15, 5086444378440369026275010381867506537515399867348245164738024292867386555020751910714815807173442603671541783996046213787437270870),(15, 272674125847724751467187702196400361922215989972098847417377929108059887715633512985749005912352113098654915309469932057901701083798142585902389048509779896076722)],18904⟩⟩,
  ⟨12,64,(-3),(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-576)⟩,⟨#[],#[(1, 0)],(-1600)⟩⟩,
  ⟨13,192,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(15, 19771772768266604445136063660032),(12, 42661315734719648701432322205),(11, 73081248938603154992732643),(8, 9259541571370516608)],#[(1, 0),(15, 19771772768266604445136063660032),(15, 3629250318734879956614781950119885400916861129747820380152307648669),(15, 179460921279364500176558793317320566282059433158035137177855395129149382991123169491386004629719680),(15, 7626394115456911504528758337951199576182752133877958493926345474807894168302189833495091787889967540742427462150733197114369739520)],20323⟩,⟨#[(15, 19771772768266604445136063660032),(12, 41287640781313682374316615766),(10, 570930875770668165205475),(9, 2361183250248162607360)],#[(1, 0),(15, 19771772768266604445136063660032),(15, 3512415929662478123952569475912396538474267224049991427476850247766),(15, 174721555409445568553603977769460721086590614674175579712164501825749563048458075240810489012161081),(15, 7780736884769779707223457979481045144150083880545765536590929858191955879882121570659347068842978407227117591935240558119391988537)],19740⟩⟩,
  ⟨14,96,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(13, 14740693792944254729609970451712),(13, 12360986190614444814498291253248),(13, 12360986133946047020062548688896)],#[(1, 0),(13, 14740693792944254729609970451712),(14, 1099312754034104770992158154434464144127687676267130525468067072),(14, 507284622671613170014471398288997642146230243255978098097228970289445770491968716357662409984)],6656⟩,⟨#[(13, 116085221530467453502496640),(13, 116085221530467556588003200),(13, 116085221530502088125063040)],#[(1, 0),(13, 116085221530467453502496640),(14, 2354200537533161249801051645787714959736790965645415038720),(15, 782269561585820037751432343619058322912882849666217736070326520021889670172244737191984520832)],8064⟩⟩,
  ⟨15,128,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(11, 37807633807200967778844),(11, 116075786595679955211314460)],#[(1, 0),(11, 37807633807200967778844),(12, 287459868933011702845274085450024542472944573297690424)],1308⟩,⟨#[(11, 23623346808551739434205184),(11, 197737013852798115716007040)],#[(1, 0),(11, 23623346808551739434205184),(12, 547927963469163564055407555728321371854911177875784832)],1308⟩⟩,
  ⟨16,128,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 154792909875119276369304749),(13, 154792946773111573238709421),(13, 154792946773111573238709421)],#[(1, 0),(13, 154792909875119276369304749),(14, 3139062366027862563201685516012312343043755638832796612954),(15, 1043047403556197655742166490886914120226851396549878815417339479012302067556695839029165872647)],7342⟩,⟨#[(13, 18177327854525466848756238385152),(13, 19301514321008765502821809258496),(13, 19301514321008765502821809258496)],#[(1, 0),(13, 18177327854525466848756238385152),(14, 1520249552005506659622116042130492700768830876144193007171665920),(15, 1530679470612780354746409679129073060250054997553895994562613127901593922946606787050036734738825216)],7795⟩⟩,
  ⟨17,256,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(15, 19771772768266604445136063660032),(12, 17396722931178271165263872),(11, 101801948293146899847168)],#[(1, 0),(15, 19771772768266604445136063660032),(15, 802042855149371920157598837719114377959959593580550074957660160),(15, 32534723416802884189135478777042985841181648387540227998986464804765064404016949518284316835840)],21545⟩,⟨#[(15, 19771772768266604445136063660032),(12, 17396722931160678979219456),(11, 101728125270454262501376)],#[(1, 0),(15, 19771772768266604445136063660032),(15, 802042855149371920157598837719114377959959593580550074957660160),(15, 32534723416800986993647603068852751068971243022233286349801319125737992716126338692237031997440)],21544⟩⟩,
  ⟨18,96,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(13, 11409551771660361537139215068083),(13, 11409551771660361537144389372851)],#[(1, 0),(13, 11409551771660361537139215068083),(14, 925638685941397890734765000942084130874137476929097896888686438)],2899⟩,⟨#[(13, 5704891956875963221607681364480),(13, 5704891956875963221607681364480)],#[(1, 0),(13, 5704891956875963221607681364480),(14, 462821697027521172328878692452907017627518879590452236738634752)],2208⟩⟩,
  ⟨19,288,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(14, 264374362957321785238592471040),(12, 11350617516960125069701120),(8, 11357234512242187677)],#[(1, 0),(14, 264374362957321785238592471040),(14, 83784479095868586883550405004168455064018019475815243759616),(14, 5023961258382336339875598700841343805950212911527411005806725939301546584679114022802423965)],15939⟩,⟨#[(14, 264374362957321785238592471040),(11, 101801948293146899847168),(8, 11357234512242187677)],#[(1, 0),(14, 264374362957321785238592471040),(14, 83784095948597916879231059597989903659121718288276686159872),(14, 5023961136958119429715886278114798448733380804964229464612141933816842466224741316347035805)],14915⟩⟩,
  ⟨20,128,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(13, 3134773702259336064139213674496),(13, 3134537328410893672853819889664)],#[(1, 0),(13, 3134773702259336064139213674496),(14, 254311984019959174609331340278166618716550359099459125213409280)],1138⟩,⟨#[(13, 3134732275557619507208510248960),(13, 3134709303163141730050338985984)],#[(1, 0),(13, 3134732275557619507208510248960),(14, 254311143999514605602068317226774190223695933027803052671774720)],1138⟩⟩,
  ⟨21,192,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(13, 12360173650785751135308764295249),(13, 11409319629568796631176529456849)],#[(1, 0),(13, 12360173650785751135308764295249),(14, 964202844946800199931448455489449312921640691184739847267458850)],3985⟩,⟨#[(14, 1425203558933782833977659171398656),(14, 1425225513762175615350419084026880)],#[(1, 0),(14, 1425203558933782833977659171398656),(15, 14800073799865672341673934893177282691629786101010051063852447057920)],4305⟩⟩,
  ⟨22,160,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(11, 37802012822045237444608),(11, 193475377861599459227993344)],#[(1, 0),(11, 37802012822045237444608),(12, 479068587535343479738597305146486178940938785199228160)],1280⟩,⟨#[(11, 47246745787784527872000),(11, 193475377861599459227731200)],#[(1, 0),(11, 47246745787784527872000),(12, 479080279548442126961942934625147761631143442983159040)],1280⟩⟩,
  ⟨23,352,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(15, 22148714361301986694568491469667),(12, 9912587848225962285306744064)],#[(1, 0),(15, 22148714361301986694568491469667),(15, 843422503735609624686470293339000601236974902838255210890420934755)],19811⟩,⟨#[(15, 22148714361301986694568491450368),(13, 1577486579084706300820217856)],#[(1, 0),(15, 22148714361301986694568491450368),(15, 898464434301069088768327297478524908650326033191074053644976128)],23110⟩⟩,
  ⟨24,128,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-512)⟩⟩,
  ⟨25,320,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(12, 6047581125853646225932288),(12, 49523646200685307340212935168)],#[(1, 0),(12, 6047581125853646225932288),(13, 15695628235336632565321470167887576581371655459513097521664)],2560⟩,⟨#[(12, 6047581125853646225932288),(12, 49523646200685307340214241792)],#[(1, 0),(12, 6047581125853646225932288),(13, 15695628235336632565321470167887576581371655459513097521664)],2560⟩⟩,
  ⟨26,192,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(11, 47251361979602143019008),(11, 232170453433919351073539584)],#[(1, 0),(11, 47251361979602143019008),(12, 574884643445031905130985892071515731267167473795859968)],1536⟩,⟨#[(11, 56696094945341672521728),(11, 232170451380277920992331264)],#[(1, 0),(11, 56696094945341672521728),(12, 574896335458130552372829079108707637384012025708938752)],1536⟩⟩,
  ⟨27,288,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(13, 348255664589123417626797459),(13, 10728949853565991104190907160192)],#[(1, 0),(13, 348255664589123417626797459),(14, 435212534546481407761166853849693289890326130123518723236355091)],5760⟩,⟨#[(12, 36971976896621123246649507840),(12, 75932159821512155548053493726)],#[(1, 0),(12, 36971976896621123246649507840),(13, 35778758689947926843124169766087117140571815813203756828638)],3925⟩⟩,
  ⟨28,192,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(13, 1901475928690381132179577706112),(13, 1485760160903281947876993471960)],#[(1, 0),(13, 1901475928690381132179577706112),(14, 137402618948660176273786742475013507006525191097262880668920920)],6360⟩,⟨#[(14, 2677433884458399694095346172952960),(14, 2674596523168108477542393043747191)],#[(1, 0),(14, 2677433884458399694095346172952960),(15, 27788502780530544658155622852357817290396916017158354475982694384375)],8823⟩⟩,
  ⟨29,448,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 249519989346292762949096893283),(13, 12043609204421308178224411316992)],#[(1, 0),(14, 249519989346292762949096893283),(15, 8004626197651957463205022003546609075696160662591433278524021128803)],15971⟩,⟨#[(14, 249519687114837859154364252160),(12, 47617172249016350218873997725)],#[(1, 0),(14, 249519687114837859154364252160),(15, 4050358071330320241005674241085502494822294888807124964598393866653)],15971⟩⟩,
  ⟨31,480,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 219808068297329024608056698083),(13, 13945278551784256552633185080832)],#[(1, 0),(14, 219808068297329024608056698083),(15, 9268335130573097213627501918053735379055682626771841885701875546851)],15075⟩,⟨#[(14, 219808068297329024608056688640),(13, 11481777873606349805583927875072)],#[(1, 0),(14, 219808068297329024608056688640),(15, 7631008128783803924910618389081162281924777018033284893699224999424)],15075⟩⟩,
  ⟨32,256,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(13, 18021345580327560823063407755264),(13, 18021345580322183525108327383040)],#[(1, 0),(13, 18021345580327560823063407755264),(14, 1461994841566111703384428059700204075932477277809028090132692992)],7278⟩,⟨#[(13, 309534051866918760949448059),(13, 309534051865919854635613563)],#[(1, 0),(13, 309534051866918760949448059),(14, 6277868036897374751675563586694834162192896256183134698230)],7547⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,32,(-12),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(8, 64004098233721600),(11, 305234939938687231640733312),(9, 3276602924888785747968)],#[(1, 0),(8, 64004098233721600),(12, 755602787814252766742052130673404955305589118038587008),(12, 17185247876813949695578243116216243579258865218451669008009924338494519394055808)],1891⟩,⟨#[(9, 6403105139905709568),(12, 45556256219785402783507560419),(10, 849435815221503350800768)],#[(1, 0),(9, 6403105139905709568),(12, 881357706547765885232884258798140165325657226140215267),(12, 22252615087555279801068839872365150946206446747689582178151130508752020212312419)],3094⟩⟩)
private noncomputable def test := oneRow pins free more 16 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m39 : ([15,55,62] : List ℕ).contains (ix (q 39)) = false) :
    siteScore q ≤ 137616 := by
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
        16 * (∑ d ∈ range (64+1), parityCharge 8 d) < 16 * (4*((137616:ℤ)+1)) := by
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
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e39 : i = 39
    · subst i; unfold more; rw [m39]; decide +kernel
    simp [more,e39]
  apply account q 16 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D0bd5d0c7fd28

namespace TileEight.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem Frame23LeftBottom (q : Layout) (h12 : q 11=23) (h24 : q 23=57) (h30 : q 29=63) (h36 : q 35=56) (h42 : q 41=48) (h48 : q 47=7) (h60 : q 59=0)  :
    objective q ≤ 550468 := by
  apply cap
  by_cases n40x15 : q 39 = 15
  · have h40 := n40x15
    by_cases n54x6 : q 53 = 6
    · have h54 := n54x6
      by_cases n45x8 : q 44 = 8
      · have h45 := n45x8
        by_cases n56x62 : q 55 = 62
        · have h56 := n56x62
          by_cases n18x5 : q 17 = 5
          · have h18 := n18x5
            by_cases n20x58 : q 19 = 58
            · have h20 := n20x58
              exact (Pack.Df9a815f5d58f.cap (physical q) (placed h12) (placed h18) (placed h20) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h56) (placed h60)).trans (by decide)
            have k20 : ([58] : List ℕ).contains (q 19).val = false :=
              (by decide +kernel : ∀ i : Fin 64, i ≠ 58 → ([58] : List ℕ).contains i.val = false) _ n20x58
            rw [← indexed] at k20
            exact (Pack.D37c755b2f196.cap (physical q) (placed h12) (placed h18) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h56) (placed h60) k20).trans (by decide)
          have k18 : ([5] : List ℕ).contains (q 17).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n18x5
          rw [← indexed] at k18
          exact (Pack.D946caabece73.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h56) (placed h60) k18).trans (by decide)
        by_cases n56x1 : q 55 = 1
        · have h56 := n56x1
          by_cases n18x5 : q 17 = 5
          · have h18 := n18x5
            by_cases n20x61 : q 19 = 61
            · have h20 := n20x61
              exact (Pack.D760f487ddc2e.cap (physical q) (placed h12) (placed h18) (placed h20) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h56) (placed h60)).trans (by decide)
            have k20 : ([61] : List ℕ).contains (q 19).val = false :=
              (by decide +kernel : ∀ i : Fin 64, i ≠ 61 → ([61] : List ℕ).contains i.val = false) _ n20x61
            rw [← indexed] at k20
            exact (Pack.De463cca47c6c.cap (physical q) (placed h12) (placed h18) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h56) (placed h60) k20).trans (by decide)
          have k18 : ([5] : List ℕ).contains (q 17).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n18x5
          rw [← indexed] at k18
          exact (Pack.D5d9b9e95d6b9.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h56) (placed h60) k18).trans (by decide)
        have k56 : ([1, 62] : List ℕ).contains (q 55).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 62 → ([1, 62] : List ℕ).contains i.val = false) _ n56x1 n56x62
        rw [← indexed] at k56
        exact (Pack.D915ccc780c1b.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h60) k56).trans (by decide)
      by_cases n45x1 : q 44 = 1
      · have h45 := n45x1
        exact (Pack.D5706a3234a8c.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h60)).trans (by decide)
      have k45 : ([1, 8] : List ℕ).contains (q 44).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 8 → ([1, 8] : List ℕ).contains i.val = false) _ n45x1 n45x8
      rw [← indexed] at k45
      exact (Pack.Dd0fa992d1d74.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60) k45).trans (by decide)
    by_cases n54x55 : q 53 = 55
    · have h54 := n54x55
      by_cases n45x6 : q 44 = 6
      · have h45 := n45x6
        exact (Pack.D73f6386a34d9.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h60)).trans (by decide)
      by_cases n45x8 : q 44 = 8
      · have h45 := n45x8
        exact (Pack.D6f10a028900b.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h45) (placed h48) (placed h54) (placed h60)).trans (by decide)
      have k45 : ([6, 8] : List ℕ).contains (q 44).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 6 → i ≠ 8 → ([6, 8] : List ℕ).contains i.val = false) _ n45x6 n45x8
      rw [← indexed] at k45
      exact (Pack.D0f2116027e35.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60) k45).trans (by decide)
    by_cases n54x1 : q 53 = 1
    · have h54 := n54x1
      exact (Pack.D3640b67417ad.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60)).trans (by decide)
    have k54 : ([1, 6, 55] : List ℕ).contains (q 53).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 6 → i ≠ 55 → ([1, 6, 55] : List ℕ).contains i.val = false) _ n54x1 n54x6 n54x55
    rw [← indexed] at k54
    exact (Pack.D19b70e36708c.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) k54).trans (by decide)
  by_cases n40x62 : q 39 = 62
  · have h40 := n40x62
    exact (Pack.D9e9621294fe7.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60)).trans (by decide)
  by_cases n40x55 : q 39 = 55
  · have h40 := n40x55
    by_cases n54x15 : q 53 = 15
    · have h54 := n54x15
      exact (Pack.D85c4a0b2e0ef.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h54) (placed h60)).trans (by decide)
    have k54 : ([15] : List ℕ).contains (q 53).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → ([15] : List ℕ).contains i.val = false) _ n54x15
    rw [← indexed] at k54
    exact (Pack.D1cb97ea4642e.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h40) (placed h42) (placed h48) (placed h60) k54).trans (by decide)
  have k40 : ([15, 55, 62] : List ℕ).contains (q 39).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 15 → i ≠ 55 → i ≠ 62 → ([15, 55, 62] : List ℕ).contains i.val = false) _ n40x15 n40x55 n40x62
  rw [← indexed] at k40
  exact (Pack.D0bd5d0c7fd28.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) k40).trans (by decide)

end TileEight.Eight

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  exact TileEight.Eight.Frame23LeftBottom
