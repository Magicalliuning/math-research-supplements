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

namespace TileEight.Pack.D11b52f35d6c8
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 27
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[7720,8040,8140,8560,8200,9444,6612,9432,8880,9700,6300,12180,6120,8468,10660,10228,6120,11540,6612,12992,7584,9676,5728,19092,9032,9604,4872,8900,6584,27244,6880,11632,9328,8536,9684,26460,7720,8964,9212,11952,7720,20128,7720,11316,12384,8360,7720,28420,6612,11568,9260,11336,7720,18796,9584,19388,9528,9016,7720,34692,7720,9120,17612,11656]
private noncomputable def cols : Array ℤ := #[0,3568,(-16),(-1560),(-1560),(-8),0,0,3440,(-1540),(-4104),(-5240),(-5240),(-4104),(-1536),3528,(-64),(-4104),(-6184),(-7080),(-7080),(-6184),(-4104),(-8),(-1560),(-5240),(-7080),(-7592),(-7592),(-7080),(-5240),(-1560),(-1544),(-5240),(-7080),(-7592),(-7592),(-7080),(-5240),(-1544),16,(-4104),(-6184),(-7080),(-7080),(-6184),(-4104),0,0,(-1488),(-4104),(-5240),(-5240),(-4104),(-1512),0,0,0,0,(-1560),(-1560),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,some (7,2),none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (7,6),none,none,none,some (0,0),none,none,some (6,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,true,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[],#[1],#[2],#[0,3],#[4],#[5],#[6],#[],#[8],#[2,9],#[10],#[0,3,11],#[12],#[1,4,13],#[14],#[],#[2,16],#[6,17],#[18],#[],#[20],#[8,21],#[4,22],#[0,2,9,23],#[24],#[],#[25],#[0,3,11,26],#[6],#[12],#[2],#[],#[],#[14],#[8],#[0,3,5,15],#[],#[],#[],#[0,6,17],#[4,10],#[18],#[],#[],#[2],#[5,20],#[12],#[0,8,21],#[],#[],#[6],#[],#[14],#[24],#[],#[],#[],#[25],#[],#[0,3,11,26]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨4,2,(-46),(-66),#[3,7,15,27,31,39,43,51,63],{11,19,23,35,47,55,59},(4, 62238247965057403618151970195183438196771537037374261614447098353576559839641),⟨#[(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0)],#[(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0)],0⟩,⟨#[(6, 567346891832),(6, 567346891832),(6, 567346891832),(6, 567346891832),(6, 567346891832),(6, 567346891832),(6, 567346891832),(6, 567346891832),(6, 567346891832)],#[(1, 0),(6, 567346891832),(7, 20120190567203591467738608752),(8, 11783894970133709022363298940025445471885729505448),(8, 849119119943475744705544742763801670428433245326614262841986832608),(9, 1047048458752365725263624060836557269117176247263343639742576528893670462735367857824300409112),(9, 9657317475688461171586576975460385352097699201940053028093070943630447927879494483900234145521174478542990381392),(9, 89073031956293903966277556582642319458475279820444077377950016941496307151200912781576792455759720964397351003559720182877314548104),(9, 821553712183553040901284844847000195463673366483271334146150570423475034490434517441454301916239807763605798579906544527862799717338494870741680615872),(9, 7577495535728019854718770869279673102818428210713403821647835481417342154986596012433052908383256650812387251152259353766303438920860481078658435134727369086871045136888)],240⟩⟩,
  ⟨6,2,(-6),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(7, 388677394369536),(9, 2438723123596320891000)],#[(1, 0),(7, 388677394369536),(9, 22517223666062416461007803646184771362936)],136⟩,⟨#[(5, 8875680000),(9, 2735316409376030439720)],#[(1, 0),(5, 8875680000),(9, 25231504667770052654279174681423792726312)],296⟩⟩,
  ⟨7,6,(-25),(-37),#[6,13,20,27,34,48],{41,55,62},(3, 5380372916045704068256906679127931908412667429806070263222),⟨#[(10, 978633132324892262400),(10, 304777428969737544568),(12, 4006116822050183442795512),(12, 2343437854315467804379872),(7, 49821090389699672),(10, 978633132324892262400)],#[(1, 0),(10, 978633132324892262400),(11, 9461573481542098967173205108227694861500171128),(13, 1571450688591076570148618371372990330361818135409044504691638776196889098185084784),(13, 3890723454338950427609590059495055874978091376820734862068359420077869090803802070502429630470215797797296720),(13, 8197743880415808924409762203369114583031846033335511118641536964449993901661655218498702355095113411036661191667880116758001375470677858984),(14, 89207630597477565840322823357224605203959613924489860110005261471593232738515808921109776767441442543138822633866566807632327826226965753075591729334928483683676757896785087568552)],8514⟩,⟨#[(10, 978633132324892262400),(10, 926488442382248606638080),(10, 397317349943334498304),(10, 66113905995759989220208),(7, 49821094684664408),(10, 978633132324892262400)],#[(1, 0),(10, 978633132324892262400),(11, 17921601355179446446292253974332647808983883218944),(12, 5676696719642373037274630829497499392289644154389592667658521949787953552490496),(12, 117644304661325219308704936335558381322040274996409414674317333021255058324419685747066121653960057815920),(12, 2513906287940575305805254511275462884241372983045244883737096067044946851195715795360731765312788068743035922549074284497331127240),(13, 213809537419385315967244851223422212666957135537938573666318515828917898743563511956359594642683964616072177988653575775294162959739602035748376014597730647660162122696)],4226⟩⟩,
  ⟨8,4,(-28),(-28),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(7, 36299067624960),(10, 619202399229544021127168),(9, 2438220550024334461012),(10, 557751660040728639001120),(8, 16196268140749405228)],#[(1, 0),(7, 36299067624960),(10, 731074265933090589411944782728347207237398528),(10, 1297938001952910782174808726860018713368158443929419232781231308884),(11, 657389355444037969647091877334267116076380289387050983059340169108533056199248803328619209114228),(11, 117002592842499023480880666725980625984011401278768536109054733105939227562836645299527536790613456601576479297978147488)],1668⟩,⟨#[(7, 31844908517036032),(9, 289375557282549960),(9, 2807659980903631822848),(11, 237628338445440098712633416),(9, 2806939969014869278720)],#[(1, 0),(7, 31844908517036032),(9, 4775944959889871991554717930455430189256),(10, 592986465478025507636172498740692666478317569692551743944444321992),(12, 270515768453438014444340207298189727014280756601823195356995741946010150723044845205374833898431039340816),(12, 6055873279071418741426591662255973324743532777643028918934119621944491837533743107113279279912640035986368317203497470545112531216)],2092⟩⟩,
  ⟨9,6,(-23),(-23),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(8, 2918420864411140096),(8, 3458817876788021432),(12, 59590639301792380855991746560),(9, 4175388123314401757492)],#[(1, 0),(8, 2918420864411140096),(9, 7515496738423491403126380283535242195128),(12, 22932587948585128546078671185236789178293410694753074500625080826380096952910008),(12, 506869003103085328750186125280784044724735647744008966197837421772908073281658267271136896235853331300844)],3742⟩,⟨#[(8, 49680678337425408),(9, 3028588856168981463088),(12, 3968596234688885480983000),(9, 3283531286038206122388)],#[(1, 0),(8, 49680678337425408),(9, 27987043690818778852912277933409626603568),(12, 2375802324855675479372655891501038520961633783323167620971324210503931304577544),(12, 95801190431790906240367992528397328739406242014594883714893175636160339718423151462905546741568669797276)],3422⟩⟩,
  ⟨10,4,(-14),(-24),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(8, 9544253924502699148),(8, 8358698982094703640),(8, 13595390908720272580)],#[(1, 0),(8, 9544253924502699148),(9, 21136102544657939127735954925974479581348),(9, 342746904470735566688559808951476517855912823072789695281512)],452⟩,⟨#[(8, 10700566460675159188),(10, 836528206584834062630912),(8, 14419549640525087916)],#[(1, 0),(8, 10700566460675159188),(10, 1194228730486779598227694833134866386293330068),(11, 3645868544238776386620471889970490374732332897726495393178021416253817152)],992⟩⟩,
  ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(10, 1089439820822394880000),(7, 40849627393563208),(6, 144087567240224),(7, 36239920566632512),(6, 213305805244208)],#[(1, 0),(10, 1089439820822394880000),(11, 1655523742045428793460856402157441329674988798024),(11, 360657562382317406362626602760496650467542196250954261113717425621221480),(11, 87892131585541079521964295149895634390477136484705919558642105241488827234183643383787436556456),(11, 17066323868016130437901308256266658828941377436555501037971999109348178898445957235390536254067387472535459360913244376)],1190⟩,⟨#[(10, 1089457835220921139200),(5, 549773115408),(6, 72602127304720),(5, 567489593488),(5, 992167723932)],#[(1, 0),(10, 1089457835220921139200),(10, 23608749349837735183028476991956520811823120),(11, 112073328041219202695242867797207503898221127978706146092936865217675296),(11, 25283817916179744751644352833081239542978592164495334911449498899662776720204363572223273795632),(11, 6028372809098639797528541735033333752714733567135999031538930942037124696785300694981762115402565391791522789239808076)],1058⟩⟩,
  ⟨12,4,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩,
  ⟨13,12,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 73234168738190605615104),(7, 68081792455817328),(6, 214456311417904),(6, 211107050618928)],#[(1, 0),(11, 73234168738190605615104),(11, 2752721103051871502622990849728806759948093653104),(11, 581702283634060767254744965025879779345079115614091704548367949300498592),(11, 112947690015601486231636006935246066065518513544131467021309011529573458891272338337800904868048)],1256⟩,⟨#[(11, 73234168738190605615104),(7, 70351185537678972),(7, 18368991010760736),(6, 214457122947120)],#[(1, 0),(11, 73234168738190605615104),(11, 2844109578664160497996743491930899830171022581884),(11, 540271575734759185210636838487559882726445595863019868097785169145225372),(11, 106686858452554304181097320793989238654744514006791729449196614344596541142388152188432361545932)],1292⟩⟩,
  ⟨14,6,(-2),(-16),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(10, 1049085241847109591785472),(10, 510735462799970037424128)],#[(1, 0),(10, 1049085241847109591785472),(11, 30160337692415169722467965512748878567206098616320)],24⟩,⟨#[(10, 83127732605970711368),(10, 83226917454069105480)],#[(1, 0),(10, 83127732605970711368),(11, 803873132245927100824619181877969527556425360)],816⟩⟩,
  ⟨15,8,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(8, 9029603689773200),(8, 4638708030397001936)],#[(1, 0),(8, 9029603689773200),(9, 5460510246709539030958597538697345925472)],208⟩,⟨#[(8, 6374986872380226652),(7, 61133946016508016)],#[(1, 0),(8, 6374986872380226652),(9, 16711795758984664592528174967350585579724)],200⟩⟩,
  ⟨16,8,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(10, 69351194880075436708),(10, 69351194880197055140),(10, 69351194905966875300)],#[(1, 0),(10, 69351194880075436708),(11, 669872339178505045328582546288151205712971080),(11, 101228245839525711564948628377749864006296468575797457641541012842476)],704⟩,⟨#[(9, 2366671447688302571520),(9, 3548271879670047191040),(9, 3548271879670047191040)],#[(1, 0),(9, 2366671447688302571520),(10, 892967222963460462369388823775761832173658112),(11, 3535501354736063908538892051850466166329731661064296206481279861403992064)],384⟩⟩,
  ⟨17,16,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 73234168738190605615104),(8, 63297582513840128),(1, 0)],#[(1, 0),(11, 73234168738190605615104),(11, 11067793514131943555070692157997372705588838400),(11, 1672517668174679591223111508363401700352512501125592610933690167394304)],1248⟩,⟨#[(11, 73234168738190605615104),(8, 67818911767261184),(7, 354592501278720)],#[(1, 0),(11, 73234168738190605615104),(11, 11067880668973950514027767041117148566307930112),(11, 1672530851513235196650663645540293486212979363899634050422848805076992)],1344⟩⟩,
  ⟨18,6,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(9, 2658926908849413759264)],#[(1, 0),(9, 2658926908849413759264)],(-6)⟩,⟨#[(9, 1329030264442023199200)],#[(1, 0),(9, 1329030264442023199200)],(-6)⟩⟩,
  ⟨19,18,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(10, 978633132324892262400),(8, 40691072343511040),(5, 566936207888)],#[(1, 0),(10, 978633132324892262400),(10, 1155557671716001453623018545673747661930496),(10, 27718050763281911840678501462726843625881982046753619674869366800)],990⟩,⟨#[(10, 978633132324892262400),(7, 425536972664832),(5, 566952985104)],#[(1, 0),(10, 978633132324892262400),(10, 1155493806403734767225183777418980409294848),(10, 27717975364429395289815132924916059289806790389135143062888874000)],942⟩⟩,
  ⟨20,8,(-7),(-17),#[39],{19,59},(1, 18446743523953737727),⟨#[(9, 3545235878465885012352)],#[(1, 0),(9, 3545235878465885012352)],(-8)⟩,⟨#[(12, 604832006879969496795328)],#[(1, 0),(12, 604832006879969496795328)],(-72)⟩⟩,
  ⟨21,12,3,(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(12, 65004094650393713148124987392)],#[(1, 0),(12, 65004094650393713148124987392)],(-108)⟩,⟨#[(10, 680352923012946840552000)],#[(1, 0),(10, 680352923012946840552000)],(-12)⟩⟩,
  ⟨22,10,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(7, 18014963449209888),(7, 22519372560868392)],#[(1, 0),(7, 18014963449209888),(8, 374662404472770736186930493719081032)],72⟩,⟨#[(7, 13792291172914192),(6, 212798449811496)],#[(1, 0),(7, 13792291172914192),(7, 23096728598616569102962806106168)],64⟩⟩,
  ⟨23,22,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(11, 82094373880443883929600),(9, 5772784068158718360)],#[(1, 0),(11, 82094373880443883929600),(11, 12407014922842621543524000916379485064118895000)],1432⟩,⟨#[(11, 80323486449367766974464),(9, 5772784068158717952)],#[(1, 0),(11, 80323486449367766974464),(11, 12139275312031356425455602359239289150088855552)],1432⟩⟩,
  ⟨24,8,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩,
  ⟨25,20,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(8, 22694403191623680),(8, 11551733182449598624)],#[(1, 0),(8, 22694403191623680),(9, 13651275535406039921000640752383514763424)],160⟩,⟨#[(8, 22694471911107612),(8, 10394321323827420332)],#[(1, 0),(8, 22694471911107612),(9, 12287482419414012031098207281305913274568)],172⟩⟩,
  ⟨26,12,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(7, 124820575755272),(7, 58794185306679920)],#[(1, 0),(7, 124820575755272),(8, 542688256195008078375805666767972472)],112⟩,⟨#[(7, 178151184406528),(7, 63333519028135024)],#[(1, 0),(7, 178151184406528),(8, 584634188168533938493971019877884016)],112⟩⟩,
  ⟨27,18,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(12, 340342610634921182629320)],#[(1, 0),(12, 340342610634921182629320)],0⟩,⟨#[(12, 50145073179075055379212664904)],#[(1, 0),(12, 50145073179075055379212664904)],0⟩⟩,
  ⟨28,12,0,(-2),#[27],{55},(1, 18446744073575333887),⟨#[(12, 45502458076742131849837608960)],#[(1, 0),(12, 45502458076742131849837608960)],0⟩,⟨#[(11, 261216549086031291988574256)],#[(1, 0),(11, 261216549086031291988574256)],0⟩⟩,
  ⟨29,28,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(10, 923311055377217127088),(9, 2659505621401547661600)],#[(1, 0),(10, 923311055377217127088),(11, 6588895248823580747298513058533307676659776881616)],976⟩,⟨#[(10, 923347084174269644800),(8, 10425921098298208400)],#[(1, 0),(10, 923347084174269644800),(11, 3298910301005790407049258578931113282039640326288)],976⟩⟩,
  ⟨31,30,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(10, 812522398887606681600),(9, 2733292597696385868072)],#[(1, 0),(10, 812522398887606681600),(11, 6770601241349577226381480970235868144347375419688)],880⟩,⟨#[(10, 812522398887606681600),(9, 2733292597696385868072)],#[(1, 0),(10, 812522398887606681600),(11, 6770601241349577226381480970235868144347375419688)],880⟩⟩,
  ⟨32,16,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(9, 2438579865491502825472),(9, 2438580425687312662528)],#[(1, 0),(9, 2438579865491502825472),(10, 736556783602174630004485781786346426581712896)],264⟩,⟨#[(10, 74075558936104682192),(10, 74075558936104682192)],#[(1, 0),(10, 74075558936104682192),(11, 715018494298784688742118864241588884375799200)],720⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨4,2,(-46),(-66),#[3,7,15,27,31,39,43,51,63],{11,19,23,35,47,55,59},(4, 62238247965057403618151970195183438196771537037374261614447098353576559839641),⟨#[(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0)],#[(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0),(1, 0)],0⟩,⟨#[(6, 567346891832),(6, 567346891832),(6, 567346891832),(6, 567346891832),(6, 567346891832),(6, 567346891832),(6, 567346891832),(6, 567346891832),(6, 567346891832)],#[(1, 0),(6, 567346891832),(7, 20120190567203591467738608752),(8, 11783894970133709022363298940025445471885729505448),(8, 849119119943475744705544742763801670428433245326614262841986832608),(9, 1047048458752365725263624060836557269117176247263343639742576528893670462735367857824300409112),(9, 9657317475688461171586576975460385352097699201940053028093070943630447927879494483900234145521174478542990381392),(9, 89073031956293903966277556582642319458475279820444077377950016941496307151200912781576792455759720964397351003559720182877314548104),(9, 821553712183553040901284844847000195463673366483271334146150570423475034490434517441454301916239807763605798579906544527862799717338494870741680615872),(9, 7577495535728019854718770869279673102818428210713403821647835481417342154986596012433052908383256650812387251152259353766303438920860481078658435134727369086871045136888)],240⟩⟩)
private noncomputable def test := oneRow pins free more 1 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h19 : q 19 = (7,2)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (7,6)) (h59 : q 59 = (0,0)) (h62 : q 62 = (6,7))  :
    siteScore q ≤ 137617 := by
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 1 * parityCharge 8 (bank j).d)) -
        1 * (∑ d ∈ range (64+1), parityCharge 8 d) < 1 * (4*((137617:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,19,23,29,35,41,47,53,55,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,2) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D11b52f35d6c8

namespace TileEight.Pack.Da609d3fdcb39
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 28
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,10240,13440,25454,15126,54497,(-36156),51361,36178,63272,(-45809),389760,(-51925),48264,94433,79797,(-51925),124586,(-36155),415744,(-16487),60094,(-64379),610944,41708,61892,(-90769),138503,(-38076),871808,(-29382),122211,51026,25503,62041,846720,0,41367,47585,145685,0,644096,0,111620,153818,19690,0,909440,(-35086),122491,48324,115931,0,601472,59738,183770,57555,40422,0,1110144,0,42973,563584,123679]
private noncomputable def cols : Array ℤ := #[0,361219,245410,196734,196734,246557,0,0,357279,196734,115482,79386,79386,115482,197172,368365,244185,115573,49061,20480,20480,49061,115573,246920,196981,79386,20480,4096,4096,20480,79386,197162,197473,79386,20480,4096,4096,20480,79386,197305,245929,115728,49178,20480,20480,49178,115728,0,0,200296,115728,79386,79386,115728,198244,0,0,0,0,197901,197804,247439,367904,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,some (7,2),none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,0),none,none,some (6,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 55 || !([62] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[1],#[2],#[3],#[0,4],#[5],#[1,6],#[7],#[],#[9],#[3,10],#[1,11],#[0,4,12],#[13],#[2,5,14],#[15],#[],#[3,17],#[7,18],#[19],#[],#[1,21],#[9,22],#[5,23],#[0,3,10,24],#[25],#[],#[26],#[0,4,12,27],#[7],#[13],#[1,3],#[],#[],#[15],#[9],#[0,1,4,6,16],#[],#[],#[],#[0,7,18],#[1,5,11],#[19],#[],#[],#[3],#[1,6,21],#[13],#[0,9,22],#[],#[],#[1,7],#[0,3,4,10,24],#[15],#[25],#[],#[],#[],#[26],#[],#[0,4,12,27]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨4,64,(-60),(-78),#[3,7,15,27,31,39,43,51,55,63],{11,19,23,35,47,59},(4, 69957720577508464268654158424516129469985802355145431722011108385560545856170),⟨#[(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992)],#[(1, 0),(12, 56067205149248296232576212992),(13, 35533404363809612954724434523550499270587896492970296459264),(14, 276734692141349674308051359369577165404826451404508105858624224506256928518695746684915777536),(14, 116934384503266705475896005815110115660136872262052416634059455172103134721336474845508034249558627790994872997765014061056),(14, 46322502290927664665409060030200774807345654044679464106873245956403266192610233797225222527590858667938669999560160552769141812810309859045993536258048),(15, 77474688377272666099106513021164340765836556058045754960104582087756205117739990707260219439189322346024933714510293056070620300350355833277347630031344947922281859584041250165906231407563177984),(15, 3666538228963838980885050902196465716226856192983780441251798918247349106990087759865474593617316469023162052532354388164060269887546128879538539107497864008072992043896532256534517725123067002506150334189183028954326574759936),(15, 169979967947326174712472909079475182313472647069504431507104677143192012833948682794499618723608148410607468942776534373843167339454070244852975603507453593887891208294651457277054330934476405175237129053298244934694920465692760662082684867696907358145806336),(15, 7757107971940585423549210047804774252435705253281976629620511305069984064729309464132641245297950588518704186542184241481795516752778290288129846634349017086937660940719253055684707925659694068749438146826545328249194515417739075520064220401364890874351085641916441727028463421236391641088),(15, 349628552995964899518120278235070325524833458603828293943306045254768038782657461309637268576425043959452249451689722509855641704806156843233361118900824573935470238053909698039242659589964831854614986547622115657531833561656504981352002974442963362084748917679606232989175914968235981263917514452179110845798473926639616)],12578⟩,⟨#[(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322)],#[(1, 0),(12, 1956014692619602854890322),(13, 309867225622505846665949565491009211153348185649370788),(14, 804363107240830114660568649669450722309562354028020142478605008999648090985099920024054),(14, 254912843923820487474785449639782866043640437174618269923373049034173422133480280791475540248818192658739311082646856),(14, 80785104901479000260565081565878115268372132117459006401896823106227487413080888513552787437113899916880018276049976199623898355802034619650357402),(15, 56295564986868069186315281879450594323579675572055891755204014267963029790984383018660788293083499680663482843506269055786146694116648973143944745494589099160000566470481858670065049093100),(15, 2283619415865299300119863639600136097830479036874965240798538422981416774098169859817483375883210243402804747768942594127276134066990118772842831513742595524908096904360245852615760344300737677992248501907210612073582398),(15, 92634608742863528624182830538513116869863362601783062058389939100930767543083538903490948109027515399924831204090209697067206339272313127082399259439327586343118267623850150372982347176832735683534399040245894813918693450502362549235747912449382767248),(15, 3757706155993540450874481692666240821401577881957243368092403941767741466792604569123314818098914213163997920158785576597521467966583809820245817816205344659228056183498320539298513760298642685605641638324748744501431229372257729189304090645522443649410501105408290249103076761953762),(15, 152430670852048773621062087421211125625502611122880344259097918355438788250132193732296431022874087968967130875933800314626630595868121983073276768952035159925983966463591924641589448085579532296930833494698765027661480506579795683439212105234390260442784055588881593358635767520459827493578037149839891478661001524)],12992⟩⟩,
  ⟨5,128,(-56),(-66),#[4,9,14,24,34,39,44,49,54],{19,29,59},(4, 69475253542284404761606490942861754042477961245525003913642039860212473567641),⟨#[(10, 90103775365939286562),(10, 90103775365939286562),(10, 90103775365939286562),(10, 90103775365939286562),(10, 90103775365939286562),(10, 90103775365939286562),(10, 90103775365939286562),(10, 90103775365939286562),(10, 90103775365939286562)],#[(1, 0),(10, 90103775365939286562),(11, 870579030014477484019627026351153944125748292),(11, 131558183424945130619973567006273571780828826396295057104297455044198),(12, 2667013914750940765871063312171738985750991324109868159471584207671286558623739529123807841281616008),(12, 51587551725022428924070733119703865637517289616853381246267426350176104337333577497109820917107079771566090325463639920069290),(12, 997848372017357072356227222379410607777986409114382436390845900806085118814706676568777202259063689019317447437566262288086805628193011775768072023244),(12, 19301194575875308836617979481091510673934280980254372463495121017224968016340057661025441241686627335487867371876508118762231064947551719555261933061754584276114573188680781550),(13, 13447685317223117619771385198563042359491779095032076697328434107056800097680671345838706535102257453741175814504694758549045993232621034942429870690495369185279676595587961755796585843599208451769845733759255175516432),(13, 33294856179801235461014851229404341185062088483943691056773307828343134194389480460991331841407400231383454752837087335700150291640753654386915756345961289021343601766975624943379430228483581409772476898597267990479031222311268106511040863048498)],2730⟩,⟨#[(8, 7375860759960758),(8, 7375860759960758),(8, 7375860759960758),(8, 7375860759960758),(8, 7375860759960758),(8, 7375860759960758),(8, 7375860759960758),(8, 7375860759960758),(8, 7375860759960758)],#[(1, 0),(8, 7375860759960758),(9, 4336915518525446848036391916134376812),(10, 41862111163780258039991151240344892348573579601356895300362786),(10, 49422057665499771897539154488092893145290230545856027509804557348041561857629813464),(10, 58347267158501736621848506363916110028262710609659471107240759940562979767383244544638680779991750136718),(11, 151330201973919659377226037484463640323235427571470125957503851818346921227023494910859381282597552208455436324067778069217518758576346180),(11, 22868373556721024750020397976068798670528714167273322822737389254849591272950383727279310263870845617630909451000054710733578563830392275883167203960538316342522),(11, 3455770905664059670809707755656816862270984874109440811525221952675459730720109195828647582819112757785607767163793187228935221170237965171438464609434512831686492316930927617458877872),(11, 522221334316289087015051466711596849911052493556870391322076024292963089952693438918985969218116995049751674688343740984904591588647836517715744237242386342442912286043353196188479410759672906622284948727398)],780⟩⟩,
  ⟨6,64,(-6),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(12, 17124941918444775967106094),(13, 19385489881926060919549641043353)],#[(1, 0),(12, 17124941918444775967106094),(14, 786365094342732007200073444673022226434248668144825990115938759)],4803⟩,⟨#[(9, 4620270178902343680),(14, 2947462592625274543548140501623892)],#[(1, 0),(9, 4620270178902343680),(14, 934091319905776130667860664959214959135268570657967464280040532)],9300⟩⟩,
  ⟨7,192,(-39),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(15, 34408355511575340751921013294126),(14, 78730055018953606510573608814),(17, 131148061648342138339184793132836721),(13, 14241983178635985830298664308678),(12, 53978873223470513117102816499),(15, 34918828237525722351907960194727936),(12, 27454707134335659659477077225)],#[(1, 0),(15, 34408355511575340751921013294126),(16, 11433988433168114970847573207966342203339880618114685482222897931164),(18, 65275873269227164144139276730490336111429624519241406226185440639420163661014470251359715118774996389485925223181),(18, 301263386690496658722764776324619634446483918003171338464932085666946737596177583818922646544066095429753400278756497283786092512205623166466652546698173139),(18, 38059570472250153911590687490203316167136288195339341244509096798162673384545298884254667271748168219846037882375629661784933273831304801686843895520523351698385051246400287207357222158432331718),(18, 3563719578692623674305118843912571225792635254453870546033268308025336758902219921379352937844627704922628059379098461899831266782096232464308664044867872068623992663235898164045516820255272324920639720636963191067783488983567034310),(18, 348922909063411673592130363748936815474863404573132592385850327320782695360256831478241541102760612795387963604451412918405097134395359342616944548937234191598376133986232348483850094387827091144678563967575258175918013876500648300561552507534419837243576132863730513071)],184976⟩,⟨#[(15, 33613573751539668285226951901365),(15, 730229595217649084793751060389101568),(15, 17250296475163173205527646833327),(13, 15196331005895028531321269917689),(12, 55874228069019562356703005512),(15, 33613573751539668285226951901365),(11, 232227149501829894160515451)],#[(1, 0),(15, 33613573751539668285226951901365),(16, 485324575105632147570010576175584328380474951289219126048853300844953781),(17, 5284615511267996359432940844969578884449303328259248696292324226494808205245729303849258774088588510072017914724),(17, 4709624255996340026680131664049916343335467195486781268095321586537089904197831141279697129492642419438201329580608177789681033881627791047957422941),(17, 3504578842623126312558301254451180418629349985974077858477660906437364389896484150398713957699665318666184469678902076408938045748486676106123335785977572181600669497574357197828140709),(17, 2329192155591387388955419307295203337484336820285883403133375020255068107117270474666447995017702514362370163342584886773229541048521400277851047814760464206787516613899906380584166689277898603374315832242377107991834458),(17, 1635993094454330640360130100937886976331499690410855795441808364553307739157030104442158298897965107120900939083220474052698003711859761355951291044253263862191293545758242790501409578926782859528414520646754862190043226388336113703648687076103281214238933)],107626⟩⟩,
  ⟨8,128,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(12, 5801094863579810660888550),(14, 2264489389947665644599618824044580),(13, 2309996212663601906022151970038),(15, 809470967294364512397858629885253820),(15, 418264380984281160612505237422523492),(13, 2309996212666051864219441519862)],#[(1, 0),(12, 5801094863579810660888550),(14, 717649600062047489540243568028957142802695038509060445324283914),(15, 539222184648684752023119867431789777337476631010211241618075253557865865710545073473596964073254144),(16, 20375794487572385907051334533266431347355540843976072467472016502777888766571277172718288330943883877200828488340705126442216609698329953724),(16, 144711094049610358087853806114592076328674395243583679562585251623315024733870862913644244275926928613654965760618751618762788275821016594005250547642054024098079504702425632),(17, 3384999663210460269455057250940576953295454168711003493379664972263505659086806010120229984535576229215790092980150705433805754471272201483868948484406932549520058801126870987493016919124020341306513485983930184554571542)],60172⟩,⟨#[(12, 52664131354926161652218654720),(14, 94901668085612979016569958769),(13, 13175611515527550975924709486498),(16, 266804756087586684381960220777720384382),(14, 4121373746798226097146453245406630),(12, 74543640486092634589292870118)],#[(1, 0),(12, 52664131354926161652218654720),(14, 273427097148620787528914007326814559533552818837105393074712945),(15, 536893369945420883649532406129175321115977102620131134683337816737743541706165703622351463975567635),(17, 11594855208355386751798025228767299742417417471351055159059828179517478367109382576940926808204607582482789288754887627120182457261160478509186960529),(17, 9392375329549592440421782094204009376736751587307670474209517900673718416383601262877025183853539157851004233289105107331465294809090714432916063811505425800641598029684821615845341751),(17, 6574366153562790713269103072720332372065601061410979550536518394801751991649207574709791829458326523500214822122549397433979084945365034335400597308851466472154519896426085203901521943848898240999746643059548895221154845)],86547⟩⟩,
  ⟨9,192,(-23),(-23),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(13, 1439650847244645925032961069),(13, 141216003036952244308014191),(17, 64751185159275574485181435291965851041792),(14, 4108896679373330422813370128294299)],#[(1, 0),(13, 1439650847244645925032961069),(14, 29199061974408802355790769613287450900644878706302223653020),(17, 28601367587713348541234430274490640801183567126336213141098051855054533495517284863437625819062902104997650897052),(17, 21538480429241500254315321977403633620476531559690046351803142730242527717701184895931670293896274612499965463315152456351893423108552705618663979575)],117368⟩,⟨#[(13, 1753405353734195374315610281),(14, 2998722959274474754757239408428453),(17, 142283058755019742696929004593691223),(14, 2837699439597326632329305283259849)],#[(1, 0),(13, 1753405353734195374315610281),(14, 950396553011255246351860396391162579866860735155783236666492494),(17, 2777822780503370894171742873513146552000036289624754309824601786366857298995695464670993517239806200649393848485),(17, 3593201764776709875243212573494247268019065472390117459265772712804422406932488818658355029452463562365024918523820287605336034519243412176660950638)],107419⟩⟩,
  ⟨10,128,(-14),(-24),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(13, 10013540119667187603791657234905),(11, 109725808545228760735394997),(13, 15735984058072990260991062604467)],#[(1, 0),(13, 10013540119667187603791657234905),(13, 29243235176033497659497334396231459200407650227739618825870),(14, 354114850562706947692496064645621060883721870431874053004555171608435524011150748824808485185)],12130⟩,⟨#[(13, 12724636777761156642248760668853),(13, 15141390748358642887023878702268),(13, 15892936722510005036429447108533)],#[(1, 0),(13, 12724636777761156642248760668853),(14, 1130339621491927280046326270209651513209243178456651034454153073),(15, 1179698462803110292199648021000527781845899684244521989034259723833037974712884597448752881569312550)],15275⟩⟩,
  ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 38211443697954618228317069313069),(12, 49336215864111912353808738152),(11, 109110420926053127414829),(12, 16544683469504619875881712179),(11, 112170890405780314393124083)],#[(1, 0),(15, 38211443697954618228317069313069),(16, 68761610759441957351200363045022907664352907635910017009795878505548693),(16, 357030695564682834346148686152100942045242926188173029550138894935126709750992870418212645785977236164546),(16, 2475265950928799019697330306449357470984641937790306940917829124727195936069593108764409076001749022357711316380602914122318444289819548149),(16, 15652638469799065658344515230544790500334978639095281720754067866597906353846136582324152183739010096792152336805999347846021602143323692049201911924386080051376165302902504)],39056⟩,⟨#[(15, 37416666849181245019455207506102),(12, 52100617979141032362195417733),(11, 25497955264099927414720512),(11, 211643382145391204470097272),(10, 991128658718510354865991)],#[(1, 0),(15, 37416666849181245019455207506102),(16, 72616677853834640587566535542343691938329493834328270839901952385813307),(16, 400565026963410403503584011731382474966825613816079298462968242685807382195276914871519504824958421633851),(16, 3097442272342097160270951893467036305521207859066679812375790041736517560105359600125831435819430705648556777831329328654761107917839863987),(16, 19249242570072380243896930801263083254635273559108813474965778533839685204074384199718047824814765310327738168597058729089081745775745663834114572159152279880280434034349050)],37001⟩⟩,
  ⟨12,128,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-1152)⟩,⟨#[],#[(1, 0)],(-3200)⟩⟩,
  ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2567191982370265233853143950951469),(12, 52915509539480763994350442788),(11, 115311563047570803033231),(12, 7021823672600658851846953498)],#[(1, 0),(16, 2567191982370265233853143950951469),(16, 73749908888431520349048243726413407191137919697814258114118928228027729),(16, 382931420238633521362415022898392744308112410090472782623033122432346420049783878423446541822438257529312),(16, 2252140093236469457690916495557141400389681847345742248532559562518074038635382762898884559666692542197150097472484483644875575267390594042)],41003⟩,⟨#[(16, 2516326725893888346120758034956470),(12, 76223382113087941814078820196),(12, 12644861730143928746201269),(10, 678322013851630246010430)],#[(1, 0),(16, 2516326725893888346120758034956470),(16, 106236876230648546463904810205047351211095241345732157459541332321374234),(16, 551613398749291800856151532386290679442381497422363047136309308786607521730083248115850947983863290859727),(16, 3281352311344102780307478961740926392853924619703188167420027715162598874640947796771758006980464094828368841052177758248757138982051451661)],40513⟩⟩,
  ⟨14,192,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(14, 2909403551453002479379672766859231),(13, 17741344117364368081914718846976),(13, 17741343815089096812508051668992)],#[(1, 0),(14, 2909403551453002479379672766859231),(14, 1641677657572950722969776001790467743700938304230026341426644959),(15, 1569327481925639845741674380339096284142769624377424613252799669147271134348752965458962626663909343)],9949⟩,⟨#[(15, 2852387943800858373003688202496),(15, 2852387943800858376302349013248),(15, 950854015019172768558373425408)],#[(1, 0),(15, 2852387943800858373003688202496),(16, 947839550563862885319048323636954382555781828754973476615129965056),(16, 4921464320787808166840391190106502845823851739819135429215983993953509518802433362675097998815458048)],22272⟩⟩,
  ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(13, 309560581521853855271670363),(13, 309495789755401363700544091)],#[(1, 0),(13, 309560581521853855271670363),(14, 6277868053314901644921927292454283197534214220392010982582)],4699⟩,⟨#[(13, 6331972450753961448437505305085),(12, 56664095718661060043186277019)],#[(1, 0),(13, 6331972450753961448437505305085),(14, 551020102253108437125660207702981458083681753543001755523355800)],5486⟩⟩,
  ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(15, 1267805348636386422288394765312),(15, 1267805348636386422288394765312),(15, 1267805348636386422288394765312)],#[(1, 0),(15, 1267805348636386422288394765312),(16, 421274878173347436631450630020776959058267954219076601014156036096),(16, 2187384226519114118616760369056083686251142831927580971223770703009311701251298889765674786729544704)],17408⟩,⟨#[(14, 4984963910449662835138474918543360),(15, 706170120372062338564568313761890304),(15, 706170120372062338564568313761890304)],#[(1, 0),(14, 4984963910449662835138474918543360),(16, 893384120925834929893080174700465476095150781989447124927170245094801408),(16, 7075595027867263774512763356806863311571098234666977044831098138387733323836958167822187631317125552930816)],17408⟩⟩,
  ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2567191982370265233853148245918765),(13, 2365552127953340268253611053),(11, 60756347676822874450989)],#[(1, 0),(16, 2567191982370265233853148245918765),(16, 13329662185831788547754575363230591916270279809444047180995328149594),(16, 69211563092824885654459756823050758754949141868906459038272818993434252966861922407975384872517373063)],42348⟩,⟨#[(16, 2516326725893888346120758034956470),(13, 420725809051762953843908280320),(12, 12644861522371346749149366)],#[(1, 0),(16, 2516326725893888346120758034956470),(16, 4569366062672214396049773785032180663374774506834362435746290767757494),(16, 23725505052709147643421775932356749291640146769311630513382615678851548430028383709273846689591946772844)],43103⟩⟩,
  ⟨18,192,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(14, 2920756116422057817850553076556800)],#[(1, 0),(14, 2920756116422057817850553076556800)],(-192)⟩,⟨#[(14, 1460363202023863126407436214221824)],#[(1, 0),(14, 1460363202023863126407436214221824)],(-192)⟩⟩,
  ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 34408355511575336635348401325101),(12, 15200285770008511995479085),(11, 58832767705107631533101)],#[(1, 0),(15, 34408355511575336635348401325101),(15, 1395773652268827678162932352668386805404520407447216627694667866),(15, 56619305860114540093501898028285360557643710969376666923131518107123765919560577289849742429319)],31505⟩,⟨#[(15, 33613573751539668285226951901366),(12, 3282576940511471444656685056),(10, 543307342223524804299394)],#[(1, 0),(15, 33613573751539668285226951901366),(15, 279462289796954819946443763469756885958855126868521136724180992182),(15, 42042087967381640439731872994741451043283386690195275593261668425073032167107842460736152006099768)],30106⟩⟩,
  ⟨20,256,(-7),(-17),#[39],{19,59},(1, 18446743523953737727),⟨#[(14, 3894341488562743757134070768742400)],#[(1, 0),(14, 3894341488562743757134070768742400)],(-256)⟩,⟨#[(17, 20769583580392112588383736995846144)],#[(1, 0),(17, 20769583580392112588383736995846144)],(-2304)⟩⟩,
  ⟨21,384,3,(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(17, 71459717631819476217557872637419009867776)],#[(1, 0),(17, 71459717631819476217557872637419009867776)],(-3456)⟩,⟨#[(15, 747702156600474111256012641345226752)],#[(1, 0),(15, 747702156600474111256012641345226752)],(-384)⟩⟩,
  ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 4993074339654250126239518),(12, 24758802261447165303203027998)],#[(1, 0),(12, 4993074339654250126239518),(13, 7848126158607969924120583020021852509466125372295381226300)],3102⟩,⟨#[(12, 3275779486411601616668532736),(12, 47590622627367738705367218419)],#[(1, 0),(12, 3275779486411601616668532736),(13, 16118648501361143292228589671538533531448783169915358062835)],2460⟩⟩,
  ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2810587087425941551509687346398254),(14, 210807519371213481634649375789)],#[(1, 0),(16, 2810587087425941551509687346398254),(16, 14593448253152188057225477499084611552669668160789641374742567520347)],47166⟩,⟨#[(16, 2822708221357349078804737573978294),(14, 198388675366047711083454791862)],#[(1, 0),(16, 2822708221357349078804737573978294),(16, 14656385732844086722932615103559694885793701825749693303896993235308)],45883⟩⟩,
  ⟨24,256,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-1024)⟩⟩,
  ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 354867974648379673159929954304),(13, 12870421937871856193297004581823)],#[(1, 0),(13, 354867974648379673159929954304),(14, 536464442778092083203282131810873335812431546731832846201115583)],5198⟩,⟨#[(13, 773903356298704866741583872),(13, 12806041200208738617989250683956)],#[(1, 0),(13, 773903356298704866741583872),(14, 519490123699168925781680745371455381711763102090955060100797492)],5172⟩⟩,
  ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(12, 7254788124231433256543770),(12, 29710562713736591586445339674)],#[(1, 0),(12, 7254788124231433256543770),(13, 9417951584388235308074499564795517990049450800270925009460)],3098⟩,⟨#[(12, 3257640547006902744893730816),(12, 47013781133113430876932106454)],#[(1, 0),(12, 3257640547006902744893730816),(13, 15928787450247290432210554805451015527238423961498085632214)],2430⟩⟩,
  ⟨27,576,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(17, 11683024464554946326849750915201280)],#[(1, 0),(17, 11683024464554946326849750915201280)],0⟩,⟨#[(17, 55126035509316436710585263746774298790144)],#[(1, 0),(17, 55126035509316436710585263746774298790144)],0⟩⟩,
  ⟨28,384,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(15, 62307562360453454811914621367109632),(15, 62307562360449912928962779541424128)],#[(1, 0),(15, 62307562360453454811914621367109632),(16, 82821588054520768939264134216765759584799259741487368197326078918823936)],19968⟩,⟨#[(14, 3325597127762817151110560159367583),(14, 4167634038964418531054745263541248)],#[(1, 0),(14, 3325597127762817151110560159367583),(15, 38905928698843852259036853684326634899073535783619457136983040593311)],13565⟩⟩,
  ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(16, 2080408549701007672642602951399570),(14, 3245314285975130406224999420532636)],#[(1, 0),(16, 2080408549701007672642602951399570),(16, 276084868526344877906279028771123178642409542196919852605038281444192302)],32914⟩,⟨#[(15, 31712155885539803934953407250613),(13, 13906554287154025579725732189861)],#[(1, 0),(15, 31712155885539803934953407250613),(16, 151419908797634884000666773949146975912258126057962976907381527916386138)],32272⟩⟩,
  ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(15, 28703889505969650892156397243282),(14, 3573017015458999095430421374215846)],#[(1, 0),(15, 28703889505969650892156397243282),(16, 303960614986090477382774661383921922469874434451020268557586103738593848)],30620⟩,⟨#[(15, 27909107745933982541895361364150),(14, 2999722031796207887300020530228234)],#[(1, 0),(15, 27909107745933982541895361364150),(16, 255189063166912060309044119372247544958396427907328587373286289577749696)],29978⟩⟩,
  ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 4716225384553070487156381762715648),(14, 4716225384553031215767631091990528)],#[(1, 0),(14, 4716225384553070487156381762715648),(15, 48974898383107825428893646268119346002179700937006008673408556990464)],14881⟩,⟨#[(15, 2535610697272628714617870373444),(15, 2535610695580088295196792607300)],#[(1, 0),(15, 2535610697272628714617870373444),(16, 842549756346694873080210767710614911547943588855604599572513989768)],21060⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨4,64,(-60),(-78),#[3,7,15,27,31,39,43,51,55,63],{11,19,23,35,47,59},(4, 69957720577508464268654158424516129469985802355145431722011108385560545856170),⟨#[(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992),(12, 56067205149248296232576212992)],#[(1, 0),(12, 56067205149248296232576212992),(13, 35533404363809612954724434523550499270587896492970296459264),(14, 276734692141349674308051359369577165404826451404508105858624224506256928518695746684915777536),(14, 116934384503266705475896005815110115660136872262052416634059455172103134721336474845508034249558627790994872997765014061056),(14, 46322502290927664665409060030200774807345654044679464106873245956403266192610233797225222527590858667938669999560160552769141812810309859045993536258048),(15, 77474688377272666099106513021164340765836556058045754960104582087756205117739990707260219439189322346024933714510293056070620300350355833277347630031344947922281859584041250165906231407563177984),(15, 3666538228963838980885050902196465716226856192983780441251798918247349106990087759865474593617316469023162052532354388164060269887546128879538539107497864008072992043896532256534517725123067002506150334189183028954326574759936),(15, 169979967947326174712472909079475182313472647069504431507104677143192012833948682794499618723608148410607468942776534373843167339454070244852975603507453593887891208294651457277054330934476405175237129053298244934694920465692760662082684867696907358145806336),(15, 7757107971940585423549210047804774252435705253281976629620511305069984064729309464132641245297950588518704186542184241481795516752778290288129846634349017086937660940719253055684707925659694068749438146826545328249194515417739075520064220401364890874351085641916441727028463421236391641088),(15, 349628552995964899518120278235070325524833458603828293943306045254768038782657461309637268576425043959452249451689722509855641704806156843233361118900824573935470238053909698039242659589964831854614986547622115657531833561656504981352002974442963362084748917679606232989175914968235981263917514452179110845798473926639616)],12578⟩,⟨#[(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322),(12, 1956014692619602854890322)],#[(1, 0),(12, 1956014692619602854890322),(13, 309867225622505846665949565491009211153348185649370788),(14, 804363107240830114660568649669450722309562354028020142478605008999648090985099920024054),(14, 254912843923820487474785449639782866043640437174618269923373049034173422133480280791475540248818192658739311082646856),(14, 80785104901479000260565081565878115268372132117459006401896823106227487413080888513552787437113899916880018276049976199623898355802034619650357402),(15, 56295564986868069186315281879450594323579675572055891755204014267963029790984383018660788293083499680663482843506269055786146694116648973143944745494589099160000566470481858670065049093100),(15, 2283619415865299300119863639600136097830479036874965240798538422981416774098169859817483375883210243402804747768942594127276134066990118772842831513742595524908096904360245852615760344300737677992248501907210612073582398),(15, 92634608742863528624182830538513116869863362601783062058389939100930767543083538903490948109027515399924831204090209697067206339272313127082399259439327586343118267623850150372982347176832735683534399040245894813918693450502362549235747912449382767248),(15, 3757706155993540450874481692666240821401577881957243368092403941767741466792604569123314818098914213163997920158785576597521467966583809820245817816205344659228056183498320539298513760298642685605641638324748744501431229372257729189304090645522443649410501105408290249103076761953762),(15, 152430670852048773621062087421211125625502611122880344259097918355438788250132193732296431022874087968967130875933800314626630595868121983073276768952035159925983966463591924641589448085579532296930833494698765027661480506579795683439212105234390260442784055588881593358635767520459827493578037149839891478661001524)],12992⟩⟩)
private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h19 : q 19 = (7,2)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h59 : q 59 = (0,0)) (h62 : q 62 = (6,7)) (m55 : ([62] : List ℕ).contains (ix (q 55)) = false) :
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
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,19,23,29,35,41,47,53,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,2) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e55 : i = 55
    · subst i; unfold more; rw [m55]; decide +kernel
    simp [more,e55]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Da609d3fdcb39

namespace TileEight.Pack.D927b1b981daa
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[90490,93050,93850,97274,94330,104252,81724,105033,99196,106441,79100,97440,77788,102624,114693,110091,77788,123958,81724,103936,86870,105524,74652,152736,101050,105684,110350,123148,81308,217952,83356,122283,103260,97308,106164,211680,90490,100669,102204,126775,90490,161024,90490,119285,129542,95708,90490,227360,81724,121549,102859,119947,90490,128771,105449,132502,105033,100666,90490,277536,90490,101178,140896,122742]
private noncomputable def cols : Array ℤ := #[0,602,(-28907),(-41259),(-41259),(-28907),(-981),0,(-141),(-41259),(-61626),(-70650),(-70650),(-61626),(-41131),1451,(-28907),(-61626),(-78202),(-85370),(-85370),(-78202),(-61626),(-28907),(-41259),(-70650),(-85370),(-89466),(-89466),(-85370),(-70650),(-41259),(-41259),(-70650),(-85370),(-89466),(-89466),(-85370),(-70650),(-41259),(-28907),(-61626),(-78202),(-85370),(-85370),(-78202),(-61626),0,0,(-40843),(-61626),(-70650),(-70650),(-61626),(-40992),0,0,0,0,(-41259),(-41259),(-28907),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,some (7,2),none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,some (6,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 53 || !([6] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-6),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(10, 903259057585350851584),(11, 186081252381742074576371712),(12, 42543116550863361658773865416)],#[(1, 0),(10, 903259057585350851584),(11, 28133536632789506397823275755798921366141382326272),(13, 52065261665040021338712978679038797658139281190905497035810850966896492867537747502024)],1175⟩,⟨#[(9, 3738529709084745216),(11, 170190953465258958426944550),(12, 76693331807802080015525334844)],#[(1, 0),(9, 3738529709084745216),(11, 25728165488002312349843830672107313211017211128870),(13, 77261257491131641290077958877878720323669308292316638278375445497487918286354292028258)],5233⟩⟩,
  ⟨7,48,(-39),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(13, 2035777356754251288351989760),(12, 3778607505503347697170688),(15, 7772279203968967293907660105984),(12, 49522109660751981754700425728),(10, 889694537954284706449137),(13, 2035777356754251288351989760),(11, 174113652223403820641944704)],#[(1, 0),(13, 2035777356754251288351989760),(14, 41288249221207032744783630303161108855601650237199009171712),(16, 14386296823935212701203589738724788850904877208549697540824565348200363078655989871194277969101025792),(16, 1860810224691462555690484632649686196489805989797457463881221043586910258649671872466334740377608941127455208700716618305568440717155466240),(16, 12503716152877972484242751233008642634208441209450986551643032732754402856512699809025495548089840907881853740374503223053451045338018258749669559829324271965173861595512561),(16, 64923006102684512409923086805982519377924747060935742691117586864810023539587702680762549328289838688326396999914513202185725114697812057363096222502024841192190945766343587049779306421464839915783233502961),(16, 454312500364705528885908359544433610198867535519103420318665708071541114667020973047419476971105204999622314162627056127555727264970381497617345725701452487756645196848388662366091174847082428351090569189184236340322804846885837698987230065)],47306⟩,⟨#[(13, 2035777356754251288351989760),(13, 11885675233762446128588913639424),(13, 1054380094291265889579040768),(12, 25910786376307194753016817894),(10, 876706877192782136187622),(13, 2035777356754251288351989760),(10, 454233058416588630000384)],#[(1, 0),(13, 2035777356754251288351989760),(14, 482152126937971938659767015866662223924051529178605252982849536),(15, 320421553532066405156125079965055121775320315108092250010537646729092185928612355322425179973844992),(15, 16623543584063761800242753027949133763963811444639649919172369023284280441310111987573998705117496561240687638908488471973398743270),(15, 755832405117619567609695631969087723093698515091907993710376040295552049821769736872262300307305270662863186886059961368461433212417239022910366084073218022149068),(15, 30660204878091590483663066531917989008560135678251435255557546605228218313095963473072894218815432613591324360290463519730516855907675532052472489002797400151049702982881999583247437060694182860),(15, 1313130752862986042638746268187198913548491148815702165219128437160044014116147768693867351861690481547058069498880816233890609882596602402870128797218633078468954419184908757474461500876411952095203165004302894712817332358860)],27919⟩⟩,
  ⟨8,32,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(7, 64110354562562289),(12, 56340026676756086417182949376),(11, 261231414848314624130662080),(13, 16083317041173252488168617721141),(13, 15226662633151758544900079015942),(11, 183837048627153198313618624)],#[(1, 0),(7, 64110354562562289),(12, 1132063250578587007700610441301510446941418473887567985),(13, 72145566556455741367492730601936254822288734120980152026447481448332277538263344228145),(14, 113474616873001075651744114838355214900267486601011111148298606617314303371288656019598341338795062795314971334319359501414),(15, 1911108154210201089254934769708390571126897475129965655128896962160172684475832698540890489199563774083625372796474432398442601646170488327104359638547302888914028),(15, 82941820340744933861512286819032718039440099315698029635634480338432328188917400051156658157214170084184574853162146030016743956446182463418561339614268029808010501778157417126420169018641367340)],19596⟩,⟨#[(7, 64677702833027442),(12, 4639504609483194600263552),(11, 175833447181400750063828107),(14, 3948338775663945689067234883093589),(13, 12636221699162080888653492180822),(11, 183846493355617536998696128)],#[(1, 0),(7, 64677702833027442),(12, 42752620596538838177383738877398898458116989562859506),(13, 19385343518040835197700421453363990731643516231264326837947679756718112985168688952445),(15, 37191273017948484720148926161396234337575328417331264604162665494034365804239510296883408314434124872799571246352221589020451870930),(15, 2069171370949869266562849408837504759466434263752500867931269597890658981760808978433894488981042204694997716216270096027704800778477360639883123235048722779090984),(15, 89353626151114376489365807602814696687893232578878475472005957642960713437653636756613128233670906492609493127767353666643089635637908920995438636039986519418079717353043401704702594024100607208)],24893⟩⟩,
  ⟨9,48,(-23),(-35),#[8,17,26,44,53],{35,62},(3, 4483644095974021144613933816005030429049751223087113100141),⟨#[(11, 93681343633758089619456),(12, 4758334233232624081577113797),(12, 43415881465738975472232674585),(12, 51376771208918358272004950106),(13, 11012714711098524651993466343258)],#[(1, 0),(11, 93681343633758089619456),(12, 92177955749796151722553743891233932402139006590757061),(13, 37797945934001978590221298334204792166693847975514690752634945909587180891187617361374),(14, 51911207006512261200120127752991838263019062885388248565414417556961216717795455054411601863602070437855438058594612500024),(14, 30670976532212493281238200066001900777665577132168108729623819632390289301807319343692265756272639045403587946126436847013302034586341973566834478278034)],11780⟩,⟨#[(11, 104754794397537294637056),(11, 259261719951477685178335234),(10, 816763633363599252000774),(12, 41368286854820572468644091994),(13, 11774201402912864859027408703306)],#[(1, 0),(11, 104754794397537294637056),(12, 641944020349123503291821402722594692324890588657274882),(12, 17418995325881170125514074194922773302131682794366005563971323102210329702641672),(13, 170775795927643832500844367574569406309708706569045845279935558687160125138000326720550057174531178857293953214562),(14, 29727930441012832253062545432981105757778753071805142537269739455512369520876963174020604221061641799593570937979525908738333616439220626015804332038060)],9982⟩⟩,
  ⟨10,32,(-14),(-24),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(10, 1192232670259918200096753),(9, 1180591629513504456832),(11, 205376057839355185205421391)],#[(1, 0),(10, 1192232670259918200096753),(11, 25975746248202153439936132744194601116383004036209),(12, 18067750836592104694723620827002003057199185204307915589526128133609662584195520)],2496⟩,⟨#[(10, 1192233662177735204653041),(11, 241903276145282485843918848),(11, 205457149726303212395418959)],#[(1, 0),(10, 1192233662177735204653041),(12, 976381161032953706518953838331573618023590003497440241),(12, 28723450636844561543337710735859006730954949816636203731411177458875853813582144)],3840⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2267928897664372084163862528),(10, 889853641121920451331825),(9, 7201811042475646464),(9, 2462649746451579410187),(8, 17433716671658390001)],#[(1, 0),(13, 2267928897664372084163862528),(14, 75677134025591972400762921581719436000234204139295093484946161),(14, 23983041109732011496342094981956878774174274478630012546323906004921587346193817472657785585),(14, 10293899432326663674226447372007890114258782945555691546278416166225936749538473169565995572313587494334178715207719896060),(14, 4032711566968332101356588233255641912102167799119218716714049608919455281479760920619786527030022015847936066956800748570741063935151507078288228943085)],9339⟩,⟨#[(13, 2267928897664372084163862528),(10, 876854451145371812600550),(9, 7201811042475646464),(9, 2467459590853610963211),(9, 3407765777047210877809)],#[(1, 0),(13, 2267928897664372084163862528),(14, 74572296686244278665567617851747461663738440572062634320151270),(14, 23632904180637345512155319479389534032581102593348728502999034399880878212327397637181227750),(14, 10182936610244433090870665946317227820446409578153398110825032525439474201415427561251323636239045772224011112627678741489),(14, 4406744846464247231715172809490840936270485806211486145506866641274699282387381671809524768672828130856570619400601789462473634542115888192603739145570)],9456⟩⟩,
  ⟨12,32,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 152566532298128977274166558720),(10, 1192380244212506952714225),(10, 774043412619861557919375),(9, 3052947808610115530059)],#[(1, 0),(14, 152566532298128977274166558720),(14, 101392066209680886487414951936622176345653188237863222800024561),(14, 52981490993362062550903071436921595143709686834425934786037002835815243561686656376269686400),(14, 20129476906427607428405464800163088193974923299654641454638711734569977783222440015584446792448842021817635693237484554187)],10266⟩,⟨#[(14, 152566532298128977274166558720),(10, 1179381054235958313982950),(10, 774043412619861557919375),(9, 2559873803332877549845)],#[(1, 0),(14, 152566532298128977274166558720),(14, 100287228870333192752219648206650202009157424670630763635229670),(14, 52631354064267396566716295934354250402116514949144650742712131230774534427820236540793128565),(14, 19473787503214426708575847284718265548719989765004725699686899311740880907949897784634112624735640936621190768900877731722)],10201⟩⟩,
  ⟨14,48,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(12, 44574305739991706025302163456),(12, 45812548084536985048889163776),(12, 45812245779259067503645294592)],#[(1, 0),(12, 44574305739991706025302163456),(13, 28642389911760061010695203146240909739215432207154984517632),(13, 106858884757639664479141704363133878585605815915782029460420003368543487767974317129728)],2560⟩,⟨#[(13, 174113658277297442685719232),(13, 174127827106550598306108096),(13, 174113658277297442685719232)],#[(1, 0),(13, 174113658277297442685719232),(14, 3531300779990167537055330253357780788873465633440294512000),(14, 1119113888335237633992677230643215896386663706895328168382861854006125169075533255817280)],5184⟩⟩,
  ⟨15,64,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(10, 295521435405069746694),(10, 308258063838613703503627)],#[(1, 0),(10, 295521435405069746694),(11, 5965954333294632989256079586344139275201476910353)],779⟩,⟨#[(10, 222463707249236469128380),(10, 920455924020335627218699)],#[(1, 0),(10, 222463707249236469128380),(11, 22096020278863640607912848772099239293287498093511)],967⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 77409037152932870651646208),(13, 77409037152932870651646208),(13, 17567209082008726503690496)],#[(1, 0),(13, 77409037152932870651646208),(14, 1569658586964774188310547075849298909816714543647686664704),(14, 497444662479822604633377314904588205961442125105907133809450323589201171984613279544064)],4352⟩,⟨#[(12, 76769059897525060805458526208),(12, 73674209799311610118210060288),(12, 73674209799311610118210060288)],#[(1, 0),(12, 76769059897525060805458526208),(13, 47672369084138033190728137838792386048837189930929056120832),(14, 368725519582649449052747927390467876492185512961577739426488816316593442115511468994138210304)],3968⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 152566532298128977274166558720),(11, 128673525173917905745920),(1, 0)],#[(1, 0),(14, 152566532298128977274166558720),(14, 48350772562686833478805071950191672229247275472107232018432),(14, 15322971465147142488848142852612643816789205421182169981472146897807230742321030302515200)],9886⟩,⟨#[(14, 152566532298128977274166558720),(11, 128673525173917905745920),(10, 755901049957154176000)],#[(1, 0),(14, 152566532298128977274166558720),(14, 48350772562686833478805071950191672229247275472107232018432),(14, 15322971467108660339171886311290102666053145950432143265015203386651922456102194134630400)],10541⟩⟩,
  ⟨18,48,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(12, 44571282023183813503129486848),(12, 44571282023183813503131059712)],#[(1, 0),(12, 44571282023183813503129486848),(13, 28249544141023243291258913906589309265627557920795670875136)],1488⟩,⟨#[(12, 9654420475614704872871954660),(12, 9653310448554676923637696768)],#[(1, 0),(12, 9654420475614704872871954660),(13, 6118469061098189163510871088184077818265255365716753781220)],451⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2035777356754251288351989760),(11, 86151457344260818630656),(7, 64110354564413681)],#[(1, 0),(13, 2035777356754251288351989760),(13, 5040447213283037188132231386391358407600806794025885696),(13, 1727701301916618405433563616605489126941655501450850377487435714840901372137363210353)],7871⟩,⟨#[(13, 2035777356754251288351989760),(10, 680888618009064192000),(7, 64110354562562289)],#[(1, 0),(13, 2035777356754251288351989760),(13, 5040394501445690485084531788614771864419901064056791040),(13, 1727701171408430413869271570407548264994791223415384813674264281283043288746571595889)],7294⟩⟩,
  ⟨20,64,(-7),(-17),#[39],{19,59},(1, 18446743523953737727),⟨#[(12, 59428376030911751337508080640)],#[(1, 0),(12, 59428376030911751337508080640)],(-64)⟩,⟨#[(15, 1267747319606713077633732593152)],#[(1, 0),(15, 1267747319606713077633732593152)],(-576)⟩⟩,
  ⟨21,96,3,(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(15, 1090408010797265213507022577150722048)],#[(1, 0),(15, 1090408010797265213507022577150722048)],(-864)⟩,⟨#[(13, 11409551771660361537144389374464)],#[(1, 0),(13, 11409551771660361537144389374464)],(-96)⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 209039784679001358336),(10, 755947932428587950878336)],#[(1, 0),(10, 209039784679001358336),(11, 14624176059354667721424853820341886908753397023360)],640⟩,⟨#[(10, 221721921229676675072),(10, 755947932428587950867072)],#[(1, 0),(10, 221721921229676675072),(11, 14624298713453259639852132266791990157974471312000)],640⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 171137144155371419869433292111),(12, 34964323242702477505922396160)],#[(1, 0),(14, 171137144155371419869433292111),(14, 181548878453277032302078231939943042144211957586815327041725775)],11358⟩,⟨#[(14, 171137144155371419869433282560),(12, 11859946004318806817435648)],#[(1, 0),(14, 171137144155371419869433282560),(14, 54236202007939413389674003850748287081460730096018075664384)],11358⟩⟩,
  ⟨24,64,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47269799448069058854912),(11, 193475354807939174696748288)],#[(1, 0),(11, 47269799448069058854912),(12, 479080293819443229665477572659622549831241794493875456)],1280⟩,⟨#[(11, 47269799448069058854912),(11, 193475354807939174696748288)],#[(1, 0),(11, 47269799448069058854912),(12, 479080293819443229665477572659622549831241794493875456)],1280⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 282898959442871975936),(10, 907137518914305541025536)],#[(1, 0),(10, 282898959442871975936),(11, 17549321251583860841371491930893252502171882357504)],768⟩,⟨#[(10, 295581095993547292672),(10, 907137518914305541014272)],#[(1, 0),(10, 295581095993547292672),(11, 17549443905682452759798770377343355751392956646144)],768⟩⟩,
  ⟨27,144,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(12, 2721411848532893129159595),(12, 55712742598113204476377218795)],#[(1, 0),(12, 2721411848532893129159595),(13, 17656935085354101064538871755914612367443137744444113736342)],3819⟩,⟨#[(12, 2721411854337051500425907),(12, 30450301427007522221584914649)],#[(1, 0),(12, 2721411854337051500425907),(13, 9650200995338457069728231061251083044639632759264294570892)],2265⟩⟩,
  ⟨28,96,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(12, 1814303543847736144649493),(12, 7427640678650391401828699797)],#[(1, 0),(12, 1814303543847736144649493),(13, 2354487944135517967741462043193776095714027844584387992490)],3733⟩,⟨#[(13, 12002171883593836084245452292480),(13, 12002171835737140497505350320512)],#[(1, 0),(13, 12002171883593836084245452292480),(14, 973665369440182727272419536031958917880517379517125360856597248)],5231⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(13, 1919739373014224050469860687),(12, 48287218130159161408445744497)],#[(1, 0),(13, 1919739373014224050469860687),(14, 250736570502130302771455270782419829405060620743349182900738752)],7951⟩,⟨#[(13, 1919739373014224050469855232),(11, 210622292866742150482756977)],#[(1, 0),(13, 1919739373014224050469855232),(14, 139951517292993376703646847355921048882101412348602615547823473)],7951⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(13, 1687599640614700494960062991),(12, 55716369818293866527957977521)],#[(1, 0),(13, 1687599640614700494960062991),(14, 289300729531467623658160819237949818194126198613764271654312896)],7503⟩,⟨#[(13, 1687599640614700494960058368),(12, 47998587385874073876633749937)],#[(1, 0),(13, 1687599640614700494960058368),(14, 249225266040583096354292383725101469657623753187812114115332529)],7503⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(12, 65218127524001973193892954112),(12, 65218127524939003460098981888)],#[(1, 0),(12, 65218127524001973193892954112),(13, 41333002152751493887789458577384159048682443769185413627904)],3371⟩,⟨#[(12, 2419192943356676392967904),(12, 2419192958560035987087072)],#[(1, 0),(12, 2419192943356676392967904),(13, 383230136796776267118269985957384164829088816963173824)],3808⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-6),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(10, 903259057585350851584),(11, 186081252381742074576371712),(12, 42543116550863361658773865416)],#[(1, 0),(10, 903259057585350851584),(11, 28133536632789506397823275755798921366141382326272),(13, 52065261665040021338712978679038797658139281190905497035810850966896492867537747502024)],1175⟩,⟨#[(9, 3738529709084745216),(11, 170190953465258958426944550),(12, 76693331807802080015525334844)],#[(1, 0),(9, 3738529709084745216),(11, 25728165488002312349843830672107313211017211128870),(13, 77261257491131641290077958877878720323669308292316638278375445497487918286354292028258)],5233⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h19 : q 19 = (7,2)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (h62 : q 62 = (6,7)) (m53 : ([6] : List ℕ).contains (ix (q 53)) = false) :
    siteScore q ≤ 137605 := by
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
        8 * (∑ d ∈ range (64+1), parityCharge 8 d) < 8 * (4*((137605:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,19,23,29,35,41,47,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,2) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e53 : i = 53
    · subst i; unfold more; rw [m53]; decide +kernel
    simp [more,e53]
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D927b1b981daa

namespace TileEight.Pack.D9c1f92ebc783
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[184370,189490,191090,198068,192225,212340,166872,213284,203677,217456,162022,194880,159069,201997,224739,222388,159092,202304,166886,207872,179223,212964,152812,305472,204993,212847,132600,203063,166157,435904,170253,233443,210479,197729,214530,423360,184370,205286,208926,262258,184370,322048,184370,232834,244361,195629,184370,454720,166871,236922,208926,233538,184370,300736,213378,310208,212628,204781,184370,555072,184370,205805,281792,234399]
private noncomputable def cols : Array ℤ := #[0,0,(-61877),(-86577),(-86572),0,0,0,(-4789),(-86580),(-126778),(-144820),(-144820),(-126699),(-86099),(-2736),(-61725),(-126644),(-159969),(-174130),(-174130),(-159969),(-126600),(-61593),(-86353),(-144820),(-174130),(-182322),(-182322),(-174130),(-144790),(-86221),(-86182),(-144705),(-174130),(-182322),(-182322),(-174130),(-144676),(-86050),(-60385),(-126399),(-159794),(-174130),(-174130),(-159741),(-125917),0,0,(-83425),(-126323),(-144676),(-144670),(-126244),(-85439),0,0,0,(-60385),(-85540),(-85796),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,some (0,5),none,some (7,5),none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (0,1),none,none,none,some (0,0),none,none,some (6,7),none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,false,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[],#[13],#[],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,32,(-6),(-4),#[5],{11,17,23,29,35,41,47,53,59},(1, 18446744073709551583),⟨#[(12, 39619522013652273785932350592)],#[(1, 0),(12, 39619522013652273785932350592)],0⟩,⟨#[(12, 61906674699135628069610979840)],#[(1, 0),(12, 61906674699135628069610979840)],0⟩⟩,
  ⟨7,96,(-39),(-47),#[6,13,20,27,34,48],{41,55,62},(3, 5380372916045704068256906679127931908412667429806070263222),⟨#[(14, 262323910243527461357687653127),(13, 885646616530772982364149075),(16, 1074512276901443048504523717199179),(15, 1276042803063025468380694653697064960),(12, 36973645596753088883624209023),(14, 262343254237232920539940782856)],#[(1, 0),(14, 262323910243527461357687653127),(15, 681015486224294372538266444259381685575798039901681060896905306),(17, 30375881672344441430272290307644326914256438088017723962035850616844123528861937749883383961596436969872805),(17, 6137424662837533084988864506618943897475143179231868431128010394209799666500252459205773087121717108499030029933108138278909573740713619140697054629),(17, 4326824115419348428046953782522177965319395158547080603916279782898368761101598713223195356958143398748549236754809476531555762044298061479228539638220188854106079179788762131914614820),(17, 2875667873526356434708504821178232746389351094703034412002640615605060186389259154918070776690936594452548200978112887970501420674765175302981798982969465462115659067520537664876498862236477787730485013226272382211648300)],118986⟩,⟨#[(14, 257526596244495340940735004803),(14, 4947942401169219408666995531890688),(14, 2057522729827891765125345679940064),(15, 1249799661279951073093304701706835898),(12, 38654926123769725105998387282),(14, 257545940238200795724941607044)],#[(1, 0),(14, 257526596244495340940735004803),(15, 25691069714578219069285394174991321652454127863221769109699170369667),(16, 3094283012726227712418275749562110234796833062151277668976227135941000814105530179096904994221155569048163),(17, 10323916147684177615815818685449558703289162363973382299414127935220679898072400751731012382139336512648575242871251421141439971851090903308468105757),(17, 7120506539830540919976028485280002655493303782936835791603265037927904828029892243616461722311252898382244730051575629023707410110282898932103469787476578309658388994335727814513670767),(17, 4732388319180414478050424564546696951623647796911198655856780403344170455984812959853691578992438047352947356646420737033166870156614657164611544601066366858050394415395165942293068534513964200112330365402618495852493555)],88815⟩⟩,
  ⟨8,64,(-42),(-38),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(11, 38685628182746662554656013),(13, 10350364838889711782779175305314),(12, 23198905972899022446407763184),(14, 3102574848679522690682152486986096),(11, 36606780177356516363893043)],#[(1, 0),(11, 38685628182746662554656013),(13, 27195729129722458526363773667224049699441470268144087049583),(14, 179366096973607511962867515093821109194934840607405116922398556115875827947374569152167463519),(15, 41767340745536888278969879066407790511411895400180244325998477623312371325347805269102331410380913503233348469256131131309102738383),(15, 1720865933849701058430571953012717020479993597057398712916078047356189624733383578664324672893198179517879616469128024548027947166413940670181629735215794625293570)],19728⟩,⟨#[(9, 2078050957653501070181),(13, 1190330203145779681027989124),(14, 5058863518434654380557530956971657),(15, 965714605711702324540426391496571860),(14, 5058863518434654384674102491365001)],#[(1, 0),(9, 2078050957653501070181),(13, 1382361487159686129994092812934232090520006409843694714857),(15, 1080516688797412008809987068759278662384215261161847604815376612465277471368177140614261990779084402),(16, 29068948332786267790701673372191965298298496844194383699041048069800418620109769697854300867381872007916279901377947572036226835915248933446),(16, 211175516537538178432019135394732579157553110674938725819661978817090224730373487841123433711986064949783742601872551030484145835989428705089451199535370099981202174264727759)],63589⟩⟩,
  ⟨9,96,(-23),(-13),#[8,26,44],{17,35,53,62},(2, 340282366920628978453544255163788492799),⟨#[(12, 35870001386455737165174009856),(16, 285352214658597526460122006946746400768),(13, 10919480249019962231120015142913)],#[(1, 0),(12, 35870001386455737165174009856),(16, 1531617911998695880619146445514883116701902368193569332760411410434031616),(16, 8569953937355821880502838219564969363440305508234597060688358613985462675511421131851349163394431069720577)],60670⟩,⟨#[(12, 8204245131905850340454532),(16, 1389209899381574765373604399193604),(15, 892735318165687649303189116366212825)],#[(1, 0),(12, 8204245131905850340454532),(16, 7213190196404434633358791110027486488537745191608062261902386896520),(17, 6460635639840180557875826510439310940844616594183014782871559312222242999347429669483127293793507708568354221409)],63814⟩⟩,
  ⟨10,64,(-14),(-18),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(12, 41568555408359321290987236467),(11, 906915731131274747223059),(12, 28052718688549427404347046327)],#[(1, 0),(12, 41568555408359321290987236467),(13, 13211722076172239449872430855464013543569213290577579266182),(13, 54720122241190119012572329793222927258154003155201290243821101322700224088690236308029)],5680⟩,⟨#[(12, 5523105110970845598653411744),(12, 41112304171687196208526262354),(14, 4050993416852886076020610591076496)],#[(1, 0),(12, 5523105110970845598653411744),(13, 14776495980021843547702557927239197637152593348598938477042),(15, 1014094700036772275703397436845073915511908577374623551043945292253750748811000150487746313446797954)],14636⟩⟩,
  ⟨11,160,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(14, 292036645955044236870090474247),(12, 34109610605051057604276398478),(10, 363610909317316479752),(11, 119439716417455859390041536),(11, 146957831359722560280573634)],#[(1, 0),(14, 292036645955044236870090474247),(15, 2901871216360768452629147893659900527245254993844380496683399548053),(15, 117713881254552644408109054983014729989731268564295015762037255520851740660136510683978976931778461),(15, 6914178938600284089318484171733909084973499717298223847658557454165253848878631713384314784310439476221852377947138461900771333469),(15, 387237010018375523109305791965628096469783384587754969212292533295001694878619019925322179738180606095184454715342232198201530804216026792182076105356864361045023)],20609⟩,⟨#[(14, 287239307163588081381863309443),(12, 54462529433517550909365349251),(9, 5253245915885933188),(14, 2929402410099661857820840015455391),(11, 153733910750425668433210493)],#[(1, 0),(14, 287239307163588081381863309443),(15, 4632982386176415436597555922566563283954341723517022408320023071750),(15, 187936092885867986120332944835171767585666913433077185721817680335897305432628834067414057242266762),(15, 32651492170078975283892008367758402388905760531778296006445985329316033904660543443133626518546504597251198896217996789284249710889),(15, 1436209273292781347982656995196186796604809010721611858894589350759024501704866145121882827911563914241820194261194207061467973939135548297181150670926799507109286)],28633⟩⟩,
  ⟨12,64,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-576)⟩,⟨#[],#[(1, 0)],(-1600)⟩⟩,
  ⟨13,192,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(15, 19647975553030860231073671381773),(12, 48581661591861621089451469817),(10, 370535143116380054280),(11, 119445324225401367768264000)],#[(1, 0),(15, 19647975553030860231073671381773),(15, 4132785058277520773491783047266558292311921416750049662244753772294),(15, 167645678711672840531044291061894481112327491037883687522106941103149306683911028388309500789527054),(15, 8939653275144053533691276142338289703418067370879548080366083934510149551983992414596114201671429246623347601864755297442756826958)],21186⟩,⟨#[(14, 301012792740983198431397396612),(12, 62299065098405418392039079139),(10, 892078720737394643076),(14, 3172798752983765608476797806946154)],#[(1, 0),(14, 301012792740983198431397396612),(15, 5299467826513958916385703193924385025820614983604298545240855612775),(15, 214971954277833988528315389220471820474331414868118339828793889049401204597332298943250086400298475),(15, 35827762733458150136908050070898237478853417949835034690223902450975395791887630703218714746075952075939652876644281369431409177941)],30490⟩⟩,
  ⟨14,96,(-16),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(13, 12546467637735235469756386509184),(13, 12546467707612893633253025513856)],#[(1, 0),(13, 12546467637735235469756386509184),(14, 1017849446327668725040178850578347293118135491983655877358912256)],5067⟩,⟨#[(14, 7429453873496394651131723136),(14, 37140921510710232220591734144)],#[(1, 0),(14, 7429453873496394651131723136),(15, 96419813686903633850994636164365930793359618414178965540338432)],1920⟩⟩,
  ⟨15,128,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(12, 42122002593362456263324892040),(12, 13753679874937917960156665869)],#[(1, 0),(12, 42122002593362456263324892040),(13, 17705932933984498790886759166473847203329697237576973980565)],4238⟩,⟨#[(14, 1996681458602946253209729838014526),(12, 35358665724305785607481487046)],#[(1, 0),(14, 1996681458602946253209729838014526),(14, 816377492974429008258182878637460436883264304615855477284220676)],10082⟩⟩,
  ⟨16,128,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(13, 154818076215625079776941511),(14, 18107791712074841641196331944),(14, 18107791698672129150141735848)],#[(1, 0),(13, 154818076215625079776941511),(15, 47006726263114805850272125894589363448498087715346152822421871),(15, 1906819353194860758312749843469070296337355299658550289129209796287559932410808849097390054679)],9552⟩,⟨#[(14, 3110023935474495855690668355962965),(13, 19016616083506010627756160712704),(13, 19016616083506010627756160712704)],#[(1, 0),(14, 3110023935474495855690668355962965),(15, 28785612553019758528325557667632261261713900878676512552722551703637),(15, 1680335702519489604762008098702513274769213673522677789005702023864755628877741709393231833314527317)],9813⟩⟩,
  ⟨17,256,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(15, 19649213493070144802108012495629),(12, 16900841058256668990378760),(10, 370535142016868426504)],#[(1, 0),(15, 19649213493070144802108012495629),(15, 797071077936969239685139508941239340287756471326971353084200469),(15, 32333044171883562151059624723246503936194233664006745578981992361418364525146896249720847468829)],20828⟩,⟨#[(14, 301012765585718496106821288068),(12, 15460079930320651006607492),(10, 892078720737394643076)],#[(1, 0),(14, 301012765585718496106821288068),(15, 781452704771486656368505418158781935405762822833058003608207624),(15, 31699487688168610735376358767373964896617200185590324086269845477486976575372810217202875040140)],20174⟩⟩,
  ⟨18,96,(-7),1,#[],{17,35,53},(1, 0),⟨#[],#[(1, 0)],(-4704)⟩,⟨#[],#[(1, 0)],(-96)⟩⟩,
  ⟨19,288,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(14, 262343268407358722140656632583),(11, 113395104633681252072461),(11, 65934861437575117205122236)],#[(1, 0),(14, 262343268407358722140656632583),(14, 83140467280004274818559237265009650742128331648240655484692),(15, 29131338759726412730034620416380828332656427803984669401673402716584814372943887470996950692432848)],16126⟩,⟨#[(14, 256443325512431280824267014276),(11, 71536446480850748586116),(10, 866211832725346679828321)],#[(1, 0),(14, 256443325512431280824267014276),(14, 81270496445660735217828328562509963678532613784578507702536),(14, 23357607378071880313690199338521185179574705505891551444796521342869480215249670235869463657)],14858⟩⟩,
  ⟨20,128,(-7),(-11),#[39],{19,59},(1, 18446743523953737727),⟨#[(13, 15212735695547148716192519165952)],#[(1, 0),(13, 15212735695547148716192519165952)],(-128)⟩,⟨#[(14, 324518553658500527271899176123392)],#[(1, 0),(14, 324518553658500527271899176123392)],(-128)⟩⟩,
  ⟨21,192,3,(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(16, 279141164902326722741645274474350641152)],#[(1, 0),(16, 279141164902326722741645274474350641152)],(-1728)⟩,⟨#[(14, 2920756116422057817850553076556800)],#[(1, 0),(14, 2920756116422057817850553076556800)],(-192)⟩⟩,
  ⟨22,160,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(11, 47236869075604006766721),(11, 146909007417738242275830861)],#[(1, 0),(11, 47236869075604006766721),(12, 363815651559453411417686708395807482064709942678709454)],1101⟩,⟨#[(11, 17943295299891752075264),(11, 193475354808590149561081088)],#[(1, 0),(11, 17943295299891752075264),(12, 479044009837944703579176610650125585944066510032471296)],1280⟩⟩,
  ⟨23,352,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(15, 22043486246619782090187906941709),(13, 14227718119628043802018455764992)],#[(1, 0),(15, 22043486246619782090187906941709),(15, 9456251931020503097574643947440202434330970306836313837769149317901)],22288⟩,⟨#[(15, 21658475144795645868085394178180),(13, 1453556554672118208344678532)],#[(1, 0),(15, 21658475144795645868085394178180),(15, 878577340774261901329260713628523600610981091872427405628702984)],22334⟩⟩,
  ⟨24,128,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-512)⟩⟩,
  ⟨25,320,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(12, 6047319612298339734548935),(12, 49523646200565663031809047495)],#[(1, 0),(12, 6047319612298339734548935),(13, 15695628214609484897731704755363163531675744480465037413774)],3015⟩,⟨#[(12, 6047695483279387254464994),(12, 49523646200601126193798314978)],#[(1, 0),(12, 6047695483279387254464994),(13, 15695628244388316548193072615812971470537328699125356072388)],3042⟩⟩,
  ⟨26,192,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(11, 56698185637230226229529),(11, 212818195587120361430109849)],#[(1, 0),(11, 56698185637230226229529),(12, 526994156231539631408726572090612632724108440440088498)],1689⟩,⟨#[(11, 36478607625695121745973),(11, 232170425765598064598466101)],#[(1, 0),(11, 36478607625695121745973),(12, 574871307331815954641724855285945165178307219337684586)],1589⟩⟩,
  ⟨27,288,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(16, 91276414137870331945688814902400)],#[(1, 0),(16, 91276414137870331945688814902400)],0⟩,⟨#[(16, 215337217110519894187615880640485917824)],#[(1, 0),(16, 215337217110519894187615880640485917824)],0⟩⟩,
  ⟨28,192,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(16, 60850942758580221297125876601600)],#[(1, 0),(16, 60850942758580221297125876601600)],0⟩,⟨#[(15, 31153781180226727460003805048892416)],#[(1, 0),(15, 31153781180226727460003805048892416)],0⟩⟩,
  ⟨29,448,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 247489172237162118094067598088),(13, 12164942156502031719062954372415)],#[(1, 0),(14, 247489172237162118094067598088),(15, 8085253109125619523920358463184090867376411841968017347088755429447)],16065⟩,⟨#[(14, 241589040447575362136555765892),(12, 56611839550220621909821053938)],#[(1, 0),(14, 241589040447575362136555765892),(15, 4815520453000994166046592849182593903264940975815218094442415950966)],15646⟩⟩,
  ⟨31,480,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 217776948956743476220019344136),(13, 14066611480142467214704061773247)],#[(1, 0),(14, 217776948956743476220019344136),(15, 9348962041654440415881190996445673534282558185901405053906948954311)],15169⟩,⟨#[(14, 211876973005250654836513947780),(13, 12633078734900915013806844458581)],#[(1, 0),(14, 211876973005250654836513947780),(15, 8396170509872129545016234271167761130794614889957686960563064542937)],14750⟩⟩,
  ⟨32,256,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(13, 19068545503158959340996844847104),(13, 19068545503154648870037137391616)],#[(1, 0),(13, 19068545503158959340996844847104),(14, 1546962309619518418495408526069675224316840183881308223502811136)],7701⟩,⟨#[(14, 19809079708551116527232198102),(14, 19809080889210678267415471574)],#[(1, 0),(14, 19809079708551116527232198102),(15, 51425156095869373557623248956155645751419998648215176899611564)],9686⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,32,(-6),(-4),#[5],{11,17,23,29,35,41,47,53,59},(1, 18446744073709551583),⟨#[(12, 39619522013652273785932350592)],#[(1, 0),(12, 39619522013652273785932350592)],0⟩,⟨#[(12, 61906674699135628069610979840)],#[(1, 0),(12, 61906674699135628069610979840)],0⟩⟩)
private noncomputable def test := oneRow pins free more 16 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h17 : q 17 = (0,5)) (h19 : q 19 = (7,5)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0)) (h62 : q 62 = (6,7))  :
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
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,17,19,23,29,35,41,47,53,55,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h17]; exact Option.some.inj ((show seat pins 17 = some (0,5) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 16 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D9c1f92ebc783

namespace TileEight.Pack.Dd3c070746725
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[11608,11928,12028,12456,12088,13288,10472,13376,12748,13612,10160,12180,9980,12924,14596,14224,9980,14996,10472,12992,11192,13488,9588,19092,12876,13512,8772,13688,10396,27244,10768,15576,13212,12412,13572,26460,11608,12840,13088,17032,11608,20128,11608,15172,16448,12264,11608,28420,10472,15392,13040,15272,11608,18796,13500,19388,13388,12856,11608,34692,11608,12992,17612,15576]
private noncomputable def cols : Array ℤ := #[0,0,(-3956),(-5456),(-5456),(-3952),0,0,(-448),(-5456),(-7992),(-9128),(-9128),(-7992),(-5444),(-232),(-3912),(-7992),(-10072),(-10968),(-10968),(-10072),(-7992),(-3800),(-5456),(-9128),(-10968),(-11480),(-11480),(-10968),(-9128),(-5456),(-5456),(-9128),(-10968),(-11480),(-11480),(-10968),(-9128),(-5456),(-3912),(-7992),(-10072),(-10968),(-10968),(-10072),(-7992),0,0,(-5340),(-7992),(-9128),(-9128),(-7992),(-5360),0,0,0,(-3772),(-5412),(-5412),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,some (7,5),none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (0,1),none,none,none,some (0,0),none,none,some (6,7),none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,false,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 17 || !([5] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,2,(-6),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(8, 39481556733279276),(8, 10979837601888337920)],#[(1, 0),(8, 39481556733279276),(9, 12979323490934920193737393953928993863724)],68⟩,⟨#[(5, 9152774400),(10, 940631762970132968252188)],#[(1, 0),(5, 9152774400),(10, 1110557502117510152413644744144127586315571996)],796⟩⟩,
  ⟨7,6,(-39),(-47),#[6,13,20,27,34,48],{41,55,62},(3, 5380372916045704068256906679127931908412667429806070263222),⟨#[(10, 1020178878508496179244),(9, 13229592054084),(12, 3439589727018638826327372),(11, 163274643883310383577956396),(7, 36310301213210220),(10, 1020178878508496179244)],#[(1, 0),(10, 1020178878508496179244),(11, 9861744683020817571779104628517496518418481520),(13, 1638127939601677619143651244706310212995257042354778829029292935717336146698604220),(13, 40591826200479095804335372263819301363809836401418105501944151797575093907508311664455756313987873925623387131624),(13, 106455483599463009926310422067895029493498035107985602814512885743444512796489811903988578945999524062424613057801428244279475398529000902484),(13, 263571011634036324075437756906756444875806771324242907307648895615660414665418243909249746128732030889725331474886244507986264870225396572223207905673115529444454895488)],6678⟩,⟨#[(10, 969400744284091392000),(10, 1030482002660999332892672),(10, 415759533186969096304),(11, 270329248746635756109300112),(7, 43065691997218380),(10, 969400744284091392000)],#[(1, 0),(10, 969400744284091392000),(11, 19932058572091589218542767418624956224090620444672),(12, 6313694599631276917844876578615136000631050941508256973940306536420298093985904),(13, 99970028974802138938695124051365004817429318625182625036865394413974160812109403663797961041734381860857271878144),(13, 254585353529161404807273915115842372375080627126764719156596017852739247375784298883945481292112048682547808119081194725992498445545108570700),(13, 630322806746536134889404396325383995735361087846779468717706674542660933351929219526594820339050221630265320519377067457473582538289164608139111165548225085551588573772)],5102⟩⟩,
  ⟨8,4,(-42),(-38),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(7, 142408399201324),(9, 2144299752618519967744),(8, 4556651878719688),(10, 698910658462359971742472),(8, 4556651743979720)],#[(1, 0),(7, 142408399201324),(9, 19780332868630767562401905511224084303916),(10, 382181728817955700319406853239218143932665688370274034741466644724),(11, 429918588312742842018808978460477691360826841934046505393094422736056981448653360996540087346172),(11, 64967460217943371943685204171832362032504807332767368451403073422053411293742085547573844047844915557572181113539355844)],1280⟩,⟨#[(6, 576139133440),(9, 1588665437633325472),(8, 10416998012628762808),(10, 869709048307888421097804),(8, 10416998083093070000)],#[(1, 0),(6, 576139133440),(9, 14652852373578372807599751953809363360),(10, 237325843187862852813588844470844511359210133399740404032426574424),(11, 459150067520312940494282733859224179223145059704199762414361850285273527992755092984927417623460),(11, 80738117861414064880350961252038663673038797193357828237909544677582444843380019450434119585986183415892988566012355668)],1508⟩⟩,
  ⟨9,6,(-23),(-23),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(8, 46289905205421100),(8, 13709452879127732),(12, 58661957635634033478236520448),(9, 3101794570656402206912)],#[(1, 0),(8, 46289905205421100),(9, 27318190299670430661323669609623236832),(12, 21948249153375144913485563882287864651628187632451339996085449315040586609737952),(12, 471587007005808802184584930994892776381466070289129322499974929552197770425438770517135057893907973292448)],3610⟩,⟨#[(8, 45159417535045632),(8, 15610734667929760768),(12, 4553713121648903081658840),(9, 2767743447923329859996)],#[(1, 0),(8, 45159417535045632),(9, 18437828149436670113908006496021702066176),(12, 1565278683216995084315841918047009496854158698942875085585174869557938066262488),(12, 72282362197861929578890604547285281297309540202576351807862872374096886666266946426819098006184276347764)],3302⟩⟩,
  ⟨10,4,(-14),(-18),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(8, 7808116509338802328),(6, 3840),(8, 13835251707316040940)],#[(1, 0),(8, 7808116509338802328),(8, 562967164826706432015587159227815064),(9, 235851963700827997191633102835603479677741123079956236304772)],388⟩,⟨#[(8, 9548757558152420444),(9, 2550126979552792018944),(8, 17929032426713824460)],#[(1, 0),(8, 9548757558152420444),(9, 34776715612081172987767300112810492606556),(10, 1080506127428047486276901962156880026762589158701552090402718523688)],556⟩⟩,
  ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(10, 1131003581404525056044),(7, 61204206538731100),(6, 4188343095084),(7, 42786828361859148),(6, 749734700)],#[(1, 0),(10, 1131003581404525056044),(11, 2478421719180283755532154962672356874318881325192),(11, 374528524093950893126940745098567724227733442349273736028186123016790196),(11, 96249083621013645261157286161452203415732380583405748227937510672279103041185832987036888678656),(11, 14544750287961362718760195839231064178493429106895826498772765118566841254111468936330943308725340756923309586890793260)],1290⟩,⟨#[(10, 1080207432781594009600),(6, 160804188981540),(5, 26575135488),(5, 988647813916),(4, 3222061260)],#[(1, 0),(10, 1080207432781594009600),(10, 51501009100293333442756398900397487479009316),(10, 60801672393316771799385309054839905150616365511466853762897752100),(11, 33629554311222134247086174818494461868806458173344675730305766320667676905335186403020880429120),(11, 6028064680164924252340820528110225262146651433274840996532585428583040597020745103779153160867131451909423937334779980)],1042⟩⟩,
  ⟨12,4,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩,
  ⟨13,12,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 75891797555125550063660),(8, 9548788465408181380),(7, 13829932133262404),(6, 211158453911600)],#[(1, 0),(11, 75891797555125550063660),(11, 3027288139400706555618449837751012855198123311280),(11, 540332265248311813519466259887423579090951760963898747901396759674773748),(11, 106696029592543507221532616346243454985537015390629553224714866748300131752089480430290966405412)],1328⟩,⟨#[(11, 72643584556649506848768),(7, 43118605985916492),(7, 38582000458736196),(6, 211157839446064)],#[(1, 0),(11, 72643584556649506848768),(11, 1747358624758477427539667105191134195794388787276),(11, 498827381238304998864346186767565521591660327858376950505570384549724304),(11, 100423988852567556570549080579210654349980512725592111341384340249892504088014105985275534819520)],1224⟩⟩,
  ⟨14,6,(-16),(-26),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(9, 2882018920398449541144),(9, 2882021452023972495384)],#[(1, 0),(9, 2882018920398449541144),(10, 870481044861886952201346609593113544189042736)],312⟩,⟨#[(10, 27778440357439218648),(10, 138512947870670996440)],#[(1, 0),(10, 27778440357439218648),(11, 1338829297148190016841789289169296763603208112)],120⟩⟩,
  ⟨15,8,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(8, 9078257882264636),(8, 20332289753652412)],#[(1, 0),(8, 9078257882264636),(9, 11996903591456808847175727364048052472)],188⟩,⟨#[(7, 143655098000424),(7, 45248202026852984)],#[(1, 0),(7, 143655098000424),(8, 417668432878690795791988547971498144)],120⟩⟩,
  ⟨16,8,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(9, 580975381499281888),(9, 580975381499281888),(9, 580975381499281888)],#[(1, 0),(9, 580975381499281888),(10, 43726492166169707295193650009065808298944),(11, 54025269953742153890534559650803853394473711187921652465692465300896)],480⟩,⟨#[(9, 3843850447072083853312),(9, 4434148509230603190272),(9, 4434148508131091562496)],#[(1, 0),(9, 3843850447072083853312),(10, 1250018768781089093712755418752281761896497152),(11, 4750667149395521276202018563825052041069538271305181344352833066093314048)],480⟩⟩,
  ⟨17,16,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 75891797555125550063660),(9, 4692908349578151980),(7, 514190508636716)],#[(1, 0),(11, 75891797555125550063660),(11, 11469599124494526086925172060944034585932562520),(11, 1733236842619559631557980547386551678061914926976742362642176809296004)],1436⟩,⟨#[(11, 72643584556649506848768),(8, 61036951844214784),(7, 319152729498624)],#[(1, 0),(11, 72643584556649506848768),(11, 10978503378495814103547474401787003398845808640),(11, 1659024534029512084587031406853622571955423471600533503469409070399488)],1304⟩⟩,
  ⟨18,6,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(9, 2658926908849413759264)],#[(1, 0),(9, 2658926908849413759264)],(-6)⟩,⟨#[(9, 1329030264442023199200)],#[(1, 0),(9, 1329030264442023199200)],(-6)⟩⟩,
  ⟨19,18,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(10, 1020178878508496179244),(7, 514190508636716),(6, 3045881727788)],#[(1, 0),(10, 1020178878508496179244),(10, 1204568976771327706761383617186383493234776),(11, 1490360225254453491573623035854982002231306861073064641168090230317188)],1026⟩,⟨#[(10, 969400744284091392000),(8, 38430440868579328),(5, 850429477656)],#[(1, 0),(10, 969400744284091392000),(10, 1144647347537109193992912302151008661610496),(10, 40882074655376140752774360166883850276398003695552512479661490200)],982⟩⟩,
  ⟨20,8,(-7),(-11),#[39],{19,59},(1, 18446743523953737727),⟨#[(9, 3545235878465885012352)],#[(1, 0),(9, 3545235878465885012352)],(-8)⟩,⟨#[(10, 75557863796489629336512)],#[(1, 0),(10, 75557863796489629336512)],(-8)⟩⟩,
  ⟨21,12,3,(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(12, 65004094650393713148124987392)],#[(1, 0),(12, 65004094650393713148124987392)],(-108)⟩,⟨#[(10, 680352923012946840552000)],#[(1, 0),(10, 680352923012946840552000)],(-12)⟩⟩,
  ⟨22,10,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(7, 72326436958780),(7, 36135724525434492)],#[(1, 0),(7, 72326436958780),(8, 333939157505260216431580398639702200)],124⟩,⟨#[(7, 124541335114752),(7, 45213292524345936)],#[(1, 0),(7, 124541335114752),(8, 417583806011080908348052446901729360)],80⟩⟩,
  ⟨23,22,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(11, 84752002697378828378156),(9, 3694977201596184817664)],#[(1, 0),(11, 84752002697378828378156),(11, 9151654921769513282715781367978085281854793179180)],1460⟩,⟨#[(11, 81503789698902785114112),(9, 5628386854274494464)],#[(1, 0),(11, 81503789698902785114112),(11, 12317724787206492092000783158149953980310077440)],1416⟩⟩,
  ⟨24,8,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩,
  ⟨25,20,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(8, 22743074636332076),(8, 11551733147687211212)],#[(1, 0),(8, 22743074636332076),(9, 13651289857387000775242134077153107677432)],204⟩,⟨#[(8, 22742884919573548),(8, 11551733337403969740)],#[(1, 0),(8, 22742884919573548),(9, 13651289829444218208492530509100513136888)],204⟩⟩,
  ⟨26,12,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(8, 3444256821239856),(8, 6352380050967395464)],#[(1, 0),(8, 3444256821239856),(9, 7502875593208510640997474452605625290936)],136⟩,⟨#[(7, 124682028980224),(7, 54255951037669984)],#[(1, 0),(7, 124682028980224),(8, 500986667568926544320559924638683232)],96⟩⟩,
  ⟨27,18,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(12, 340342610634921182629320)],#[(1, 0),(12, 340342610634921182629320)],0⟩,⟨#[(12, 50145073179075055379212664904)],#[(1, 0),(12, 50145073179075055379212664904)],0⟩⟩,
  ⟨28,12,(-14),(-12),#[27],{55},(1, 18446744073575333887),⟨#[(12, 226895073756614121752880)],#[(1, 0),(12, 226895073756614121752880)],0⟩,⟨#[(11, 7253556650451445754463936)],#[(1, 0),(11, 7253556650451445754463936)],0⟩⟩,
  ⟨29,28,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(11, 61720086138885234106412),(9, 3103092170299032060104)],#[(1, 0),(11, 61720086138885234106412),(11, 7685958827147542779519754513455590238716199723252)],1060⟩,⟨#[(10, 914114748961566515200),(8, 14474692347678482632)],#[(1, 0),(10, 914114748961566515200),(11, 4578259713147279052229174837829891437440997982408)],1016⟩⟩,
  ⟨31,30,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(10, 737492470363320096579584),(9, 2881154780662216098056)],#[(1, 0),(10, 737492470363320096579584),(11, 21385706904815520575464253550094857400588515016968)],888⟩,⟨#[(10, 803299035655443243008),(9, 2438432922893186859272)],#[(1, 0),(10, 803299035655443243008),(11, 6039404233491749203858693386741847415647618597128)],888⟩⟩,
  ⟨32,16,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(9, 3769343737611444846592),(9, 3769344019637253210112)],#[(1, 0),(9, 3769343737611444846592),(10, 1138362543025464012145297360865248599284449280)],408⟩,⟨#[(10, 73989907001788363408),(10, 73989906890119213712)],#[(1, 0),(10, 73989907001788363408),(11, 714604508768082646929115935066135068380849440)],656⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,2,(-6),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(8, 39481556733279276),(8, 10979837601888337920)],#[(1, 0),(8, 39481556733279276),(9, 12979323490934920193737393953928993863724)],68⟩,⟨#[(5, 9152774400),(10, 940631762970132968252188)],#[(1, 0),(5, 9152774400),(10, 1110557502117510152413644744144127586315571996)],796⟩⟩)
private noncomputable def test := oneRow pins free more 1 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h19 : q 19 = (7,5)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (0,1)) (h59 : q 59 = (0,0)) (h62 : q 62 = (6,7)) (m17 : ([5] : List ℕ).contains (ix (q 17)) = false) :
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
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,19,23,29,35,41,47,53,55,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e17 : i = 17
    · subst i; unfold more; rw [m17]; decide +kernel
    simp [more,e17]
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Dd3c070746725

namespace TileEight.Pack.Def266ddd87d5
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[24674,25954,26354,28066,26594,31570,20174,31616,29156,32866,18862,48720,18206,28263,34668,34522,18206,50576,20174,51968,24569,31892,16638,76368,29922,31940,11294,26359,19998,108976,21246,37454,31200,27934,32372,105840,24674,29646,30638,41462,24674,80512,24674,36654,40000,27166,24674,113680,20174,38125,30800,36894,24674,75184,32084,77552,31940,29794,24674,138768,24674,30274,70448,37414]
private noncomputable def cols : Array ℤ := #[0,20734,6176,0,0,0,0,0,20576,0,(-10210),(-14754),(-14754),(-10210),9,21012,6176,(-10146),(-18530),(-22114),(-22114),(-18530),(-10210),6176,0,(-14754),(-22114),(-24162),(-24162),(-22114),(-14754),0,0,(-14754),(-22114),(-24162),(-24162),(-22114),(-14754),0,6500,(-10210),(-18530),(-22114),(-22114),(-18530),(-10052),0,0,356,(-10210),(-14754),(-14754),(-10210),0,0,0,0,6176,0,0,0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,some (0,5),none,some (7,5),none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (7,6),none,none,none,some (0,0),none,none,some (6,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,false,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[],#[13],#[],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,8,(-6),(-4),#[5],{11,17,23,29,35,41,47,53,59},(1, 18446744073709551583),⟨#[(10, 604795095351013840912672)],#[(1, 0),(10, 604795095351013840912672)],0⟩,⟨#[(10, 945063916784232767193216)],#[(1, 0),(10, 945063916784232767193216)],0⟩⟩,
  ⟨7,24,(-25),(-37),#[6,13,20,27,34,48],{41,55,62},(3, 5380372916045704068256906679127931908412667429806070263222),⟨#[(12, 16182778443954948190642176),(12, 5616265358185564058029536),(14, 66275035287442432632592919751),(14, 41166531296634300976130534108),(9, 3825934012746232446366),(12, 16182778443954948190642530)],#[(1, 0),(12, 16182778443954948190642176),(13, 2564059163407737934933691660069554510199300374722530784),(15, 6979311229310873003582407639648704058617397897646583704676742889732509653642320225524571749031),(15, 283114498208497592842979201330579227596964591966780773867010805397235348246408870341800833082752138205584139625017705793512835),(15, 45485291939611485354275031673315000561909381290557960531843139823419490416296622661748392947014344933092141241173306769105362147657408492211020499436878933649185),(16, 8113698971375932279855479781303834346137757840904193983085631991839376518919731721907270442315723370294218633645747674565449140268812706355155542705672236895338575767997416778139610701532486975318674204803)],33229⟩,⟨#[(12, 16182778443954948190642176),(12, 53863540819731569695752491008),(12, 8117935649267144278671360),(13, 8055021054536866969454579104478),(9, 3825934012746232446366),(12, 16182778443954948190642176)],#[(1, 0),(12, 16182778443954948190642176),(13, 17070517784083039935669105703984925343172303250279189200896),(14, 88623129884578499866240690234412383769485799110317492623233939883578139213059171848226897920),(15, 16347077817949159582583580299541215878946046278390391579571218776517165586604587128205230651765744632509087836594457068296527157982),(15, 708590063704003145674826957574322701233892532405823835121851268312267904973356871886325857012695380644965974375888176412548093863211080750124106505147654373055612),(15, 28743827833328101606137812294129825478136662409289913907048923885304145466004972781947484808776075263260780845558664702579862761692364281322643177777701657497279962054775018671837812522358873212)],20211⟩⟩,
  ⟨8,16,(-28),(-28),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(9, 5229901875889405952),(11, 174156185817067523123052544),(10, 1134328051729382680756224),(12, 47613681580858667394098649501),(10, 1181597878137291136016424)],#[(1, 0),(9, 5229901875889405952),(11, 26323115467426258350083894403328172922141401284608),(12, 15288800727148958682230070249394944879287505082751906772652648306119097331744768),(13, 171860472915571647778937834606521091880533142391822120119824277481641116077327940494489418095064763835458536581533),(13, 518552636136822495624300867797581087251988062914328811354800170183378785423943215164529262270005081148572642295745003685791872507910451931589)],4933⟩,⟨#[(9, 3465546353130700800),(12, 22098682301805402811653695490),(13, 10404860038305407723365842373674),(14, 2671059237209393299924751091734654),(13, 10404860038305407721166819118122)],#[(1, 0),(9, 3465546353130700800),(12, 427450729504807580728105942615157655879439869964724226),(13, 81117817920667936819273264760403685603206180193374299436868824479955720547378229253164),(14, 138925948272084430195516912542294364814540811215904121848681869651316501228457396942646494115350406173295527435848354802858),(15, 1974268915185894795606213055003109226427708949821093069394827941794329892793981416299412195909778763794038421658029230882022585087836702393546266988755781478398164)],17922⟩⟩,
  ⟨9,24,(-23),(-13),#[8,26,44],{17,35,53,62},(2, 340282366920628978453544255163788492799),⟨#[(10, 772996076902629931008),(14, 4472543641518346300835655148699648),(11, 149965855280486301059843040)],#[(1, 0),(10, 772996076902629931008),(14, 1417409973950984055595601664070657517253152704690178372689526784),(14, 480771135940466317066238626331763162948721438384259743177421367577553018630060798221834847200)],15716⟩,⟨#[(10, 630072128311478910976),(14, 85501097415431048318073448288),(13, 13866301779746213683876000961598)],#[(1, 0),(10, 630072128311478910976),(14, 27096379364710870487370497686086863525187833722833826490208),(15, 373818143043509123950729168334243528064959749092011050036072275839801570210301326711614262706387870)],16488⟩⟩,
  ⟨10,16,(-14),(-18),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(9, 2364642029014668509440),(9, 2364642026923280007424),(10, 886624864615702999678703)],#[(1, 0),(9, 2364642029014668509440),(10, 714234143545964339262860789207480026832503296),(11, 4360474063364837994898169746884198835327300706388166450546751716971085039)],1391⟩,⟨#[(10, 658231799489836557302159),(10, 884575871186261768455168),(12, 48292799156166895377713142050)],#[(1, 0),(10, 658231799489836557302159),(11, 29838334684722693853871309815874099411989155938703),(12, 27522319839606447340140898564018747733457263242939511838644942609185761010789041)],3501⟩⟩,
  ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(12, 17996757613337631697805312),(9, 3825934012746340973982),(8, 63861834379354624),(9, 2994209227366701631812),(8, 11429573585568571038)],#[(1, 0),(12, 17996757613337631697805312),(13, 2540973785303925545128014824289372613720385153517048824222),(13, 6291146397374095548089774324503091843855498263091409124972283273701517602515808420254),(13, 27752455154274918610808264717055266043172162226395563409129809831642754011119469270421416721360389613863222936290),(13, 83413131810220300111389702436234729159580099721652840608227886056428965765430679186265493063391241985329394416894827262564136429091354854272)],5020⟩,⟨#[(12, 17996757613337631697805312),(10, 678321548011159515888190),(1, 0),(12, 44538026676337701313313761534),(8, 11429573585568571038)],#[(1, 0),(12, 17996757613337631697805312),(13, 3521890672289025212776630434313278487558868240919559406142),(13, 8719778954424580438798377236584356202803543012328773945595863364147986136292141564478),(13, 108101207968284701912822015866152148683360819214427126507979673002208937541026882399533628723148789329837982731068),(13, 282347008240433460217670392229680652169383947439223122615100526244987934538098369950431588905905289332344671163300707123629016310638414629850)],6932⟩⟩,
  ⟨12,16,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-144)⟩,⟨#[],#[(1, 0)],(-400)⟩⟩,
  ⟨13,48,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 1209685032704129559575150592),(10, 640505542480851108395550),(9, 1500575822310642730146),(9, 2994209225163383408964)],#[(1, 0),(13, 1209685032704129559575150592),(13, 3325850989735842497498921234200231659745167616569496830494),(13, 10693398696247425741707921851973495544751957628171261989541963932523233923782752879296),(13, 38651903921897730625158864007632034455628402675146882055232337364332427931517245483892993219152052101535893865476)],5414⟩,⟨#[(13, 1209685032704129559575150592),(10, 867400710971573098216158),(8, 11719107301265810082),(12, 47014360102117845546034391422)],#[(1, 0),(13, 1209685032704129559575150592),(13, 4502951254117962098677259966228918708351347321452509528798),(13, 13607757791306189847433029206113839972226458577118608368847623275626256663705129599872),(13, 125013659811842441510316061809583451787438304856165699443419608985065399998672000367085533950668651905501833202942)],7520⟩⟩,
  ⟨14,24,(-2),(-16),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(12, 68717461088917992375941726208),(12, 30263948213940419469884391424)],#[(1, 0),(12, 68717461088917992375941726208),(13, 31365514855212495992585815024473646734412782622499809263616)],96⟩,⟨#[(12, 453568678458357362985696),(12, 2825218498872516395363350)],#[(1, 0),(12, 453568678458357362985696),(13, 447575213500429551133545196910424704737849730311313142)],2998⟩⟩,
  ⟨15,32,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(10, 839186199993388809132742),(9, 2363493588043697291520)],#[(1, 0),(10, 839186199993388809132742),(11, 22071744108741395464652397038983030138037306799046)],966⟩,⟨#[(11, 236772224359475737812858816),(9, 2316057631494129058)],#[(1, 0),(11, 236772224359475737812858816),(12, 586064938286249670251166405280662325389923042917755234)],1984⟩⟩,
  ⟨16,32,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(11, 14187870694169589130368),(12, 1814389763750683715979876),(12, 1814389763750683715979876)],#[(1, 0),(11, 14187870694169589130368),(12, 35095402115883019299845636625572353402436945743588),(13, 711622934620152712880716849959712695031376905763845183326859713856324265284835656)],3016⟩,⟨#[(10, 1072877200535804243476480),(10, 1077599567023175014416384),(10, 1077599567023179309383680)],#[(1, 0),(10, 1072877200535804243476480),(11, 41580327739281350385825072264927967295682445049856),(12, 19776101173594721508851244117087757866501607662649992812545432787425361186521088)],912⟩⟩,
  ⟨17,64,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 1209685032704129559575150592),(10, 1073265109674381707264),(9, 6389552340169049088)],#[(1, 0),(13, 1209685032704129559575150592),(13, 2995102495951507749396262494889062823743964273838407680),(13, 7415514607477424794089450593560388089088720611565597269887715491316406686028414976)],5414⟩,⟨#[(13, 1209685032704129559575150592),(10, 1073265039305637529600),(1, 0)],#[(1, 0),(13, 1209685032704129559575150592),(13, 2995102495951507749396262494889062823743964273838407680),(13, 7415514603003900038084211598171790009744637215185889232126335736404536800981565440)],5060⟩⟩,
  ⟨18,24,(-7),1,#[],{17,35,53},(1, 0),⟨#[],#[(1, 0)],(-1176)⟩,⟨#[],#[(1, 0)],(-24)⟩⟩,
  ⟨19,72,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(12, 16182778443954948190642176),(10, 703969306361211750400),(5, 1063036847070)],#[(1, 0),(12, 16182778443954948190642176),(12, 313034065880541057509598906013933975183755297824768),(12, 223218145110436685228947093490398994813794767390433922277300990118742371860510)],3994⟩,⟨#[(12, 16182778443954948190642176),(9, 6389576714376889344),(5, 1063036847070)],#[(1, 0),(12, 16182778443954948190642176),(12, 313028355495633293297952688930338502527268242726912),(12, 223218034655528606287216110993656579627679980617325839210523632577548836667422)],3738⟩⟩,
  ⟨20,32,(-7),(-11),#[39],{19,59},(1, 18446743523953737727),⟨#[(11, 232170434987175275216242176)],#[(1, 0),(11, 232170434987175275216242176)],(-32)⟩,⟨#[(12, 4951760157213631495972851456)],#[(1, 0),(12, 4951760157213631495972851456)],(-32)⟩⟩,
  ⟨21,48,3,(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(14, 4259506572120546064568887290101760)],#[(1, 0),(14, 4259506572120546064568887290101760)],(-432)⟩,⟨#[(12, 44571282023183813503131060480)],#[(1, 0),(12, 44571282023183813503131060480)],(-48)⟩⟩,
  ⟨22,40,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(9, 2887955294275584000),(9, 2954366985054621614400)],#[(1, 0),(9, 2887955294275584000),(10, 446668884976118029981783119568104531144704320)],320⟩,⟨#[(9, 2887955294317527040),(9, 2954361355555087401280)],#[(1, 0),(9, 2887955294317527040),(10, 446668884976118228052189405228948515172352320)],320⟩⟩,
  ⟨23,88,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 1325765526678735077812224000),(11, 96990761233200850735104)],#[(1, 0),(13, 1325765526678735077812224000),(13, 3282515573362003547902579316820608487566256827301642240)],5796⟩,⟨#[(13, 1354779746349486178005172224),(11, 96990761233200850735104)],#[(1, 0),(13, 1354779746349486178005172224),(13, 3354360070849916073555636055827275528246503159249256448)],5796⟩⟩,
  ⟨24,32,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-128)⟩⟩,
  ⟨25,80,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(10, 369478091309767262208),(10, 818580033115010463291061)],#[(1, 0),(10, 369478091309767262208),(11, 15836624144589809891674922992184290825639794027189)],693⟩,⟨#[(10, 369655983495214233758),(10, 755947572492804909660958)],#[(1, 0),(10, 369655983495214233758),(11, 14625727702960804379298456055954129861769351914428)],798⟩⟩,
  ⟨26,48,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(9, 3465546353130700800),(9, 3545240382065545937280)],#[(1, 0),(9, 3465546353130700800),(10, 536002661971341635978139743481725437373645184)],384⟩,⟨#[(9, 3465546353181032448),(9, 3545233626666104881536)],#[(1, 0),(9, 3465546353181032448),(10, 536002661971341873662627286274738218206822784)],384⟩⟩,
  ⟨27,72,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(14, 5572090405124829572405147424)],#[(1, 0),(14, 5572090405124829572405147424)],0⟩,⟨#[(14, 3285889629486343180576585345401120)],#[(1, 0),(14, 3285889629486343180576585345401120)],0⟩⟩,
  ⟨28,48,0,(-2),#[27],{55},(1, 18446744073575333887),⟨#[(14, 2981647914928099521362424348278784)],#[(1, 0),(14, 2981647914928099521362424348278784)],0⟩,⟨#[(13, 17114733927409212706468071997632)],#[(1, 0),(13, 17114733927409212706468071997632)],0⟩⟩,
  ⟨29,112,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(12, 15276379389318328960557056),(10, 716324326158259834323550)],#[(1, 0),(12, 15276379389318328960557056),(13, 3717643011931864349269655039419082154432859346048414384734)],4002⟩,⟨#[(12, 15276379389318326813073408),(10, 716324470273447910179422)],#[(1, 0),(12, 15276379389318326813073408),(13, 3717643011931864349269655039419082154432859346039824450142)],4002⟩⟩,
  ⟨31,120,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(12, 13462326450978146097438720),(10, 1094040001926724823221150)],#[(1, 0),(12, 13462326450978146097438720),(13, 5679189390369096189141737577039179489761871715603284755358)],3554⟩,⟨#[(12, 13462326450978146097438720),(11, 139985125792605959445939360)],#[(1, 0),(12, 13462326450978146097438720),(13, 5679189390369096189141737577039189162350182323912271479968)],3554⟩⟩,
  ⟨32,64,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(11, 239447327211148103698087936),(11, 239447327216921158219202560)],#[(1, 0),(11, 239447327211148103698087936),(12, 1185533279090412441340573591014436892599893015382720512)],1584⟩,⟨#[(12, 1209239562971766696864132),(12, 1209239562971766696864132)],#[(1, 0),(12, 1209239562971766696864132),(13, 191608716549791811995640873786646135795113213833335560)],2436⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,8,(-6),(-4),#[5],{11,17,23,29,35,41,47,53,59},(1, 18446744073709551583),⟨#[(10, 604795095351013840912672)],#[(1, 0),(10, 604795095351013840912672)],0⟩,⟨#[(10, 945063916784232767193216)],#[(1, 0),(10, 945063916784232767193216)],0⟩⟩)
private noncomputable def test := oneRow pins free more 4 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h17 : q 17 = (0,5)) (h19 : q 19 = (7,5)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (7,6)) (h59 : q 59 = (0,0)) (h62 : q 62 = (6,7))  :
    siteScore q ≤ 137592 := by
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
        4 * (∑ d ∈ range (64+1), parityCharge 8 d) < 4 * (4*((137592:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,17,19,23,29,35,41,47,53,55,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h17]; exact Option.some.inj ((show seat pins 17 = some (0,5) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Def266ddd87d5

namespace TileEight.Pack.Da825183cdec1
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 27
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[24655,25935,26335,27951,26575,31504,20193,31272,29265,32576,18929,48720,18225,28704,36624,34781,18225,38402,20193,51968,24625,32296,16657,76368,29920,32296,13599,28108,19984,108976,21024,39789,31072,27970,32632,105840,24655,29906,30432,46244,24655,80512,24655,38728,43305,27185,24655,113680,20193,39772,30800,39104,24655,75184,32240,77552,31968,29742,24655,138768,24655,30014,70448,39768]
private noncomputable def cols : Array ℤ := #[0,20094,6000,0,0,6096,0,0,19902,56,(-10208),(-14735),(-14735),(-10208),160,20560,5936,(-10172),(-18511),(-22095),(-22095),(-18511),(-10208),6477,0,(-14735),(-22095),(-24143),(-24143),(-22095),(-14735),0,16,(-14735),(-22095),(-24143),(-24143),(-22095),(-14719),32,6192,(-10208),(-18511),(-22095),(-22095),(-18511),(-10208),0,0,160,(-10208),(-14735),(-14735),(-10208),264,0,0,0,6432,0,0,0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,some (7,5),none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,some (7,6),none,none,none,some (0,0),none,none,some (6,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,false,false,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 17 || !([5] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[0],#[],#[1],#[2],#[0,3],#[4],#[5],#[6],#[],#[8],#[2,9],#[10],#[0,3,11],#[12],#[1,4,13],#[14],#[],#[2,16],#[6,17],#[18],#[],#[20],#[8,21],#[4,22],#[0,2,9,23],#[24],#[],#[25],#[0,3,11,26],#[6],#[12],#[2],#[],#[],#[14],#[8],#[0,3,5,15],#[],#[],#[],#[0,6,17],#[4,10],#[18],#[],#[],#[2],#[5,20],#[12],#[0,8,21],#[],#[],#[6],#[],#[14],#[24],#[],#[],#[],#[25],#[],#[0,3,11,26]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨4,8,(-46),(-60),#[3,7,15,27,31,39,43,51,63],{11,19,23,35,47,55,59},(4, 62238247965057403618151970195183438196771537037374261614447098353576559839641),⟨#[(7, 71481276248176),(7, 71481276248176),(7, 71481276248176),(7, 71481276248176),(7, 71481276248176),(7, 71481276248176),(7, 71481276248176),(7, 71481276248176),(7, 71481276248176)],#[(1, 0),(7, 71481276248176),(8, 327068787890175378184712233210080),(9, 24615990966011776541020631697047155954859287361534198096),(9, 227042442735382799762823918123966317610893923310679603663444468319482241472),(10, 35906010559077991767291388531640683094315514221328905296763544578807987549158919719777649710764153930288),(10, 42390335199438369842837252428063951648719713649610345439761032221595331734610326105286705382905044436951350010733058662744736),(10, 50045674535859273770923725142104601435283946012665713641698091395019288278179384305769186976390015483960967107496267314281282319681696626518000400),(10, 59083504010186180712742437385788446864618980721320632279197006507439646943976676033420096591026871923663288696733711951448876484623634703378393277945927243276728779648),(10, 69753489757049373212074147674077508791721639931599562830334448721811247156398760267603291433947785867814725586369331874196528978692427068883941659634425254352274915257736994580490351510512)],640⟩,⟨#[(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856)],#[(1, 0),(8, 9077982473797856),(9, 5337742176646703812967866973703848384),(10, 51522598355421856049219878449655252121321328740131563446600352),(10, 60827147895999719258509728600729714640357206825668956935144070582204999209390539648),(11, 1232516028716901037468975495973118226002428896901908001644146798663573879974407574719850658179645851286130678432864),(11, 186252556275593426925816661519339865013212833934117078101543202237965441510182762967211546193966218102714383168083419162113869241324733760),(11, 28145690531348953538486643662853906056035340513567166551061402159814881566708164587420689555533348452468811632000067336287481309329713570317744251028354850883104),(11, 4253256499278842671765794160808389984333519845057773306492580864831335053193980548712181640392754163428440328816976230435612579901831341749462725673150169638998759774684218606103234304),(11, 642733949927740414787755651337349969121295376685378943165632029899031495326391924823367346729990147753540522693346142750651805032181952637188608291990629344545122813591819318385820813242674346612043013818336)],1056⟩⟩,
  ⟨6,8,(-6),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(9, 9156961272576638976),(10, 562569614299715914026003)],#[(1, 0),(9, 9156961272576638976),(11, 10880896031689424318979267741986921613190859298835)],239⟩,⟨#[(8, 4638848767615836160),(12, 61427971803676717055544949799)],#[(1, 0),(8, 4638848767615836160),(12, 1212152633066743999471880083404670476090012900090215463)],3175⟩⟩,
  ⟨7,24,(-25),(-37),#[6,13,20,27,34,48],{41,55,62},(3, 5380372916045704068256906679127931908412667429806070263222),⟨#[(12, 16093031569922506855084032),(12, 5894953064140825874533856),(14, 65906460427397144648173187211),(14, 65907593795352540821272473540),(9, 2363921446535298154752),(12, 16093031569922506855084032)],#[(1, 0),(12, 16093031569922506855084032),(13, 2549845329680160684427885355300456296466177068909325792),(15, 6940605181733523996759935918289417345343333919852376118971556732103322429003929160583713996395),(15, 281544394552448476045700432199402272245988615968587181626296938824524026963722771071587390945100577239131778940852344247512623),(15, 28130490139254267525992999112059360821438000111858918851287123936947745347730648499951167131308411682059953106681464137843364724574827436079849828409472689598255),(16, 5017551794419066513648289194037958390790447542144401216830729878656501173055675533056586597145449893993879599492755929283403450017701824264801920187676761065322851079726251709650765315321527626902143921967)],35253⟩,⟨#[(12, 16093031569922506855084032),(12, 40514203969739842087707803648),(12, 465029187796056084709392),(13, 12379514922276346085343383906),(9, 2880430285554484117816),(12, 16093031569922506855084032)],#[(1, 0),(12, 16093031569922506855084032),(13, 12840299498688914985209893394536400284685055850482561048576),(13, 31791041731736867109215928905396965138944700415060626779393467677584162148409437577232),(14, 21175821632040437516177434254927353479164109832273381757888153267524030431417397365119231543631592609661678132555477438834),(14, 7708307829201269915687816582357007688164230842144561804844679317649945099498895523514051466545673467699703289949560060889680717540445366712178673865386),(14, 2442860274095872683026875676045646163221069631648976179011230172925388017933124003094202009416327960349782277020191977635627628586317598602530999400758493618053395391935278728762026)],16292⟩⟩,
  ⟨8,16,(-28),(-28),#[7,15,31,39,63],{23,47,55},(3, 3699006379781436878688615031647289491006384239244729572205),⟨#[(9, 1037927466442175905792),(11, 200160788641812562667757568),(10, 1180346885254339529645099),(12, 46898427357818104213357939384),(10, 1129527210124191100633088)],#[(1, 0),(9, 1037927466442175905792),(11, 32810247719979033492313398544694047531726270758912),(12, 17626694672056066109414500280351213341540446539695510063475857281804757845848107),(13, 182608119509429986495051394374289411486412789049723569040362023448965141850967573459626627585800564688681918786275),(13, 541068464772213254733186034360076864795600671876821781956142237216813753148258232371052386043123488482809860030878080392240774856124331715299)],5451⟩,⟨#[(10, 380598347145621895577600),(10, 76983222403437810356),(11, 203184574893106788311265280),(12, 76216995558791615144667079982),(11, 203184574893110241465335808)],#[(1, 0),(10, 380598347145621895577600),(11, 7357512514826769298568367855470927804625504150196),(12, 12059912530635473398831943793871752212257628937916203898908410481168651212243636),(13, 210680896534575121739933718656145148006513001982293830397950321433275135320872658063598101073518529517512525957090),(13, 646675419560075686565845132485409756682927806752425672333507577798075300485839612341359854040226569810876809124806654503234751765290616178658)],6104⟩⟩,
  ⟨9,24,(-23),(-23),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(10, 607988552599077403648),(10, 204242758670857460519542),(14, 3889393143755186325576880057352192),(11, 226604781183439537615006781)],#[(1, 0),(10, 607988552599077403648),(11, 3958429745855391307681047035854971425698796022390),(14, 396133213197502021296323587960241937523433881653172195223205186502631174170737133411673801334),(14, 140660832761061618166933784969976596402141509030602120661758620561123623613437784490923867009778081997626117685993732228787)],14698⟩,⟨#[(10, 868762751214948135936),(10, 908520987969892785324062),(14, 57743342413577178787972147040),(11, 236345049406326416174602106)],#[(1, 0),(10, 868762751214948135936),(11, 17577833629738567844392768964543717837147578259486),(14, 24483553780066862667613053311879138203297581709088442591262489041406570193422929828387153790),(14, 23536043705492621728744677787164612444291714678838497130371629788843676876478384258625005089443042132240213687480265830136)],13300⟩⟩,
  ⟨10,16,(-14),(-18),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(10, 642795285079596183597600),(8, 4611734758458687552),(10, 1087131912443903179948952)],#[(1, 0),(10, 642795285079596183597600),(10, 848169554376581901828949493081663696452354656),(11, 5275402285400652215306044432198198107399109653009862753640226022570968568)],1528⟩,⟨#[(9, 4620332964136102361592),(10, 703766452990113994506300),(11, 198896955640561703132988296)],#[(1, 0),(9, 4620332964136102361592),(11, 25040216588056237780254827576770817745365985378868),(12, 17459884575717129557134881632193442440778683057172678267841472240876122044630460)],1916⟩⟩,
  ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(12, 17907010721287493317881856),(9, 2882160230761347813688),(8, 36169948980084736),(9, 2805061982289735450928),(5, 549756338192)],#[(1, 0),(12, 17907010721287493317881856),(13, 1915625050626537785523416214392660922860722354332419285304),(13, 4742857900862650662747223600273794563694064138794071484109515558361160291062051299640),(13, 23167453132249600581407004729241056086615699460686350330642839539646081466118594231837038053794999007737018770024),(13, 58848583120581096072541776212647094475504119959836814873818027523480676140629648285241019783342581883770176711325814745103732443698168390264)],4639⟩,⟨#[(12, 17906955385558871011356672),(9, 2439726037113539531016),(8, 63297237305843728),(8, 11574409992380350624),(8, 10376294162352859280)],#[(1, 0),(12, 17906955385558871011356672),(13, 1621349980146681379189734680229181968908255615170775933192),(13, 4014268148808976368325897440116837794291661377505815818130568366908770246479474254104),(13, 15951849560736127075734437547633193101819735575207779659991573650088024766948185345515967321453819916223855649208),(13, 52893593496787195908428049828637618899358932049046766684567314456713968961407365274975426334675217251282749255521722348310300385909101879880)],4623⟩⟩,
  ⟨12,16,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-144)⟩,⟨#[],#[(1, 0)],(-400)⟩⟩,
  ⟨13,48,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 1203941933999106430476607488),(9, 3918347877788422455720),(9, 3400843156065219699056),(8, 11554003263804145856)],#[(1, 0),(13, 1203941933999106430476607488),(13, 2602410566360658460310028492180685753225990646267050910120),(13, 12029111409720529677405083526777478605030809126136284787427497623675735660051033285400),(13, 35795640323294154379895832059862734232897316725761901948056544501726291809679498511565694499461033949633406886872)],5159⟩,⟨#[(13, 1203941933999106430476607488),(9, 3990693702753321181616),(9, 3252980410147286466912),(8, 13835269988845355200)],#[(1, 0),(13, 1203941933999106430476607488),(13, 2651456410709913443692459272681881046917914800637176439216),(13, 11907679780759526956820202010931593892516963160857967679030363213495498937547667792656),(13, 36697590776452982954188997929632825043317665083708560138254928941721590458917973275167501050195784482400880026576)],5151⟩⟩,
  ⟨14,24,(-2),(-16),#[13,27],{41,55},(2, 226854911280625642308898390555868441258),⟨#[(12, 68716516615621418446898987008),(12, 68715935214600467783071694848)],#[(1, 0),(12, 68716516615621418446898987008),(13, 43551769755948401157763401545490192761472198859023868231680)],96⟩,⟨#[(12, 453790147500024435575328),(12, 1360705927196273721215520)],#[(1, 0),(12, 453790147500024435575328),(13, 215559811270094027914315398518597002769291238952408128)],2496⟩⟩,
  ⟨15,32,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(10, 196332757300414824880),(10, 513052375754082991424336)],#[(1, 0),(10, 196332757300414824880),(11, 9917546921819852892558692645339265004622137525504)],890⟩,⟨#[(10, 16691998177635204323533),(10, 438380099497868063590962)],#[(1, 0),(10, 16691998177635204323533),(11, 8797568500543358633843696787615323322664997176063)],576⟩⟩,
  ⟨16,32,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(12, 1530932457857416965966477),(12, 1814274497511661492841614),(12, 1020916843359447771311246)],#[(1, 0),(12, 1530932457857416965966477),(13, 287413078838452832604572208648655204489426595822171931),(14, 746075925556772515517896093572458411866198183292447755035005239140915332644268820554665)],3470⟩,⟨#[(11, 254459479079650858851138319),(11, 209520364299406077203841024),(11, 209533504797443167627771904)],#[(1, 0),(11, 254459479079650858851138319),(12, 1148538935915321492107347843814358060495560796232282895),(13, 67622427326821350902507193871660378848052515393620271750579331515930835386677798757135)],2169⟩⟩,
  ⟨17,64,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 1203941933999106430476607488),(10, 1051338098998784179200),(1, 0)],#[(1, 0),(13, 1203941933999106430476607488),(13, 2980881536533398176907088687111077698367790499427901440),(13, 7380305212882439312521030497894222102428226562121899448837691627055720171702444032)],5022⟩,⟨#[(13, 1203941933999106430476607488),(10, 1051338098998784179200),(9, 6353453174405382144)],#[(1, 0),(13, 1203941933999106430476607488),(13, 2980881536533398176907088687111077698367790499427901440),(13, 7380305217300743356942425470773563172836870190457188505082753660898229638432677888)],5374⟩⟩,
  ⟨18,24,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(11, 174127826240381456412181632)],#[(1, 0),(11, 174127826240381456412181632)],(-24)⟩,⟨#[(11, 87056826111703561200207744)],#[(1, 0),(11, 87056826111703561200207744)],(-24)⟩⟩,
  ⟨19,72,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(12, 16093031569922506855084032),(9, 6046614538638237184),(5, 549756355088)],#[(1, 0),(12, 16093031569922506855084032),(12, 311291974666043099832419577843141713468979525513216),(12, 121841628183586045073676144473879340860366871003005870877441082815427254808592)],3686⟩,⟨#[(12, 16093031569922506855084032),(9, 6624203426521603600),(5, 549773115408)],#[(1, 0),(12, 16093031569922506855084032),(12, 311292688464156570358875354978591147551040407466000),(12, 121841641990449554941392517285972142758631219349644381260788252508076446773280)],3718⟩⟩,
  ⟨20,32,(-7),(-11),#[39],{19,59},(1, 18446743523953737727),⟨#[(11, 232170434987175275216242176)],#[(1, 0),(11, 232170434987175275216242176)],(-32)⟩,⟨#[(12, 4951760157213631495972851456)],#[(1, 0),(12, 4951760157213631495972851456)],(-32)⟩⟩,
  ⟨21,48,3,(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(14, 4259506572120546064568887290101760)],#[(1, 0),(14, 4259506572120546064568887290101760)],(-432)⟩,⟨#[(12, 44571282023183813503131060480)],#[(1, 0),(12, 44571282023183813503131060480)],(-48)⟩⟩,
  ⟨22,40,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(9, 1302406201784483840),(9, 3028298076539687403848)],#[(1, 0),(9, 1302406201784483840),(10, 457710367217988943470567839678892910248960328)],328⟩,⟨#[(9, 1014739875097821184),(9, 3028298076537535734088)],#[(1, 0),(9, 1014739875097821184),(10, 457688610434923123401699460715098616090829128)],328⟩⟩,
  ⟨23,88,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 1320022427973711948713685711),(11, 95588123802040741165056)],#[(1, 0),(13, 1320022427973711948713685711),(13, 3268294613943893975413405509042623362190083052904633039)],5758⟩,⟨#[(13, 1320022427973711948713680896),(11, 95588123802040741165056)],#[(1, 0),(13, 1320022427973711948713680896),(13, 3268294613943893975413405509042623362190083052891136000)],5758⟩⟩,
  ⟨24,32,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-128)⟩⟩,
  ⟨25,80,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(10, 369655950511847047168),(10, 755947572316745444426368)],#[(1, 0),(10, 369655950511847047168),(11, 14625727702881053195506470433462844962190661649024)],640⟩,⟨#[(10, 369655985696307654672),(10, 377789345946126374056684)],#[(1, 0),(10, 369655985696307654672),(11, 7314649653983004210710343176078028471049279947516)],748⟩⟩,
  ⟨26,48,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(9, 1449061827605528576),(9, 4136689113933161882048)],#[(1, 0),(9, 1449061827605528576),(10, 625140436281680446126658436730299795469107648)],448⟩,⟨#[(9, 3467802559597617168),(9, 3988826930963030344128)],#[(1, 0),(9, 3467802559597617168),(10, 602970380800444281131241650955395028946141648)],448⟩⟩,
  ⟨27,72,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(14, 5572090405124829572405147424)],#[(1, 0),(14, 5572090405124829572405147424)],0⟩,⟨#[(14, 3285889629486343180576585345401120)],#[(1, 0),(14, 3285889629486343180576585345401120)],0⟩⟩,
  ⟨28,48,0,(-2),#[27],{55},(1, 18446744073575333887),⟨#[(14, 2981647914928099521362424348278784)],#[(1, 0),(14, 2981647914928099521362424348278784)],0⟩,⟨#[(13, 17114733927409212706468071997632)],#[(1, 0),(13, 17114733927409212706468071997632)],0⟩⟩,
  ⟨29,112,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(12, 15186504545786218611798016),(10, 777753173999931504756370)],#[(1, 0),(12, 15186504545786218611798016),(13, 4036426770839370653588531726520861727227809938531615515282)],4016⟩,⟨#[(12, 15186632524576829867683840),(10, 758845243309963408606850)],#[(1, 0),(12, 15186632524576829867683840),(13, 3938335092280206723546469213039901190783132229961624330882)],4016⟩⟩,
  ⟨31,120,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(12, 13372837899214771234863407),(11, 215409657064845059620179106)],#[(1, 0),(12, 13372837899214771234863407),(13, 8738409732893913235783747396436780080552296615617305652689)],3776⟩,⟨#[(12, 13372837899214771234861056),(11, 179292998203858013025832098)],#[(1, 0),(12, 13372837899214771234861056),(13, 7273165132959920607270851060933251179611354329337470264482)],3776⟩⟩,
  ⟨32,64,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(11, 212855984909354463356518400),(11, 212855987216323922501304320)],#[(1, 0),(11, 212855984909354463356518400),(12, 1053824580995928234099327741469911178045140016693248000)],1408⟩,⟨#[(12, 1209866905430048549497948),(12, 1209735440272507046906972)],#[(1, 0),(12, 1209866905430048549497948),(13, 191636491147444297101625004103432441245824399790004408)],3164⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨4,8,(-46),(-60),#[3,7,15,27,31,39,43,51,63],{11,19,23,35,47,55,59},(4, 62238247965057403618151970195183438196771537037374261614447098353576559839641),⟨#[(7, 71481276248176),(7, 71481276248176),(7, 71481276248176),(7, 71481276248176),(7, 71481276248176),(7, 71481276248176),(7, 71481276248176),(7, 71481276248176),(7, 71481276248176)],#[(1, 0),(7, 71481276248176),(8, 327068787890175378184712233210080),(9, 24615990966011776541020631697047155954859287361534198096),(9, 227042442735382799762823918123966317610893923310679603663444468319482241472),(10, 35906010559077991767291388531640683094315514221328905296763544578807987549158919719777649710764153930288),(10, 42390335199438369842837252428063951648719713649610345439761032221595331734610326105286705382905044436951350010733058662744736),(10, 50045674535859273770923725142104601435283946012665713641698091395019288278179384305769186976390015483960967107496267314281282319681696626518000400),(10, 59083504010186180712742437385788446864618980721320632279197006507439646943976676033420096591026871923663288696733711951448876484623634703378393277945927243276728779648),(10, 69753489757049373212074147674077508791721639931599562830334448721811247156398760267603291433947785867814725586369331874196528978692427068883941659634425254352274915257736994580490351510512)],640⟩,⟨#[(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856),(8, 9077982473797856)],#[(1, 0),(8, 9077982473797856),(9, 5337742176646703812967866973703848384),(10, 51522598355421856049219878449655252121321328740131563446600352),(10, 60827147895999719258509728600729714640357206825668956935144070582204999209390539648),(11, 1232516028716901037468975495973118226002428896901908001644146798663573879974407574719850658179645851286130678432864),(11, 186252556275593426925816661519339865013212833934117078101543202237965441510182762967211546193966218102714383168083419162113869241324733760),(11, 28145690531348953538486643662853906056035340513567166551061402159814881566708164587420689555533348452468811632000067336287481309329713570317744251028354850883104),(11, 4253256499278842671765794160808389984333519845057773306492580864831335053193980548712181640392754163428440328816976230435612579901831341749462725673150169638998759774684218606103234304),(11, 642733949927740414787755651337349969121295376685378943165632029899031495326391924823367346729990147753540522693346142750651805032181952637188608291990629344545122813591819318385820813242674346612043013818336)],1056⟩⟩)
private noncomputable def test := oneRow pins free more 4 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h19 : q 19 = (7,5)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h55 : q 55 = (7,6)) (h59 : q 59 = (0,0)) (h62 : q 62 = (6,7)) (m17 : ([5] : List ℕ).contains (ix (q 17)) = false) :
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
        (∑ j, ((bank j).X.margin + (bank j).Y.margin + 4 * parityCharge 8 (bank j).d)) -
        4 * (∑ d ∈ range (64+1), parityCharge 8 d) < 4 * (4*((137617:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,19,23,29,35,41,47,53,55,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h55]; exact Option.some.inj ((show seat pins 55 = some (7,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e17 : i = 17
    · subst i; unfold more; rw [m17]; decide +kernel
    simp [more,e17]
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Da825183cdec1

namespace TileEight.Pack.D216b04926e29
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,320,420,848,480,1708,(-1148),1800,1112,1960,(-1460),12180,(-1640),1620,2876,2520,(-1640),3956,(-1148),12992,(-576),1892,(-2032),19092,1296,1928,(-2968),4460,(-1176),27244,(-920),4072,1568,776,1908,26460,0,1268,1484,5392,0,20128,0,3596,4688,608,0,28420,(-1140),3832,1436,3672,0,18796,1876,5796,1792,1296,0,34692,0,1360,17612,4136]
private noncomputable def cols : Array ℤ := #[0,11144,7720,6176,6176,7720,0,0,11184,6176,3632,2480,2480,3632,6176,11616,7720,3632,1536,640,640,1536,3632,7760,6176,2480,640,128,128,640,2480,6176,6184,2480,640,128,128,640,2480,6184,7728,3632,1536,640,640,1536,3632,0,0,6256,3632,2480,2480,3632,6280,0,0,0,7768,6184,6184,0,11584,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,some (7,5),none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,6),none,none,none,none,none,some (0,0),none,none,some (6,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,false,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 55 || !([1,62] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,2,(-6),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(7, 387859203098632),(8, 10401116219318468616)],#[(1, 0),(7, 387859203098632),(8, 752410263001370977722487407105808400)],24⟩,⟨#[(5, 558891286784),(8, 14176403639625628852)],#[(1, 0),(5, 558891286784),(8, 1104921405321549211821383741614636212)],196⟩⟩,
  ⟨7,6,(-39),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(10, 1006330296447294873608),(9, 866396507537023200),(12, 3968725393439106816970024),(8, 11533895048597348424),(7, 59004220145154160),(10, 29331296805624365285376),(8, 3182688)],#[(1, 0),(10, 1006330296447294873608),(11, 9728136310224124125176784893411817224526774504),(13, 1615918479301046295975405412424022635947550817506958315492740141917663714895334928),(13, 6017003841430352980580185708997358476799138906043874743783023172516910776205878299192179394936613158433156697688),(13, 24574238298627675875078739667097018226810720235639312748303325981554835290269136184138386719968428107604119369295716873616945513893999218376),(13, 66371807239814386087174375430061309256363410114874536171663089435220759523919626721721668339121935578449852430641862550964730230459823644083980021447012885035225517768),(13, 164328635323795016122335233220732083787780803698798089936329100840241589411532969565241295013523845850017939212949572091699319426828328973322118709338052249132502806610687348558108025989956177704)],5786⟩,⟨#[(10, 997097908406494003200),(10, 633415597559153015521280),(10, 628045898123150131240),(9, 2661528020758500077816),(7, 59004220128375912),(10, 997097908406494003200),(7, 54255951029213280)],#[(1, 0),(10, 997097908406494003200),(11, 12255694360333958985063679523747445627709107666944),(12, 3881509414130495370793977326667702312430958822314655837672525429850340014456872),(12, 115404561588147955849316026238502697725900534114561486870373849190648997948042670272374467208341851996448),(12, 2513916899702121960558412692237309693961221600701629303731752277697664591921619907465427295760630992336604157893435160941401375112),(12, 48626225774100838949302245668433606028857152397140562459946071625569167779752138930355517415238888675841342695052988639490437405605124685575188161131086216),(12, 1037846018241945360248300211330595626483930510224172111502284396384878853566650820563187928720798871303409188699857718847851377337032430857255777265997206304418488222461528802361832)],3578⟩⟩,
  ⟨8,4,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(5, 286008072),(9, 2735749612586124976128),(8, 5197250830095372416),(10, 765023613648193387692720),(9, 2735169480537705464008),(7, 27058987603471464)],#[(1, 0),(5, 286008072),(9, 25232836497004753801845071136276172779528),(9, 289336309830114395428792227765015636100270202507468237516936),(11, 530087815314690122664725659438705927898637335325305703903893725943911454095344449474295053828920),(11, 103441988699377333884507154206664283735464181289335822645691008700964962884139309003686658281796748172976870341814305792),(11, 16203599845414453657598461142128533225529421260481901370194641238323420190371413872101826455180155146512428378630621450492382072869670741345384)],1544⟩,⟨#[(5, 285745152),(9, 1877182517377991104),(8, 7523386803868956800),(10, 945396237268760966783464),(10, 680298123564843064623704),(6, 142980132572216)],#[(1, 0),(5, 285745152),(9, 17313952738856817475563513643383620032),(10, 171467044220314332186053621485298236529579943187327730074824278592),(11, 471675805723452443582743729379438430856203864984700775387850705817932598104666271182080018990120),(11, 116690918097429853634893863489283026483355812621104429105474889257838285663958156225021416016572080172369269723625850496),(12, 79210533910620760096696929618230364768910861754332916062762742816575533603607596629347023450955606126785885684840333298723563448179119388153518746332333752)],2016⟩⟩,
  ⟨9,6,(-23),(-23),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(8, 42929780559222792),(8, 5764841119946686676),(12, 60132238216585219661093339136),(9, 4247445998827296936252)],#[(1, 0),(8, 42929780559222792),(9, 6844263979368933983602102931163938216156),(12, 23077476499464078649140842399853167116231459349872297727318986178137720832442588),(12, 510791701109266494330342734058874416725976017062878741169791276540842560990896858689555685168379843084824)],3802⟩,⟨#[(8, 44060078915492864),(9, 2586084861943194083328),(12, 5120475517400547194407384),(9, 3062167398636851478860)],#[(1, 0),(8, 44060078915492864),(9, 23892343886818114058203047126385120327680),(12, 2028772196979491066906070514482577552986120510249472777256726771138229030193624),(12, 85728213990825747874875757005707768426286251801761756889678829425417249233792001262129972911838953622308)],3474⟩⟩,
  ⟨10,4,(-14),(-18),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(8, 9833610372903374992),(5, 8968),(8, 13835251810798424264)],#[(1, 0),(8, 9833610372903374992),(8, 708921597761664761004740603177117848),(9, 257864813364547888459785729971498548364243730202679578911072)],344⟩,⟨#[(8, 9833610303772850296),(8, 10991167347389134848),(8, 13315059424098293928)],#[(1, 0),(8, 9833610303772850296),(9, 24545607419651814645025283072884327178360),(9, 371098275652262274203273166637834956493604061447175033532704)],424⟩⟩,
  ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(10, 1117136984944797491208),(7, 54466258598375520),(6, 3909240458760),(1, 0),(6, 175922544118832)],#[(1, 0),(10, 1117136984944797491208),(11, 2204122335393808138546426805806058328403621265512),(11, 333077583038458029760094573421795480423012366835679293028074140523921520),(11, 50333261258753447762612996254535027133609218404248891818563157396524259280334262664872992014448),(11, 10759847778618842227527321105172194257333843819816890259822955756872028685954020848182945776116546737791916553917366432)],1174⟩,⟨#[(10, 1107922611302522880000),(6, 141837545243680),(6, 3350892579840),(6, 246351688597560),(1, 0)],#[(1, 0),(10, 1107922611302522880000),(11, 741817566151255028500743060045965293435903475744),(11, 112100314335251948790273299259653791022425061112788497146017746088034336),(11, 46157334522842428345938983405843170620821954511838824412614779764229315400103124761134437023832),(11, 6975099183656737665059328571044725341636102761153383494753018872148037869870227046506131903185429776377497617050943576)],1118⟩⟩,
  ⟨12,4,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩,
  ⟨13,12,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 75005921282813901914120),(7, 68082067333725304),(7, 18368991010760744),(1, 0)],#[(1, 0),(11, 75005921282813901914120),(11, 2752988842726516880539124890672758344883485507712),(11, 526501799437596184474005894207374552024046802974722917100577670922813608),(11, 79562702426709134147019875249241428317544310118436923144214116368799335694615358656495793520808)],1264⟩,⟨#[(11, 77957111963425037058048),(7, 40743522357223488),(6, 178713589353000),(7, 40534890027027528)],#[(1, 0),(11, 77957111963425037058048),(11, 1656773106705598545037445361171536130376753840192),(11, 388466832971090179449478667038646685163462125714500858495025481481633896),(11, 96268437451109959555915712506702800292132303769654191195593453631734675522653518175713204961456)],1240⟩⟩,
  ⟨14,6,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(8, 15611886954964064256),(8, 15618642354405120000),(8, 17348050896114167808)],#[(1, 0),(8, 15611886954964064256),(9, 36818403295277937404419537910490086780928),(10, 1106821300821334908803634621082487777928587857783841513326050852864)],264⟩,⟨#[(10, 83082643729824580136),(10, 83154701323946394152),(10, 83172715722455876136)],#[(1, 0),(10, 83082643729824580136),(11, 803611412321086577571983379369426448403154000),(11, 121438323161492412612561374627800390600479895182930748705232290678392)],600⟩⟩,
  ⟨15,8,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(8, 9078258017011904),(8, 3770639115850405108)],#[(1, 0),(8, 9078258017011904),(9, 4437665442753797428314679660296222747060)],244⟩,⟨#[(8, 5796133755253987448),(8, 8671716266876108960)],#[(1, 0),(8, 5796133755253987448),(9, 17052731090258978216092199293823234502936)],240⟩⟩,
  ⟨16,8,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(10, 37037779532669960736),(10, 37037779532669977120),(10, 37037779532669977120)],#[(1, 0),(10, 37037779532669960736),(11, 357509247149473512413434133938843535093466176),(11, 54025269953748286867315592069893311490503733820598793093839066236512)],544⟩,⟨#[(9, 4138420481925222252544),(9, 4138423016299528470528),(9, 4138423016299528470528)],#[(1, 0),(9, 4138420481925222252544),(10, 1249931656432809166691678860748330954632757248),(11, 4640077421806651390505105820412974644917485937947235812266558936854888448)],448⟩⟩,
  ⟨17,16,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 75005921282813901914120),(8, 70079542436886536),(7, 390075558276104)],#[(1, 0),(11, 75005921282813901914120),(11, 11335663921040331909640345426628480625817944080),(11, 1712997115664108948508962899313984031144172400621275169857392183623704)],1384⟩,⟨#[(11, 74415337101272803147776),(8, 67818912035696640),(7, 354614143887360)],#[(1, 0),(11, 74415337101272803147776),(11, 11246373785404202458117127670418111319074897920),(11, 1699503968647736667241517601035269648215719408734691740916888958369792)],1360⟩⟩,
  ⟨18,6,(-7),(-9),#[17],{35,53},(1, 18446744073709420543),⟨#[(9, 2658926908849413759264)],#[(1, 0),(9, 2658926908849413759264)],(-6)⟩,⟨#[(9, 1329030264442023199200)],#[(1, 0),(9, 1329030264442023199200)],(-6)⟩⟩,
  ⟨19,18,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(10, 1006330296447294873608),(7, 460985401488392),(5, 292066705936)],#[(1, 0),(10, 1006330296447294873608),(10, 1188203490502989317316224251902274992717840),(10, 14579687626266097724198102211563056993635887612335124321382826016)],974⟩,⟨#[(10, 997097908406494003200),(7, 425524087762944),(5, 566952985104)],#[(1, 0),(10, 997097908406494003200),(10, 1177293166324097057686118008379535992389632),(10, 27743711506088377984511593830997112670138876189575159952247210000)],958⟩⟩,
  ⟨20,8,(-7),(-11),#[39],{19,59},(1, 18446743523953737727),⟨#[(9, 3545235878465885012352)],#[(1, 0),(9, 3545235878465885012352)],(-8)⟩,⟨#[(10, 75557863796489629336512)],#[(1, 0),(10, 75557863796489629336512)],(-8)⟩⟩,
  ⟨21,12,3,(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(12, 65004094650393713148124987392)],#[(1, 0),(12, 65004094650393713148124987392)],(-108)⟩,⟨#[(10, 680352923012946840552000)],#[(1, 0),(10, 680352923012946840552000)],(-12)⟩⟩,
  ⟨22,10,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(7, 18015798887983144),(7, 36135724542342216)],#[(1, 0),(7, 18015798887983144),(8, 499766862084224657555198558732851312)],104⟩,⟨#[(7, 176763808650240),(7, 36135724525423680)],#[(1, 0),(7, 176763808650240),(8, 334423381392626808471268268225095744)],64⟩⟩,
  ⟨23,22,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(11, 83866126425067180229832),(9, 2293457843635911565312)],#[(1, 0),(11, 83866126425067180229832),(11, 5678758978814196611727444272582836641270504408264)],1472⟩,⟨#[(11, 83275542243526081462272),(9, 6061578495927164928)],#[(1, 0),(11, 83275542243526081462272),(11, 12585595194114880446570436426781061900639879168)],1464⟩⟩,
  ⟨24,8,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩,
  ⟨25,20,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(8, 22694437551362048),(8, 11551733182315384992)],#[(1, 0),(8, 22694437551362048),(9, 13651275540476642321913558358920083398816)],160⟩,⟨#[(8, 22694471911112752),(8, 8079457869478514848)],#[(1, 0),(8, 22694471911112752),(9, 9559896167147546477303785348907957108944)],160⟩⟩,
  ⟨26,12,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(7, 9008874511018008),(7, 40639599047750744)],#[(1, 0),(7, 9008874511018008),(8, 458392016628964889755492592928729200)],104⟩,⟨#[(7, 212227387297800),(7, 40745152147098704)],#[(1, 0),(7, 212227387297800),(8, 376287549921932320515879711989067864)],80⟩⟩,
  ⟨27,18,(-14),(-2),#[26],{53},(1, 18446744073642442751),⟨#[(12, 340342610634921182629320)],#[(1, 0),(12, 340342610634921182629320)],0⟩,⟨#[(12, 50145073179075055379212664904)],#[(1, 0),(12, 50145073179075055379212664904)],0⟩⟩,
  ⟨28,12,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(10, 56668452049098876920376),(10, 55340285204290396680)],#[(1, 0),(10, 56668452049098876920376),(11, 1097196925615424517365321009682324337167144551488)],568⟩,⟨#[(8, 10430495893720412160),(8, 13875696211206340656)],#[(1, 0),(8, 10430495893720412160),(9, 28647631047196096697638253337073818845232)],192⟩⟩,
  ⟨29,28,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(10, 951062262695198515912),(9, 2659503932551674814592)],#[(1, 0),(10, 951062262695198515912),(11, 6589163249835083950919001444826461292608094061384)],1000⟩,⟨#[(10, 941757817060359716864),(8, 9272982001507414144)],#[(1, 0),(10, 941757817060359716864),(11, 2933534630336227661556142312544375608606325571712)],992⟩⟩,
  ⟨31,30,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(10, 840282657428265984608),(9, 3102947492160998584584)],#[(1, 0),(10, 840282657428265984608),(11, 7684754042146503517321600120884562611480836375400)],944⟩,⟨#[(10, 831050269387465113600),(9, 2438864705507454726408)],#[(1, 0),(10, 831050269387465113600),(11, 6039672234567086505067916092764516047005599842568)],936⟩⟩,
  ⟨32,16,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(9, 3325754935263803506688),(9, 3325756061714548293632)],#[(1, 0),(9, 3325754935263803506688),(10, 1004427286318956558017078687994099968889651200)],360⟩,⟨#[(10, 37001750838789038680),(10, 73931302924683108952)],#[(1, 0),(10, 37001750838789038680),(11, 714321255521226151290537556507724979644957872)],600⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,2,(-6),(-14),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(7, 387859203098632),(8, 10401116219318468616)],#[(1, 0),(7, 387859203098632),(8, 752410263001370977722487407105808400)],24⟩,⟨#[(5, 558891286784),(8, 14176403639625628852)],#[(1, 0),(5, 558891286784),(8, 1104921405321549211821383741614636212)],196⟩⟩)
private noncomputable def test := oneRow pins free more 1 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h19 : q 19 = (7,5)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,6)) (h59 : q 59 = (0,0)) (h62 : q 62 = (6,7)) (m55 : ([1,62] : List ℕ).contains (ix (q 55)) = false) :
    siteScore q ≤ 137586 := by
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
        1 * (∑ d ∈ range (64+1), parityCharge 8 d) < 1 * (4*((137586:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,19,23,29,35,41,47,53,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,6) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e55 : i = 55
    · subst i; unfold more; rw [m55]; decide +kernel
    simp [more,e55]
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D216b04926e29

namespace TileEight.Pack.Db4bb7901506d
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[46075,47355,47755,49467,47995,53003,41643,53371,50787,54011,40395,48720,39675,52206,57871,56258,39675,62378,41643,51968,44354,53708,38107,76368,51270,53810,36051,63296,41467,108976,44827,62078,52507,49403,53958,105840,46075,50859,51915,66588,46075,80512,46075,60317,65529,48635,46075,113680,41643,61723,51915,60726,46075,75184,53606,67571,53307,51195,46075,138768,46075,51451,70448,62548]
private noncomputable def cols : Array ℤ := #[0,(-992),(-15232),(-21435),(-21435),(-15048),(-589),0,(-1323),(-21435),(-31611),(-36155),(-36155),(-31611),(-21435),0,(-15259),(-31611),(-39931),(-43515),(-43515),(-39931),(-31611),(-15259),(-21435),(-36155),(-43515),(-45563),(-45563),(-43515),(-36155),(-21435),(-21435),(-36155),(-43515),(-45563),(-45563),(-43515),(-36155),(-21435),(-15008),(-31611),(-39931),(-43515),(-43515),(-39931),(-31558),0,0,(-21107),(-31611),(-36155),(-36155),(-31611),(-21217),0,0,0,(-15219),(-21435),(-21435),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,some (7,5),none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (1,7),none,none,none,none,none,some (0,0),none,none,some (6,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,false,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,8,(-4),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(10, 590620210303724453888),(10, 982879778199353132318752)],#[(1, 0),(10, 590620210303724453888),(11, 19014513486488405554254932602272896492869488082976)],32⟩,⟨#[(7, 424420146425856),(9, 4184630107889095592692)],#[(1, 0),(7, 424420146425856),(10, 632137796352211914679696306088250071393342708)],421⟩⟩,
  ⟨7,24,(-39),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(12, 16022178774633737379643392),(11, 33441843942038298428640),(14, 53935014774917465995582895232),(10, 786600872961011855163034),(9, 4136214015014575768000),(12, 770391890214162342396297216),(9, 3545233626666104979840)],#[(1, 0),(12, 16022178774633737379643392),(13, 2538546999550900305402137587582792631682474900791231712),(15, 6910010232014707520321699393613826597421301981643430797361143959320669515961605525442053290336),(15, 1803653713182502050118812387451697265151416779850921770061571436023638996476147494519006541929148824837197268992927825032512355322),(15, 122373258135962781210084728948904367492650151935072049984568896142990924939218051172828400387831880530834768142715527484548868996579326667435032783838196304526778),(15, 5137819225692245806766602793351599959410604392458146761020057067481596317441527931971890028722345297286631436337670209354899127494148929192867134686341760457136323806135362352045832844085116346),(15, 277819793134333897951074082367621774668232894225620035766734025684613790233124652473983722195961472006156014108432199164485296148226924145057294848270645110376925273948941308083673300835637781112163906685539243816321250311994)],23234⟩,⟨#[(12, 16022178774633737379643392),(12, 41945458809269988199922515968),(12, 8290455272668748613279744),(11, 172960821115049522067915896),(8, 16565647791741789669),(12, 16022178774633737379643392),(9, 1777811715503249621184)],#[(1, 0),(12, 16022178774633737379643392),(13, 13293962324263833420583339983955334112546937086400377913344),(14, 69015395804776280950015558428597400956614199186111195630941510298126200092719534647039492096),(14, 33411985475780350141660759398854387606582056201296816576050475379334838665551191788344221033315512686742007652669377610872),(14, 11320763091605705087345237421767033050633836274204116316695540489872273774016013483988912894862690067590926327935148775928236320707663081342412408702301),(14, 3587693038207511916337742439367702274181732006207008089636482873724950359657786041534040684443710647930120170652039605171420305574248865541877469693005242641967489747854130080597341),(14, 1198631288497899868766291572486926276453473653587813242810376080798869716694209268605576096598012926018879816052026723388300398388850779488474495771302313642125199657868495525267427495551553005477386408601011741)],13527⟩⟩,
  ⟨8,16,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(7, 36028814333059136),(11, 194732135426716573122953216),(10, 630978399941551156910614),(12, 67472208945002089254769758163),(12, 63115601759550007600250092735),(8, 13871298508302106816)],#[(1, 0),(7, 36028814333059136),(11, 30889304408504536709287406477811812129406768513088),(11, 6511526261205731012396871688131205316757468743541606946785242023145419350),(13, 201961738969814364934510866612618460212694193047842243857456980837019988558054648677828122322910727294939461661225),(14, 27611328504326657956471076025348148069812372631421683450020686163656912515224102914994940319331943779845838646807508213617613171326990335067964644663016),(14, 8944899702777339151731985839901922831320484400390127368520673820353059341739240406536951502476715592345984242065961018252391498286316564204976768054148079283135960153395029028249512)],9392⟩,⟨#[(1, 0),(11, 28200409931764292980385),(9, 4139003990525673028032),(12, 69187091249016681731080740344),(12, 48756092733691921951606540760),(9, 2956102014403294017856)],#[(1, 0),(1, 0),(11, 4261525461278334586125628215359085919539105441),(12, 3243645339915479747652372611588766807238232198028066570244836615987277347559521),(13, 151228778462389797552920924267537721799020523565626962225438783675627203628158189002379910011449794561304609633881),(14, 20920363263736258645570843038007475134403230133071457713590818642405586020203565177686264963875235460617527977832772141248840465692465367953402635247665),(14, 6954128453525654239039500471965726486950747725734743668260388557881157097783117101843887801799197312856380592785496809713043689919035606183759280441954343909314275749931660446818673)],8689⟩⟩,
  ⟨9,24,(-21),(-21),#[8,17,26,44],{35,53,62},(3, 3586915277363817573890218942526507646467292829499918534948),⟨#[(10, 281587678438376673378304),(11, 14184399275522679369405),(13, 17808761469468412534102769532928),(11, 205535189830028544258147349)],#[(1, 0),(10, 281587678438376673378304),(12, 89094434643037896948883731141294780575701444500117181),(14, 236502139834048671020604339634566789905259623411311010306650387657377070831411216278868674237),(14, 88669559700048891233768173137369496626207355620038452724541076450204481194734653897870202038602978617387514911620211182290)],10517⟩,⟨#[(10, 590791479263350019072),(10, 425013430797082631864889),(14, 106160442645992405136706254624),(11, 155998386917326795195935997)],#[(1, 0),(10, 590791479263350019072),(11, 8230674192924808346430929785834971575609672823353),(14, 11469688848751087989093672935867915708425741355521069784650863323037115315798711672141756761),(15, 3769666392220142735204175038780793190223295855153014998923654361849643292031580244212776095451714742754221026098461385063838105174)],16274⟩⟩,
  ⟨10,16,(-14),(-18),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(10, 590812319756269686161908),(8, 8304652063653822605),(10, 580163185200983398985208)],#[(1, 0),(10, 590812319756269686161908),(10, 857953253296944366467400522460850299380381313),(11, 3818444227751193396739623991359106099740895932757158233021049974160764025)],1145⟩,⟨#[(10, 605377177207543295312384),(9, 3189440685154559361152),(10, 988567211863182728561131)],#[(1, 0),(10, 605377177207543295312384),(11, 19583116033534483015779417845919043049358227538560),(11, 5849108702503082152032698581840822282169415668315331011374970951159602283)],1425⟩⟩,
  ⟨11,40,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(12, 17836157925997624330813440),(9, 4138988232385035960768),(8, 36170086419038208),(8, 18185817856874930684),(8, 13845514139205681344)],#[(1, 0),(12, 17836157925997624330813440),(13, 2749393178860972718906111108122582548055092483285553512896),(13, 6807167799705519437105095006107251610675381168540499152802732166028587203754728620480),(13, 26324210904946952707319639618423147348637309294720215651525132182608280235944303788722005547096231751010879505084),(13, 83040558634323841532181508948799263600466674541587976043441532702777048572630415873507390010594795387530157609321284308691253067223396746108)],4884⟩,⟨#[(12, 17836084139021328418865152),(8, 11935947098853254565),(8, 54254853676908544),(8, 15263544471878947795),(6, 165270972008805)],#[(1, 0),(12, 17836084139021328418865152),(12, 62093904619197546335540423311402817445878524764639397),(13, 2511523939684059351079435811005453031584068628478779526459172910834911146191610486949),(13, 14147879823138682828766714257090908681572230950823830644485712303027763617925550658364883266563798353678092927352),(13, 38471182261324409172424305538789569353343309222946070681700146035957677459615049125192099565068491090984858711180566280458795168040389157277)],4405⟩⟩,
  ⟨12,16,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-144)⟩,⟨#[],#[(1, 0)],(-400)⟩⟩,
  ⟨13,48,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(13, 1257436348047169318416285696),(10, 610961928897786020369925),(9, 2957254918315714969920),(8, 16149909091620233440)],#[(1, 0),(13, 1257436348047169318416285696),(13, 3172700952674804056870700518730153759225339755499495662085),(13, 12712492242430129540449104863471374088082813792774289391876177642315973524495393137477),(13, 39892810521500493124793072232769988045258320318281996006792141140666064821665575103366256889722193414570563118117)],5221⟩,⟨#[(13, 1199407908705667118030389248),(9, 3298112132493749671269),(9, 2957254918315714969920),(8, 13889101940702363840)],#[(1, 0),(13, 1199407908705667118030389248),(13, 2191640394232748212141613813672452543900892411304280367461),(13, 10283503949911938093399133336487733148552969241815054376120760225013166765293829399205),(13, 32676326192761324342726514281841708988370721522456399557036885202563389290131869380465322502374703843531936277349)],5029⟩⟩,
  ⟨14,24,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(11, 188663283147071982479278080),(11, 188663294499520743173455872),(11, 188663287578612366544404480)],#[(1, 0),(11, 188663283147071982479278080),(12, 934066204551254992362297634575093378839966815403507712),(12, 27101456554698412504221954450184760519024169586101949071719113820101983439552512)],1344⟩,⟨#[(12, 1091243836044082057328760),(12, 807987184110679593916536),(12, 1360484441811870713669809)],#[(1, 0),(12, 1091243836044082057328760),(13, 172891449563236676049751111783575464515574868304015600),(13, 533687341442520582938689989537665823382603822473726281890654168762740926886893985)],2360⟩⟩,
  ⟨15,32,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(9, 11547262150148854601),(9, 1346941080153629046234)],#[(1, 0),(9, 11547262150148854601),(10, 205262603318520558322963595814302120075497251)],475⟩,⟨#[(10, 341671747495600667807009),(9, 4388185879719906031579)],#[(1, 0),(10, 341671747495600667807009),(11, 17456626341351109560459100181213867668783819682556)],764⟩⟩,
  ⟨16,32,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(12, 604998032085735705479201),(12, 604999185288784025294881),(12, 604998032085735705479201)],#[(1, 0),(12, 604998032085735705479201),(13, 95823452808954026573320378526561921340937417428717634),(13, 237247377869554661019571646314831375097642041329180929972521529954633409259272291)],2081⟩,⟨#[(11, 256558602355133170307055616),(11, 293884133172683302724976640),(11, 294035322723157824009160704)],#[(1, 0),(11, 256558602355133170307055616),(12, 1362580059968894195946515322488713959533266366951358464),(13, 84789382840814514929012113914413709275473069482698333934430147032801602850839235469312)],1954⟩⟩,
  ⟨17,64,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(13, 1199407908705667118030389248),(10, 1034027390132233830400),(9, 5775888555368939520)],#[(1, 0),(13, 1199407908705667118030389248),(13, 2969654463308574830205109365181089441491863835419607040),(13, 7352508329479216661945778136722107945146351807222282340330635300618344553830678528)],5312⟩,⟨#[(13, 1199407908705667118030389248),(10, 1034027390132233830400),(9, 5775888555368939520)],#[(1, 0),(13, 1199407908705667118030389248),(13, 2969654463308574830205109365181089441491863835419607040),(13, 7352508329479216661945778136722107945146351807222282340330635300618344553830678528)],5312⟩⟩,
  ⟨18,24,(-5),(-7),#[17],{35,53},(1, 18446744073709420543),⟨#[(11, 290227220060167438187496000)],#[(1, 0),(11, 290227220060167438187496000)],(-24)⟩,⟨#[(11, 174127826240381456412181632)],#[(1, 0),(11, 174127826240381456412181632)],(-24)⟩⟩,
  ⟨19,72,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(12, 16022178774633737379643392),(10, 664731938937662668800),(7, 36310289310818368)],#[(1, 0),(12, 16022178774633737379643392),(12, 309926858080221763939697549331581826342607067021312),(12, 469276320069941121269586790521012196985087614686616703578841988337118005952576)],3960⟩,⟨#[(12, 16022178774633737379643392),(10, 664731938937662668800),(7, 36310289309769792)],#[(1, 0),(12, 16022178774633737379643392),(12, 309926858080221763939697549331581826342607067021312),(12, 469276320069941121269586790521012196985087614686616703578841988337118005952576)],3960⟩⟩,
  ⟨20,32,(-7),(-11),#[39],{19,59},(1, 18446743523953737727),⟨#[(11, 232170434987175275216242176)],#[(1, 0),(11, 232170434987175275216242176)],(-32)⟩,⟨#[(12, 4951760157213631495972851456)],#[(1, 0),(12, 4951760157213631495972851456)],(-32)⟩⟩,
  ⟨21,48,3,(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(14, 4259506572120546064568887290101760)],#[(1, 0),(14, 4259506572120546064568887290101760)],(-432)⟩,⟨#[(12, 44571282023183813503131060480)],#[(1, 0),(12, 44571282023183813503131060480)],(-48)⟩⟩,
  ⟨22,40,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(9, 534961018150979220538),(9, 2362918253191309194496)],#[(1, 0),(9, 534961018150979220538),(10, 438001119388994242495056597813117017066531130)],314⟩,⟨#[(9, 2885699087808675840),(9, 2362918253191309082880)],#[(1, 0),(9, 2885699087808675840),(10, 357378621588564478644208794971762837042921728)],256⟩⟩,
  ⟨23,88,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(13, 1315488402680272636267467456),(11, 140329875853758635446894592)],#[(1, 0),(13, 1315488402680272636267467456),(13, 5692574936045863192729256726187846804844599137034762195648)],5728⟩,⟨#[(13, 1344502622351023736460410880),(11, 94480778461651180978176)],#[(1, 0),(13, 1344502622351023736460410880),(13, 3328912038206983154364482926119302145994402720830455808)],5728⟩⟩,
  ⟨24,32,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-128)⟩⟩,
  ⟨25,80,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(10, 369656079246031126528),(10, 818518928179515207571125)],#[(1, 0),(10, 369656079246031126528),(11, 15836625005055032105123348028035254600793136802485)],693⟩,⟨#[(10, 369715751941094139904),(10, 409696421410441034793653)],#[(1, 0),(10, 369715751941094139904),(11, 7931522153151481154356695619480442412774216858293)],693⟩⟩,
  ⟨26,48,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(9, 239813326694300890138),(9, 3009239968814419067206)],#[(1, 0),(9, 239813326694300890138),(10, 491060769459899023065317509657147337968484704)],352⟩,⟨#[(9, 3463466412794019840),(9, 2999998582379054697285)],#[(1, 0),(9, 3463466412794019840),(10, 453688200410940705838813412994472938123564357)],325⟩⟩,
  ⟨27,72,(-12),0,#[26],{53},(1, 18446744073642442751),⟨#[(14, 91270843556525925423682404493440)],#[(1, 0),(14, 91270843556525925423682404493440)],0⟩,⟨#[(14, 4472471872392149282043636522418176)],#[(1, 0),(14, 4472471872392149282043636522418176)],0⟩⟩,
  ⟨28,48,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(12, 3713820339433334888966313965),(12, 5319665562776542550346958912)],#[(1, 0),(12, 3713820339433334888966313965),(13, 2862907492437227660858206656317790481638798165289660690477)],2304⟩,⟨#[(11, 177057144543211070330765504),(11, 206085510544264500861075840)],#[(1, 0),(11, 177057144543211070330765504),(12, 948331026575077093311391165774800993266607218130158144)],1555⟩⟩,
  ⟨29,112,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(12, 15115632146044528473148096),(11, 183813404508433118246995136)],#[(1, 0),(12, 15115632146044528473148096),(13, 7457363186943970718311110960273611722743711705684624543616)],3968⟩,⟨#[(12, 15115705933020823311351808),(10, 756464441262651885748864)],#[(1, 0),(12, 15115705933020823311351808),(13, 3926062399643618638398726752380931882295775446600941306496)],3968⟩⟩,
  ⟨31,120,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(11, 33885374157336669435396096),(11, 212839434707077411114910880)],#[(1, 0),(11, 33885374157336669435396096),(12, 610776201366833928512673065878384431328420808727463072)],1408⟩,⟨#[(12, 13301948205651611505131520),(11, 178989511757867794223137952)],#[(1, 0),(12, 13301948205651611505131520),(13, 7260892443246514244944174960412915042888058251073870365856)],3744⟩⟩,
  ⟨32,64,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(11, 225548888201956727680663552),(11, 225548888195937262295842816)],#[(1, 0),(11, 225548888201956727680663552),(12, 1116687508149506440934651843093389825575874439601455104)],1492⟩,⟨#[(12, 1209445986317412118592007),(12, 1209447139511664345381383)],#[(1, 0),(12, 1209445986317412118592007),(13, 191608718557102514061771142474117484921366470736335886)],2567⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,8,(-4),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(10, 590620210303724453888),(10, 982879778199353132318752)],#[(1, 0),(10, 590620210303724453888),(11, 19014513486488405554254932602272896492869488082976)],32⟩,⟨#[(7, 424420146425856),(9, 4184630107889095592692)],#[(1, 0),(7, 424420146425856),(10, 632137796352211914679696306088250071393342708)],421⟩⟩)
private noncomputable def test := oneRow pins free more 4 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h19 : q 19 = (7,5)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (1,7)) (h59 : q 59 = (0,0)) (h62 : q 62 = (6,7))  :
    siteScore q ≤ 137604 := by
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
        4 * (∑ d ∈ range (64+1), parityCharge 8 d) < 4 * (4*((137604:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,19,23,29,35,41,47,53,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 4 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Db4bb7901506d

namespace TileEight.Pack.Da9c6b99c219c
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[363564,373804,377004,390700,378924,416882,327084,421932,398095,428084,316588,389760,311340,415479,458412,447913,311340,492072,327084,415744,347092,425805,298796,610944,405548,428580,442245,499702,325676,871808,335404,495536,413484,389164,428116,846720,363564,402860,409260,534317,363564,644096,363564,477861,517194,383020,363564,909440,327084,485676,412332,482516,363564,512663,424108,530041,421932,404524,363564,1110144,363564,408108,563584,496560]
private noncomputable def cols : Array ℤ := #[0,(-1390),(-116524),(-165932),(-165932),(-116524),(-4169),0,(-3767),(-165932),(-247852),(-284204),(-284204),(-247852),(-164235),(-1097),(-116524),(-247852),(-314412),(-343084),(-343084),(-314412),(-247852),(-115749),(-165932),(-284204),(-343084),(-359468),(-359468),(-343084),(-284204),(-165932),(-165932),(-284204),(-343084),(-359468),(-359468),(-343084),(-284204),(-165932),(-116524),(-247852),(-314412),(-343084),(-343084),(-314412),(-247852),0,0,(-164901),(-247852),(-284204),(-284204),(-247852),(-162860),0,0,0,(-115749),(-165932),(-165932),0,0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,some (7,5),none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,some (6,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,false,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 53 || !([6,15] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,64,(-6),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(12, 17479029625437707699490816),(14, 2807340174749204757748111181351775),(14, 3818045058101158457238030459934676)],#[(1, 0),(12, 17479029625437707699490816),(14, 889718065058050357696813025392752324137296218809634764213455711),(15, 1395450405535725921911419327998130770508831366919193303760803718100126399175388092742619728396821299)],10862⟩,⟨#[(11, 112884630718929519495168),(12, 78252705636304736206783471499),(14, 4587585661520171615296877319321673)],#[(1, 0),(11, 112884630718929519495168),(13, 24799949345795239317852906347264654319824442506690490830731),(15, 1236243338835823425582340042961081717701065341097025148778633227520120907132405868047470760229783508)],19983⟩⟩,
  ⟨7,192,(-39),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(15, 34227610749947287446595269820416),(14, 32828069619574084377195325184),(17, 130255697832167202105036363495875584),(14, 2767630853269788819117536319070749),(11, 207809507990310880719600991),(15, 34227610749947287446595269820416),(13, 11409319629568796631176532988416)],#[(1, 0),(15, 34227610749947287446595269820416),(16, 11373911704671760225195974208379856821988556175459473633428295919360),(18, 64932983167400921512848459069836320325335882624312764913546669971917150750968802295299125864832814974971381140224),(18, 457391591536794568868471807417336876522311761383743379068727197491493123315755641551383717605085878596475766674294383930381360391395138270594680875782630685),(18, 45036920786143897541783133531963712900146791850158415537352313933970276484692960304856969074448255995735574424111613960557627792720460272055071215650642452842788261217030011885043741331907801724),(18, 3831317500995775203409637929027833351309701851007078240249721392953659623188436701109004124088296745333251681321916384501563836388495260065880781467526056338195306611569155967710591965416986328903479120350949191336887290755269390972),(18, 474515850598723944499913263591637347946144786385839898000377618437560969187584614198094083848632685201740323574758487189917004027290648006235211656460022514242290328639906178933073893231759704056759221082985695559106422785138410184410610587190554719902578302461563503740)],187324⟩,⟨#[(15, 34227610749947287446595269820416),(14, 4763487866845098598751681943699456),(15, 17666258797657069875619074899968),(14, 1882303675037955209999539684302680),(11, 308452582484950876317274105),(15, 34227610749947287446595269820416),(12, 59435630766421059847153781358)],#[(1, 0),(15, 34227610749947287446595269820416),(16, 405225555386046690387213006634610379364229962261306824251523117407535104),(17, 4412419966185575871464218848133678139383752518634318028140298340497911039934045520218288351296675722258471190528),(17, 4091318954786701880301310786696940758102071079482654910317127543521707989935481908493770916473655445426670391046344126035014815856057472330081771352),(17, 2983811156292476181582745414875929079962577037997050917481248356680802532367428835408221457872273590266068233844554631597460816966073096279002352877366099060477266074652694821201913681),(17, 1983082661606771137311945662854157012408957231813539575333310321865013309964427950420167407426768032496024422398841681436289571005205731230017196614756599388019480473612890001039327844704746900748844391052496964241467217),(17, 1493943264015665956288304739596620965257070317800872034609013150544482767820674383742258288039756023252756487924837077653319101369017812346888662502540453985884112306565247465581112297531251930212108726798634458080382398451742911623722278205973006515057087)],108410⟩⟩,
  ⟨8,128,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(1, 0),(14, 3616194052119970477066695890436096),(12, 79096361257945225708152266745),(15, 882406512593655357314163195273897282),(15, 1104337381604234550999387532474215000),(13, 15195325236760919754472628893689)],#[(1, 0),(1, 0),(14, 1146017640177925956234401414452747925401514699381273085299654656),(14, 493342933094384371719166683117388740904779186361329217044744091502359169562428424992650579961),(16, 27076609313729993815604122224304217423026585500850081523164528397948204861275448434909095426323209619516709203884939508201207487704722011451),(17, 8360818969835615922389517548364450757149224848715631680495227076856218408250890028406021623819214536684348278481921344434564610288174961651971661083817517836211716706465407092407066515),(17, 6085620699201604080599596330983900609338519051539831250245374482192030643626600665497486264283013066823755912285484185711898352546018324653180707631161450588879526604640350269434522701991978035900822972509589371233040268)],74782⟩,⟨#[(1, 0),(14, 546600539346248804440),(13, 16191756366521432910771978049931),(16, 183207797863676321534286734488027870457),(15, 1038207100918712648708704564233953785),(12, 67077909507437745538114162059)],#[(1, 0),(1, 0),(14, 173224625446836554662804334814694075550045390121048),(15, 436488921456239097339390698644690046552075416960692654213174720242136537020617557850062636824248803),(16, 30399039818751483437020085506523746147009813981076839793388302064211646820552699189344528530707135511647317900613765085971203056643455350492),(17, 8742058621354269979319438395413099135243581999261817009749608840585895587189119426204120064967074880887517907788692111113772739306180307863309399043888045862087450906816895159647262933),(17, 6108890034717507010665114491092887963485324109038169252965860339352430279507512888784290861762947308281138183037340447719321622850017015485491135767985815987819926463378793619099748968178343857077337513521153494141167200)],81211⟩⟩,
  ⟨9,192,(-23),(-35),#[8,17,26,44,53],{35,62},(3, 4483644095974021144613933816005030429049751223087113100141),⟨#[(13, 1582968293367178076282068992),(14, 20105887836986298457772435734),(13, 14815089651079354016970728764679),(14, 3103842504408204816656666228401130),(15, 766675083628710433049985321823389564)],#[(1, 0),(13, 1582968293367178076282068992),(14, 32105475444839735374152244845497941952114741088416906275094),(15, 399385682496308547660895832294338184655412419836855034645145270456456312158107931825590251886820893),(15, 42720886647443185601690926280548056211691642401245497894309497746553398751996368629164642099451295238366961837525700339267826246151),(16, 130871993533944811505714210977489682786892267366692565186782073583666623411017612297832072583181019100910627790052691447408502783615549310420562671937118190217850993390430595)],49340⟩,⟨#[(13, 1766445180841003577679446016),(13, 19596042775889117836016043983353),(13, 7968628916323005374615855194280),(14, 3053022878762489561989825583571120),(15, 806452093877466494420484365838762430)],#[(1, 0),(13, 1766445180841003577679446016),(14, 794916071471730221313958996788093944443938501639637860940464633),(15, 743091071955458137074245487953525715423758970721931374419811254695918062701914084860714052017095329),(15, 56227283002317538005932221900814167883583033417277159203820311746456411825525809976056546983292203692376018372055071177153996563281),(16, 153395379918562230946140442014093667186916725978979712107198575803385027879948822216898551090946716387770332249460925057481173956318841160386961621720702722864856218695066895)],42589⟩⟩,
  ⟨10,128,(-14),(-18),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(12, 69336698402621114265861361152),(11, 155800352166671465803955207),(13, 13310638870125438016068948530944)],#[(1, 0),(12, 69336698402621114265861361152),(13, 28292549973184167400354528870700736527325623852832632402439),(14, 318017820616081919637880068890991215570930774810777601658769854544319557494762877287869311239)],10503⟩,⟨#[(12, 59278430861058629068587502584),(12, 39621335992785592477307371520),(13, 17114446023606435433622984987904)],#[(1, 0),(12, 59278430861058629068587502584),(13, 31339911321758322110666645636265019545722709837881045617656),(14, 382730499423210100515316217421137997713435271757164029399566403247325720906226573058328371448)],9976⟩⟩,
  ⟨11,320,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(15, 38030717297859396926075610071040),(11, 207885582362870858910465375),(12, 9673768316759992380162048),(12, 52767197320477250034021173928),(1, 0)],#[(1, 0),(15, 38030717297859396926075610071040),(16, 37083129992418440337312199298339182315583523621823710924025703369213279),(16, 192546619397648730026813844911958670387495271682892595356806794708979902864490128541728854742658946368863),(16, 2982605502731697828387493451828222234105640956770302848448848888680729326760289288673546529075885035639838768300313361360456006536826130439),(16, 15486573182082484879209808197103311560205353371781321954601325398287692488291130163345007481384652403137211826249599168056267163277901684831996262001537412107184224929779719)],37575⟩,⟨#[(15, 38030717297859396926075610071040),(11, 245531771459856199905887832),(12, 9673768316759992380162048),(1, 0),(11, 154742504928695728966992896)],#[(1, 0),(15, 38030717297859396926075610071040),(16, 43796259146760665073197467898094835179565266054447944090612717088933464),(16, 227403178816678427525316593240651408512670807338826188081955775925572184615983694862591576630164633159256),(16, 1180744810990673060082902584386062329626062174584965160310471049996173119231528730416158395128347060637306705203725322485775079793357227608),(16, 9995374064918113214327971497880199307193739532729468333254537474046211409020452407446474429670169600667316168587991130538051917608925977034593657962882425316634704010021464)],36120⟩⟩,
  ⟨12,128,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-1152)⟩,⟨#[],#[(1, 0)],(-3200)⟩⟩,
  ⟨13,384,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(16, 2555624462704768778452769156628480),(11, 182485743935989183058132151),(12, 59435632537308490949040540672),(11, 232113812733275821018449408)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 32554421726696868037775234345355271532964133625890533662348726999909559),(16, 599069774013384764373141254813258555016634342564377491625768636722556967439654149358226738214612191613111),(16, 4226989421713461440950030765084964891230756300817540303354932093284939588427535856124660733265139184148717215010285139245294677282925254327)],39607⟩,⟨#[(16, 2555624462704768778452769156628480),(12, 59293358261367146372722399993),(12, 59435632537308490949040540672),(9, 2365803934652571975936)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 82646766982792665464581776748351267602354002862093944651592993070451449),(16, 859164100923252948920201923065110392111317656816283577100976697366847969424694495635283164199095430092537),(16, 4647108614866471653164655017356674622892392660681648888971705949985090249158323916904317990797078252140433040935992228701785371563894839289)],40185⟩⟩,
  ⟨14,192,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(14, 3164204457321567443027799966744576),(14, 3164204459135066852914185986113536),(14, 3164204457321567443027799966744576)],#[(1, 0),(14, 3164204457321567443027799966744576),(15, 32858322056284072165732375765901672579023363144367575718972463513600),(15, 1999340187263701146765115366372895473008410188803100129399106969733654661332845180138128334999519232)],10752⟩,⟨#[(14, 26598898331874800413317250494),(15, 1901585880825801427052429033662),(15, 2371994518603841060043441947195)],#[(1, 0),(14, 26598898331874800413317250494),(15, 77137487462859311422699102627787387032022643212028728489967228),(16, 4092663672989118018075952354473041825253002539982374402189165219531793987212704692721600040961294519)],17723⟩⟩,
  ⟨15,256,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(13, 309532514801835810363270400),(13, 9272993303815222973516449059840)],#[(1, 0),(13, 309532514801835810363270400),(14, 376153171752204639430880158396388534698736531873114510337759488)],5120⟩,⟨#[(13, 309560590746316099385501689),(13, 7623855885338130611593227015168)],#[(1, 0),(13, 309560590746316099385501689),(14, 309260293127331812623676228025498846460863296182618221583424505)],5120⟩⟩,
  ⟨16,256,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(14, 19810848342747816555329256755),(14, 19810849523411499265093451059),(14, 19810849523411499265093451059)],#[(1, 0),(14, 19810848342747816555329256755),(15, 51426961445677195701352071697598455987882324012287124180499046),(16, 2187355870545645724754371055400456548741462527972870963036937420790876390701916747212990917277431705)],15668⟩,⟨#[(14, 3273281273750716830747276937052160),(14, 3722980324181681210928232392556544),(14, 3722980324181733380626315852382208)],#[(1, 0),(14, 3273281273750716830747276937052160),(15, 36325641507540412182662763646596333472497479333174192576024552243200),(16, 4734613505021375342596422422756301316623112459565745234094451095875309540908868715330909464746670307868672)],12151⟩⟩,
  ⟨17,512,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(16, 2555624462704768778452769156628480),(13, 2321420947934803488273334272),(1, 0)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 13269599436545398980665813959578660100341134858647500418923230134272),(16, 68899699468390193899864694612784319342211434330995438295481578852799058131228072572369825792278921216)],40960⟩,⟨#[(16, 2555624462704768778452769156628480),(13, 2321420947935084963250044928),(12, 14510651610237753882574848)],#[(1, 0),(16, 2555624462704768778452769156628480),(16, 13269599436545398980665813959578660100341134858647500418923230134272),(16, 68899699469154105703372552329857878080373973908363429163618935593803525610224056133636882218610589696)],44032⟩⟩,
  ⟨18,192,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(14, 2920756116422057817850553051386405),(14, 2920756116422057817850553051992613)],#[(1, 0),(14, 2920756116422057817850553051386405),(15, 30330634214257412735714314704841929146489736443896173944795365188682)],4453⟩,⟨#[(14, 29712374398524139849569036193),(14, 192365978584633818433348886866432)],#[(1, 0),(14, 29712374398524139849569036193),(15, 998928884210333318839545675223114990752856536206282429121787122081)],1344⟩⟩,
  ⟨19,576,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(15, 34227610749947287446595269820416),(12, 14510652475139988570243072),(1, 0)],#[(1, 0),(15, 34227610749947287446595269820416),(15, 1388441549939541414122960295043992172410428887128044044516589568),(15, 56321880453205530281397618664987573492429806128942330240498242237063455907889837586297108037632)],30144⟩,⟨#[(15, 34227610749947287446595269820416),(13, 1547613966826159415068983296),(1, 0)],#[(1, 0),(15, 34227610749947287446595269820416),(16, 11373933191412440073040170771137139273264151169547718912638372020224),(16, 59056837578955818889187184303553937601297477455842356944676330133798190328287390104490309390664990720)],32192⟩⟩,
  ⟨20,256,(-7),(-11),#[39],{19,59},(1, 18446743523953737727),⟨#[(14, 3894341488562743757134070768742400)],#[(1, 0),(14, 3894341488562743757134070768742400)],(-256)⟩,⟨#[(15, 83076749736559603455915353014564864)],#[(1, 0),(15, 83076749736559603455915353014564864)],(-256)⟩⟩,
  ⟨21,384,3,(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(17, 71459717631819476217557872637419009867776)],#[(1, 0),(17, 71459717631819476217557872637419009867776)],(-3456)⟩,⟨#[(15, 747702156600474111256012641345226752)],#[(1, 0),(15, 747702156600474111256012641345226752)],(-384)⟩⟩,
  ⟨22,320,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(12, 3249593792436841970460029096),(12, 41457694607784004206447327327)],#[(1, 0),(12, 3249593792436841970460029096),(13, 14167992652719839398783232909530400691601452935221737212167)],2311⟩,⟨#[(12, 8065954544929083634125246881),(12, 41455725380960647564394235999)],#[(1, 0),(12, 8065954544929083634125246881),(13, 15694358234169660714410155001258150883460582289523125258752)],2560⟩⟩,
  ⟨23,704,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(16, 2859866796573078786706471301191680),(14, 2515226774149080270960436438892544)],#[(1, 0),(16, 2859866796573078786706471301191680),(16, 213972250758748888286225267164646244509501999109295924917863652066891776)],46848⟩,⟨#[(16, 2859866796573078786706471301152768),(14, 207983296273138390977279426560)],#[(1, 0),(16, 2859866796573078786706471301152768),(16, 14849327199685602960199975200261700115735224056524685376516599578624)],46848⟩⟩,
  ⟨24,256,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-1024)⟩⟩,
  ⟨25,640,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(13, 773901435355549190571687936),(13, 12677279714813765751091436196864)],#[(1, 0),(13, 773901435355549190571687936),(14, 514267256257329916799032337401028565660807998947070905732305920)],5120⟩,⟨#[(13, 773901435355549259291164672),(13, 15212580915274836803121951283200)],#[(1, 0),(13, 773901435355549259291164672),(14, 617117568574787951784573178731624118686696613105304457340524544)],6144⟩⟩,
  ⟨26,384,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(11, 37274850024528104390656),(11, 284123005669515507972898648)],#[(1, 0),(11, 37274850024528104390656),(12, 703609412719765301921473908162104258725695374866351960)],1880⟩,⟨#[(11, 7022189743644440264960),(11, 245418489975915895802285912)],#[(1, 0),(11, 7022189743644440264960),(12, 607767600699608441758992381466095082981657159924025432)],1880⟩⟩,
  ⟨27,576,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(14, 44571282242445003792522119694),(14, 3650922863060212327958248922789646)],#[(1, 0),(14, 44571282242445003792522119694),(15, 18956906722292469988360754692374611944311379576751497402795292508444)],14094⟩,⟨#[(14, 44571282331568090674967925665),(14, 1977294140395666844160128248228930)],#[(1, 0),(14, 44571282331568090674967925665),(15, 10266731951991766170452251025718716643541609473762838051952537026531)],11330⟩⟩,
  ⟨28,384,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(14, 7507283417168065625041565513),(14, 486777832301250214305430143860041)],#[(1, 0),(14, 7507283417168065625041565513),(15, 2527591622498095464399059676088905061960147665762605603305799906450)],15689⟩,⟨#[(15, 604720115934519282963276303043659264),(15, 604720115818459384670764945882744320)],#[(1, 0),(15, 604720115934519282963276303043659264),(16, 803796746782828950233018525574410006099235364601945947888356198161845248)],16443⟩⟩,
  ⟨29,896,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(15, 32326212226170223105631305357312),(14, 3083045105021139849983632743605760)],#[(1, 0),(15, 32326212226170223105631305357312),(16, 262281105146347502074202729754704398081968793812370007849339652099046912)],32256⟩,⟨#[(15, 32326154197730881603430919438336),(13, 11410712406560322341516150313472)],#[(1, 0),(15, 32326154197730881603430919438336),(16, 124244071922921975627228785195927487198181216091501406537309003316204032)],32256⟩⟩,
  ⟨31,960,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(15, 28523086336330470528670236691200),(14, 3083040154772139982981163208678656)],#[(1, 0),(15, 28523086336330470528670236691200),(16, 262279841369922275827364049461817853386176630991902039400371484234901504)],28928⟩,⟨#[(15, 28523096007737027445978512228352),(13, 18382713374342060576437996363008)],#[(1, 0),(15, 28523096007737027445978512228352),(16, 200163176425326459688973858774246658330031237210981298765998891319958784)],28928⟩⟩,
  ⟨32,512,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(14, 3644044452167735941949371078148096),(14, 3644044452167957302878255592767488)],#[(1, 0),(14, 3644044452167735941949371078148096),(15, 37841074775469293596907400344338475812031130810111924383937644724224)],11498⟩,⟨#[(14, 39615428542004124773345046762),(14, 39615428541986110374835564778)],#[(1, 0),(14, 39615428542004124773345046762),(15, 102850312083467404400239729225084943880495601295177156982890964)],12522⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,64,(-6),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(12, 17479029625437707699490816),(14, 2807340174749204757748111181351775),(14, 3818045058101158457238030459934676)],#[(1, 0),(12, 17479029625437707699490816),(14, 889718065058050357696813025392752324137296218809634764213455711),(15, 1395450405535725921911419327998130770508831366919193303760803718100126399175388092742619728396821299)],10862⟩,⟨#[(11, 112884630718929519495168),(12, 78252705636304736206783471499),(14, 4587585661520171615296877319321673)],#[(1, 0),(11, 112884630718929519495168),(13, 24799949345795239317852906347264654319824442506690490830731),(15, 1236243338835823425582340042961081717701065341097025148778633227520120907132405868047470760229783508)],19983⟩⟩)
private noncomputable def test := oneRow pins free more 32 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h19 : q 19 = (7,5)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (h62 : q 62 = (6,7)) (m53 : ([6,15] : List ℕ).contains (ix (q 53)) = false) :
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
        32 * (∑ d ∈ range (64+1), parityCharge 8 d) < 32 * (4*((137612:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,19,23,29,35,41,47,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (7,5) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e53 : i = 53
    · subst i; unfold more; rw [m53]; decide +kernel
    simp [more,e53]
  apply account q 32 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.Da9c6b99c219c

namespace TileEight.Pack.D59ee65a95080
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[11536,11856,11956,12384,12016,13268,10428,13328,12656,13520,10100,12180,9936,13108,14548,13824,9936,15656,10428,12992,10832,13428,9544,19092,12840,13488,13816,15804,11064,27244,11216,15560,13176,12376,13468,26460,11536,12796,13004,16462,11536,20128,11536,15132,16320,12176,11536,28420,10428,15400,12988,15248,11536,16072,13436,16924,13360,12808,11536,34692,11536,12872,17612,15624]
private noncomputable def cols : Array ℤ := #[0,(-360),(-3832),(-5376),(-5376),(-3832),(-328),0,(-376),(-5376),(-7928),(-9056),(-9056),(-7928),(-5376),(-288),(-3832),(-7928),(-10000),(-10896),(-10896),(-10000),(-7928),0,(-5376),(-9056),(-10896),(-11408),(-11408),(-10896),(-9056),(-5376),(-5376),(-9056),(-10896),(-11408),(-11408),(-10896),(-9056),(-5376),(-3816),(-7928),(-10000),(-10896),(-10896),(-10000),(-7912),0,0,(-5312),(-7928),(-9056),(-9056),(-7928),(-5312),0,0,0,(-3776),(-5376),(-5376),(-3800),0,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,some (2,7),none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,some (6,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (_i : I) (_s : S) : Bool := true
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,2,(-6),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(7, 352397788711936),(8, 10979837601753597968),(10, 623897041526328243126664)],#[(1, 0),(7, 352397788711936),(8, 793948637869649893898636557092399120),(10, 1120165477729609929425653874688384140532196074633861202792356954520)],416⟩,⟨#[(5, 17456964096),(8, 9536509117343215740),(9, 3511739394989353007476)],#[(1, 0),(5, 17456964096),(8, 688396117398175959040665197027298428),(10, 843347626010943958181400309614135702414876609470677206608720167408)],520⟩⟩,
  ⟨7,6,(-39),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(10, 978633132324892262400),(9, 2165966473965736200),(12, 3817535921805074457136368),(9, 2954949094005631254848),(7, 59004220128375912),(10, 48202297961021344399360),(9, 6480347424)],#[(1, 0),(10, 978633132324892262400),(11, 9460788832274265450101048947264188465841094920),(13, 1571441649845173239911394983589694406158425816085412495689388839638604540524695032),(13, 12029896743193202357452695827867387359301443781112646485545665720134719462618128810309150885995590268887669739320),(13, 39461440048681847786280250821231207365883340905779531677095081063058074922090560916223151190815485847124595559871477259453009160264331693984),(13, 106916693605231587314079509415942782750721160154908762559287993537749119546895984311846858603266508771672893331847093786818478954601742466643780339780070414903999860640),(13, 264712911763846714431979841054139246878327189535853051431670697166549209034420641392823198331655656098869297538751381509038278913666809164916678569811295496097559451189685813704823024625702277312)],5978⟩,⟨#[(10, 978633132324892262400),(10, 652323528266713198116864),(11, 49619453879274318397680),(8, 13889312357458417856),(7, 59004220128375912),(10, 978633132324892262400),(7, 54467057261752368)],#[(1, 0),(10, 978633132324892262400),(11, 12621069769666684714614600731926516382623090769920),(12, 3997301558602849942333238598295568851901766448116796716841163326204850599100656),(12, 104202557268382043244541820953363685962748762639582023959132450386449444476832274187130509668731239530928),(12, 2297238623644528001292463559844439619159312099607787800510064138430914369827291116180749266945017775030023151332241144294466290200),(12, 44435057924892189375589019973397601081304240924826792099402488506337466244268890211191150514522726578043953051983233740421310236515742205604750207879643672),(12, 956777041805992572664309279606870412741682157630675698902851790544702962186673322950841526069870023100518910882273327376914707461158973248535247010800249779111761227601098284040776)],3666⟩⟩,
  ⟨8,4,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(6, 1108919485440),(10, 727936849362428080827392),(9, 2953359306836995498016),(11, 184268546218177072512598118),(10, 1038921301859235841802832),(9, 2953359305737483870240)],#[(1, 0),(6, 1108919485440),(10, 859439754268038294637512698911037445660355584),(10, 1541723553576242626195493406537371348833693132047531662786614701088),(12, 301739833659663153126512173751951726897266319866241441359987918912101308713929455452681331061821287764102),(12, 8219842101174278609825007549576375007879161919620394992436364329162195438745421589508519471744198093196820038849054318726955274966),(12, 175758722238130805167211900635082295102880143337879339577242105013854927820057303184755093860560268670157031175209034272557450503695920004610609568848286454)],2779⟩,⟨#[(6, 2225611048960),(9, 2022702881309938080),(8, 14465764588141975696),(9, 9037499400445127445),(10, 860301253725632875635248),(8, 9835993528115681360)],#[(1, 0),(6, 2225611048960),(9, 18656141194455913871911933135129117088),(10, 329602816799435623673345961774462851905077982711808881249401520688),(11, 104474838398029390907577931160865045040747480548284660001856453295017740592259661041110162811717),(11, 73185138275254995275546676487944752527255941053092186205135310158362626545489532475442814950216718427809869945283505525),(12, 55746218102726277863624684409127216434850515299971669875048839127638041138901154067571585458802647370560694090576636801765692524656796381107677886316533189)],1949⟩⟩,
  ⟨9,6,(-23),(-35),#[8,17,26,44,53],{35,62},(3, 4483644095974021144613933816005030429049751223087113100141),⟨#[(8, 45190445321199616),(8, 3458888349416733920),(9, 3401492260740545927168),(9, 3910718053472844052840),(10, 774468630363073050939984)],#[(1, 0),(8, 45190445321199616),(9, 4118009513227212970765778598280196980960),(10, 685456453537508256888834641584470988409007992473271118135925539040),(11, 438298974719354648943275122675129912435322491817448555113518419959783156817312349544667082605128),(11, 117954554777167608089770154311122577976727993690465332126279573438226464195716725709934363823702116832554361145682150552)],1734⟩,⟨#[(8, 41817143646397440),(8, 9837163410169044144),(8, 2050386876207502480),(9, 2182055662480961737028),(9, 4029183968749914661300)],#[(1, 0),(8, 41817143646397440),(9, 11616879129952501255795086618002314143920),(9, 129159923766187616633081532518621281126265457996933431019840),(10, 778108367850409754767111709350721398289595530918076542995981286188379000250973163397764),(11, 65918037377192124058226529087409038928493650800473217537924510411263917188130431952116648718221675401995910580011459640)],1206⟩⟩,
  ⟨10,4,(-24),(-14),#[9,39,49],{19,29,59},(2, 340282366604025208943407449743004270591),⟨#[(8, 7527767294559160424),(9, 3223090213308780096000),(8, 12684546680172853408)],#[(1, 0),(8, 7527767294559160424),(9, 38615017599869904227903057286335061981800),(10, 1036059779440445469010018776004068730158213595603196070716039984392)],613⟩,⟨#[(8, 11000042745237633160),(8, 14834238376315256848),(8, 16195120181895270560)],#[(1, 0),(8, 11000042745237633160),(9, 30432302977594094819593152500398866895000),(10, 956998452697678443811741261572745284391988616005672762005234426168)],501⟩⟩,
  ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(10, 1089457852830287052800),(7, 59004220128375912),(1, 0),(5, 824928133912),(6, 175922542021160)],#[(1, 0),(10, 1089457852830287052800),(11, 2386631634098582758336755124149412518968564957288),(11, 360657575546353864931900612804142175201295345290381413831836762764263528),(11, 67022695021625328703848418137507500212993686221097331098402246062890394269620029925051051638912),(11, 13281883702454336397394924043703321422967187484705099096275631653643470853229225518580096702895207824113551536182968488)],1134⟩,⟨#[(10, 1089457852830287052800),(7, 36310289309769792),(6, 3908420472320),(6, 175965491855400),(1, 0)],#[(1, 0),(10, 1089457852830287052800),(11, 1472746877975692804599228702128483224801689698368),(11, 222555235586269146275218340481785152689310096162555998278118642093621312),(11, 54501034877040860655971667511491622263837162335864794197973830994047415847012061515590653755496),(11, 8235963532321514106511695492710484042691269392007331549979490344789832681589745670693742063631905902622637237802680424)],1126⟩⟩,
  ⟨12,4,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩,
  ⟨13,12,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 73234168738190605615104),(7, 68081792455818360),(7, 40922448397741128),(6, 211141410357296)],#[(1, 0),(11, 73234168738190605615104),(11, 2752721103051871502622990849728806900754335055992),(11, 664563699477680177170996166007101045090021596385914521795574136144462016),(11, 125469353148498513068167226789987714510960495776022848478345596856211706383671129191028026147056)],1296⟩,⟨#[(11, 73234168738190605615104),(7, 40778706729310272),(7, 40851529897485384),(4, 2290092040)],#[(1, 0),(11, 73234168738190605615104),(11, 1656059395704403558137959143303691606947843342400),(11, 498840867796872249599641613745313009672661697880794479350676598384967816),(11, 79556588330467571900106600683450429686775697366597080778854037689656003480925246202610486313104)],1192⟩⟩,
  ⟨14,6,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(9, 2954365871269701787704),(9, 2438868091466384683008),(9, 2438868091459935940608)],#[(1, 0),(9, 2954365871269701787704),(10, 814707446277460531675355143588660272215179320),(10, 1396674633918237849956244105842828817089946539250465093147865202744)],344⟩,⟨#[(10, 83028547706148061736),(10, 83172715774045815336),(10, 83118619698779357736)],#[(1, 0),(10, 83028547706148061736),(11, 803611412383424578344087259842836461468533840),(11, 121438323170912664948226634608394271663886284515263541955562294052472)],600⟩⟩,
  ⟨15,8,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(8, 9069323813945440),(8, 2305878193587904640)],#[(1, 0),(8, 9069323813945440),(9, 2732921418577015013810592961270336585952)],128⟩,⟨#[(8, 9051731624206336),(8, 9250428818993209472)],#[(1, 0),(8, 9051731624206336),(9, 10915674983079475598775890327604195049600)],128⟩⟩,
  ⟨16,8,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(10, 37037841174077421216),(10, 37037849970200871584),(10, 37037849970200871584)],#[(1, 0),(10, 37037841174077421216),(11, 357509417373774327071863930615880821315667264),(11, 54025295677317334453331963551363485115236656792350218617318559975392)],672⟩,⟨#[(9, 3843132118524860841984),(9, 3843852694465244315648),(9, 3843852694465244315648)],#[(1, 0),(9, 3843132118524860841984),(10, 1160728675701115891232771203860411359636258816),(11, 4308739650945731145704091352288585082531418815543914744621004593226121216)],416⟩⟩,
  ⟨17,16,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 73234168738190605615104),(8, 63297650830663680),(7, 49929671459351552)],#[(1, 0),(11, 73234168738190605615104),(11, 11067793514131943555070692157997372705588838400),(11, 305497709071199244326602066203774890499216377523215418335801564171534336)],1336⟩,⟨#[(11, 73234168738190605615104),(8, 63297547751448576),(7, 390075558276096)],#[(1, 0),(11, 73234168738190605615104),(11, 11067793514131943555070692157997372705588838400),(11, 1672517684261330496428401555459584991146407982749912957096927105581056)],1336⟩⟩,
  ⟨18,6,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(9, 2658926908849413759224),(9, 2658926908849413759224)],#[(1, 0),(9, 2658926908849413759224),(10, 803415282071959272149999587486747975936778736)],242⟩,⟨#[(9, 1477470597003547320608),(9, 1477758827379699032352)],#[(1, 0),(9, 1477470597003547320608),(10, 446385407873140523438464689978427886696579648)],154⟩⟩,
  ⟨19,18,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(10, 978633132324892262400),(8, 42951668384962560),(4, 2282258568)],#[(1, 0),(10, 978633132324892262400),(10, 1155568315934712568022657673716208870703104),(10, 14541158800358191581234412305529310285199917497734718425398075400)],990⟩,⟨#[(10, 978633132324892262400),(7, 354614143887360),(4, 2282258568)],#[(1, 0),(10, 978633132324892262400),(10, 1155472517966312538425905521334057991749632),(10, 14541045702079416754939359498813133781087130011307003507427336200)],918⟩⟩,
  ⟨20,8,(-17),(-7),#[39],{19,59},(1, 18446743523953737727),⟨#[(12, 604832006879969496795328)],#[(1, 0),(12, 604832006879969496795328)],(-72)⟩,⟨#[(9, 3545235878465885012352)],#[(1, 0),(9, 3545235878465885012352)],(-8)⟩⟩,
  ⟨21,12,3,(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(12, 65004094650393713148124987392)],#[(1, 0),(12, 65004094650393713148124987392)],(-108)⟩,⟨#[(10, 680352923012946840552000)],#[(1, 0),(10, 680352923012946840552000)],(-12)⟩⟩,
  ⟨22,10,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(7, 1396032803840),(7, 45213292524349520)],#[(1, 0),(7, 1396032803840),(8, 417015898542178661576212710191298640)],80⟩,⟨#[(7, 177317893248000),(7, 45213292524344400)],#[(1, 0),(7, 177317893248000),(8, 417827194926324728393126619777628240)],80⟩⟩,
  ⟨23,22,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(11, 82094373880443883930800),(9, 2145595096618466705408)],#[(1, 0),(11, 82094373880443883930800),(11, 5312937336690395252316299662830513479474603852976)],1432⟩,⟨#[(11, 82094373880443883929600),(9, 5772784068158717952)],#[(1, 0),(11, 82094373880443883929600),(11, 12407014922842621543524000914360323287153819648)],1432⟩⟩,
  ⟨24,8,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩,
  ⟨25,20,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(8, 22694506406109200),(8, 11551733216676176048)],#[(1, 0),(8, 22694506406109200),(9, 13651275550627789405385630755258850484416)],176⟩,⟨#[(8, 22712098592165952),(8, 8079457903972470960)],#[(1, 0),(8, 22712098592165952),(9, 9559901364524949694690569232156438200560)],176⟩⟩,
  ⟨26,12,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(7, 9008874494107664),(7, 45178383030300752)],#[(1, 0),(7, 9008874494107664),(8, 500093287075252768679915432846594144)],96⟩,⟨#[(7, 212227387300872),(7, 40639599030833232)],#[(1, 0),(7, 212227387300872),(8, 376287549921932320515879711989074008)],80⟩⟩,
  ⟨27,18,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(10, 83172874361468600744),(10, 179542241134285970465344)],#[(1, 0),(10, 83172874361468600744),(11, 3473565685062494479792203884899336642978245608424)],576⟩,⟨#[(9, 297027622060217634816),(9, 3621330107343845867880)],#[(1, 0),(9, 297027622060217634816),(10, 591645623997178560879253144507753022909497704)],392⟩⟩,
  ⟨28,12,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(10, 37778986117723333493360),(10, 56668452049047194862208)],#[(1, 0),(10, 37778986117723333493360),(11, 1827412787860761852177570251914600353313992541424)],672⟩,⟨#[(9, 2736184488112653598768),(9, 3105982368560449609816)],#[(1, 0),(9, 2736184488112653598768),(10, 881805961421975950697733399518630227409469576)],384⟩⟩,
  ⟨29,28,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(9, 1330191088721909047296),(9, 2881298051425353437352)],#[(1, 0),(9, 1330191088721909047296),(10, 636149070329416399837499694224394381930291368)],312⟩,⟨#[(10, 923365124986844774400),(8, 12162067550743087272)],#[(1, 0),(10, 923365124986844774400),(11, 3847241241855644423847607213710075356268451479720)],1000⟩⟩,
  ⟨31,30,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(9, 2170196857832140800),(9, 3324741611034677207400)],#[(1, 0),(9, 2170196857832140800),(10, 502420907583751579797093912674960051515392360)],360⟩,⟨#[(10, 812585519719912243200),(9, 2808232776970809762096)],#[(1, 0),(10, 812585519719912243200),(11, 6953378497637380309505828546745132187997370810672)],944⟩⟩,
  ⟨32,16,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(8, 17343609075426934784),(8, 17343609144146411520)],#[(1, 0),(8, 17343609075426934784),(9, 40903154716987975827090589061335190896640)],240⟩,⟨#[(10, 73940318971486511664),(10, 73940318868407296560)],#[(1, 0),(10, 73940318971486511664),(11, 714364832942173829376607070689094230930932832)],560⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,2,(-6),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(7, 352397788711936),(8, 10979837601753597968),(10, 623897041526328243126664)],#[(1, 0),(7, 352397788711936),(8, 793948637869649893898636557092399120),(10, 1120165477729609929425653874688384140532196074633861202792356954520)],416⟩,⟨#[(5, 17456964096),(8, 9536509117343215740),(9, 3511739394989353007476)],#[(1, 0),(5, 17456964096),(8, 688396117398175959040665197027298428),(10, 843347626010943958181400309614135702414876609470677206608720167408)],520⟩⟩)
private noncomputable def test := oneRow pins free more 1 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h19 : q 19 = (2,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (h62 : q 62 = (6,7))  :
    siteScore q ≤ 137608 := by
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
        1 * (∑ d ∈ range (64+1), parityCharge 8 d) < 1 * (4*((137608:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,19,23,29,35,41,47,59,62} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h11]; exact Option.some.inj ((show seat pins 11 = some (5,7) by decide +kernel).symm.trans eq)
    · rw [h19]; exact Option.some.inj ((show seat pins 19 = some (2,7) by decide +kernel).symm.trans eq)
    · rw [h23]; exact Option.some.inj ((show seat pins 23 = some (7,1) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (7,7) by decide +kernel).symm.trans eq)
    · rw [h35]; exact Option.some.inj ((show seat pins 35 = some (7,0) by decide +kernel).symm.trans eq)
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D59ee65a95080

namespace TileEight.Pack.D3121f6f002d3
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,2560,3360,6784,3840,13792,(-8992),14272,8768,15861,(-11616),97440,(-12928),11979,24107,18693,(-12928),33964,(-8992),37195,(-4211),14816,(-16064),152736,10368,15264,18993,32634,(-9600),217952,(-7168),30779,13056,6400,15573,211680,0,9952,11680,44513,0,161024,0,28779,38668,4992,0,227360,(-8992),31115,12256,29623,0,35178,14560,41040,14272,9984,0,277536,0,10880,140896,31179]
private noncomputable def cols : Array ℤ := #[0,90571,61696,49344,49344,61696,90443,0,90304,49344,29056,19840,19840,29056,49344,90848,61696,29056,12288,5120,5120,12288,29056,61696,49344,19840,5120,1024,1024,5120,19840,49344,49344,19840,5120,1024,1024,5120,19840,49344,61696,29056,12288,5120,5120,12288,29056,0,0,49781,29056,19840,19840,29056,49781,0,0,0,61808,49344,49344,61696,91312,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,some (6,7),none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 19 || !([23,58,61] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,16,(-6),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(10, 738230191724846645248),(11, 164461146663885660118581248),(13, 11675064337702131071639573851691)],#[(1, 0),(10, 738230191724846645248),(11, 24864803347592220660506437236219033877444628054016),(13, 88084653640954728245257647242108066879787114240072468221065835329400272574622197968427)],3691⟩,⟨#[(8, 18155411957891072),(11, 203099581508721389372419264),(12, 63981999668865336006930513003)],#[(1, 0),(8, 18155411957891072),(11, 30707242126643967220963041335365770140261638735040),(13, 70597431887252125063945664948727640762007538341763184519714388313642371604147616969003)],4587⟩⟩,
  ⟨7,48,(-39),(-49),#[6,13,20,27,34,48,55],{41,62},(3, 6277101688618583767756498964231651823593679172935774109695),⟨#[(13, 2069933680631494108780167168),(12, 3490681520055367919405616),(15, 8224145377188674885614313269504),(12, 49212327123350154340482812400),(10, 1133970934892186188055488),(13, 509625349787637406817421099008),(11, 174142000257359093795390592)],#[(1, 0),(13, 2069933680631494108780167168),(14, 41980956662375934424533034944376846964598092318693784291888),(16, 14627678938539345064283695958810284395150330347119062841574947269115636927482395464920182691877385008),(16, 1849181880976760060674957649689531679545896251762084972066175691420920967653731837462322459151957653041388286098856058195331897914214612256),(16, 13224560482780101047304747943774645769498491919180549853368190082190628570005594643834225839595112086093994747794583799821408632613544651488755298975977068954104756294418656),(16, 72682989461759482373328133387222781273994152010396058854930989559646946921949142717902066404621682418690274310660271923685990404888389055786586549063211112112488416319899463157980278300544559558062283718880),(16, 494604637582313034710710939036048533349970674096577007439420028493434406373370240869020870595427777968758089419328047888208861050708857348923586086256232175209792812424169469363926598552906191964094014711554265880168089836180528299572757856)],47792⟩,⟨#[(13, 2069933680631494108780167168),(13, 11885705749472117416235322720256),(13, 1276840082340675561301475328),(12, 41694417616198235876747970768),(10, 618052396157721641496075),(13, 2069933680631494108780167168),(9, 3548692391179875188736)],#[(1, 0),(13, 2069933680631494108780167168),(14, 482152819706028202935457677765218608187636541238132680252456960),(15, 320421783769911280659574948698697899914624284732924398458018814342146530731623050007421398703669248),(15, 18833091515889447970387566798602270137199522911565643311622631854935375167429971855840710657107898761574520649784107567793417226448),(15, 821407332401014763228369895904043541229580179042963750902847511038186444507952522569348346400442620936381732208514516508734564268049595135764134017231045597694683),(15, 33320239945289478584440903223811976705813674693875995940352118325298282487021585390561741680966795956305303537260964692920846766927158447992948124205254126343612230082392116683556744241116711643),(15, 1421034594448955366831728727168852771132628121196772186795286317486773502193465014558683750741461485298119600668262915789158856045519829397888604824168271557971668152355235390721049085053849646588697068161193486919184757394139)],28099⟩⟩,
  ⟨8,32,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(8, 13889102078665605312),(12, 76674287678585590400288534528),(11, 279715278209223047356473147),(13, 16427464450410243406881905014827),(13, 18076400664575688653487150775429),(11, 279715278218318207541436219)],#[(1, 0),(8, 13889102078665605312),(13, 25473185408894306994249986622808305661242242456935268835520),(13, 91164795442472792479099798021297947919769858432696569129148658442811854200352965838843),(14, 127516457631043345836403000195969277825655612484762847051474782107424824620310866791433449447116536972791982515639048232998),(15, 2190431565679626997064308820954590904985613573001539878470296765136271615558355933955560395819789214106478415475415477536473140456646438773182312521735033926663339),(15, 97101858215732169951326202877799199285523243613115992619025085035631120304187707177707677013619287615345636136393169145564099433691638460935375467406311192411463455245412348656135890196562494438)],21793⟩,⟨#[(8, 13889102078665605312),(12, 3657025200045808988241675),(11, 244322313545420415676876368),(13, 15134426413464304466136820266229),(13, 15094807491781527602295853422416),(11, 183846493355617537000342720)],#[(1, 0),(8, 13889102078665605312),(12, 71924007935522259619312079350067575383338028212469707),(13, 27444982489696154162713728641388881229090470454226134110733501933811390731372338574875),(14, 79893708479565059883300791057445077728753590205966269323027433175512422517607952442543889553821182767707190848594118978320),(15, 1539521641043574036315547907015572695075290018818031986682811743118537532593554461512804547613965845653033560623002319925691740810650195542509373432680913170350688),(15, 67868480614268465025060714410335929737598601998857256941371665099460098043658127134450514285372620000993043531148909109817494197990237088220044988852652020446463709318165834084421366853596628768)],19083⟩⟩,
  ⟨9,48,(-23),(-35),#[8,17,26,44,53],{35,62},(3, 4483644095974021144613933816005030429049751223087113100141),⟨#[(11, 80319448689589432221696),(11, 29117793516329588731381),(12, 46124527334203456087943041024),(12, 51780713189213714774764771573),(13, 12914190653947356975354781373152)],#[(1, 0),(11, 80319448689589432221696),(12, 99415173878747997627147422077195908667128416523765),(13, 36188641474297152343426592068014858745283457725816814550058316987041197594153673205237),(13, 190203793292842921338128536271371601856308275335737948204647028640170021310678195624159423945269509830540643356394),(14, 32854400445094474005507447259606350091030728969284894056161755849147868704507226283416237285245719042353427252128033904973151734144784270765739483505098)],12074⟩,⟨#[(11, 99218137994110964465664),(10, 756156815407217021812736),(11, 107991856105210060944725120),(12, 37340745764407952502560958485),(12, 76152560314902107919944171264)],#[(1, 0),(11, 99218137994110964465664),(11, 14637149519376674607959867331916275819150813298688),(12, 9803673917703374422996199973020569970139026451011009575295482244442763913069696),(13, 123423053006721552327104698132961873037041536738913938267944757737064642040244894470397438509002526877398425316501),(14, 23081632146842444949433727854323604245001362954969150165540130712213252116351236917223013067448179221875359256705580039589694900804098095180480628743061)],9232⟩⟩,
  ⟨10,32,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(11, 183814204657359857111139520),(9, 4030628985765319093173),(8, 9223512776499036288),(11, 191765903858973266016054517)],#[(1, 0),(11, 183814204657359857111139520),(11, 37761414833952548397046853835572329414457063353973),(11, 6148791887344694042537437190158029542395253443803051261965496836974685941),(12, 427051228598044824111255267857045469850646779434230852610514569712151940293627893349103283558864717261802)],3050⟩,⟨#[(10, 920578999248308142878475),(11, 154818099685909795002385408),(8, 13093430544047617280),(11, 174160917393406686161536128)],#[(1, 0),(10, 920578999248308142878475),(11, 41193355382239264664719003472593387934571902295819),(11, 6849877042540917459488543705860186292919839865952570616342483908968449803),(12, 439097170924594887693011863715955106614043211601448693775401623951000619011812476074943722979807018617739)],3136⟩⟩,
  ⟨11,80,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(13, 2302085221541614904592039936),(10, 1134474893319988480771008),(1, 0),(1, 0),(9, 4140141153889642840512)],#[(1, 0),(13, 2302085221541614904592039936),(14, 96468856687218489512702104631017410363434267451557476606936000),(14, 30572201020720889996666410277470044619910568105148195700879649330847213361268935054149551040),(14, 9688717243553730944551050135649655103622833905822078929969127122841216369434939334039826948693695750683438415955456164800),(14, 4502672862557436880172815497198795376092399693612475075046750188229654429257231029758194645861840957912461483140822981484849134782300785459612506654080)],9200⟩,⟨#[(13, 2302085221541614904592039936),(10, 618052396157721641496075),(9, 5775866522186711040),(9, 4030628985765318885813),(9, 4140141153889642840512)],#[(1, 0),(13, 2302085221541614904592039936),(14, 52576682387678292941761401903948975359011660280595235241902603),(14, 16662215754278207695553313256280074833903698506896026078407013958202533450695049899570020875),(14, 9688717245959372513666201257738434656370686126388755977285599999978414102943156247893460596230697128085763976126873469888),(14, 4502672863319815124928515728334109269165547780773852733963528608807456952236530981376808676127642285427735903333546749596492285623841604517768920565120)],9520⟩⟩,
  ⟨12,32,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-288)⟩,⟨#[],#[(1, 0)],(-800)⟩⟩,
  ⟨13,96,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(14, 154752403594988373025389281280),(11, 175833405300377315572757643),(10, 680685504838229400552000),(7, 66383750421626997)],#[(1, 0),(14, 154752403594988373025389281280),(14, 116860481690813970147958580650600637996646390726187393582548107),(14, 55369007772173504193663873789474769684422852900303279743059918422892397458099917647104886475),(14, 18727379909893035645820809721968204675719603188178650711447578533840318793707551814637321231142250748081803588999246251840)],10240⟩,⟨#[(14, 154752403594988373025389281280),(10, 781133143136240927397525),(10, 680685504838229400552000),(9, 3541788394984398913920)],#[(1, 0),(14, 154752403594988373025389281280),(14, 66439723113310128778136537700970536458385180657942438970999445),(14, 39390031553489656551685573581401400568079917772011953402233959720125489712559666973538338005),(14, 16356810529045382274129115627667692035182535793675109135852564389765891629260668364278420778640677593910041170243821586005)],10005⟩⟩,
  ⟨14,48,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(12, 50453727506762777302110306304),(12, 52216710245270913531427684352),(12, 52216279962149832381747167232)],#[(1, 0),(12, 50453727506762777302110306304),(13, 32535424013247684311236876698476759286646048183540172455936),(13, 121521803982970979020869319259263518202673913049940985010153869670812260739732444020736)],2892⟩,⟨#[(13, 174113658277297403155870400),(13, 174127827106550598306108096),(13, 174113658277297442685719232)],#[(1, 0),(13, 174113658277297403155870400),(14, 3531300779990167537055330253357780788849468990076176311680),(14, 1119113888335237633992677230643215896386663706895328168382861853612964164197820661774400)],5184⟩⟩,
  ⟨15,64,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(10, 295713025488722777525),(10, 604758345942870361036725)],#[(1, 0),(10, 295713025488722777525),(11, 11700582103985963613730107790479629497315305411946)],949⟩,⟨#[(10, 295725410387580157952),(10, 1121180710893892292761525)],#[(1, 0),(10, 295725410387580157952),(11, 21684773124518232936262442501486727783245234416565)],949⟩⟩,
  ⟨16,64,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(12, 1209946476440393658884075),(12, 1209947629643441978699755),(12, 1209946476440393658884075)],#[(1, 0),(12, 1209946476440393658884075),(13, 191642885997729101787717284369016360146690478518845398),(14, 497428298669340571390882831936372670756854655663384427463349373569835206579415948668865)],4075⟩,⟨#[(12, 74504916496907746689921581056),(12, 74504916496907746689921581056),(12, 74504921220427432607886606336)],#[(1, 0),(12, 74504916496907746689921581056),(13, 47218498962912438803907829172637096007024624468370487508992),(14, 367738262987670289939584418533502246600699344902273497620281135625813844106746810659942432768)],3851⟩⟩,
  ⟨17,128,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(14, 154752403594988373025389281280),(11, 137015530117534913789952),(10, 664731305000489779200)],#[(1, 0),(14, 154752403594988373025389281280),(14, 49043545108958187333580087835561612583276699528365192773632),(14, 15542519850062532136309822426336680275158934419017939694532610324768120299151396139171840)],10688⟩,⟨#[(14, 154752403594988373025389281280),(11, 137015530117534913789952),(1, 0)],#[(1, 0),(14, 154752403594988373025389281280),(14, 49043545108958187333580087835561612583276699528365192773632),(14, 15542519848672772623954822845153282245235945912822237831334524785599065569799445094072320)],10112⟩⟩,
  ⟨18,48,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(12, 44571282023183813503130842955),(12, 44571282023183813503131060043)],#[(1, 0),(12, 44571282023183813503130842955),(13, 28249544141023243291258913907408925622459288223606870994582)],1819⟩,⟨#[(12, 29714188163029828260579510528),(12, 29716001551759250204341569792)],#[(1, 0),(12, 29714188163029828260579510528),(13, 18833316781954754313668716912970751443658464805755141755392)],1488⟩⟩,
  ⟨19,144,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(13, 2069933680631494108780167168),(11, 80319441934189991165952),(8, 13889102078678188224)],#[(1, 0),(13, 2069933680631494108780167168),(13, 5125006958082592187963355468143015841708985409588428800),(13, 2927047997694118516903048352653664463138366977644472342937392461686034628935632814272)],7984⟩,⟨#[(13, 2069933680631494108780167168),(10, 812450147590476595200),(8, 13889102078665605312)],#[(1, 0),(13, 2069933680631494108780167168),(13, 5124971877761030430649115181234507639661380902988546048),(13, 2927047910839449212291803732653648360906831652227455399255836429647529422658225569984)],7600⟩⟩,
  ⟨20,64,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(12, 30953639507163679413772487680),(12, 30953337275708775756478811136)],#[(1, 0),(12, 30953639507163679413772487680),(13, 19617954516416822768109575081495188974148470539141326575616)],1536⟩,⟨#[(12, 30953412833572501670802230272),(12, 30953563949299953499449068544)],#[(1, 0),(12, 30953412833572501670802230272),(13, 19617942543795409753352869156909034526654695059225235691520)],1536⟩⟩,
  ⟨21,96,3,(-7),#[20],{41,62},(1, 18446744073708503039),⟨#[(15, 1090408010797265213507022577150722048)],#[(1, 0),(15, 1090408010797265213507022577150722048)],(-864)⟩,⟨#[(13, 11409551771660361537144389374464)],#[(1, 0),(13, 11409551771660361537144389374464)],(-96)⟩⟩,
  ⟨22,80,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 138129580745050895602805),(10, 755947932428587951183488)],#[(1, 0),(10, 138129580745050895602805),(11, 17293965522970948897262226179303954015854933420789)],757⟩,⟨#[(10, 369295873819353088000),(10, 755947932428587950736000)],#[(1, 0),(10, 369295873819353088000),(11, 14625725961145965599733190552756827967092426670720)],640⟩⟩,
  ⟨23,176,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(14, 169609195334374674795958642112),(12, 37150594882290235783839481856)],#[(1, 0),(14, 169609195334374674795958642112),(14, 192898086894811508856068872995327293467177022132899949385360832)],11584⟩,⟨#[(14, 173323015452230815620656005120),(12, 12393703728827536865755136)],#[(1, 0),(14, 173323015452230815620656005120),(14, 54928974554210767244449019736118227435490154152276036419584)],11584⟩⟩,
  ⟨24,64,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-256)⟩⟩,
  ⟨25,160,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(11, 47269800838530361196544),(11, 193475354806548713394406656)],#[(1, 0),(11, 47269800838530361196544),(12, 479080293819873451586277305885794214758035263659181312)],1280⟩,⟨#[(11, 47269800838530361196544),(11, 193475354806548713394406656)],#[(1, 0),(11, 47269800838530361196544),(12, 479080293819873451586277305885794214758035263659181312)],1280⟩⟩,
  ⟨26,96,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(10, 201881600333491527527595),(10, 705059202194340437557845)],#[(1, 0),(10, 201881600333491527527595),(11, 17544681765115192630821272873294221070128344466176)],768⟩,⟨#[(10, 381857491754713164800),(10, 705120307034084599933525)],#[(1, 0),(10, 381857491754713164800),(11, 13643421919734669265001872884427345009982423499349)],597⟩⟩,
  ⟨27,144,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(12, 2721411977435932319025600),(12, 22285640790234114455018409536)],#[(1, 0),(12, 2721411977435932319025600),(13, 7063032705920131276926047312766419361799416827963075205120)],3648⟩,⟨#[(12, 2721412070472922243006464),(12, 55718184092629133589922974528)],#[(1, 0),(12, 2721412070472922243006464),(13, 17656935085362896646156806946647338124138940524469150550848)],2880⟩⟩,
  ⟨28,96,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(13, 898744482695204585248588001115),(13, 950737964341731319982640033648)],#[(1, 0),(13, 898744482695204585248588001115),(14, 75026274141879141865071552074756941914567476080174040626683595)],4315⟩,⟨#[(13, 10221574343802832973020633497984),(13, 9350180570518121137950419845152)],#[(1, 0),(13, 10221574343802832973020633497984),(14, 793878202125512097696892684613172210313160526969120233598484896)],4160⟩⟩,
  ⟨29,224,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 125040633717095696536924329408),(12, 52001945163740942092760778176)],#[(1, 0),(14, 125040633717095696536924329408),(14, 270021696791923440471558156563787200244374462011353459350051712)],8256⟩,⟨#[(14, 125040633717095696502564585472),(12, 52001945163740942092760779392)],#[(1, 0),(14, 125040633717095696502564585472),(14, 270021696791923440471558156563787200244374526580306033968679552)],8256⟩⟩,
  ⟨31,240,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(13, 1721755963627146633816838784),(12, 52001642784712085843642943616)],#[(1, 0),(13, 1721755963627146633816838784),(14, 270016988702205228693676686445324089234917374296397334688307968)],7424⟩,⟨#[(13, 1721755963627146620931932160),(12, 52001643006073014728157563008)],#[(1, 0),(13, 1721755963627146620931932160),(14, 270016988702205228693660352891711884188671132315240558274545792)],7424⟩⟩,
  ⟨32,128,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(12, 76671868725547338082163884032),(12, 76671868725401815519204474880)],#[(1, 0),(12, 76671868725547338082163884032),(13, 48591787077889419138977538996343163838620697161163796905984)],3963⟩,⟨#[(13, 154777707902090493879693317),(13, 154777744799722150935179269)],#[(1, 0),(13, 154777707902090493879693317),(14, 3138934025082586225241234819397112548328990336157715963914)],4101⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,16,(-6),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(10, 738230191724846645248),(11, 164461146663885660118581248),(13, 11675064337702131071639573851691)],#[(1, 0),(10, 738230191724846645248),(11, 24864803347592220660506437236219033877444628054016),(13, 88084653640954728245257647242108066879787114240072468221065835329400272574622197968427)],3691⟩,⟨#[(8, 18155411957891072),(11, 203099581508721389372419264),(12, 63981999668865336006930513003)],#[(1, 0),(8, 18155411957891072),(11, 30707242126643967220963041335365770140261638735040),(13, 70597431887252125063945664948727640762007538341763184519714388313642371604147616969003)],4587⟩⟩)
private noncomputable def test := oneRow pins free more 8 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (h62 : q 62 = (6,7)) (m19 : ([23,58,61] : List ℕ).contains (ix (q 19)) = false) :
    siteScore q ≤ 137607 := by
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
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h62]; exact Option.some.inj ((show seat pins 62 = some (6,7) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e19 : i = 19
    · subst i; unfold more; rw [m19]; decide +kernel
    simp [more,e19]
  apply account q 8 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D3121f6f002d3

namespace TileEight.Pack.D19f55dc39fbb
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,320,420,848,480,1720,(-1084),1831,1092,2004,(-1396),12180,(-1576),1664,3040,2433,(-1576),2233,(-1084),4642,2948,1884,(-1968),19092,1320,1904,(-2877),4141,(-1136),27244,(-832),4008,1652,864,1968,26460,0,1212,1476,5478,0,20128,0,3620,4898,664,0,28420,(-1084),3936,1476,3694,0,18796,1896,5284,1814,1272,0,34692,0,1384,5116,3952]
private noncomputable def cols : Array ℤ := #[0,0,7692,6148,6148,7692,11260,0,11289,6150,3608,2480,2480,3608,6172,11319,7692,3608,1536,640,640,1536,3608,7806,6148,2480,640,128,128,640,2480,6148,6148,2480,640,128,128,640,2480,6148,7692,3608,1536,640,640,1536,3608,0,0,6174,3608,2480,2480,3608,6244,11352,0,0,7722,6148,6148,7722,11290,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (0,1),none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 62 || !([55] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,2,(-6),(-24),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(7, 13951840484398616),(8, 13222382959079926579)],#[(1, 0),(7, 13951840484398616),(9, 17656707712973542078027406432262759956043)],79⟩,⟨#[(8, 2308094843928739872),(9, 2134334936919964553103)],#[(1, 0),(8, 2308094843928739872),(10, 366894116505864066311292548537222700790726063)],231⟩⟩,
  ⟨7,6,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(10, 964784550263690956800),(9, 577606485335503160),(8, 12008391725295873702),(9, 3872153834030052362147),(7, 52090487766527580),(10, 964784550263690956800),(10, 1017519556858342597850973),(8, 16118294006230671327)],#[(1, 0),(10, 964784550263690956800),(11, 9326439643497162553311639391666502059541389624),(11, 574534164585149894260085849875625365724761661046594180714371322462409182),(11, 305428517072074669211182913486793077192473877918693191983915007312572415453990238193685242456961),(11, 53408563435382380828762582980902479126379931556522369979437803678903812995720249535165661795618470500252662367876877277),(12, 35476720649493414038662450332771829700238024960044056415696275695477356824605732475707629829976412861981322655252168288194236144034429887148961777178514397),(12, 1558681825230852803433431710931551090037934330446107725065600550143661744782708653544108021168408085234782196146069056444449914617292143264611220695613824974876987421899082955220794),(12, 34520162269659195820267644281613241766934466284760232966451952053331377995997260590645030497002409978751513915547753128548656504027158639334103822810924781938785641213126120662503722640284008217161307117593)],3771⟩,⟨#[(10, 964784550263690956800),(9, 3918362795952536333312),(8, 18085043208569636864),(9, 2680007486298279934242),(7, 52090487766527324),(10, 964784550263690956800),(10, 1151019725798841955386318),(9, 2846357864387171057858)],#[(1, 0),(10, 964784550263690956800),(11, 9696504680236114173696449166302824552458740178944),(11, 2328434106797988572652524567637195952765032298002212332426338932782407680),(11, 503166443383189966335436878381130796636550645254345600452901904838633814649355493984914444071202),(11, 83289874014702656808272396632753406852976392599310683963679690805205003370744241417537312131973989821945210343818400126),(12, 55331408631684381757971750197043552097382148025936173908186782860765800458295552510599738718745261748482928383899899001886139596196994034771912727726924158),(12, 2057231681125240054782652580706662115259750344213651446850886280178985235826798075369327331551981528075333631474617943470325825232882536667674140659679286807225553306226903770269004),(12, 45829546030666992346020170903395847131119835351272720626079218922171835190023404511159219658682871151192157863188794289904335783324846469696331419911150112052040394378569694940796687858232442921686324815374)],4004⟩⟩,
  ⟨8,4,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(5, 515446932751),(9, 4399042540867293338624),(8, 9472331293643733635),(10, 886316954498606792701664),(6, 76425722136593),(8, 13523380594618905275)],#[(1, 0),(5, 515446932751),(9, 41852562037205212957205385816494377335311),(10, 1024515563174433932489575027117201881270647093202425883978270769298),(11, 715823526522229854354037445088591176369944604811251273687897457730889424920791578071476517929842),(11, 109512515602827333829730278745732597642547760149377216278294725562994244891809319684001300546533950345026004439137225603),(11, 18777045640531554178191584846012036677496649236857879878814516295223054791194797428496071116366145567389089953368270255458211272342621772932158)],1598⟩,⟨#[(4, 1343644085),(9, 2635086533250478514),(8, 15262073845868527819),(10, 1028111374697714572854038),(5, 1021532182709),(8, 15262073847596581067)],#[(1, 0),(4, 1343644085),(9, 450489735362110313523225228320388905911),(10, 356011257036242392469280130800167391419008418570482010640601457282),(11, 566642450177421346112572940751573582174825447062459553163662272926490075672748351111326723798424),(11, 87915018845295140841884542624353392097911640055529920590778075301686905328244516289133995369265888513688541170670345645),(11, 15799268443900671182567096436738164427794586997984770713157240863054845206101348665998326434474396342938239384256480527755295923981024828323448)],1746⟩⟩,
  ⟨9,6,(-35),(-47),#[8,17,26,44,62],{35,53},(3, 4385564382089355076344451065369253057656293429095328832365),⟨#[(8, 46904769304045056),(9, 2996359386005643396),(12, 67677696710373230132395626496),(8, 17924599195834579966),(6, 201053492481075)],#[(1, 0),(8, 46904769304045056),(10, 226389230820757469125242852891208014145668),(12, 25321520889662897845446228346513928182235935434253558570092640770888671511056516),(13, 140780194858002717575638655051471542683026626514624012340719028045883081685264862413131111255658678583925157388674),(13, 352741982079052149183603652724357429815661874006228384192996682488999292238951618994064979687209752080090370151229304299478528203369951674805)],4358⟩,⟨#[(8, 47752492769257728),(11, 285742857561025558687860736),(12, 40456497372025478388855676928),(9, 2624670138785747435762),(6, 241211805819270)],#[(1, 0),(8, 47752492769257728),(12, 707321075059650537465302046408236237043787553382764544),(13, 60427727539978397403693954910614845385700698866025456223787065569887168388345907789824),(13, 160284887171914312378173277319232208986825533901271448250965065087456622285736681024800121893503998151683009970418),(13, 401870681652280778069195137315219580801964384732089226053300076882237208855209095859305377541975291781336456087122034977557549074172331770104)],4606⟩⟩,
  ⟨10,4,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(7, 70245632421412476),(7, 37719951958887487),(5, 486420200396),(8, 8533340529503798420)],#[(1, 0),(7, 70245632421412476),(8, 995131054306515460199942049300855739),(8, 76987235180736261987851965237239219281556733777533383),(9, 2342000442580404179517356992859749309097100089486753612483994553112546510297947)],353⟩,⟨#[(7, 70245632421412220),(8, 10340158113383907471),(6, 150772952596624),(8, 9223512817468970640)],#[(1, 0),(7, 70245632421412220),(9, 22755644528653650218325478175352669737739),(9, 236613664616409490443049991610425735993261135283061118612251),(9, 3110525363664655479343444319154720981360477429893072570080919814589739472737195)],445⟩⟩,
  ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(10, 1075609253159719833600),(7, 53260368679546718),(1, 0),(5, 550310003216),(5, 1035119559582)],#[(1, 0),(10, 1075609253159719833600),(11, 2158026575187981515891752633077129014714656886878),(11, 326111755776341106472664409303951455716286032867881276731594836434489438),(11, 57628390626018347617960674111771905371208102043219843709205700535845746398892800848075939680366),(11, 11073831462688433368865879955785551893505386287248512717099430074264948510360643191439621221395276977514523734510239884)],1094⟩,⟨#[(10, 1075591238761193574400),(7, 52196040882794076),(6, 3070901799680),(6, 149570668077090),(5, 897810498394)],#[(1, 0),(10, 1075591238761193574400),(11, 2112332250269551076298473102188038232793208062044),(11, 319206647674190135385650786603198021714606471603941487853004289285816412),(11, 65976167540972201114066414033924557312329822178274869240065544056388143929615669452491548856446),(11, 12019941804949329806010380835642471090229513674842161753079016103026591056463870187492303560542511720945292146104197272)],1134⟩⟩,
  ⟨12,4,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩,
  ⟨13,12,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 72348292465878957465600),(7, 71485882078609278),(7, 43121059336234572),(4, 2694982314)],#[(1, 0),(11, 72348292465878957465600),(11, 2889669946632982306725552792559970572814791118974),(11, 699069059565560291163198238873394804259501735702636480310700972557267146),(11, 110857689113617548905770320527090766681582920405089626622649491530010754391558535806204938371284)],1240⟩,⟨#[(11, 72348292465878957465600),(7, 70351185537678972),(7, 43121059336234572),(6, 255149826876090)],#[(1, 0),(11, 72348292465878957465600),(11, 2843975708826837809038676471458924108106447356028),(11, 692163941579127914691939626266680906786800284224861711544226693314306248),(11, 134857543449807549831557081270568880328804319532692466734414003977451425467745508278373051707650)],1286⟩⟩,
  ⟨14,6,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(9, 2882742024662601969664),(9, 2882889520848933236736),(9, 2882886139850677825536)],#[(1, 0),(9, 2882742024662601969664),(10, 870546506765330570828764951917450648403075072),(10, 1541659187990920663573462433796513978220106853478771669567673491456)],336⟩,⟨#[(10, 94567233661238663135768),(9, 435731549047161288),(9, 434039381286912456)],#[(1, 0),(10, 94567233661238663135768),(10, 111645517661501427335640990481659547364516832),(11, 276245238409779210570165225891820857767369929201728230903124017619338664)],536⟩⟩,
  ⟨15,8,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(7, 141936019676184),(7, 49786986017859696)],#[(1, 0),(7, 141936019676184),(8, 459365740678912922214147054923589768)],112⟩,⟨#[(7, 141867300166422),(7, 50921682017724528)],#[(1, 0),(7, 141867300166422),(8, 469790899836587196826941077173872262)],112⟩⟩,
  ⟨16,8,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(9, 580305570221218810),(9, 580305570221218810),(9, 580305570221218810)],#[(1, 0),(9, 580305570221218810),(10, 43701212146810116182995995767531687026676),(11, 54009630023769175296409505076286557797120150740318529817903901773294)],506⟩,⟨#[(9, 4008540748677639588864),(9, 4010198073340511928320),(9, 4010198073340511928320)],#[(1, 0),(9, 4008540748677639588864),(10, 1210954392974458961780461685236052803882883072),(11, 4495177836576993725254896130480146872424476055200106793575941841845563392)],440⟩⟩,
  ⟨17,16,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 72348292465878957465600),(8, 59906602149663744),(7, 336883436692992)],#[(1, 0),(11, 72348292465878957465600),(11, 10933858310677749377785865523681818745474293760),(11, 1652277963736772074527233608041513416753728494920037813686172318081024)],1300⟩,⟨#[(11, 72348292465878957465600),(8, 59906705228878848),(7, 336883436692992)],#[(1, 0),(11, 72348292465878957465600),(11, 10933858310677749377785865523681818745474293760),(11, 1652277963736772074527233608041513416753728494920037813686172318081024)],1300⟩⟩,
  ⟨18,6,(-7),(-19),#[17],{35,53},(1, 18446744073709420543),⟨#[(9, 2658926908849413759264)],#[(1, 0),(9, 2658926908849413759264)],(-6)⟩,⟨#[(11, 10637440402780975106016)],#[(1, 0),(11, 10637440402780975106016)],(-150)⟩⟩,
  ⟨19,18,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(10, 964784550263690956800),(8, 39561032020823040),(5, 637822108242)],#[(1, 0),(10, 964784550263690956800),(10, 1139202829666374178577498308432100370223104),(10, 30992968506149750028231204383389987578466967514610895794719250450)],976⟩,⟨#[(10, 964784550263690956800),(8, 39561032020823040),(5, 708691231316)],#[(1, 0),(10, 964784550263690956800),(10, 1139202829666374178577498308432100370223104),(10, 34287194638499534949378200361764820260973949970933057632586260500)],978⟩⟩,
  ⟨20,8,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(9, 3120960764770565325172),(9, 3120960764770565325184)],#[(1, 0),(9, 3120960764770565325172),(10, 942928418044623571551156963522514060501910260)],330⟩,⟨#[(9, 2363203105867715150208),(9, 2364644257748473708928)],#[(1, 0),(9, 2363203105867715150208),(10, 714234058040092827611803657926172925911171840)],248⟩⟩,
  ⟨21,12,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(9, 2658060528871111016760),(9, 2658060528874338545976)],#[(1, 0),(9, 2658060528871111016760),(10, 803349884054597167238316140256210525352477296)],300⟩,⟨#[(10, 340121067231117001974392),(10, 274229405486157352174144)],#[(1, 0),(10, 340121067231117001974392),(11, 11881125509391634806628856363413673892137035154616)],276⟩⟩,
  ⟨22,10,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(7, 142202781733888),(7, 46347988524210514)],#[(1, 0),(7, 142202781733888),(8, 428090412341217199752944070118111826)],82⟩,⟨#[(7, 80630130578432),(7, 46347988524212306)],#[(1, 0),(7, 80630130578432),(8, 427806458606766076367024201762896466)],82⟩⟩,
  ⟨23,22,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(11, 81208497608132235781284),(9, 2034698036355383060480)],#[(1, 0),(11, 81208497608132235781284),(11, 5038638040016205577236974715752258969159966049444)],1408⟩,⟨#[(11, 81208497608132235780096),(9, 5556188247332382720)],#[(1, 0),(11, 81208497608132235780096),(11, 12273079719388427366239174280044769327039275008)],1408⟩⟩,
  ⟨24,8,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩,
  ⟨25,20,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(8, 22694489158078464),(8, 11551733164934189216)],#[(1, 0),(8, 22694489158078464),(9, 13651275548087497683440076289825069719712)],160⟩,⟨#[(8, 22694489158078464),(8, 11551733164934189216)],#[(1, 0),(8, 22694489158078464),(9, 13651275548087497683440076289825069719712)],160⟩⟩,
  ⟨26,12,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(7, 107297616205824),(7, 55390647029081442)],#[(1, 0),(7, 107297616205824),(8, 511331332772823718704803830239105634)],98⟩,⟨#[(7, 116093709228032),(7, 55390647029081186)],#[(1, 0),(7, 116093709228032),(8, 511371897592031022045649525718422114)],98⟩⟩,
  ⟨27,18,(-14),(-12),#[26],{53},(1, 18446744073642442751),⟨#[(12, 340342610634921182629320)],#[(1, 0),(12, 340342610634921182629320)],0⟩,⟨#[(12, 1392682627287510483802819104)],#[(1, 0),(12, 1392682627287510483802819104)],0⟩⟩,
  ⟨28,12,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(9, 615389077688468310),(9, 545043644614369795985)],#[(1, 0),(9, 615389077688468310),(10, 82360770729630399180786597398120168187218663)],401⟩,⟨#[(10, 586201191990338040889392),(10, 586201083798290788515888)],#[(1, 0),(10, 586201191990338040889392),(11, 22664877692533632288295140528517925857271643996256)],544⟩⟩,
  ⟨29,28,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(10, 909516542925618303652),(9, 2881298895850283569332)],#[(1, 0),(10, 909516542925618303652),(11, 7137092494060683938654336204750357920613100569432)],988⟩,⟨#[(10, 909498528527133986816),(8, 13026758679198222516)],#[(1, 0),(10, 909498528527133986816),(11, 4121272711742887204750356631795163463757680492724)],988⟩⟩,
  ⟨31,30,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(10, 798682841635034419772),(9, 2881155062137192808716)],#[(1, 0),(10, 798682841635034419772),(11, 7136021317560109554921701690040855182671255307080)],884⟩,⟨#[(10, 798682841635034419200),(9, 2475326692515582673208)],#[(1, 0),(10, 798682841635034419200),(11, 6130748085824930633712359823611240628409885221176)],884⟩⟩,
  ⟨32,16,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(9, 4397958495357404473856),(9, 4397958501404718426624)],#[(1, 0),(9, 4397958495357404473856),(10, 1328119130905444819037406353224510568419873792)],476⟩,⟨#[(9, 1156169230531379167),(9, 1156169216706953183)],#[(1, 0),(9, 1156169230531379167),(10, 87282630024728971197229507484643715054526)],479⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,2,(-6),(-24),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(7, 13951840484398616),(8, 13222382959079926579)],#[(1, 0),(7, 13951840484398616),(9, 17656707712973542078027406432262759956043)],79⟩,⟨#[(8, 2308094843928739872),(9, 2134334936919964553103)],#[(1, 0),(8, 2308094843928739872),(10, 366894116505864066311292548537222700790726063)],231⟩⟩)
private noncomputable def test := oneRow pins free more 1 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (0,1)) (h59 : q 59 = (0,0)) (m62 : ([55] : List ℕ).contains (ix (q 62)) = false) :
    siteScore q ≤ 137606 := by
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
        1 * (∑ d ∈ range (64+1), parityCharge 8 d) < 1 * (4*((137606:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,53,59} : Finset I) := by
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
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (0,1) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e62 : i = 62
    · subst i; unfold more; rw [m62]; decide +kernel
    simp [more,e62]
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D19f55dc39fbb

namespace TileEight.Pack.D432a7c2d96ab
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,5120,6720,13568,7680,27227,(-18240),28583,17053,33347,(-23139),194880,(-26112),25152,48256,35139,(-26112),60556,(-18240),73676,47761,30369,(-32384),305472,20837,29991,(-51518),66301,(-18789),435904,(-14693),61697,25821,12645,30951,423360,0,19648,23634,90181,0,322048,0,57720,78753,9728,0,454720,(-18240),61998,24384,58697,0,300736,29799,85925,28874,20635,0,555072,0,21659,81374,62727]
private noncomputable def cols : Array ℤ := #[0,181080,123520,98816,98953,123851,181646,0,180398,98816,58011,39680,39680,58011,99046,0,123520,58011,24576,10240,10240,24576,58011,123520,98816,39680,10240,2048,2048,10240,39680,98816,98816,39680,10240,2048,2048,10240,39680,98816,124122,58011,24576,10240,10240,24576,58011,0,0,100259,58011,39680,39680,58011,99165,182565,0,0,123749,98816,98816,123886,182254,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,some (1,7),none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 62 || !([55] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,32,(-4),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(12, 2660718489304383382514716672),(13, 14512556489108169848896800950656)],#[(1, 0),(12, 2660718489304383382514716672),(13, 36773723229222375744383880015602866185588908164621130312064)],2661⟩,⟨#[(9, 8749559264228919909),(12, 51752846514887606954380703859)],#[(1, 0),(9, 8749559264228919909),(12, 1001125035449200524096329725221472179240846841245698264)],2648⟩⟩,
  ⟨7,96,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(14, 267411369980391919158432890880),(13, 202519812867468171246515545),(11, 112407079718108033547912904),(13, 14822427464801079035944258787170),(11, 220879099955024059612114357),(14, 267411369980391919158432890880),(14, 4007301083468884212568069752534018),(13, 12438821612043779963665975571360)],#[(1, 0),(14, 267411369980391919158432890880),(15, 694219447788135153168234143017710999421539602777207405282104665),(15, 49624623460680381887893870783973109118974561635748682803767903783826040957302827459684433025604641),(15, 18221712424652019256333100741778908285525762429186489903478260538609610826956502212656499680233388540509681640738258519073463841667),(15, 899636877607997005904207424277414259414470567213888174467905596611646713689145411332526301878136794812620728754007438157353225270233077288014806900734648051841336),(16, 160493999697086328374992036660445058185329864035905893239143641546984240633260138812945660479276232327143077971672058741559425353910047922529476467698389687912104458489378870422612449120011828033532687038776),(16, 2119826340892276694474205185783928891461481717014772681906688339083909835423649027238652092752134912333949089342239546270785313556910861591274331827703803070289232475671645410499566600400633836535577287897825025195769747175835255187839806778),(16, 13660959874639209254180882872508107469374775468207214906984691352315527947861481952518157968996709059038915404639244867067924344544092850883294869624711355975553191722954394233596141943155409985743805869306865802623733124728701262524324640329293389630554673368314473334079706)],60538⟩,⟨#[(14, 267411369980391919158432890880),(13, 19430602845241822514344056635392),(13, 12546815951861311358064791650304),(13, 11160153776173855595884545266075),(11, 237652945704130725545059876),(14, 267411369980391919158432890880),(14, 4346405358340456203484193932752274),(12, 62437041190677987051968956744)],#[(1, 0),(14, 267411369980391919158432890880),(15, 12913362543084888738359657126672132223617867003297820750046602199040),(15, 862058736113996820719079818426283381410697909439905967351088994200916734759100927503093901815709696),(15, 47173166623791910531922422579244333932069272169695876684383751769729681298033778254603895562258038071591249034718033959827102601627),(16, 71680758166403221918040402364792655255457354833268749711761371741028329777321746581697576012390905767028779532358906821682773957895636619922027688164183661599470784312448959),(16, 372187775507882281730035491955699493379544252478739936225886594892024184544545228548858005167125930141737221522375161155560234051009936474648098992264394413987472029439310636872625778321005103535105215764415),(16, 3327872962721566177531939445446811268559332127783874479508342134544667586596143628442100307051939584259699718985961382265125223870794184970120685430629855407679353860056903768819866914345942501725097547017108406223151158375226202004707691857),(16, 18984136795595950669580774988018440063605332218865529630715271816761157368148120162034993703130126826592707826795801176080115345668919163838238092470805497076813246274096515469462584588471191545586548651461010135012068200618204212402410574106994040843108585376303457408472729)],64024⟩⟩,
  ⟨8,64,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(10, 161991565429009945945088),(14, 2803576221471996514000707961585664),(12, 68005566013235441302579607503),(14, 3626965532921190414234539222656712),(11, 223293890144152268218746880),(12, 61543488777733801987156584065)],#[(1, 0),(10, 161991565429009945945088),(14, 902250837671151769792739393878435957828350045260300799542132736),(14, 397819368143269208489104958388510858583258800188257213664724364820502009812064003935939938255),(15, 64829385258141288854243234721714280606564224872953789504142749467415454482326843810228982619398071722173800408121324057634105372311),(15, 2792026141605494554224486897427038645310344908519326971199373097862307598898513201931876346574300467840746666101183480852610980633120653231329256235852959231946391),(15, 127431440464452206411840990580539797943573100979487836012679491734128094857280179810412912755601755500798493806619818939892226862912142420848789553792184875846527816390488948733834287012391105816)],25472⟩,⟨#[(10, 178962301011590775808),(14, 57800635226662162722786468352),(12, 47460239685740595225224764880),(14, 3656130475946226423453435189784907),(11, 11444481705895807222843),(12, 33975006651024327424499763991)],#[(1, 0),(10, 178962301011590775808),(14, 18317752484662807739187071616401210268722765926834114683392),(14, 78086340315593518210829588191397598564661056476296887132631938758666792511160027351537184720),(15, 37879211824458330935122694015962406305974341847021080388350366512015191432713136079709805217252597414175429234248024952702977859867),(15, 1536563379374299127320633986945885128268926850377085240235255085388361695983991313440817303818001636856971871176170883514977422626479479694448533366263213688874326),(15, 70154527235692571244203679121883422111377589955864623910009445168518814402102195493348727808403161554920562111768853407282699514954880466361707094391808172244197361373743145009211419861494231149)],26771⟩⟩,
  ⟨9,96,(-33),(-35),#[8,17,26,44,62],{35,53},(3, 4385564382089355076344451065369253057656293429095328832365),⟨#[(12, 1773620236218718845471399936),(13, 232202611192159055334055644),(16, 208167610588032185507253117645460733952),(13, 8349592868355031925799798739859),(12, 11201245942128391707426892050)],#[(1, 0),(12, 1773620236218718845471399936),(14, 9156882886812820967215089944630568909309217655080437401099996),(16, 5624930657642546938432726278512152472733381020425543426089559340206798992654743851248631331914892348890844),(16, 31657247359817912589830556870987650180161585816142242656964926031390160497735651958004767420424996852572825263979212556637692220154307228271),(16, 166558983603072871732462314615504767261464248588485167202550871122767109627903547178877924143175210921140032955660816452088941400976766767558823059640701203620390138976091009)],56888⟩,⟨#[(12, 12314215799790813921341440),(12, 35165236927892320243059415322),(16, 1364580905891899151366481898429568),(12, 72340439471717093210629529318),(10, 907580673117639200736000)],#[(1, 0),(12, 12314215799790813921341440),(13, 11147619155537883356187914945704113714044296620823034800410),(16, 254531668642084371973552345613999745346868394364673134055258421048412048159320303179811599974678951224730),(16, 4039295442309903666176042588289675634564141714873528820807424110462105132073304121687828259391257047753340088234134539231879628594720273536),(17, 820200983468468362727930558699592889918990375217628489688124345767245050441515984329329268897022449254675433159256457212241653063298502481825558136410998607166280381954303217624872832)],65871⟩⟩,
  ⟨10,64,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(9, 2675391576505925579417),(12, 54645489399756868086651786009),(9, 2680003264860815307417),(12, 46696008713657954897683802563)],#[(1, 0),(9, 2675391576505925579417),(12, 1165721081520190830510238028137445757668370037796971442),(12, 24648021463753584633321087491432610109801268679576486135728281127607681116582987),(13, 218685403478773147492004485234960672529796900853547985943219653158645429299872358993475783107899837547282195140110)],5767⟩,⟨#[(12, 43278628203654222740487030973),(12, 50533083342657206946140796013),(9, 1268827353736087505033),(12, 46703744220893448957732936046)],#[(1, 0),(12, 43278628203654222740487030973),(13, 29727625808458177966319555271590353383139259616238805069098),(13, 75682546201293364898272643281636039691733144838170980229831276478236324460253252799923),(13, 278102091515518939099465545145912184490007621080163896491957128424161211893420375342704476542473270893185611831073)],7400⟩⟩,
  ⟨11,160,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(14, 297124239102292873371388477440),(11, 206827255761750789082760536),(9, 7562786450640422400),(10, 711410215080207950899802),(9, 4036342188920617003957)],#[(1, 0),(14, 297124239102292873371388477440),(15, 2251890287556549247964731329920395285538575314501584138099940394328),(15, 91347522389414547281404745318086155107483786091333088921688102958580711100695624732589372943893848),(15, 5335571996136718159743166578130535711329699040192346154238016773494866021229183484300131760115071922320474313942738603084812453810),(15, 264436643478189745628323804090350001965429246670473244233529810378039315241248043517557759481990738521990827729590256585969901098142677999406185366808260078963047)],18445⟩,⟨#[(14, 297124046665858696389591040000),(11, 198958538821777707556551972),(10, 707431238362950374400),(9, 3058898932896229005131),(10, 647330837794727154717220)],#[(1, 0),(14, 297124046665858696389591040000),(15, 2166321438972023666992945293935572871763149918840028527248507274532),(15, 87876437538999746609404652277993851218237016718591139352437189235872495276477234974204262064719140),(15, 4460962970519403599753921262113625117321378455658368641773698194646645781699431017073039088093445084353095217339969191303880083055),(15, 241150539199364583246785660758740373664506510085969401275810791299190279498678231602244556921507846509644120515784321162528669883331542615902142697781866745399443)],18264⟩⟩,
  ⟨12,64,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-576)⟩,⟨#[],#[(1, 0)],(-1600)⟩⟩,
  ⟨13,192,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(15, 20135733071289822930569070116864),(12, 42622620663758451741158914203),(11, 113438745158903345676233317),(10, 710860271381635557583450)],#[(1, 0),(15, 20135733071289822930569070116864),(15, 3625973973167435465920300410260501512569386962280739244113696491675),(15, 197150702649929649195445080833207621073329872599044767511921297659945519406553654304317333695367936),(15, 9627458874962238855989551991750151599921657989251382219421547160589302598226083167887410445789788677541024849111383949087314087258)],21082⟩,⟨#[(15, 20916873236078897884030417502208),(11, 280305359782372779941820222),(10, 886309251091591634598638),(9, 4408146490617140347357)],#[(1, 0),(15, 20916873236078897884030417502208),(15, 3051707043268992323249413809685881512862902304878877764986190366526),(15, 173855668461864964494445642593925094115914286508796334638973317577454382211688194899882211863300652),(15, 8344029039360099248656821041812594054088317677761046441624141231270390491370923009416099008890653632826215437058246531958878538761)],19977⟩⟩,
  ⟨14,96,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(13, 13868933424823507590988214304768),(13, 13871457399733558745338186039296),(13, 13871457365569477152086971908096)],#[(1, 0),(13, 13868933424823507590988214304768),(14, 1125224255986912457944160699304378614482894689021070744339087360),(15, 1121760392997583813828282596502429052380437022692769791685609794287026402635092128590735287139696640)],5986⟩,⟨#[(14, 292535657059592955379615091696194),(13, 116085221530924403667566247),(13, 116085220553101657409650343)],#[(1, 0),(14, 292535657059592955379615091696194),(15, 1518866342374801308018584406549482320530369108818308174247743504617),(15, 61612538578491912296455389917807298398348541230097060384893566468358528685905943508347839924690832)],8770⟩⟩,
  ⟨15,128,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(11, 92395682813125342588228058),(11, 199834780040014831866940577)],#[(1, 0),(11, 92395682813125342588228058),(12, 723421151338009741048758686680000619945357901939848827)],1796⟩,⟨#[(11, 37779924301721766408422),(11, 154780302289280744778314982)],#[(1, 0),(11, 37779924301721766408422),(12, 383264212823398926241277005288329128005749761149552076)],1254⟩⟩,
  ⟨16,128,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(14, 9905644396425638329847686003),(14, 9905712870811701932056159091),(14, 9905712870811701932056159091)],#[(1, 0),(14, 9905644396425638329847686003),(15, 25713854680794416012464038549589729000938820951876755176736486),(15, 1043077866249296243162257784288104802652400118333147872336117305725465385905143785278390692441)],9076⟩,⟨#[(14, 2758546363239340126907432697856000),(14, 2758546363239340126907432697856000),(14, 2758546363239340126907432697856000)],#[(1, 0),(14, 2758546363239340126907432697856000),(15, 28645740398657285289266717617603914446018990849951119621545481207808),(15, 1743015485003608058675336535627507321354545972601952514727796379467396172151505364468688662627876864)],8704⟩⟩,
  ⟨17,256,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(15, 19966135285907725832907890098176),(12, 18138315565489072397877248),(1, 0)],#[(1, 0),(15, 19966135285907725832907890098176),(15, 809927376147303039707431582230757786819828002512185875769589760),(15, 32854557584460916063386996929466062001220627996338647533343204870632307028393726618570577674240)],20480⟩,⟨#[(15, 19966135285907725832907890098176),(12, 18138315565489072397877248),(11, 101949570031860547528704)],#[(1, 0),(15, 19966135285907725832907890098176),(15, 809927376147303039707431582230757786819828002512185875769589760),(15, 32854557585623941362974053136990685993672798305243259928740282966079448698023072154369268908032)],21861⟩⟩,
  ⟨18,96,(-5),(-7),#[17],{35,53},(1, 18446744073709420543),⟨#[(13, 19016151770973692531427250276608)],#[(1, 0),(13, 19016151770973692531427250276608)],(-96)⟩,⟨#[(13, 11409551771660361537144389374464)],#[(1, 0),(13, 11409551771660361537144389374464)],(-96)⟩⟩,
  ⟨19,288,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(14, 267411369980391919158432890880),(11, 113392162855890963136512),(8, 11212556365589420955)],#[(1, 0),(14, 267411369980391919158432890880),(14, 84746620636780240376573338305981767690826316313343056412672),(14, 4960604913372402817340277245747057315158055523190691414238281389869148366862910535596687515)],15227⟩,⟨#[(14, 267411369980391919158432890880),(12, 11360064844572988670365696),(8, 11212726789891726235)],#[(1, 0),(14, 267411369980391919158432890880),(14, 84746945788126150761098251546186026646739290660970992500736),(15, 10374663949704159810717231728748693465004550537763221790496177518480168904529787003634120848670875)],16096⟩⟩,
  ⟨20,128,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(13, 9614396969730630313626132551680),(13, 9614770837898659113098679425024)],#[(1, 0),(13, 9614396969730630313626132551680),(14, 780010189094169636278382992161624143816125682846923886463823872)],3755⟩,⟨#[(13, 10141823809624409765136981563392),(13, 10142133294634231110205706344448)],#[(1, 0),(13, 10141823809624409765136981563392),(14, 822796220288463695739408062014464097175895257392448800011857920)],3968⟩⟩,
  ⟨21,192,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(13, 11409319629568796852102246845842),(13, 11409319629568797475704529751442)],#[(1, 0),(13, 11409319629568796852102246845842),(14, 925633977827753438952905508847948722599737089012392496822786852)],3282⟩,⟨#[(14, 1083870973756078990876961717708565),(14, 833863336534355930765252609713152)],#[(1, 0),(14, 1083870973756078990876961717708565),(15, 9957291566952785972403053278061578545928966135688005041872098216725)],3228⟩⟩,
  ⟨22,160,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(10, 305852860238990540800),(10, 1099467019621691567008675)],#[(1, 0),(10, 305852860238990540800),(11, 21273624134330000805788266703724602367972962540451)],931⟩,⟨#[(10, 473026478406983352320),(10, 1099467019621691566860195)],#[(1, 0),(10, 473026478406983352320),(11, 21275240938356894275966028043298432625459300735907)],931⟩⟩,
  ⟨23,352,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(15, 22343076878943108082340317907968),(13, 9825917094479267232703873810432)],#[(1, 0),(15, 22343076878943108082340317907968),(15, 6530467692723332690273403079729007276251718862447396673933537201152)],23424⟩,⟨#[(15, 22343076878943108082340317888512),(13, 1624942710489371104423968768)],#[(1, 0),(15, 22343076878943108082340317888512),(15, 906348955299000208318160041990168317510194442122709854456905728)],23424⟩⟩,
  ⟨24,128,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-512)⟩⟩,
  ⟨25,320,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(12, 6047581125290558833557504),(12, 49523646200685870427606616576)],#[(1, 0),(12, 6047581125290558833557504),(13, 15695628235336610261854012701896927337946376943398679480832)],2560⟩,⟨#[(12, 6047581125290558833557504),(12, 49523646200685870427606616576)],#[(1, 0),(12, 6047581125290558833557504),(13, 15695628235336610261854012701896927337946376943398679480832)],2560⟩⟩,
  ⟨26,192,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(11, 30944440218442899390464),(11, 232170453433919351073992192)],#[(1, 0),(11, 30944440218442899390464),(12, 574864456453666272034428203674764092403610994340791808)],1536⟩,⟨#[(11, 56696094945341433446400),(11, 232170453433919351073277440)],#[(1, 0),(11, 56696094945341433446400),(12, 574896335458130552354331521550177313957372131579790848)],1536⟩⟩,
  ⟨27,288,(-12),0,#[26],{53},(1, 18446744073642442751),⟨#[(16, 5981525982424888977778287959397671424)],#[(1, 0),(16, 5981525982424888977778287959397671424)],0⟩,⟨#[(16, 293098058855747145164104575442338447360)],#[(1, 0),(16, 293098058855747145164104575442338447360)],0⟩⟩,
  ⟨28,192,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(13, 232170443061061151601007464),(13, 232113760825617998043487080)],#[(1, 0),(13, 232170443061061151601007464),(14, 4708401075066642558948618389781420020303831226742006363856)],7016⟩,⟨#[(13, 17273942085922768614050622341769),(13, 18338802548452587407381408777271)],#[(1, 0),(13, 17273942085922768614050622341769),(14, 1444528580080213675820386185396122178916148065979481419484907200)],8055⟩⟩,
  ⟨29,448,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(14, 252557298589648191753142938624),(13, 11659800940648839563247618929253)],#[(1, 0),(14, 252557298589648191753142938624),(15, 7749573092096174986670908145109549133592360818025091055868735307365)],15973⟩,⟨#[(14, 252557298589648191753142927360),(12, 41581481821696632999774672997)],#[(1, 0),(14, 252557298589648191753142927360),(15, 3536952866387038486143681138554478563563337290857024233021086271589)],15973⟩⟩,
  ⟨31,480,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(14, 222845075309229549754809066880),(13, 13561470288011787937673572562277)],#[(1, 0),(14, 222845075309229549754809066880),(15, 9013282024624995878631720511876938598001393959792545530734189918949)],15077⟩,⟨#[(14, 222845075309229549754809057280),(13, 10709256437498271784305990349029)],#[(1, 0),(14, 222845075309229549754809057280),(15, 7117602923055884452901212303315828971438705383835339953259645407461)],15077⟩⟩,
  ⟨32,256,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(13, 17800911829955681523676290744320),(13, 17800911829954181641931690344448)],#[(1, 0),(13, 17800911829955681523676290744320),(14, 1444115479344441981998462884690189267517714184865202377636970496)],7189⟩,⟨#[(14, 19809599200567818338979029416),(14, 19809600381226183810511298984)],#[(1, 0),(14, 19809599200567818338979029416),(15, 51425340015911650980304350490087439721105161240788913665917776)],8616⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,32,(-4),(-12),#[5,17],{11,23,29,35,41,47,53,59},(2, 226854911280625642308916404937332269738),⟨#[(12, 2660718489304383382514716672),(13, 14512556489108169848896800950656)],#[(1, 0),(12, 2660718489304383382514716672),(13, 36773723229222375744383880015602866185588908164621130312064)],2661⟩,⟨#[(9, 8749559264228919909),(12, 51752846514887606954380703859)],#[(1, 0),(9, 8749559264228919909),(12, 1001125035449200524096329725221472179240846841245698264)],2648⟩⟩)
private noncomputable def test := oneRow pins free more 16 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h53 : q 53 = (1,7)) (h59 : q 59 = (0,0)) (m62 : ([55] : List ℕ).contains (ix (q 62)) = false) :
    siteScore q ≤ 137611 := by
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
        16 * (∑ d ∈ range (64+1), parityCharge 8 d) < 16 * (4*((137611:ℤ)+1)) := by
    decide +kernel
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({11,23,29,35,41,47,53,59} : Finset I) := by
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
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h53]; exact Option.some.inj ((show seat pins 53 = some (1,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e62 : i = 62
    · subst i; unfold more; rw [m62]; decide +kernel
    simp [more,e62]
  apply account q 16 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D432a7c2d96ab

namespace TileEight.Pack.D8f854a82dea8
open TileEight.Pack.Common (W R wcheck rcheck)
open Finset
private abbrev I := Label 8
private abbrev S := Cell 8
private abbrev J := Fin 26
noncomputable def ix (s : S) := 8*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[0,320,420,848,480,1652,(-1172),1808,1048,2008,(-1484),12180,(-1664),1628,3028,2200,(-1664),4180,(-1172),4585,3040,1892,(-2056),19092,1296,1912,2420,4072,(-1264),27244,(-872),3820,1560,752,1972,26460,0,1196,1508,5557,0,20128,0,3572,4896,576,0,28420,(-1172),3838,1412,3656,0,5248,1868,5296,1808,1232,0,34692,0,1432,4992,3820]
private noncomputable def cols : Array ℤ := #[0,11348,7736,6192,6192,7736,11388,0,11348,6192,3632,2480,2480,3632,6216,11356,7736,3632,1536,640,640,1536,3632,7744,6192,2480,640,128,128,640,2480,6192,6192,2480,640,128,128,640,2480,6192,7736,3632,1536,640,640,1536,3632,0,0,6264,3632,2480,2480,3632,6248,11384,0,0,7744,6192,6192,7744,11384,0]



private noncomputable def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,some (5,7),none,none,none,none,none,none,none,none,none,none,none,some (7,1),none,none,none,none,none,some (7,7),none,none,none,none,none,some (7,0),none,none,none,none,none,some (6,0),none,none,none,none,none,some (0,7),none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none]
private noncomputable def emptySeats : Array Bool := #[false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,false,true,true,true,true,true,false]
private noncomputable def free (s : S) : Bool := emptySeats[ix s]?.getD false
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0


private noncomputable def more (i : I) (s : S) : Bool := (i != 53 || !([1,15] : List ℕ).contains (ix s)) && (i != 62 || !([55] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[],#[7],#[1,8],#[9],#[2,10],#[11],#[0,3,12],#[13],#[4,14],#[1,15],#[5,16],#[17],#[],#[19],#[7,20],#[3,21],#[1,8,22],#[23],#[],#[24],#[2,10,25],#[5],#[11],#[1],#[],#[],#[13],#[7],#[2,4,14],#[],#[],#[],#[5,16],#[3,9],#[17],#[],#[],#[1],#[4,19],#[11],#[7,20],#[],#[0,3,12,21],#[5],#[1,2,8,22],#[13],#[23],#[],#[],#[],#[24],#[1,3,15],#[2,10,25]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def data : Array (Band 8) := #[
  ⟨6,2,(-6),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(7, 459063402697728),(8, 13294723063583082496),(8, 13294723063583082496)],#[(1, 0),(7, 459063402697728),(9, 15700916532002217084559122488953594204160),(9, 289471265406028316606014552887256339902336888417900891754496)],56⟩,⟨#[(6, 2801273080320),(8, 14990442707404456120),(6, 178129475765272)],#[(1, 0),(6, 2801273080320),(9, 17735972392165184593279502733808177889464),(9, 195032400267404713733764747171388234354863484622796285407440)],272⟩⟩,
  ⟨7,6,(-51),(-63),#[6,13,20,27,34,48,55,62],{41},(4, 61303468074615377818639399330616610855858188490613404601122761250942711531656),⟨#[(10, 1015562684488095744000),(9, 144413197649211704),(7, 40884811765646928),(9, 3733533776646280259988),(7, 40708337985135688),(10, 1015562684488095744000),(10, 1049389738961129916195704),(9, 3099063149032145854800)],#[(1, 0),(10, 1015562684488095744000),(11, 9817164981386206399209031355469790981250171192),(11, 250067775542456223471318685950847511936646345834392876866573332994572680),(11, 248570503200766710434526889145452167742681428993536116092168612980723745329438481926651148264220),(11, 43239573113513829463145532441461070204125414390340157292084601006401323874905879878214469788389717591230222645465621348),(12, 28719355438779258563329252993481122333633402259601425248469321752112477870462826297138302076147270392372131114543122844945804636528835543484504255402689380),(12, 1455334816129388069968183056964473981712654263121597710276582739252033326662139007781938651344123193832376368412373068661476619037339567136719933288221398910888792230828135661487836),(12, 34735976374595322401859379968924157459137180953079735172540576870185513549597376902610697547351807922943414109492906610635089283370328452082647472862624407775531921919254748361239768527749241555202015348780)],3846⟩,⟨#[(10, 1015562684488095744000),(9, 4583740650626427682816),(8, 15046747154222172160),(9, 3031182350633049166152),(7, 36204736193503296),(10, 1015562684488095744000),(10, 1073024598280441707770764),(8, 15914832677746302124)],#[(1, 0),(10, 1015562684488095744000),(11, 11341988097327499283270242464127569840505777520640),(11, 2432085052666594098765528605115515599301031184154813356518914438823903232),(11, 538655698094742665139885567087529924693266833578777670450032623006540473340012627165754864025928),(11, 86445268285226620749801697309615322985775176917400014565234858289900261152159969185543103810802854855655442221871120776),(12, 57427453101712521381843117521320789531724897459004525005380100627199444548396342550427156665884178170647282870779905216293553308048396025166213297862574472),(12, 2030896438381871785353305429110200327673261858504185370625262479873011800246881077196003442742301872277956596002368567294175435065339508157642833802903290769676121565607364691248404),(12, 43595320326030909200614524365653538171369159326752586325794426770625384524434204633614602533435688976577086095369039138409014831316592247999016877696242869826007326480464710203003836121814670940218462504384)],3978⟩⟩,
  ⟨8,4,(-42),(-40),#[7,15,31,39,55,63],{23,47},(3, 4595735105586286484344346316417464478951925705779520957878),⟨#[(1, 0),(10, 633415678676748686524416),(8, 10411354905696571536),(10, 920556425223720296787699),(5, 566935683600),(8, 15042251454923460816)],#[(1, 0),(1, 0),(10, 747805242708108011971887858870872205053591552),(10, 1120036884998926873189978632647443112052374035149534998357352988816),(11, 761212771228287203276584433146403648071652637547229211370965731756868241307755500482627427769219),(11, 116292701825176788279875451230594849616399488410573543033256672902340475161054004704406659015883100309587479166458174355),(11, 20051839621175099709236184575529352759277642106226896246397018361663030641005379590034483281386850373496232005210854857463050791874367154887779)],1683⟩,⟨#[(1, 0),(10, 161688700569394897432),(8, 15039999928913940688),(10, 898126356491900029669027),(5, 566952477200),(8, 10410228868887646352)],#[(1, 0),(1, 0),(10, 190888325056914145804019734168399568724504),(10, 342824878921432606104970770587780964558322309110441995751635264232),(11, 505076091977032631375438488661521307294434304988783060271322123936910532056360444170743187266955),(11, 77586421213027748793217156283948123738675426370363746505221373280027526439828197256735498697824349870905372318488124827),(11, 13440193904123306691894073199061477059759509408320545585573675451843716432237755440855469173094377095131304237252840983048874154771916136734251)],1664⟩⟩,
  ⟨9,6,(-35),(-49),#[8,17,26,44,53,62],{35},(3, 5282293199968807828402714479745933423880610312854557126070),⟨#[(8, 45212608023797760),(8, 22650215902277872),(8, 14758524986558304396),(8, 17361640446319717620),(9, 2590480923536279173564),(7, 54254301862507108)],#[(1, 0),(8, 45212608023797760),(9, 26662622186962473926672800792791163120),(10, 336268552642387818742464761388684012154463313820975398042420670844),(10, 863692127792432622260026132525610544201923154288858331240181884631818225940047225176688),(11, 57088139610885374857150728992973090458024291491583089034211931963824643089898165364037305712698729761291533889913119788),(11, 9770692694258916640857988429548334818108674676082079801112487167846904569124092159967304635460448803374705482559249464233821179449448916944016)],1386⟩,⟨#[(8, 54255129091686400),(6, 142970871480320),(8, 10134225096263378084),(8, 17361640446319718640),(10, 675958436747036913041980),(6, 214456307223592)],#[(1, 0),(8, 54255129091686400),(8, 170714575929239195441532192975536128),(9, 135516679304655269996025498076625494148457127422830052559012),(10, 801526619317632343884859805774153764703667109539137184178382220177859309828918429176212),(11, 77588421493018472873401148396372099543768444277202488481748875843651776147144647004427868104539432237312811505912415184),(11, 12296719229800793063577549874919938627905611300764896605488106366696124084505921843192436876843998759429542523790089146062058607273119857361912)],1242⟩⟩,
  ⟨10,4,(-28),(-28),#[9,19,39,49],{29,59},(3, 3586915277363639173372816261277445151629363626900423067940),⟨#[(7, 59429765758596201),(8, 12772957310652790831),(4, 17827984),(8, 11624530609579268521)],#[(1, 0),(7, 59429765758596201),(9, 24031368186467184058795670219278768226968),(9, 221702381125222129866692081399998593856829485801953365934744),(9, 3212281593021081127158679170962490648007341030594770338312287772935412106564929)],451⟩,⟨#[(7, 53796930624434271),(8, 12049574317087801664),(6, 155729512998976),(8, 11621714760300509353)],#[(1, 0),(7, 53796930624434271),(9, 22328293830610810592364798409913076105375),(9, 233479678287199918026008489304137715174254200074064835215519),(9, 3320907986281518774617181380659983219012911380509468999687063513231444330861384)],466⟩⟩,
  ⟨11,10,(-35),(-35),#[10,21,32,43,54],∅,(3, 4483644090858765423483679875840726910631936879618659113837),⟨#[(10, 1126387387384124620800),(7, 40778706729313352),(7, 283686986588160),(5, 550310003216),(4, 2282258568)],#[(1, 0),(10, 1126387387384124620800),(11, 1655880815390575234182358842696195550492984655944),(11, 250229660351501328984337051423945814811438906463222263665271185459953736),(11, 46161412575324606520820042560914544158537630582907335896129731842178242735015889858262888169560),(11, 7606455519220042861359519194955185574929010016865250984607102023272290002476241305274233386579731420537372695549018208)],1158⟩,⟨#[(10, 1126369372985598361600),(7, 36310289309769792),(6, 3350892579840),(6, 175965491855400),(6, 141287789430816)],#[(1, 0),(10, 1126369372985598361600),(11, 1473103777053711301528450348503965374446504542272),(11, 222609175228873581539854105221916630675125961763494263050726224441671744),(11, 54509186005371521540140440481697891059113121894834356035120665266963295587927412518477977731176),(11, 10760155606792251559396162861285265987577404564104159296670501760062227163857080363269117460389736732808843456896221320)],1166⟩⟩,
  ⟨12,4,3,(-5),#[],{11,23,35,47,59},(1, 0),⟨#[],#[(1, 0)],(-36)⟩,⟨#[],#[(1, 0)],(-100)⟩⟩,
  ⟨13,12,(-28),(-28),#[12,25,38,51],∅,(3, 3586915277352399597793047595838188986630783316914246666532),⟨#[(11, 75596505464355000680448),(7, 59004220128375912),(6, 3350074690560),(6, 211158590226480)],#[(1, 0),(11, 75596505464355000680448),(11, 2387524186835576025016159002179037108593118888040),(11, 360792454321786399899094618623988500760213337530545995550441989134827624),(11, 79564740457817845933783274260853476391053754870400883983218172458511244718993431599130964443288)],1272⟩,⟨#[(11, 75596505464355000680448),(7, 54465433964653656),(6, 3350074690560),(5, 567481221136)],#[(1, 0),(11, 75596505464355000680448),(11, 2204747235610998034268653717774851108953502433368),(11, 333171982376056894014060168197132910869407531619446920196173689769869400),(11, 58695301904609149476577395353481203654339494759441892581683813808562835087526210643454559731816)],1232⟩⟩,
  ⟨14,6,(-16),(-28),#[13,27,55],{41},(2, 340281068846723829756431446010465615871),⟨#[(9, 2956818923481987035136),(9, 3326476069746417610752),(9, 3326474380896557346816)],#[(1, 0),(9, 2956818923481987035136),(10, 948675412667975900137401958700155884938485760),(11, 3590620873503772510162582251248981285123455832879823125280300032787005440)],384⟩,⟨#[(9, 434042686268490232),(9, 434042686302044664),(9, 434042686276878840)],#[(1, 0),(9, 434042686268490232),(10, 32731066181008100159081691922133106516976),(11, 40479460355944707915513038360684527273473219951556206523529164654056)],504⟩⟩,
  ⟨15,8,(-14),(-14),#[14,44],{29,59},(2, 226854911280316157299095059885250489002),⟨#[(7, 35755770778632),(7, 40709418018939984)],#[(1, 0),(7, 35755770778632),(8, 375474985887147951385274977371584600)],80⟩,⟨#[(7, 70940142867464),(7, 40709418018938960)],#[(1, 0),(7, 70940142867464),(8, 375637245163977164748657759288326232)],80⟩⟩,
  ⟨16,8,(-28),(-14),#[15,31,63],{47},(2, 255211775190703847588307583533750157311),⟨#[(10, 37037779532669977120),(10, 37037779532669977120),(10, 32426093514242589216)],#[(1, 0),(10, 37037779532669977120),(11, 357509247149473512413434133938843535093466176),(11, 54025269953748286867315592069893311490503733820598793093839066236512)],544⟩,⟨#[(10, 633309465492586407952384),(10, 633309470000584081833984),(10, 633309470000584081833984)],#[(1, 0),(10, 633309465492586407952384),(11, 24491084954119548510186029468192956687336320598016),(11, 5551559739290188678286768587015202521616273332445662822248326019506307072)],536⟩⟩,
  ⟨17,16,(-21),(-21),#[16,33,50],∅,(2, 340282365653287863087571253332503691263),⟨#[(11, 75596505464355000680448),(9, 4620710844295151616),(7, 425536972664832)],#[(1, 0),(11, 75596505464355000680448),(11, 11424954056676461361163563182838849932560957440),(11, 1726490262680481229776408197592698414072625392507858598797895341703168)],1408⟩,⟨#[(11, 75596505464355000680448),(9, 4620710844295151616),(7, 425536972664832)],#[(1, 0),(11, 75596505464355000680448),(11, 11424954056676461361163563182838849932560957440),(11, 1726490262680481229776408197592698414072625392507858598797895341703168)],1408⟩⟩,
  ⟨18,6,(-7),(-21),#[17,53],{35},(2, 226854830150987227702234709131147258538),⟨#[(9, 2658926908849413755112),(9, 2658926908849413759208)],#[(1, 0),(9, 2658926908849413755112),(10, 803415282071959272149980679556040415754183120)],226⟩,⟨#[(9, 1624755756267118600480),(9, 1625909240721678868768)],#[(1, 0),(9, 1624755756267118600480),(10, 491052253773088012135320391133148497440064064)],170⟩⟩,
  ⟨19,18,(-21),(-21),#[18,37,56],∅,(2, 340277174624079890856814213772118851583),⟨#[(10, 1015562684488095744000),(8, 45212401865367552),(1, 0)],#[(1, 0),(10, 1015562684488095744000),(11, 9817992952083926514485583442750710009374146560),(11, 1483653147071089190458836956303254223441731470053344157301573861212160)],1022⟩,⟨#[(10, 1015562684488095744000),(7, 496459801442304),(1, 0)],#[(1, 0),(10, 1015562684488095744000),(10, 1199113814681881576946330495425013993029632),(10, 1415663721899920160319876422683099369106832891977374342662963200)],974⟩⟩,
  ⟨20,8,(-21),(-21),#[19,39],{59},(2, 226854911280625340077461500747462650538),⟨#[(9, 2271077120046503395712),(9, 2272410537379925950848)],#[(1, 0),(9, 2271077120046503395712),(10, 686344501941979322253345937731497177790350080)],238⟩,⟨#[(9, 2363491336243866861952),(9, 2364644257748473708928)],#[(1, 0),(9, 2363491336243866861952),(10, 714234058040092827611803657926172925911171840)],248⟩⟩,
  ⟨21,12,(-9),(-21),#[20,62],{41},(2, 205587263348066988342455489791003372202),⟨#[(9, 2658060528871110969624),(9, 2658060528882407321880)],#[(1, 0),(9, 2658060528871110969624),(10, 803349884054673300512008749054033567439962672)],268⟩,⟨#[(10, 330713263782261961294400),(10, 330851686420408820859456)],#[(1, 0),(10, 330713263782261961294400),(11, 12794028771261263392071283982686263189775369045120)],268⟩⟩,
  ⟨22,10,(-14),(-14),#[21,43],∅,(2, 226854911280548271056461059891237923498),⟨#[(7, 106949149070336),(7, 45213292524346448)],#[(1, 0),(7, 106949149070336),(8, 417502676372666301666361055943096400)],80⟩,⟨#[(7, 71764776981504),(7, 45213292524347472)],#[(1, 0),(7, 71764776981504),(8, 417340417095837088302978274025830480)],80⟩⟩,
  ⟨23,22,(-14),(-14),#[22,45],∅,(2, 226854911279387702269630989495240927914),⟨#[(11, 84456710606608278996176),(9, 2441320590653356425216)],#[(1, 0),(11, 84456710606608278996176),(11, 6044402127821567719194499521705858840313637995728)],1496⟩,⟨#[(11, 84456710606608278994944),(9, 6350372923695611904)],#[(1, 0),(11, 84456710606608278994944),(11, 12764175465387139349616871939201800514125938688)],1496⟩⟩,
  ⟨24,8,0,2,#[],{23,47},(1, 0),⟨#[],#[(1, 0)],0⟩,⟨#[],#[(1, 0)],(-32)⟩⟩,
  ⟨25,20,(-14),(-14),#[24,49],∅,(2, 226854910963712992251858491630382918314),⟨#[(8, 22694402923253760),(8, 11623790849518817697)],#[(1, 0),(8, 22694402923253760),(9, 13736512605769562349737044522977664295585)],161⟩,⟨#[(8, 22694402923188224),(8, 11551733251169079456)],#[(1, 0),(8, 22694402923188224),(9, 13651275535386232880372074667982981292192)],160⟩⟩,
  ⟨26,12,(-14),(-14),#[25,51],∅,(2, 226854906210023241395996547167885634218),⟨#[(7, 72043983542272),(7, 54255951029217376)],#[(1, 0),(7, 72043983542272),(8, 500743596804272820618220816064090208)],96⟩,⟨#[(7, 107228355632136),(7, 49717167029757024)],#[(1, 0),(7, 107228355632136),(8, 459204585625142600347589717789808744)],96⟩⟩,
  ⟨27,18,(-14),(-14),#[26,53],∅,(2, 226854830150987227702225701966252255914),⟨#[(9, 1302128039313875016),(9, 3325604613322942108080)],#[(1, 0),(9, 1302128039313875016),(10, 502355445763506583685305542820142288330097144)],432⟩,⟨#[(9, 149169941594505252864),(9, 3473467360328552620392)],#[(1, 0),(9, 149169941594505252864),(10, 547000726289128285279151538929801858912797032)],376⟩⟩,
  ⟨28,12,(-14),(-14),#[27,55],∅,(2, 226853613206411008601973243533410871978),⟨#[(9, 1702089735711088),(9, 185332135177033550212)],#[(1, 0),(9, 1702089735711088),(10, 27941356375764405811698258784540636702561012)],388⟩,⟨#[(9, 4582880456478500595712),(9, 4583379078382597726208)],#[(1, 0),(9, 4582880456478500595712),(10, 1383970540008437665839647017035842157893697536)],496⟩⟩,
  ⟨29,28,(-14),(-14),#[28,57],∅,(2, 226834142093191502998258167781119404714),⟨#[(11, 61424794329727100388048),(9, 3250954353264860192944)],#[(1, 0),(11, 61424794329727100388048),(11, 8051468106360147273222498991176484617603625485184)],1072⟩,⟨#[(11, 61424794329727100387328),(8, 12749813690395586736)],#[(1, 0),(11, 61424794329727100387328),(11, 4030375179419514665134868082700079790762101801136)],1072⟩⟩,
  ⟨31,30,(-14),(-14),#[30,61],∅,(2, 221537999297485978814995333704177068714),⟨#[(10, 849433901433552077416),(9, 2437567668814771986696)],#[(1, 0),(10, 849433901433552077416),(11, 6039850335486727695273084210940543000207343698800)],880⟩,⟨#[(10, 849433901433552076800),(8, 12722774500444246192)],#[(1, 0),(10, 849433901433552076800),(11, 4029303872016369837635165633335093572132887363760)],880⟩⟩,
  ⟨32,16,(-14),(-14),#[31,63],∅,(2, 141784319550391026433849381059715312298),⟨#[(10, 633341751802747433320448),(10, 633341751908300549586944)],#[(1, 0),(10, 633341751802747433320448),(11, 24491397164626769962363258326045953537863363723264)],536⟩,⟨#[(10, 73931302967540417056),(10, 73931302864461201952)],#[(1, 0),(10, 73931302967540417056),(11, 714321255521170347420980034154649511746602048)],544⟩⟩]
private noncomputable def bank (j : J) := data[j.val]?.getD (⟨6,2,(-6),(-26),#[5,17,53],{11,23,29,35,41,47,59},(2, 340282285791300048856692911608403325951),⟨#[(7, 459063402697728),(8, 13294723063583082496),(8, 13294723063583082496)],#[(1, 0),(7, 459063402697728),(9, 15700916532002217084559122488953594204160),(9, 289471265406028316606014552887256339902336888417900891754496)],56⟩,⟨#[(6, 2801273080320),(8, 14990442707404456120),(6, 178129475765272)],#[(1, 0),(6, 2801273080320),(9, 17735972392165184593279502733808177889464),(9, 195032400267404713733764747171388234354863484622796285407440)],272⟩⟩)
private noncomputable def test := oneRow pins free more 1 W R row col bank menu
private noncomputable def page (a : Fin 8) :=
  (List.finRange 8).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem cap (q : Label 8 ≃ Cell 8) (h11 : q 11 = (5,7)) (h23 : q 23 = (7,1)) (h29 : q 29 = (7,7)) (h35 : q 35 = (7,0)) (h41 : q 41 = (6,0)) (h47 : q 47 = (0,7)) (h59 : q 59 = (0,0)) (m53 : ([1,15] : List ℕ).contains (ix (q 53)) = false) (m62 : ([55] : List ℕ).contains (ix (q 62)) = false) :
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
    · rw [h41]; exact Option.some.inj ((show seat pins 41 = some (6,0) by decide +kernel).symm.trans eq)
    · rw [h47]; exact Option.some.inj ((show seat pins 47 = some (0,7) by decide +kernel).symm.trans eq)
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e53 : i = 53
    · subst i; unfold more; rw [m53]; rfl
    by_cases e62 : i = 62
    · subst i; unfold more; rw [m62]; rfl
    simp [more,e53,e62]
  apply account q 1 (by norm_num) pins obeys bank menu unique bounded trueData checked row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end TileEight.Pack.D8f854a82dea8

namespace TileEight.Eight

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
theorem Frame47LeftBottom (q : Layout) (h12 : q 11=47) (h24 : q 23=57) (h30 : q 29=63) (h36 : q 35=56) (h42 : q 41=48) (h48 : q 47=7) (h60 : q 59=0)  :
    objective q ≤ 550468 := by
  apply cap
  by_cases n63x55 : q 62 = 55
  · have h63 := n63x55
    by_cases n20x58 : q 19 = 58
    · have h20 := n20x58
      by_cases n54x6 : q 53 = 6
      · have h54 := n54x6
        by_cases n56x62 : q 55 = 62
        · have h56 := n56x62
          exact (Pack.D11b52f35d6c8.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
        have k56 : ([62] : List ℕ).contains (q 55).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 62 → ([62] : List ℕ).contains i.val = false) _ n56x62
        rw [← indexed] at k56
        exact (Pack.Da609d3fdcb39.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63) k56).trans (by decide)
      have k54 : ([6] : List ℕ).contains (q 53).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 6 → ([6] : List ℕ).contains i.val = false) _ n54x6
      rw [← indexed] at k54
      exact (Pack.D927b1b981daa.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) (placed h63) k54).trans (by decide)
    by_cases n20x61 : q 19 = 61
    · have h20 := n20x61
      by_cases n54x6 : q 53 = 6
      · have h54 := n54x6
        by_cases n56x1 : q 55 = 1
        · have h56 := n56x1
          by_cases n18x5 : q 17 = 5
          · have h18 := n18x5
            exact (Pack.D9c1f92ebc783.cap (physical q) (placed h12) (placed h18) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
          have k18 : ([5] : List ℕ).contains (q 17).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n18x5
          rw [← indexed] at k18
          exact (Pack.Dd3c070746725.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63) k18).trans (by decide)
        by_cases n56x62 : q 55 = 62
        · have h56 := n56x62
          by_cases n18x5 : q 17 = 5
          · have h18 := n18x5
            exact (Pack.Def266ddd87d5.cap (physical q) (placed h12) (placed h18) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63)).trans (by decide)
          have k18 : ([5] : List ℕ).contains (q 17).val = false :=
            (by decide +kernel : ∀ i : Fin 64, i ≠ 5 → ([5] : List ℕ).contains i.val = false) _ n18x5
          rw [← indexed] at k18
          exact (Pack.Da825183cdec1.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h56) (placed h60) (placed h63) k18).trans (by decide)
        have k56 : ([1, 62] : List ℕ).contains (q 55).val = false :=
          (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 62 → ([1, 62] : List ℕ).contains i.val = false) _ n56x1 n56x62
        rw [← indexed] at k56
        exact (Pack.D216b04926e29.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63) k56).trans (by decide)
      by_cases n54x15 : q 53 = 15
      · have h54 := n54x15
        exact (Pack.Db4bb7901506d.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) (placed h63)).trans (by decide)
      have k54 : ([6, 15] : List ℕ).contains (q 53).val = false :=
        (by decide +kernel : ∀ i : Fin 64, i ≠ 6 → i ≠ 15 → ([6, 15] : List ℕ).contains i.val = false) _ n54x6 n54x15
      rw [← indexed] at k54
      exact (Pack.Da9c6b99c219c.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) (placed h63) k54).trans (by decide)
    by_cases n20x23 : q 19 = 23
    · have h20 := n20x23
      exact (Pack.D59ee65a95080.cap (physical q) (placed h12) (placed h20) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) (placed h63)).trans (by decide)
    have k20 : ([23, 58, 61] : List ℕ).contains (q 19).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 23 → i ≠ 58 → i ≠ 61 → ([23, 58, 61] : List ℕ).contains i.val = false) _ n20x23 n20x58 n20x61
    rw [← indexed] at k20
    exact (Pack.D3121f6f002d3.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) (placed h63) k20).trans (by decide)
  by_cases n54x1 : q 53 = 1
  · have h54 := n54x1
    have k63 : ([55] : List ℕ).contains (q 62).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 55 → ([55] : List ℕ).contains i.val = false) _ n63x55
    rw [← indexed] at k63
    exact (Pack.D19f55dc39fbb.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) k63).trans (by decide)
  by_cases n54x15 : q 53 = 15
  · have h54 := n54x15
    have k63 : ([55] : List ℕ).contains (q 62).val = false :=
      (by decide +kernel : ∀ i : Fin 64, i ≠ 55 → ([55] : List ℕ).contains i.val = false) _ n63x55
    rw [← indexed] at k63
    exact (Pack.D432a7c2d96ab.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h54) (placed h60) k63).trans (by decide)
  have k54 : ([1, 15] : List ℕ).contains (q 53).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 1 → i ≠ 15 → ([1, 15] : List ℕ).contains i.val = false) _ n54x1 n54x15
  rw [← indexed] at k54
  have k63 : ([55] : List ℕ).contains (q 62).val = false :=
    (by decide +kernel : ∀ i : Fin 64, i ≠ 55 → ([55] : List ℕ).contains i.val = false) _ n63x55
  rw [← indexed] at k63
  exact (Pack.D8f854a82dea8.cap (physical q) (placed h12) (placed h24) (placed h30) (placed h36) (placed h42) (placed h48) (placed h60) k54 k63).trans (by decide)

end TileEight.Eight

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
  exact TileEight.Eight.Frame47LeftBottom
