import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H4_R1

/- Side nine, diagonal frame. Printed labels 60,72,80 are at
0,80,8 in row-major order. Charge several divisor classes along one
sequence of partial sums. Two integer certificates suffice. The bounds
do not require pinning 36, 40, 48 or any label other than 60,72,80,30.
Liuning Peng (@Magicalliuning), with Codex. Parts of the earlier base
use AI assistance from Antigravity. See also Cameron-Lyons's use of
nested divisor costs in the public Delacorte search. -/
/- Exact Delacorte certificates. Credit @Magicalliuning, AI-assisted.
The divisor variance calculation follows @thehalvo. Coordinate-accounting
precedents include Pavlovsky and @damred. All margins, group memberships,
tables and transitions below are checked inside Lean on the actual board. -/
/-! The integer squared-distance identity used to separate the divisor groups
in the Delacorte score. Each ordered-pair sum is twice the unordered one. -/
namespace DiagonalPairVariance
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

end DiagonalPairVariance

/-! A radial upper certificate for arbitrary Delacorte squares. Coordinates are doubled so
that the center is integral for both parities of the side length. The divisor decomposition
is the one used in @thehalvo's project notes. -/
namespace DiagonalPair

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
  have h := DiagonalPairVariance.divisor_variance Finset.univ (fun i : Label n => i.val+1) x y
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

end DiagonalPair

namespace DiagonalPair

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

end DiagonalPair

namespace DiagonalPair
open Finset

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
end DiagonalPair
namespace DiagonalPair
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

end DiagonalPair
namespace DiagonalPair.Pack
open Finset

abbrev Matrix := Array (ℕ × ℕ)
def get (t : Matrix) (i s : ℕ) := let f := t[i]?.getD (0,0); (f.2 >>> (s*f.1)) % (2^f.1)

structure Axis where
  rows : Matrix
  pot : Matrix
  margin : ℤ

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

end Band
end DiagonalPair.Pack

namespace DiagonalPair.Pack
open Finset
variable {n m : ℕ} [NeZero n]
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
end DiagonalPair.Pack
/- Charges for nested divisor classes. A sequence of free labels may
   close several sums at different prefix lengths. The list of charges
   and the prefix lengths are data that must be verified independently. -/
namespace DiagonalPair.Pack.Nested
open Finset

/-- We split the potential at each layer into its values before and
    after subtracting the charge. Both packed tables are nonnegative.
    The signed shift recovers the full value even for negative offsets. -/
structure Adjust where
  reached : Matrix
  offsets : Array ℤ

def Adjust.offset (p : Adjust) (k : ℕ) := p.offsets[k]?.getD 0

def step (n : ℕ) (p : Axis) (a : Adjust) (j : ℕ) :=
  (List.range (j*(n-1)+1)).all fun z =>
    (List.range n).all fun y =>
      decide (get p.pot j z + get p.rows j y ≤ get a.reached (j+1) (z+y))

def settle (n : ℕ) (p : Axis) (a : Adjust) (charge : ℕ → ℕ → ℤ) (j : ℕ) :=
  (List.range (j*(n-1)+1)).all fun z =>
    decide ((get a.reached j z : ℤ) ≤ get p.pot j z + a.offset j + charge j z)

def checked (n k : ℕ) (p : Axis) (a : Adjust) (charge : ℕ → ℕ → ℤ) :=
  ((List.range k).all (step n p a)) &&
  ((List.range (k+1)).all (settle n p a charge)) &&
  ((List.range (k*(n-1)+1)).all fun z => decide (get p.pot k z = 0)) &&
  decide ((∑ j ∈ range (k+1), a.offset j) ≤ p.margin)

def accum {n : ℕ} (c : ℕ → Fin n) (t : ℕ) := ∑ j ∈ range t, (c j).val

theorem axis (n k : ℕ) (p : Axis) (a : Adjust) (charge : ℕ → ℕ → ℤ)
    (c : ℕ → Fin n) (v : checked n k p a charge = true) :
    (∑ j ∈ range k, (get p.rows j (c j).val : ℤ)) ≤
      p.margin + ∑ t ∈ range (k+1), charge t (accum c t) := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨transitions,cost⟩,last⟩,total⟩ := v
  have small (t) : accum c t < t*(n-1)+1 := by
    have h : accum c t ≤ ∑ _j ∈ range t, (n-1) :=
      sum_le_sum (fun j _ => Nat.le_sub_one_of_lt (c j).isLt)
    simp only [sum_const,card_range,smul_eq_mul] at h
    omega
  have adjust (t) (h : t ≤ k) :
      (get a.reached t (accum c t) : ℤ) ≤
        get p.pot t (accum c t) + a.offset t + charge t (accum c t) := by
    have z := List.all_eq_true.mp cost t (List.mem_range.mpr (Nat.lt_succ_of_le h))
    exact of_decide_eq_true (List.all_eq_true.mp z _ (List.mem_range.mpr (small t)))
  let F (j : ℕ) := a.offset j + charge j (accum c j)
  have go (t) (h : t ≤ k) :
      (∑ j ∈ range t, (get p.rows j (c j).val : ℤ)) ≤
        get a.reached t (accum c t) + ∑ j ∈ range t, F j := by
    induction t with
    | zero => simp
    | succ t ih =>
      have s := List.all_eq_true.mp transitions t (List.mem_range.mpr h)
      have z := List.all_eq_true.mp s (accum c t) (List.mem_range.mpr (small t))
      have e : get p.pot t (accum c t) + get p.rows t (c t).val ≤
          get a.reached (t+1) (accum c (t+1)) := by
        rw [show accum c (t+1) = accum c t + (c t).val by unfold accum;rw [sum_range_succ]]
        exact of_decide_eq_true (List.all_eq_true.mp z _ (List.mem_range.mpr (c t).isLt))
      have r := ih (by omega)
      have g := adjust t (by omega)
      rw [sum_range_succ,sum_range_succ]
      unfold F at *
      omega
  have g := go k le_rfl
  have u := adjust k le_rfl
  have e : get p.pot k (accum c k) = 0 :=
    of_decide_eq_true (List.all_eq_true.mp last _ (List.mem_range.mpr (small k)))
  have z : (∑ j ∈ range (k+1), F j) ≤
      p.margin + ∑ j ∈ range (k+1), charge j (accum c j) := by
    unfold F; rw [sum_add_distrib];exact add_le_add_left total _
  rw [sum_range_succ] at z
  unfold F at g z
  omega

variable {n : ℕ}

structure Cut (n : ℕ) where
  d : ℕ
  len : ℕ
  rate : ℤ
  bX : ℤ
  bY : ℤ
  frozen : Finset (Label n)

def Cut.prefixSet [NeZero n] (c : Cut n) (p : Band n) := (range c.len).image p.tile

def Cut.bias [NeZero n] (c : Cut n) (pins : Array (Option (Cell n))) (f : Cell n → Fin n) :=
  (∑ i ∈ c.frozen, coord n (f ((seat pins i).getD (0,0)))) +
    (c.len:ℤ)*(1-n)

def Cut.correct [NeZero n] (c : Cut n) (p : Band n) (pins : Array (Option (Cell n))) (sc : ℤ) : Prop :=
  c.len ≤ p.count ∧ c.d ≤ n*n ∧ 1 < n*n/c.d ∧ c.rate = sc*(c.d.totient : ℤ) ∧
    group n c.d = c.prefixSet p ∪ c.frozen ∧ Disjoint (c.prefixSet p) c.frozen ∧
    (∀ i ∈ c.frozen, (seat pins i).isSome = true) ∧
    c.bX = c.bias pins x ∧ c.bY = c.bias pins y

instance cutDec [NeZero n] (c : Cut n) (p : Band n) (pins : Array (Option (Cell n))) (sc : ℤ) :
    Decidable (c.correct p pins sc) := by unfold Cut.correct; infer_instance

theorem Cut.center [NeZero n] {c : Cut n} {p : Band n} {pins : Array (Option (Cell n))} {sc : ℤ}
    (g : p.accurate pins sc) (a : c.correct p pins sc)
    (q : Label n ≃ Cell n) (ok : obey pins q) (f : Cell n → Fin n) :
    ∑ i ∈ group n c.d, coord n (f (q i)) =
      c.bias pins f + 2 * (accum (fun j => f (q (p.tile j))) c.len : ℤ) := by
  obtain ⟨sz,_,_,_,eq,dis,pinned,_,_⟩ := a
  have t (i) (hi : i ∈ c.frozen) : q i = (seat pins i).getD (0,0) := by
    have ht := pinned i hi
    cases hs : seat pins i with
    | none => simp [hs] at ht
    | some s => exact ok i s hs
  have one (j : ℕ) (h : j ∈ range c.len) : p.index (p.tile j) = j :=
    g.2.2.2.2.1 j (mem_range.mpr ((mem_range.mp h).trans_le sz))
  have inj : Set.InjOn p.tile ↑(range c.len) := by
    intro i hi j hj e
    simpa only [one i hi,one j hj] using congrArg p.index e
  rw [eq,sum_union dis,Cut.prefixSet,sum_image inj]
  rw [sum_congr rfl (fun i hi => congrArg (fun s => coord n (f s)) (t i hi))]
  simp only [coord,Cut.bias,accum,Nat.cast_sum,sum_sub_distrib,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul,← mul_sum]
  ring

theorem Cut.price [NeZero n] {c : Cut n} {p : Band n} {pins : Array (Option (Cell n))} {sc : ℤ}
    (g : p.accurate pins sc) (a : c.correct p pins sc)
    (q : Label n ≃ Cell n) (ok : obey pins q) :
    c.rate * (c.bX + 2 * (accum (fun j => x (q (p.tile j))) c.len : ℤ))^2 +
    c.rate * (c.bY + 2 * (accum (fun j => y (q (p.tile j))) c.len : ℤ))^2 =
    sc * penalty n q c.d := by
  have hx := Cut.center g a q ok x
  have hy := Cut.center g a q ok y
  obtain ⟨_,_,live,rate,_,_,_,ex,ey⟩ := a
  rw [penalty,if_pos live,ex,ey,rate,← hx,← hy]
  unfold x y
  ring
end DiagonalPair.Pack.Nested
namespace DiagonalPair.Pack.Nested
open Finset

structure Bundle (n : ℕ) where
  base : Band n
  points : Array (Cut n)
  dx : Adjust
  dy : Adjust

namespace Bundle
variable {n : ℕ} (b : Bundle n)
def ids := range b.points.size
def cut (j : ℕ) := b.points[j]?.getD ⟨0,0,0,0,0,∅⟩
def key (j : ℕ) := (b.cut j).d
def keys := b.ids.image b.key

def bill (f : Cut n → ℤ) (t z : ℕ) :=
  ∑ j ∈ b.ids, if (b.cut j).len = t then (b.cut j).rate * (f (b.cut j) + 2 * (z:ℤ))^2 else 0

def check [NeZero n] (pins : Array (Option (Cell n))) (sc : ℤ) :=
  b.base.accurate pins sc ∧ (∀ j ∈ b.ids, (b.cut j).correct b.base pins sc) ∧
  (∀ i ∈ b.ids, ∀ j ∈ b.ids, b.key i = b.key j → i = j) ∧
  checked n b.base.count b.base.X b.dx (b.bill Cut.bX) = true ∧
  checked n b.base.count b.base.Y b.dy (b.bill Cut.bY) = true

instance checkDec [NeZero n] (pins : Array (Option (Cell n))) (sc : ℤ) :
    Decidable (b.check pins sc) := by unfold check;infer_instance

theorem collect [NeZero n] {pins : Array (Option (Cell n))} {sc : ℤ}
    (ok : b.check pins sc) (f : Cut n → ℤ) (c : ℕ → Fin n) :
    (∑ t ∈ range (b.base.count+1), b.bill f t (accum c t)) =
      ∑ j ∈ b.ids, (b.cut j).rate * (f (b.cut j) + 2 * (accum c (b.cut j).len : ℤ))^2 := by
  unfold bill
  rw [sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  have small : (b.cut j).len ∈ range (b.base.count+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (ok.2.1 j hj).1)
  simp only [sum_ite_eq,if_pos small]

theorem bounded [NeZero n] {pins : Array (Option (Cell n))} {sc : ℤ}
    (ok : b.check pins sc) : b.keys ⊆ range (n*n+1) := by
  intro d h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact mem_range.mpr (Nat.lt_succ_of_le (ok.2.1 j hj).2.1)

theorem payment [NeZero n] {pins : Array (Option (Cell n))} {sc : ℤ}
    (ok : b.check pins sc) (q : Label n ≃ Cell n) (h : obey pins q) :
    (∑ i, b.base.grant i (q i)) ≤
      b.base.X.margin + b.base.Y.margin + ∑ d ∈ b.keys, sc * penalty n q d := by
  let X := fun j => x (q (b.base.tile j))
  let Y := fun j => y (q (b.base.tile j))
  have r := axis _ _ _ _ _ X ok.2.2.2.1
  have c := axis _ _ _ _ _ Y ok.2.2.2.2
  rw [b.collect ok Cut.bX X] at r
  rw [b.collect ok Cut.bY Y] at c
  have inj : Set.InjOn b.key ↑b.ids := fun i hi j hj eq => ok.2.2.1 i hi j hj eq
  rw [b.base.total ok.1,keys,sum_image inj]
  have s := sum_congr (show b.ids = b.ids from rfl)
    (fun j hj => Cut.price ok.1 (ok.2.1 j hj) q h)
  rw [sum_add_distrib] at s
  unfold key
  rw [← s]
  simp only [X,Y,x,y] at r c ⊢
  linarith only [r,c]

end Bundle

variable {n m : ℕ} [NeZero n]

theorem cap (q : Label n ≃ Cell n) (sc : ℤ) (pos : 0 < sc)
    (pins : Array (Option (Cell n))) (h : obey pins q)
    (b : Fin m → Bundle n) (menu : Label n → Finset (Fin m))
    (disjoint : ∀ i j, i ≠ j → Disjoint (b i).keys (b j).keys)
    (ok : ∀ i, (b i).check pins sc)
    (row : Label n → ℤ) (col : Cell n → ℤ)
    (feas : ∀ i, sc * (weight n i * radius n (q i)) ≤
      row i + col (q i) + ∑ j ∈ menu i, (b j).base.grant i (q i))
    (T : ℕ) (total : (∑ i, row i) + (∑ s, col s) +
        (∑ j, ((b j).base.X.margin + (b j).base.Y.margin)) < sc * (4*((T:ℤ)+1))) :
    siteScore q ≤ T := by
  have nonneg (d : ℕ) : 0 ≤ sc * penalty n q d := by
    unfold penalty;split <;> positivity
  have sub : (univ.biUnion fun j => (b j).keys) ⊆ range (n*n+1) := by
    intro d hd
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hd
    exact (b j).bounded (ok j) hj
  have joint : (∑ j, ∑ d ∈ (b j).keys, sc * penalty n q d) ≤
      sc * ∑ d ∈ range (n*n+1), penalty n q d := by
    rw [← sum_biUnion (show (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun j => (b j).keys) from fun i _ j _ e => disjoint i j e),mul_sum]
    exact sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => nonneg d)
  have allowed (i) : sc * (weight n i * radius n (q i)) ≤
      row i + col (q i) + ∑ j, (b j).base.grant i (q i) := by
    apply le_trans (feas i)
    apply add_le_add_right
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro j _ _
    unfold Band.grant
    split <;> positivity
  have all := sum_le_sum (s:=univ) (fun i _ => allowed i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,Equiv.sum_comp q col,sum_comm] at all
  have bill := sum_le_sum (s:=univ) (fun j _ => (b j).payment (ok j) q h)
  rw [sum_add_distrib] at bill
  have lt : (∑ i, weight n i * radius n (q i)) - ∑ d ∈ range (n*n+1), penalty n q d <
      4*((T:ℤ)+1) := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [all,bill,joint,total]
  apply place_deduction q T (fun _ => 0) (fun _ => 0) (-4*((T:ℤ)+1)+1)
  · simp only [zero_add,zero_sub,sum_neg_distrib];omega
  · simp only [sum_const_zero];omega
end DiagonalPair.Pack.Nested

namespace DiagonalPair.Pack.Skip62
open Finset DiagonalPair.Pack.Nested

private abbrev I := Label 9
private abbrev S := Cell 9
private abbrev J := Fin 20
def ix (s : S) := 9*s.1.val + s.2.val
private def rows : Array ℤ := #[21227,21867,22099,22739,22299,24179,22339,24179,22011,24544,18435,27320,18795,24627,25987,25813,17725,28497,18626,29154,25773,24836,18058,30719,23571,25205,25857,28576,16906,28240,17362,28163,25667,24470,27108,31331,18562,25379,25954,32112,21227,30802,21227,27086,29085,21847,21227,31537,22339,28194,23104,27736,21227,30913,24304,30481,23746,21201,21227,57472,21227,22355,28966,28163,24544,31047,21227,26773,23191,31438,21227,55168,21227,23155,29390,27847,24485,31438,21227,51328,25889]
private def cols : Array ℤ := #[0,(-18),(-6531),(-9807),(-10803),(-9807),(-6485),(-17),0,(-17),(-8667),(-13601),(-16139),(-16895),(-16139),(-13601),(-8667),(-17),(-6530),(-13601),(-17587),(-19399),(-19931),(-19399),(-17587),(-13601),(-6515),(-9807),(-16139),(-19399),(-20579),(-20903),(-20579),(-19399),(-16139),(-9807),(-10802),(-16895),(-19931),(-20903),(-21227),(-20903),(-19931),(-16895),(-10786),(-9807),(-16139),(-19399),(-20579),(-20903),(-20579),(-19399),(-16139),(-9792),(-6454),(-13601),(-17587),(-19399),(-19931),(-19399),(-17587),(-13601),0,(-1),(-8651),(-13601),(-16139),(-16895),(-16139),(-13601),(-8651),(-1),10075,(-1),(-6468),(-9807),(-10739),(-9792),(-6421),0,0]
private def weights : Array ℤ := #[81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
private def rs : Array ℤ := #[128,100,80,68,64,68,80,100,128,100,72,52,40,36,40,52,72,100,80,52,32,20,16,20,32,52,80,68,40,20,8,4,8,20,40,68,64,36,16,4,0,4,16,36,64,68,40,20,8,4,8,20,40,68,80,52,32,20,16,20,32,52,80,100,72,52,40,36,40,52,72,100,128,100,80,68,64,68,80,100,128]
private def coeff : Array ℕ := #[0,81,40,54,40,64,26,66,40,54,32,70,24,72,30,40,40,64,24,72,32,36,30,66,24,60,36,54,24,56,16,60,32,40,32,48,24,72,36,48,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (6,8),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none,none,none,none,none,none,none,none,some (8,8),none,none,none,none,none,none,none,some (0,8),none]
private def emptySeats : Array Bool := #[false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[6],#[7],#[8],#[0],#[9],#[1],#[10],#[2],#[11],#[3],#[12],#[4],#[0,13],#[5],#[14],#[],#[15],#[7],#[2,16],#[8],#[17],#[0,3],#[18],#[9],#[4,19],#[1],#[],#[5,10],#[],#[2],#[0,6],#[11],#[],#[3,7],#[],#[1,12],#[8],#[4],#[],#[0,13],#[2],#[5],#[9],#[14],#[],#[],#[],#[15],#[0,10],#[7],#[4],#[2,16],#[],#[8],#[11],#[1,5,17],#[],#[],#[],#[18],#[6,12],#[9],#[2],#[4,19],#[],#[],#[0,13]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def Skip62Band0 : Bundle 9 := ⟨⟨9,6,(-56),(-56),#[35,17,53,8,26,44,62,80],{71},#[8,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,8,1,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,0,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,2,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,7],⟨#[(11, 473635025372661265608076290048),(8, 2000279819613846417571),(11, 313040226616468420492697578522),(10, 1020966008336004479287360),(8, 2500040633723136286116),(9, 1689184141916624254812005),(9, 1228363973690243181735713),(8, 2361214634207894511262)],#[(1, 0),(11, 542894725212888292695558),(11, 168017779364469824027177021419814528687962500257341),(13, 761162836995396390664226854526867588051714022201707341222711364269173741524999890539621595236),(14, 38336569921765062002517459798894156124582863465587969678243523662548567799274735973785551808305964736477327495669824906832360223348900),(14, 199054851571781494027097757906404690059354681344412242355232876231449313482613421891543120385666750640180217856783383617895828520664970172154789043681328382225610725569),(14, 1033551880492277447113071291493359731039905418647569267060976530973346690941803435122534866700364191659522972389361104841801444979374310370616091552255207017173337658243369022660949621404757592586606785),(14, 5366508182212815783116380935568033759198320405616053907263317455715270978517690653217966357562621020175724483493277452891718433835483881522071102949947962879949822302052075394920891178625192216104628563344544872217096301162700180789470),(1, 0)],2986⟩,⟨#[(11, 477443853364297422310090938789),(8, 2702849566040047792290),(11, 320780829737054497867533675547),(10, 966664506548503956998160),(8, 2518557185798700046247),(9, 1607611793614460045615475),(9, 1216032614703619457553698),(8, 2047615181115229605774)],#[(1, 0),(11, 93736493899534510199762847),(11, 29010062571084417822146221538838147071714662161444783),(13, 1389513084499963369057933892564461018303548235666632933012345251443101098144552800463941441982),(14, 60516652047222639900477937082306171469855298323251049357289300500156793186561862000609454626080450954425474479036884256525988503755214),(14, 314220422313839358282738315664392210834879942774645061487382919397765715636456043903929489100472014042692199526656490722663894389593359533285621204921925225130420853229),(14, 1631525711667634953230160188227315069043418021786704930473662198642690351510478611221996070372297026175278739538922774795603716372645946711309890941136920860033195369088069346700257502247650436341013004),(14, 8471365827310659935205669223643239228135727357891516044718134345273415766547814005164293170364801498414030097416302588489541810945809593763842217058326869741844508121184223636894693681676813542599671096686173304332442143989711229934125),(1, 0)],3353⟩⟩,#[⟨36,1,12,0,0,{71}⟩,⟨18,3,6,(-16),(-16),{71}⟩,⟨9,8,6,(-56),(-56),{71}⟩],⟨#[(1, 0),(11, 473635025372661265608076290048),(11, 10349566335771571396031056636389213734580202190671296169),(12, 502916974593012824302537170440710297874390500715709297394254338807036391374722917812554327),(14, 38336569921765062002517459798894156124582863465587969678243523662548567799274735973785551808305964736477327495669824906832360223348900),(14, 509715080592722854224415920587247347355363818586972172548747721622815185341404881443510204892768793674825092055007775430441345130104798116507055767783160936340809420773704),(14, 6997065923428104743989853328541939161143658266635070625229665162851747822373719864356885029638677957080561694132774058819421253211043217862950329477651442165811274416261386448045093310779047125366854490662),(14, 26460895906777740363557661116141681493712155101857977063841753811544857702654406395340582494017394696848195268435953793169352202320654670246877509264550628729295456302703135289708544072785651476009227136579741366505000995613618903801960930),(14, 67653692041891293223504442580632118454684129853914193985855272614252870268145593966551030955477929787598204483941636857158321067058991425535227988473796362382810661029655391134526544675233804077565542222599136336679038848232571882307897366947364663021039241365731999684988)],#[0,(-1542),108,(-5133),0,135,357,260,8801]⟩,⟨#[(1, 0),(11, 477443853364297422310090938789),(12, 917631026765745600502168304193162735524704273708035397187649),(12, 515427987867080027992041650612552177034056200425198639383526331995636548702035658661530570),(14, 60516652047222639900477937082306171469855298323251049357289300500156793186561862000609454626080450954425474479036884256525988503755214),(14, 513604438946732697812600367240037490006993450988444092481260556767808047936358148273090136904241992470999344124360248478633694301911386751396593273860990271020444481346165),(14, 6664519498614155698327268500426747125938203762037427710609144315837475524335108631870043419662731909301320203654191015836299843493576306472977703591987981643521081841657795763653778696700002286411834235744),(14, 26158744655977505197543121042100455390027789161331956052787656815041079588615407033638443845511044968759187194696579196969760097037532466885672871476794384396544864375286870323939206838577852794061186150174432262379814988772071420193938222),(14, 58688258164555606829634384682232727389226174274882829698866920378700674407604173684769781215253371358078991305273026152250233567533905112379617435060799586691123414172977993644349620924103750279163366863798998291939843035684138427994201629749025751130514835863268712995515)],#[0,(-1530),146,(-5108),0,136,340,257,9112]⟩⟩
private noncomputable def Skip62Band1 : Bundle 9 := ⟨⟨10,4,(-52),(-32),#[39,19,9,49,69],{29,59,79},#[5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5],⟨#[(11, 550528267759933805201441888003),(9, 388119501539539496330386),(8, 14033920755553714752),(8, 3296366314348510036673),(11, 578710012967282558215890071389)],#[(1, 0),(12, 323248731602742052783796765978624),(14, 329120127225932930446111932498896803875423971491556506058881797499895808),(14, 1699931688388721716642225271147399757338746220114002665322359862035415038791689832849728469429557215084544),(14, 8815646718998789810571172392872091209485757845484569786013173392830876295405632756175806014730379463049192238275220732189679871841536032768),(1, 0)],4117⟩,⟨#[(12, 177751523022205629242932292368579),(9, 540292206899206805425061),(8, 361122072162982925056),(8, 3555637699372022608048),(11, 584902738799248890320712798033)],#[(1, 0),(13, 2295445205850039622167193456640),(13, 70666822340733710020054299208149380768041845529076400748130611),(13, 1433293436103243816250357666120859840814693109860644459072066417321394695916611950308228337952),(13, 29070644553271334219312835199509489476831607274790317094162447606272580971485603067321298993080687814422577097673540881223952),(1, 0)],4633⟩⟩,#[⟨40,1,16,(-16),0,{79}⟩,⟨20,2,8,(-32),(-16),{59,79}⟩,⟨10,5,4,(-52),(-32),{29,59,79}⟩],⟨#[(1, 0),(11, 550528267759933805201441888003),(13, 1711945795958728842590978409472166856137428377583544255408490553490),(14, 1708891214203490963834015086034742341982033784009917332472405988246778224048948151089152334863180363710528),(14, 8955935155314472536316683190943772451879340314527217450435612722423227492415632935271504521460196977290935136323284795940993121321183346881),(14, 52827421076937768185938825705889589308742881143067805916186912916601791500940621002453343781699186605724664966965853995578684834528557777943999643673887831272853409965213533)],#[0,(-2301),(-8046),64,193,14207]⟩,⟨#[(1, 0),(12, 177751523022205629242932292368579),(13, 46949162557619152429698405385950198810848329796536439255096406437),(13, 159982935462707239677094356854386967236547124997645394077897765056792716057731952496512714830131),(13, 32525260442575274327691143097406326182175886574443437761406949621211894061784580440307895464051974534395982368612109250267320784),(14, 7129774289125798980013508845925236408660185076686266817442209600789814156703927200855981673008287886195536836400110077104583973976669906489121954451030912580566293967034465)],#[0,(-1853),(-1934),19,192,8209]⟩⟩
private noncomputable def Skip62Band2 : Bundle 9 := ⟨⟨11,10,(-56),(-56),#[21,43,65,10,32,54,76],∅,#[7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7],⟨#[(8, 10414316122790137902),(9, 1319735419052998249275671),(10, 1137491510256582545347875757),(11, 291499949740873987993124928),(8, 2986193889539864650145),(8, 17506275646621545024),(8, 14467990586042927150)],#[(1, 0),(8, 10414316122790137902),(8, 192111704853049039621740302770528292910),(13, 1083938910803879206003811591452923685758722267082181164323965506736026993879659020999446569007),(13, 39836168308281885627087402639839271355738093939593121843191236801345971581229047846256716992685994064836444326892757476368495),(13, 807973482668580834163677324692415094962116489044746242447473599286055193147906825819846110783231159232869470078414097319730321158215216058873648503309394031),(13, 16387649124373110399211890605668564879419114780289442518122004978138011539735361361456947205711375863846956600038825658194891200047247923938560946514207045686390816364156304060840037769391),(1, 0)],3989⟩,⟨#[(7, 645642041373277464),(8, 4565929655733589018360),(10, 1136280238241706057344651179),(11, 284394040868571487636473871),(8, 3263979871698947272880),(8, 16999896463979571984),(8, 14467961826941913093)],#[(1, 0),(7, 645642041373277464),(7, 46523412119708296508881464480038297),(13, 1053379640779222085605820366902763361348284504497863974032973527572323494167026317305244114961),(13, 38865048157329009059748337680427892792316917096959175261088692581768465520458285499174334096920081696986601534905281611120672),(13, 788276825992594550593330617665038144337163935512791062650066735692012910040556853012691329786817420418637904138399675636945863160009920339847121943831330848),(13, 15988153465848256413222025990294037604400295123572180788070412192311862992689828868661395932556967454881913318600540157119367312936833732123639398610120089337297621682190905663619821682736),(1, 0)],3896⟩⟩,#[⟨22,3,10,(-24),(-24),∅⟩,⟨11,7,10,(-56),(-56),∅⟩],⟨#[(1, 0),(8, 10414316122790137902),(9, 6240367440183518196680808571562620881372663621),(11, 27879905790353003737960864058665912190434112919390524056544918688579781865806883803),(13, 39836168308281885627087402639839271355738093939593121843191236801345971581229047846256716992685994064836444326892757476368495),(13, 553491651392458760324226474707065659569096254602987318829144494102357910345227588123406794028258530268878567959271479744704459623849112427884635875428662968592),(13, 16387649124373110399211890605668564879419114780289442518122004978138011539735361361456947205711375863846956600038825658194891200047247923938560946514207045686390816364156304060840037769391),(14, 11974153682245411638060317295375937376883111581824633136239376247383414684903835779069130383565526115861674438965598461897133389943295838450562016760938322287683739416097781140790621258836851714422308849301265120943436068677295532490973)],#[0,0,279,(-4820),0,161,0,8369]⟩,⟨#[(1, 0),(7, 645642041373277464),(9, 5702792994004690570576003861466602072493974800),(11, 28087072149380379945462550556223391788428313227241778881206893463597792606094963652),(13, 38865048157329009059748337680427892792316917096959175261088692581768465520458285499174334096920081696986601534905281611120672),(13, 604964222864024095111158873097774920302396842867524547430716374863273668231568655662797180978703914583758035010337030445448823858648195692273599618458503561424),(13, 15988153465848256413222025990294037604400295123572180788070412192311862992689828868661395932556967454881913318600540157119367312936833732123639398610120089337297621682190905663619821682736),(14, 11682251093590648692321770244975453919901451177097675390036458764083048477360946776209972425298801609993614251560248845420178827401021174874733857808142263829929025708697446802913636965893388359375452129346685289654767190238971916435509)],#[0,0,247,(-4813),0,176,0,8286]⟩⟩
private noncomputable def Skip62Band3 : Bundle 9 := ⟨⟨12,4,(-32),(-32),#[23,47,11,35],{59,71},#[4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(11, 367516388035927391631835225205),(10, 1047782832924803600809174835),(9, 1429382874886040719656364),(12, 121179457933444433205493387754287)],#[(1, 0),(11, 367516388035927391631835225205),(13, 29735330937436509735178547070567026842068438406432617184833443),(13, 603104161773222892973799417329021690404098145784705500786120472305336733239177089897328996385),(1, 0)],4724⟩,⟨#[(11, 362257411744626557832302560371),(10, 1027248837453285514326789939),(9, 66684986516878506097999),(12, 76872250567336496172111339956266)],#[(1, 0),(11, 362257411744626557832302560371),(13, 31342551019250043879412117887241144086169828089698152369491907),(13, 635702457795779541348262742828419603482011965985931842519305858902507937993221783606470783236),(1, 0)],3677⟩⟩,#[⟨24,2,8,(-8),(-8),{71}⟩,⟨12,4,4,(-32),(-32),{59,71}⟩],⟨#[(1, 0),(11, 367516388035927391631835225205),(12, 12889816063985614246373184544270204509179594571045797249804200),(13, 2520707940584636736049546839146611360296256436572679146810541962004954760484198800508516009029967),(13, 258796993870115849779556935385590807246957738301065404986667586089761246068233725120823024024349207306662324079884433663480093520)],#[0,0,(-2555),302,6977]⟩,⟨#[(1, 0),(11, 362257411744626557832302560371),(11, 193471008748259199774658129090619127177942632670863007654),(13, 117461754477398723859864893723656077684548014409616799982706662751144534204593999028178197672210),(13, 164186352453058723046274964828951861175902125937912008612273472170446278386060637135877146131484775921696729302837562972042918190)],#[0,0,(-2589),14,6252]⟩⟩
private noncomputable def Skip62Band4 : Bundle 9 := ⟨⟨13,12,(-48),(-48),#[25,51,77,12,38,64],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6],⟨#[(8, 2949137180322563153887),(9, 1276477800813571932764942),(11, 442462691135787108276873405846),(11, 283027427341413866003923008),(9, 1789063340279121479951746),(8, 15756540946829466176)],#[(1, 0),(8, 2949137180322563153887),(8, 49619343781568048284287097875679400874449),(13, 1189893506498650501049834058217450842060513607019362870376847244214286142857884325337709551681),(14, 83055234702400354684087295125083251501661056605048823084081428526554230441991688480691299309908294791447935845850233805905885365813377),(14, 431247434230146160897200609809874501742448497938531723371149749980622292335800973629900698951004171928079934320972935571154470168022997581798383903523205273800143159433),(1, 0)],4214⟩,⟨#[(8, 2945737243877008584879),(8, 4400629428906099642351),(11, 447107084043113922587953700260),(11, 275921518469111365647271951),(9, 1817379326302789868675456),(8, 12356533032230562587)],#[(1, 0),(8, 2945737243877008584879),(8, 49215009236876132807997702724782729175713),(13, 1142017192447367099853005026832726300840369947451489671753488078986774842911537738116487725073),(14, 80969932554307136840190331610227117273281956498571803638443058877327927336186221687640374168109770584785352187539377775807128587239456),(14, 420419926437505817992590626118729439315785033918670949885927608498380233172153202707644926229846007917740185737868356004945315821287987363146419967134634500058721845280),(1, 0)],4054⟩⟩,#[⟨26,3,12,(-24),(-24),∅⟩,⟨13,6,12,(-48),(-48),∅⟩],⟨#[(1, 0),(8, 2949137180322563153887),(9, 9588526774048032303036978222364204542449146861),(11, 46681447271150542680929579819844454585549207564038714637151192523689586170206043751),(14, 83055234702400354684087295125083251501661056605048823084081428526554230441991688480691299309908294791447935845850233805905885365813377),(14, 1427076119509453149805985904531964513964594947433696260581270118240415083170518151434162153661623759559645833078343750666676812514603595807319521124374066107557834811294211),(14, 2239164698004392602666467445482128821530126115162460397183050001027601223248832835071247605854196440203274742990083131842342067719538697864782334220416658067414958505353726118154768496518366273411104969)],#[0,0,284,(-5338),0,378,8890]⟩,⟨#[(1, 0),(8, 2945737243877008584879),(9, 8871455266647909832980478354905138019583606686),(11, 47095968236200395578359229575423592513637912874105818917418687417683349100924384837),(14, 80969932554307136840190331610227117273281956498571803638443058877327927336186221687640374168109770584785352187539377775807128587239456),(14, 1449710448701267223806654131118466299687292926809926522488069006709892118268151048908645171745452962592265933855856245733636089995882822270271309203937209963804474892648864),(14, 2182945063306904784363185129855788197343967970701454617105766877543777016504467714141681278436078115510230487531987206516361337036993307025020472528420036423884506631585812641229084522864152481950285883)],#[0,0,253,(-5324),0,384,8741]⟩⟩
private noncomputable def Skip62Band5 : Bundle 9 := ⟨⟨14,6,(-40),(-40),#[27,55,13,41,69],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5],⟨#[(8, 2739599750438722835412),(10, 970469653452084158415013730),(8, 12279672487631497792),(11, 350806468227460435915063753820),(8, 4273330604811729607128)],#[(1, 0),(8, 2739599750438722835412),(12, 1077847758875115620425038581216190702378339899140530565248),(12, 85395897405793261888364148749288359489865535726906658815372379989629740488690700185792),(12, 6765760037717632903996250764909979574450113319192033033646416886689049265363626221162562038605318934362177607557295),(1, 0)],2381⟩,⟨#[(8, 3591400782913465266386),(10, 1027343508829087214839057249),(8, 767366112897475844398),(11, 340280653345765352182445567068),(8, 4162217794805245719537)],#[(1, 0),(8, 3591400782913465266386),(12, 1076308902878365765854690683779253825653030850089425100832),(12, 85273976672796714177166302460364174227883415887202721511120601556187581350208313569317),(12, 6756100482069924191499349639601335949346866667864659611276104722828457093794948944700239298144867635194908436742198),(1, 0)],2401⟩⟩,#[⟨28,2,12,(-16),(-16),∅⟩,⟨14,5,6,(-40),(-40),∅⟩],⟨#[(1, 0),(8, 2739599750438722835412),(11, 91035579059194451395484731675284206696512898164420750390),(12, 85395897405793261888364148749288359489865535726906658815372379989629740488690700185792),(13, 191775895971645944312234529890406726019889155585038164210064556796487970640650958145812095148925745206710292264441564478011958556),(12, 721836052494966684639879073721702609709517388965185296411509779653770544816315235149781911080404543908484312006339053501386142762121553317080424839)],#[0,0,(-2122),0,1133,3370]⟩,⟨#[(1, 0),(8, 3591400782913465266386),(11, 99947513787868232981694841411571394912248135513307909171),(12, 20480505974160935795253179299965737703680924719990593753521318018779541254194360927371342),(13, 186021341660711139234189906670103111033301481168793918820050801512416361194500985927149564544335124449413601692807128131930809473),(12, 703100221893676145464069395491447562265012098258345329774119860140435433375120031695581446399093048990833526553813344542165919019068052600979804455)],#[0,0,(-2029),41,1099,3290]⟩⟩
private noncomputable def Skip62Band6 : Bundle 9 := ⟨⟨15,8,(-28),(-24),#[14,44,74],{29,59},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3],⟨#[(7, 3615264782633929585),(7, 3615265710731900530),(9, 1547031962650513693377414)],#[(1, 0),(7, 3615264782633929585),(8, 17043362014023725155942621435109281868721),(1, 0)],313⟩,⟨#[(7, 4281327064034137546),(7, 5441708067855881674),(9, 1840299364965297581870468)],#[(1, 0),(7, 4281327064034137546),(7, 313742652069865100014515248408909258),(1, 0)],464⟩⟩,#[⟨30,0,8,(-4),0,{29,59}⟩,⟨15,3,8,(-28),(-24),{29,59}⟩],⟨#[(1, 0),(7, 3615264782633929585),(8, 34124202392800244106261033102272548953571),(10, 666714424994961856765300892961321055119136323149545795726823497266172053047)],#[(-128),0,50,391]⟩,⟨#[(1, 0),(7, 4281327064034137546),(8, 45768598390100694131620613847693167392148),(9, 47376513457753034465571591000480303191104799929850435598791286939598)],#[0,0,74,390]⟩⟩
private noncomputable def Skip62Band7 : Bundle 9 := ⟨⟨16,8,(-40),(-24),#[31,63,15,47],{79},#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(7, 7107338888415832305),(7, 7025706712761378929),(9, 1659480355872049625169823),(11, 603154324070921207375436787676)],#[(1, 0),(7, 7107338888415832305),(13, 47365135788693908528067067118702737531437811394309400703787039),(13, 960679084998870767277008360932593489002236256150845698118018357636030268752634775911169777759),(1, 0)],2189⟩,⟨#[(7, 6962788225009592431),(7, 6963351209324849392),(9, 1735019737385977562120063),(11, 605936060610174404444450006980)],#[(1, 0),(7, 6962788225009592431),(13, 47465685886869672753861125102607873364088977962537390047756319),(13, 962718483275759005917223760896867344359202983620358042292112948375315955814202928644037935151),(1, 0)],2196⟩⟩,#[⟨32,2,16,(-16),(-16),∅⟩,⟨16,4,8,(-40),(-24),{79}⟩],⟨#[(1, 0),(7, 7107338888415832305),(8, 66592420985115226512450516702693894046434),(13, 2929956697576472689038658256523111735378585583235753325498529609013132545952814978550530893922750),(13, 329720410545797847100440584846080365816001547091562405325801604641579955743158233641953564877812195143005707026129486080045180987)],#[0,0,(-3901),351,5739]⟩,⟨#[(1, 0),(7, 6962788225009592431),(8, 65570327692461384515953057209435095613663),(13, 3063474224997152942212746050186879047040875124184515258574346397195005575944563149268488592810398),(13, 331243710806491325319439470647163773097683772787627037817852272366954311480136882430809728900719848761817054781364610367136892915)],#[0,0,(-3904),367,5733]⟩⟩
private noncomputable def Skip62Band8 : Bundle 9 := ⟨⟨17,16,(-32),(-32),#[33,67,16,50],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(8, 16209496080376913983),(9, 1286383706862093069032720),(12, 40746724669383779411653009472),(10, 87657092903354700625616896)],#[(1, 0),(8, 16209496080376913983),(13, 59469184152509017725949522295204715242070064610329060141432895),(13, 2145407994299391978546680279235314884750253243776001005527452054950962606208355889756024807551),(1, 0)],3231⟩,⟨#[(8, 12447807114271763471),(9, 1220141448434697813721346),(12, 39837395171127744570905899024),(10, 634433639600823324926992)],#[(1, 0),(8, 12447807114271763471),(13, 56857591032600345101213886601524600875444258799626532007280655),(13, 2097525338602714006038379521052697288968332686012295390802840597868548285677647933856412811295),(1, 0)],3136⟩⟩,#[⟨34,2,16,(-16),(-16),∅⟩,⟨17,4,16,(-32),(-32),∅⟩],⟨#[(1, 0),(8, 16209496080376913983),(10, 398237078627966772968709033112270152770863144354127),(13, 2145407994299391978546680279235314884750253243776001005527452054950962606208355889756024807551),(13, 12229585217965580178611857620632086754813876230766820991984049098394463649127293315807069884851291018795469101032080250921492607)],#[0,0,(-3824),0,7055]⟩,⟨#[(1, 0),(8, 12447807114271763471),(9, 5772359663330132716641161185506030233814785297),(13, 2097525338602714006038379521052697288968332686012295390802840597868548285677647933856412811295),(13, 42542868071578408384624769974630560980168645648328217981981017910764842637383563913276931317178049793113913604156282978517039)],#[0,0,(-3838),0,6974]⟩⟩
private noncomputable def Skip62Band9 : Bundle 9 := ⟨⟨19,18,(-32),(-32),#[37,75,18,56],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4],⟨#[(7, 27945243101141120),(8, 2921287057517375614366),(11, 283032743501456717385465920),(9, 3325939025425188966464)],#[(1, 0),(7, 27945243101141120),(13, 56707645690830360659516174850609609720743382501168072513888256),(13, 1907038850868988509694697213755097963460463316013493741805402649337353757667340759294175477824),(1, 0)],2447⟩,⟨#[(7, 27378994879158272),(8, 2366875894779621560192),(11, 275926834593125420009850896),(9, 2891592206061436563984)],#[(1, 0),(7, 27378994879158272),(13, 56657422758937816484415038495041004823405224755174576151658496),(13, 1859162536817732891362224343584245157182591094737940410586540828404770212798351698665291390992),(1, 0)],2322⟩⟩,#[⟨38,2,18,(-16),(-16),∅⟩,⟨19,4,18,(-32),(-32),∅⟩],⟨#[(1, 0),(7, 27945243101141120),(8, 54041013888144912846147252717726236463006),(13, 1907038850868988509694697213755097963460463316013493741805402649337353757667340759294175477824),(13, 38679343103402018260358058031583869776879054285307340626841384480355952759435032202542688044580053664362061563608756640678016)],#[0,0,(-4450),0,6897]⟩,⟨#[(1, 0),(7, 27378994879158272),(8, 43791175565183519662528763371721201922176),(13, 1859162536817732891362224343584245157182591094737940410586540828404770212798351698665291390992),(13, 37708296091501387895008993949966783896593870617488457153067772055320998593294384666943097818747335835127505545685195353890848)],#[0,0,(-4480),0,6802]⟩⟩
private noncomputable def Skip62Band10 : Bundle 9 := ⟨⟨21,12,(-24),(-24),#[20,41,62],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(8, 2496301081987750515654),(8, 3036372467827533983174),(8, 2575931208212425389997)],#[(1, 0),(8, 2496301081987750515654),(8, 40980400466883187684299027195009604501721),(1, 0)],362⟩,⟨#[(8, 2905742746877551867564),(8, 3498335136860546176684),(8, 3498344142960289289900)],#[(1, 0),(8, 2905742746877551867564),(8, 59409171592729027234833249363311781648044),(1, 0)],361⟩⟩,#[⟨21,3,12,(-24),(-24),∅⟩],⟨#[(1, 0),(8, 2496301081987750515654),(9, 6680530732872494884111177667353385107733538700),(9, 27334409203653995401493965539772774422168621614798621230976729031046)],#[0,0,179,183]⟩,⟨#[(1, 0),(8, 2905742746877551867564),(9, 7730108307202788253923550286351435663894283608),(9, 38298216906356445969648528100227504766536392493230652813184767001944)],#[0,0,172,189]⟩⟩
private noncomputable def Skip62Band11 : Bundle 9 := ⟨⟨23,22,(-24),(-24),#[22,45,68],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(12, 39469527400319012365035077696),(10, 1087165639773834979467328),(10, 623860232537293636255808)],#[(1, 0),(12, 39469527400319012365035077696),(12, 3127398651981099011210507385358551925824542341571421634688),(1, 0)],3585⟩,⟨#[(12, 38560197900910055950961643536),(10, 1031624746241881550988304),(9, 4443447749534254875152)],#[(1, 0),(12, 38560197900910055950961643536),(12, 3055336183487926460520166408822924899428915575145747025952),(1, 0)],3444⟩⟩,#[⟨23,3,22,(-24),(-24),∅⟩],⟨#[(1, 0),(12, 39469527400319012365035077696),(12, 3127398651981099011210507385358551925824542341571421634688),(12, 247778051621367424132216374928235889683033841959558205615595341486324537295937219297472)],#[0,0,0,3585]⟩,⟨#[(1, 0),(12, 38560197900910055950961643536),(12, 3055336183487926460520166408822924899428915575145747025952),(12, 242068674308953732380158808725440876273205003895230349715807998497057405016043255926832)],#[0,0,0,3444]⟩⟩
private noncomputable def Skip62Band12 : Bundle 9 := ⟨⟨25,20,(-24),(-24),#[24,49,74],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3],⟨#[(9, 3842989702123127783487),(7, 5773966583191046224),(8, 2958441704779725955232)],#[(1, 0),(9, 3842989702123127783487),(9, 18149369551243135807530562938203767314792511),(1, 0)],576⟩,⟨#[(9, 3408390681180250759695),(7, 5773966583191048288),(8, 2662132416254278918304)],#[(1, 0),(9, 3408390681180250759695),(9, 16098224689538753639989480486957571709010463),(1, 0)],529⟩⟩,#[⟨25,3,20,(-24),(-24),∅⟩],⟨#[(1, 0),(9, 3842989702123127783487),(9, 1805700295836594063160374047180232900944846991),(10, 283690245505406964698497379414752694090186947243233389502521932758446047455)],#[0,0,80,496]⟩,⟨#[(1, 0),(9, 3408390681180250759695),(9, 1803649150974889680992832964728986705339064943),(10, 255311883705432717025537928930714916971651034005115307242816875840803472575)],#[0,0,80,449]⟩⟩
private noncomputable def Skip62Band13 : Bundle 9 := ⟨⟨27,18,(-24),(-24),#[26,53,80],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[(8, 3499641435902933244071),(8, 3223368404769630035864),(8, 3499569378308894267559)],#[(1, 0),(8, 3499641435902933244071),(8, 66976877352771661622506686687665254866840),(1, 0)],357⟩,⟨#[(8, 3350770446620439385766),(8, 3075290060016821249943),(8, 3350770446620438861478)],#[(1, 0),(8, 3350770446620439385766),(8, 61512291112144769877412348377605382514326),(1, 0)],348⟩⟩,#[⟨27,3,18,(-24),(-24),∅⟩],⟨#[(1, 0),(8, 3499641435902933244071),(9, 8111666418795369546270807578179182719416569151),(9, 40627666107737912604951437334692453793460466306311739773081029086527)],#[0,0,167,190]⟩,⟨#[(1, 0),(8, 3350770446620439385766),(9, 7754199025544247546660851013330825144337603389),(9, 38095426991858235035746571671050363787167330698528530060131177765180)],#[0,0,167,181]⟩⟩
private noncomputable def Skip62Band14 : Bundle 9 := ⟨⟨29,28,(-16),(-16),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 202237479254951737362161757356032),(11, 386718671513534064883929417728)],#[(1, 0),(12, 202237479254951737362161757356032),(1, 0)],3577⟩,⟨#[(12, 47537426671917663178521680393),(11, 317703665512924589079587426304)],#[(1, 0),(12, 47537426671917663178521680393),(1, 0)],3595⟩⟩,#[⟨29,2,28,(-16),(-16),∅⟩],⟨#[(1, 0),(12, 202237479254951737362161757356032),(12, 23864918494735480483490619155402326100943437268665775106326528)],#[0,0,3577]⟩,⟨#[(1, 0),(12, 47537426671917663178521680393),(12, 6445645407863454070821351497829290866257196917973774173190665)],#[0,0,3595]⟩⟩
private noncomputable def Skip62Band15 : Bundle 9 := ⟨⟨31,30,(-16),(-16),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 187021802582683659155379770359808),(11, 354515296671588760104241989632)],#[(1, 0),(12, 187021802582683659155379770359808),(1, 0)],3265⟩,⟨#[(12, 43667957142592274356973148489),(9, 568899748963222764511592)],#[(1, 0),(12, 43667957142592274356973148489),(1, 0)],2497⟩⟩,#[⟨31,2,30,(-16),(-16),∅⟩],⟨#[(1, 0),(12, 187021802582683659155379770359808),(12, 22006430391643537866328873716060277754811857870830934074064896)],#[0,0,3265]⟩,⟨#[(1, 0),(12, 43667957142592274356973148489),(12, 756895884624762457210950704546166117879024328428272488782513)],#[0,0,2497]⟩⟩
private noncomputable def Skip62Band16 : Bundle 9 := ⟨⟨33,20,(-16),(-16),#[32,65],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(10, 94632248162227039862800),(10, 755012303859408356030071424)],#[(1, 0),(10, 94632248162227039862800),(1, 0)],640⟩,⟨#[(10, 94632231273711240560640),(10, 774374024885917975115776640)],#[(1, 0),(10, 94632231273711240560640),(1, 0)],640⟩⟩,#[⟨33,2,20,(-16),(-16),∅⟩],⟨#[(1, 0),(10, 94632248162227039862800),(11, 59800268717475379921572364590988570720948750395605713552)],#[0,0,640]⟩,⟨#[(1, 0),(10, 94632231273711240560640),(11, 61333512912566229062371054392629161236501960774114509440)],#[0,0,640]⟩⟩
private noncomputable def Skip62Band17 : Bundle 9 := ⟨⟨35,24,(-16),(-16),#[34,69],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2],⟨#[(9, 886661676358474719248),(9, 1399666882721929091985720)],#[(1, 0),(9, 886661676358474719248),(1, 0)],312⟩,⟨#[(9, 888912947444501757952),(9, 1475372320401397181690168)],#[(1, 0),(9, 888912947444501757952),(1, 0)],312⟩⟩,#[⟨35,2,24,(-16),(-16),∅⟩],⟨#[(1, 0),(9, 886661676358474719248),(10, 433164472521964541001179749516470858818978559992136)],#[0,0,312]⟩,⟨#[(1, 0),(9, 888912947444501757952),(10, 456571531209023153814797241627504036632660692853048)],#[0,0,312]⟩⟩
private noncomputable def Skip62Band18 : Bundle 9 := ⟨⟨37,36,(-16),(-16),#[36,73],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2],⟨#[(11, 604388100510769284941488881664),(10, 1007849264267982062665516032)],#[(1, 0),(11, 604388100510769284941488881664),(1, 0)],2497⟩,⟨#[(11, 275931559267704267181985713),(9, 304151069771789475357024)],#[(1, 0),(11, 275931559267704267181985713),(1, 0)],2033⟩⟩,#[⟨37,2,36,(-16),(-16),∅⟩],⟨#[(1, 0),(11, 604388100510769284941488881664),(12, 17485776696026380775109137997342907143102305645658234078429184)],#[0,0,2497]⟩,⟨#[(1, 0),(11, 275931559267704267181985713),(12, 404630155975950970770562615876449268969236686544073937918225)],#[0,0,2033]⟩⟩
private noncomputable def Skip62Band19 : Bundle 9 := ⟨⟨39,24,(-16),(-16),#[38,77],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2],⟨#[(10, 113558697812261194547216),(10, 929248829863101570138948368)],#[(1, 0),(10, 113558697812261194547216),(1, 0)],784⟩,⟨#[(10, 113558697794651811840000),(10, 929248829863101570138931968)],#[(1, 0),(10, 113558697794651811840000),(1, 0)],768⟩⟩,#[⟨39,2,24,(-16),(-16),∅⟩],⟨#[(1, 0),(10, 113558697812261194547216),(11, 73600215495280268736474047838385889831952706407996588832)],#[0,0,784]⟩,⟨#[(1, 0),(10, 113558697794651811840000),(11, 73600215495280181581632040879428814948256188182491235072)],#[0,0,768]⟩⟩
private noncomputable def pool : Array (Bundle 9) := #[Skip62Band0,Skip62Band1,Skip62Band2,Skip62Band3,Skip62Band4,Skip62Band5,Skip62Band6,Skip62Band7,Skip62Band8,Skip62Band9,Skip62Band10,Skip62Band11,Skip62Band12,Skip62Band13,Skip62Band14,Skip62Band15,Skip62Band16,Skip62Band17,Skip62Band18,Skip62Band19]
private noncomputable def bank (j : J) := pool[j.val]?.getD Skip62Band0
private noncomputable def base (j : J) := (bank j).base

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem table : ∀ d : Fin (81+1), mass 9 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 82 : ℤ) := by
  apply all_fin; decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wcheck (i : I) : W i = weight 9 i := (checkRec i).trans (sum_weight table i).symm
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem rcheck : ∀ s : S, R s = radius 9 s := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem different : ∀ i j : J, i ≠ j → Disjoint (bank i).keys (bank j).keys := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item0 : (bank 0).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item1 : (bank 1).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item2 : (bank 2).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item3 : (bank 3).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item4 : (bank 4).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item5 : (bank 5).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item6 : (bank 6).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item7 : (bank 7).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item8 : (bank 8).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item9 : (bank 9).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item10 : (bank 10).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item11 : (bank 11).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item12 : (bank 12).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item13 : (bank 13).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item14 : (bank 14).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item15 : (bank 15).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item16 : (bank 16).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item17 : (bank 17).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item18 : (bank 18).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item19 : (bank 19).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem passed (j : J) : (bank j).check pins 1 := by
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

private noncomputable def test := oneRow pins free more 1 W R row col base menu
private noncomputable def page (a : Fin 9) :=
  (List.finRange 9).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines0 : page 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines1 : page 1 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines2 : page 2 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines3 : page 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines4 : page 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines5 : page 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines6 : page 6 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines7 : page 7 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines8 : page 8 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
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
set_option maxHeartbeats 12000000 in
private theorem total :
    (∑ i, row i) + (∑ s, col s) +
    (∑ j, ((bank j).base.X.margin + (bank j).base.Y.margin)) <
    1 * (4*((298824:ℤ)+1)) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem cap (q : Label 9 ≃ Cell 9) (h59 : q 59 = (0,0)) (h71 : q 71 = (8,8)) (h79 : q 79 = (0,8)) (h29 : q 29 = (6,8))  :
    siteScore q ≤ 298824 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,71,79,29} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h71]; exact Option.some.inj ((show seat pins 71 = some (8,8) by decide +kernel).symm.trans eq)
    · rw [h79]; exact Option.some.inj ((show seat pins 79 = some (0,8) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (6,8) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply DiagonalPair.Pack.Nested.cap q 1 (by norm_num) pins obeys bank menu different passed row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end DiagonalPair.Pack.Skip62

namespace DiagonalPair.Pack.Skip78
open Finset DiagonalPair.Pack.Nested

private abbrev I := Label 9
private abbrev S := Cell 9
private abbrev J := Fin 20
def ix (s : S) := 9*s.1.val + s.2.val
private def rows : Array ℤ := #[21249,21889,22121,22761,22321,24201,22361,24201,22033,24475,18460,27458,18813,24611,25991,25836,17823,28614,18644,29148,25747,24853,18076,30874,23605,25307,25965,28709,16861,28240,17317,28211,25726,24557,27103,31418,18517,25371,26044,31961,21249,30948,21249,27039,29244,21865,21249,31824,22361,28277,23008,27755,21249,31027,24359,30589,23795,21244,21249,57472,21249,21612,29062,28211,24567,31100,21249,26950,23209,31617,21249,55168,21249,22716,29514,27843,24535,31563,21249,51328,26008]
private def cols : Array ℤ := #[0,(-6),(-6501),(-9811),(-10839),(-9811),(-6454),(-6),0,(-10),(-8654),(-13627),(-16161),(-16917),(-16161),(-13627),(-8660),(-16),(-6506),(-13627),(-17609),(-19421),(-19953),(-19421),(-17609),(-13627),(-6488),(-9811),(-16161),(-19421),(-20601),(-20925),(-20601),(-19421),(-16161),(-9807),(-10835),(-16917),(-19953),(-20925),(-21249),(-20925),(-19953),(-16917),(-10831),(-9811),(-16161),(-19421),(-20601),(-20925),(-20601),(-19421),(-16161),(-9792),(-6459),(-13627),(-17609),(-19421),(-19953),(-19421),(-17609),(-13627),(-6436),6,(-8647),(-13627),(-16161),(-16917),(-16161),(-13627),(-8652),0,10165,2,(-6493),(-9803),(-10735),(-9803),0,0,0]
private def weights : Array ℤ := #[81,121,135,161,145,201,147,201,189,217,151,265,153,217,239,241,145,279,153,289,237,221,147,329,205,229,243,281,137,353,141,273,245,217,259,367,153,229,255,361,81,333,81,261,293,187,81,369,147,277,199,269,81,333,215,321,207,177,81,449,81,181,291,273,217,341,81,257,201,361,81,431,81,193,299,269,217,357,81,401,243]
private def rs : Array ℤ := #[128,100,80,68,64,68,80,100,128,100,72,52,40,36,40,52,72,100,80,52,32,20,16,20,32,52,80,68,40,20,8,4,8,20,40,68,64,36,16,4,0,4,16,36,64,68,40,20,8,4,8,20,40,68,80,52,32,20,16,20,32,52,80,100,72,52,40,36,40,52,72,100,128,100,80,68,64,68,80,100,128]
private def coeff : Array ℕ := #[0,81,40,54,40,64,26,66,40,54,32,70,24,72,30,40,40,64,24,72,32,36,30,66,24,60,36,54,24,56,16,60,32,40,32,48,24,72,36,48,32]
private def pins : Array (Option S) := #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (8,6),none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some (0,0),none,none,none,none,none,none,none,none,none,none,none,some (8,8),none,none,none,none,none,none,none,some (0,8),none]
private def emptySeats : Array Bool := #[false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false]
private def free (s : S) : Bool := emptySeats[ix s]?.getD false
private def row (i : I) := rows[i.val]?.getD 0
private def col (s : S) := cols[ix s]?.getD 0
private def W (i : I) := weights[i.val]?.getD 0
private def R (s : S) := rs[ix s]?.getD 0
private def more (_i : I) (_s : S) : Bool := true
private def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[6],#[7],#[8],#[0],#[9],#[1],#[10],#[2],#[11],#[3],#[12],#[4],#[0,13],#[5],#[14],#[],#[15],#[7],#[2,16],#[8],#[17],#[0,3],#[18],#[9],#[4,19],#[1],#[],#[5,10],#[],#[2],#[0,6],#[11],#[],#[3,7],#[],#[1,12],#[8],#[4],#[],#[0,13],#[2],#[5],#[9],#[14],#[],#[],#[],#[15],#[0,10],#[7],#[4],#[2,16],#[],#[8],#[11],#[1,5,17],#[],#[],#[],#[18],#[6,12],#[9],#[2],#[4,19],#[],#[],#[0,13]]
private def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def Skip78Band0 : Bundle 9 := ⟨⟨9,6,(-56),(-56),#[35,17,53,8,26,44,62,80],{71},#[8,8,8,8,8,8,8,8,3,8,8,8,8,8,8,8,8,1,8,8,8,8,8,8,8,8,4,8,8,8,8,8,8,8,8,0,8,8,8,8,8,8,8,8,5,8,8,8,8,8,8,8,8,2,8,8,8,8,8,8,8,8,6,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,7],⟨#[(11, 477348540970765235960292694016),(7, 5295435706827435729),(10, 1179832278079670274007969751),(10, 1052931935893745321241704),(7, 5882266973053675613),(9, 1229221979436154896038672),(8, 3591189878989389538766),(7, 4416344601739153993)],#[(1, 0),(11, 3404422293457363650500134405),(11, 1053617666926658295737678030179995766467084600373988877),(13, 746898238374658971388580646844309717466826873228880504038636284111956834779377098097796569098),(14, 39534246796515258188036946310638229705381012082214450720785623492433207641129034209165025770332135513044211266704269978669849449158770),(14, 205273545446086747898722636523189634089780704287108049928850734078807547652230253292512959016742607942948668435919430346477267986224442206807092112999452222552709290110),(14, 1065841185160022393020953287438884966578464451103674292329812085175508517339167185617501399199999252689567433439747763474230298378282650186832529836383146990988622487663178606878972008054332954260232330),(14, 5534163837403421811941605295678962018552928249251472099960868800810106166655299947730823872111453584482833163259693143685283255052888194647786997294498658327245160015489344969122760721786480922494996276633460281621053077879629642619030),(1, 0)],2570⟩,⟨#[(11, 462270169833992548380947855717),(7, 5369208573366630108),(10, 1182254841706837058579805147),(10, 939420940965630791412740),(7, 5880015174313766244),(9, 1286969729796461586403108),(8, 3634070088150648362727),(7, 4125862288326449740)],#[(1, 0),(11, 92226732813820491495970704),(11, 28542791310675802336244331600655680117829715032385442),(13, 1379330140144607600231706662437274416901952071508399534006586552909470587187673810522415094188),(14, 60072935541721954228761682373741978488457708290068573709788257639324181126770454650769116438395072180249950273049903746700350208465328),(14, 311916514496248096506263616226026572447615313812480126206023182837536490398565277529691050694480266408476041186710459303063737752994829151239848798142062846722316868035),(14, 1619563138344002014025479902167462123597507262071167340846578028889542303196158916038436934524711753844711747313863752126801146366765605118136475308194973177121012639412079593273510286403204314904107479),(14, 8409252595422368093106101972986402697933325507669872216318670575185958738707045966943548074629973065427494465886570681655781886449798343881593810315138324752571526911060032379913602777822494401269435329303531401751389189221660668205561),(1, 0)],2886⟩⟩,#[⟨36,1,12,0,0,{71}⟩,⟨18,3,6,(-16),(-16),{71}⟩,⟨9,8,6,(-56),(-56),{71}⟩],⟨#[(1, 0),(11, 477348540970765235960292694016),(11, 8049044307791761125488725720308226842057459958304413270),(12, 490479156411185880572388365293844297746538721325072776617362221078408669449142592765626852),(14, 39534246796515258188036946310638229705381012082214450720785623492433207641129034209165025770332135513044211266704269978669849449158770),(14, 305914888990136730386132016334127755233272459047663764233764343982029049164405591066263710022446618762453895770726514658440546848936704330007747679356687216997702995318991),(14, 5096215467522356776737873801705130505042995198110123266870136782514871205093031872618833884146298526286623921779938407163448060716239905405567015948283970287849437587296674944841703660806337289876696226190),(14, 19745429176635604745920640369257163620598836065179090071820311468236554843647895333445225894510601540933082031343172539485967336616756434944182229317873468153268046149237836051033903134690106092675824867642714165653775193334096950806108504),(14, 32256668457736041665538439707203365042422009364619129400252185869055987919763336218929771746869668833280770159963547362319500686904728650525081231213112310900811459988560410089744357775117339324464786177132864855755833707671632336350189069292084931165368166373897545750751)],#[0,(-1541),73,(-5158),0,81,260,194,8661]⟩,⟨#[(1, 0),(11, 462270169833992548380947855717),(12, 465554016958562638914797330054160840830940483751026421131244),(12, 486077537942366200339801217570915633049806789604598242769091354097746670680514887297858429),(14, 60072935541721954228761682373741978488457708290068573709788257639324181126770454650769116438395072180249950273049903746700350208465328),(14, 306021531959186891734739557313830592171630293657189136310041516430787778107151926090500888114124356420919423143477305687397133318703474716952180436041829827621872602896916),(14, 5331929941460334452713256152092983310818925782474583971883783100939955809490074681523095575808412401573960651679035538201330192968129694026131251436145670751305959929670378235038936261644606913095298685671),(14, 20053560373838956702368434228263772370431519809915804945128221083404266955046976564518523594032271968981273071999097038359127763908385874166862445032758731059305859129368803852456005013456992409429135335634034969331206882129813476488862398),(14, 30158289661489953234152683989636020587271184105643738797662367862696869837149771970472073645614284706746681711385785149828830403976781583778811689635518509377707481808431974255803240444929414156400082140869822375566711811642860460414822376097254462106195157240117330385477)],#[0,(-1579),74,(-5167),0,81,272,197,9008]⟩⟩
private noncomputable def Skip78Band1 : Bundle 9 := ⟨⟨10,4,(-48),(-36),#[39,19,9,49,69],{29,59,79},#[5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5],⟨#[(12, 164201940044042108853487158434061),(9, 397845076901124777846178),(9, 2504278451426202361448),(8, 2259881967421447765639),(11, 578092708097937596701610780491)],#[(1, 0),(12, 305182021274959921363366870204416),(14, 315693300371430108176894606772201322402798397844741156075291318800416768),(14, 1624616332437697258245390266587211387467193239604739531381262875979881258220453134946401557664575339692032),(14, 8426040799074287331757931582647522244065167304025244511064854058842163758098724192290770908197918123121815232140075205007731263424473399296),(1, 0)],4444⟩,⟨#[(12, 159367840750386088233377177085914),(9, 847037782401909798932171),(8, 12584570928931122692),(8, 2259879429748559799661),(11, 557033967854089986498455115501)],#[(1, 0),(12, 19675603979071658519127097343),(13, 75186353777359822217850883656364328198463080054098825919754263),(13, 1524960423917474905178851614222972287799218889699555358130814302739635467711314081967492231195),(13, 30929871947252515502268135324057184266056858470561724962384144713157414566859520107648991342158272419895187959462759847251982),(1, 0)],4264⟩⟩,#[⟨40,1,16,(-16),0,{79}⟩,⟨20,2,8,(-32),(-16),{59,79}⟩,⟨10,5,4,(-48),(-36),{29,59,79}⟩],⟨#[(1, 0),(12, 164201940044042108853487158434061),(13, 1618964845553055606375952243446419981455825902263820721536660324770),(14, 1639175561886697284932048715779143087512535530935600865500087831073346434263497902085465338994212956209256),(14, 8524170016186293383445205975081081662319745715013625001723037009593290243053905664715223231558153171943759746318772866180929650366195613831),(14, 50796923097322848393905363043125903320942349203807878884701080866923034939719282761909386862672092674350178142639984308580758800399580503194861403149674046829742992476587851)],#[0,(-1779),(-7774),104,135,13758]⟩,⟨#[(1, 0),(12, 159367840750386088233377177085914),(13, 73696395636925263138608385779705519022996343319322010014899556554),(13, 1524960423917474905178851614222972287799218889699555358130814302739635467711314081967492231195),(13, 20679550472773733584270826947767971957751914702192306455202800994608396063833513531270930492056663737435261305484260450186334344),(13, 6176266689845565111201616171892835162790515671634982196237604842422684582313243118835316553857532149429278745353808296822928543553782085913567848670868817508091)],#[0,(-2085),(-1869),0,122,8096]⟩⟩
private noncomputable def Skip78Band2 : Bundle 9 := ⟨⟨11,10,(-56),(-56),#[21,43,65,10,32,54,76],∅,#[7,7,7,7,7,7,7,7,7,7,3,7,7,7,7,7,7,7,7,7,7,0,7,7,7,7,7,7,7,7,7,7,4,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,7,7,7,7,7,7,5,7,7,7,7,7,7,7,7,7,7,2,7,7,7,7,7,7,7,7,7,7,6,7,7,7,7],⟨#[(8, 103003234611395663213),(9, 1357597359926657237774119),(10, 1108411126692748037943317396),(11, 295581477019504521567344744),(8, 2689462944902018288529),(9, 2513665113245670842472),(8, 16204122676470538344)],#[(1, 0),(8, 103003234611395663213),(8, 191991832150127531721832870404077164656),(13, 1083935926029634971560329464690394097881294903709120830006369008106970761317586838751407374448),(13, 40394002369537797538093767772681938600307358649124094512144456119499226376410996647792293119008330808076225793214333694664920),(13, 819287701589841756107185763315112026771097316860549821185426458175289663411273024268905076839690840359870461085331883859870757011080528997065041806610292952),(13, 16617128746879510365148589701820816317757151245405398522208601657668055939192634865893492733048368010273910294279002486047193253781479801426418251060717024260691606816982009282372968603968),(1, 0)],3982⟩,⟨#[(8, 1578742760440665052505),(9, 1574079126484586050961745),(10, 1119302074013069011829254045),(11, 281067870757991281896069124),(8, 2449291875654165776014),(8, 12731826266566602756),(8, 10995662014887008260)],#[(1, 0),(8, 1578742760440665052505),(8, 29122663661655259652690162962880695736669),(13, 1002444539297203642928518501420481383531226661648829628589411593759073785302440263808597065736),(13, 38410390584784882712137489086699425884083498295839472715315496259599050386314275729675007159590939497466615067907092587831308),(13, 779055274876852606326252367067218498304997171698687732099187967646169582168731829924078584734002642909101215295860749893977525410673136074101418406749839382),(13, 15801118188937767226224500482683561779945033353393887189070095956948242578781015030727089395783267894069884258010967289569660538162673110062095467888334232667367158050908760723038948499482),(1, 0)],3772⟩⟩,#[⟨22,3,10,(-24),(-24),∅⟩,⟨11,7,10,(-56),(-56),∅⟩],⟨#[(1, 0),(8, 103003234611395663213),(9, 6530842505410936928587942386477007832410716564),(11, 27168131478303847649292912795557537955647870530043624343368901091485049106599076868),(13, 40394002369537797538093767772681938600307358649124094512144456119499226376410996647792293119008330808076225793214333694664920),(13, 498577879607922612104300388374769276304717991891529326374421873495103357968079308975511808480777072026065623758805794733988974787384869943374304314503357301097),(13, 16617128746879510365148589701820816317757151245405398522208601657668055939192634865893492733048368010273910294279002486047193253781479801426418251060717024260691606816982009282372968603968),(14, 12141835870167160841047294989373994621144209027286283370556517920767939691927863491396246626558849968676325223128256101243787616708514561542041577147319100343417491662192005857554563152020861139726446221980851248399973747147454826463656)],#[0,0,292,(-4844),0,145,0,8389]⟩,⟨#[(1, 0),(8, 1578742760440665052505),(9, 9342743891112376453108546861332200437082475946),(11, 29954755048858554632307707907659524600069099276175403639643370398696152900000920570),(13, 38410390584784882712137489086699425884083498295839472715315496259599050386314275729675007159590939497466615067907092587831308),(13, 453911014803400478026750409227149630116849756370707505008148919063332411073314805937262445821421825515413649044944833827252886022026812465024415790792754012314),(13, 15801118188937767226224500482683561779945033353393887189070095956948242578781015030727089395783267894069884258010967289569660538162673110062095467888334232667367158050908760723038948499482),(13, 320484751303746459747580180237810574448347833461984882986894402149443349141304761605259442872927854448809983173902487064739751968723516879876236171330963778757414959099266319028033482898102317964119019952868756153933854)],#[0,0,333,(-4750),0,132,0,8057]⟩⟩
private noncomputable def Skip78Band3 : Bundle 9 := ⟨⟨12,4,(-32),(-32),#[23,47,11,35],{59,71},#[4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(11, 328824866227772436300034989054),(10, 1035681771118215012236878554),(8, 3458958692483120325),(12, 109135713315140017387735016573688)],#[(1, 0),(11, 328824866227772436300034989054),(13, 34054571612246375282154086974125964121546240253674210105691994),(13, 690708770316469431544598512284472110939548399130920770032016193490324642214912753883129294879),(1, 0)],4238⟩,⟨#[(11, 317993947956103643524335901689),(10, 894250430966527071183654618),(9, 847397318744663907220178),(12, 78219458006993724635237549389893)],#[(1, 0),(11, 317993947956103643524335901689),(13, 36164542238070344948535195312642053212814054480907679095648237),(13, 733504058801104439145834363732171696554772509376869875587400614977415946027610669667598520332),(1, 0)],3733⟩⟩,#[⟨24,2,8,(-8),(-8),{71}⟩,⟨12,4,4,(-32),(-32),{59,71}⟩],⟨#[(1, 0),(11, 328824866227772436300034989054),(11, 183794931405367782727012704724640664797089739998078875352),(13, 690708770316469431544598512284472110939548399130920770032016193490324642214912753883129294879),(13, 233072620592192181960863866982137932963657674333471876397780423352582238683869017274230050894182840864085149503052776241880808215)],#[0,0,(-2690),0,6928]⟩,⟨#[(1, 0),(11, 317993947956103643524335901689),(11, 169231079030205058875599247089790963589661639513822621395),(13, 1494438026309438749654465616190028657161612946610085826810840035165786180354708976868120392315071),(13, 167065602910223404138560630786939048500553928505425552665785953683649103533892740569603190087366105907084786740688767612885497937)],#[0,0,(-2842),179,6396]⟩⟩
private noncomputable def Skip78Band4 : Bundle 9 := ⟨⟨13,12,(-48),(-48),#[25,51,77,12,38,64],∅,#[6,6,6,6,6,6,6,6,6,6,6,6,3,6,6,6,6,6,6,6,6,6,6,6,6,0,6,6,6,6,6,6,6,6,6,6,6,6,4,6,6,6,6,6,6,6,6,6,6,6,6,1,6,6,6,6,6,6,6,6,6,6,6,6,5,6,6,6,6,6,6,6,6,6,6,6,6,2,6,6,6],⟨#[(8, 1269110997757149367468),(8, 3905161444432444109787),(11, 417388358644043884140316730692),(11, 287109545204225940676892776),(9, 1609188488961023119919444),(8, 17348001659472638048)],#[(1, 0),(8, 1269110997757149367468),(8, 181315334624076192588307310088999702640),(13, 1263240853699529336759475609782684860089538994159104407097265684900704059992829223052003508336),(14, 84253296094239121671559547594768030444346663881462133170713103095392755929456074512863083888024897233993766296005806011747705076236504),(14, 437468124631322453901877985147306795167996755094628420707914384540622821784513721968022722266523557858200584723621872807868037938675985626028396660240795658827301568728),(1, 0)],4114⟩,⟨#[(7, 5251303135242500172),(8, 4083503996316435831009),(11, 420175083109756154340669279565),(11, 272444158808197376111038468),(9, 1543038049748215712907600),(8, 10982065350193485828)],#[(1, 0),(7, 5251303135242500172),(7, 378396269566773510689745221217368656),(13, 1165451188770695570260052486614550819534211491496271962294671310156007925767785027170636627976),(14, 79949590113812258934945235279990603940547822015199071812064075302201082826543698850850537772933949343667473173045942951266902073442316),(14, 415122005589094504152353996107893210150603685690714202518005229356154096935764226752477176545378556207391449882399282689461253964695594347049222114549814238332833955862),(1, 0)],3848⟩⟩,#[⟨26,3,12,(-24),(-24),∅⟩,⟨13,6,12,(-48),(-48),∅⟩],⟨#[(1, 0),(8, 1269110997757149367468),(9, 6240016340879099012813341429733450294956609415),(11, 39979950359730978112432189701200759840657124945754360296543661299233162686526039476),(14, 84253296094239121671559547594768030444346663881462133170713103095392755929456074512863083888024897233993766296005806011747705076236504),(14, 1283663014435678468589695950296080051285564424369268246970140849005566328373588744294933541260120324700249830396807601842585444056743159465284297528300411660147112452801068),(14, 2271464369232338025433824699370928511823666008495001859528980564387694769356987193662336773676354742526223340694319895667402566780292344950007489149253972117658044631323054212817814445005896751315337528)],#[0,0,279,(-5564),0,340,9059]⟩,⟨#[(1, 0),(7, 5251303135242500172),(9, 6548643419864199297178056200072073024660480813),(11, 42380797905732778860279824163477886404927848270722427583878736113597848586608840093),(14, 79949590113812258934945235279990603940547822015199071812064075302201082826543698850850537772933949343667473173045942951266902073442316),(14, 1230801969350887240504943140976590465868589531339280713164621348424810212949548055893772356715781670239794660034409980077240901789641935636607624918922478349012394478960988),(14, 2155436685528932550775374463761896592248255377311825432907458483932171221177748282715185938046569743195171658657550372018710257766110377935449604132660616593526724516424813459840700133042471578899054618)],#[0,0,221,(-5483),0,326,8784]⟩⟩
private noncomputable def Skip78Band5 : Bundle 9 := ⟨⟨14,6,(-40),(-40),#[27,55,13,41,69],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5],⟨#[(8, 1980028781356396469875),(10, 951072483498532748310320922),(8, 17125329479039249779),(10, 1216129662058989058322814969),(8, 2441894502260076407940)],#[(1, 0),(8, 1980028781356396469875),(12, 1071717402292576832374137314216689644367730455970996596752),(12, 84910200518201488650254615903377324330484713479211534521079716777090113302380693151875),(12, 6727279165774839515851414882571957075997932011323768573423311831531234785654364437902884819162239272833275340824719),(1, 0)],2159⟩,⟨#[(8, 1961871404553862010236),(10, 951073671018941488142439205),(8, 9531029740450710537),(10, 1218543933852176710210930681),(8, 3350993401126253017039)],#[(1, 0),(8, 1961871404553862010236),(12, 1079381751724029749535011199959913209801132858534020309029),(12, 85517432840522749849897672936864409089930440455564376790522476769252685642124319617070),(12, 6775389066891622542224982110596836919424155461801673819892513110243106323490672886850756362245503132190376123568184),(1, 0)],2141⟩⟩,#[⟨28,2,12,(-16),(-16),∅⟩,⟨14,5,6,(-40),(-40),∅⟩],⟨#[(1, 0),(8, 1980028781356396469875),(10, 1306366767972917175847725783572371654213725319979917),(12, 84910200518201488650254615903377324330484713479211534521079716777090113302380693151875),(13, 170111686805112523935525972899253528180863328764529611716396549273818562036120256280016365011520370177593036036091248959000339580),(12, 412704426400833906065131923623820455821409967792826269203213009851537216319899550843775632003099454756765289932709204925150998683966560027692294419)],#[0,0,(-2179),0,1005,3333]⟩,⟨#[(1, 0),(8, 1961871404553862010236),(10, 1304910980915167983363579260932977617904968042146721),(12, 85517432840522749849897672936864409089930440455564376790522476769252685642124319617070),(13, 170450292084782405115820044391343265415629858221439424706849721418682045367360628344854173359500604883066406595914245337104647207),(12, 565711271281539378333261599849591081486356942895762489945202183766185738701926931862642641249683381692583309866329460415695045142945099883724079367)],#[0,0,(-2180),0,1007,3314]⟩⟩
private noncomputable def Skip78Band6 : Bundle 9 := ⟨⟨15,8,(-24),(-28),#[14,44,74],{29,59},#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3],⟨#[(8, 740472843825062093968),(7, 3265805720772343243),(9, 1229922360426561942954274)],#[(1, 0),(8, 740472843825062093968),(8, 4094042999385294115265846646255293477522),(1, 0)],404⟩,⟨#[(7, 4918054763075407944),(7, 4924810162517648968),(9, 1319822731558594799321371)],#[(1, 0),(7, 4918054763075407944),(7, 354869971404558651858449856196126796),(1, 0)],251⟩⟩,#[⟨30,0,8,0,(-4),{29,59}⟩,⟨15,3,8,(-24),(-28),{29,59}⟩],⟨#[(1, 0),(8, 740472843825062093968),(8, 29032069952399011782730727680313663421403),(9, 28700173998895179083231520385730807926250534712500990412408612956596)],#[0,0,73,331]⟩,⟨#[(1, 0),(7, 4918054763075407944),(8, 46427775768671835942213706022249663599760),(9, 36609926026159787985075070942472034188364309117052243520691253466983)],#[(-128),0,68,311]⟩⟩
private noncomputable def Skip78Band7 : Bundle 9 := ⟨⟨16,8,(-40),(-24),#[31,63,15,47],{79},#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(7, 5497208877964039892),(7, 5497208877964056276),(9, 1527318784058812721639851),(11, 545884327109376220355016146791)],#[(1, 0),(7, 5497208877964039892),(13, 46260206502979212880819771062100663894386265855681831690903568),(13, 938268456642935043827004073621775669294922546777375847056130100245640881546206494389472206968),(1, 0)],1988⟩,⟨#[(7, 5150431877094169562),(7, 5150431911724440538),(9, 1697203840540228895741803),(11, 585498408366508389100248514407)],#[(1, 0),(7, 5150431877094169562),(13, 47716837392824907719252387384107576001897464822392482738757670),(13, 967812440992117043275757710223410468184036272309974785888018606161144017832778143518271529002),(1, 0)],2057⟩⟩,#[⟨32,2,16,(-16),(-16),∅⟩,⟨16,4,8,(-40),(-24),{79}⟩],⟨#[(1, 0),(7, 5497208877964039892),(8, 51873520221636241879904594562123833770408),(13, 2696282182908910864678174990274145601396746264639118119367093006971258104032406995779865742574011),(13, 298408523125951606000276046972678503230217761150853446633424198662673714140124798829076463045514221929563284077616050259140478943)],#[0,0,(-3944),323,5609]⟩,⟨#[(1, 0),(7, 5150431877094169562),(8, 48496190752657507744621449132045981290932),(13, 2996721574943667617782380795004304071261233670362558664952120956057224531854238423200750411039121),(13, 320073248881158168646222220544672224670102931355288473546312524540303390879487709191290163370014837522169527720361925683829917585)],#[0,0,(-3954),359,5652]⟩⟩
private noncomputable def Skip78Band8 : Bundle 9 := ⟨⟨17,16,(-32),(-32),#[33,67,16,50],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(8, 13539403379870382952),(8, 2290350702642172275076),(12, 41346399068433663525216628840),(10, 722006242582308793715816)],#[(1, 0),(8, 13539403379870382952),(13, 57611076204862946813937724024753635302093630705233914517020784),(13, 2176981306205754840045523625616194760250536680210174529317735705940628339143148576043490042072),(1, 0)],3147⟩,⟨#[(8, 9126653785952256515),(9, 1253031991921780033938701),(12, 39218198389090205095929229316),(9, 302229346934257068277248)],#[(1, 0),(8, 9126653785952256515),(13, 54547476584176175279667466363699706636571408036040023229382663),(13, 2064923064343402362638188729588226212037311589088770371534979056737071439549378820781857718283),(1, 0)],3026⟩⟩,#[⟨34,2,16,(-16),(-16),∅⟩,⟨17,4,16,(-32),(-32),∅⟩],⟨#[(1, 0),(8, 13539403379870382952),(9, 2778868442113833254200051303963406461036822252),(13, 2176981306205754840045523625616194760250536680210174529317735705940628339143148576043490042072),(13, 44154426551957759934625443091344098740885396716091927679876596814445955719666019329512560650966744347109831848376968824512832)],#[0,0,(-3972),0,7119]⟩,⟨#[(1, 0),(8, 9126653785952256515),(9, 5926764825664344374164790338697825667979353872),(13, 2064923064343402362638188729588226212037311589088770371534979056737071439549378820781857718283),(13, 10704693892867010192491369119203617458271690759458063159866553242676856068383795733181371362274214894350184252684578368536854539)],#[0,0,(-3831),0,6857]⟩⟩
private noncomputable def Skip78Band9 : Bundle 9 := ⟨⟨19,18,(-32),(-32),#[37,75,18,56],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4],⟨#[(7, 317978791745625612),(8, 2292880607253452835972),(11, 287114861328239995039471720),(9, 3326479457380473163853)],#[(1, 0),(7, 317978791745625612),(13, 56657563765740411780239377282646206122870725754791035868741648),(13, 1934542069894340958984964622208712772138831429524932299821647726930896430241097773887739879544),(1, 0)],2451⟩,⟨#[(7, 608478560970873868),(8, 3328340409695127693496),(11, 272600664482685951757801476),(9, 337939389569098428071424)],#[(1, 0),(7, 608478560970873868),(13, 56657563749278057292742595750243516448481146447851359562465288),(13, 1836752405815391485617112889728545455101160310687268953045213306837825456620157289051214471180),(1, 0)],2338⟩⟩,#[⟨38,2,18,(-16),(-16),∅⟩,⟨19,4,18,(-32),(-32),∅⟩],⟨#[(1, 0),(7, 317978791745625612),(8, 43791295456410975956204317680315017511056),(13, 1934542069894340958984964622208712772138831429524932299821647726930896430241097773887739879544),(13, 39237174657093162112704713789310965080289812807827610340269753747383481027492233958009998076214265451367824857137395604717765)],#[0,0,(-4480),0,6931]⟩,⟨#[(1, 0),(7, 608478560970873868),(9, 4202844224657478869052237724635829091080200388),(13, 1836752405815391485617112889728545455101160310687268953045213306837825456620157289051214471180),(13, 12054073950362126930159672715809272744673155591626722213598921100292599726800866133839911862909307915352803625046745932441477132)],#[0,0,(-4420),0,6758]⟩⟩
private noncomputable def Skip78Band10 : Bundle 9 := ⟨⟨21,12,(-24),(-24),#[20,41,62],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(9, 737982280886694996154628),(8, 3517000560611506567354),(8, 3481698273588554944184)],#[(1, 0),(9, 737982280886694996154628),(8, 34823447869657900023159239532918632663242),(1, 0)],450⟩,⟨#[(8, 3272441607629427467957),(8, 3628550237365405520820),(8, 3628550237365406701749)],#[(1, 0),(8, 3272441607629427467957),(8, 65568684277054984397383343663300616688564),(1, 0)],378⟩⟩,#[⟨21,3,12,(-24),(-24),∅⟩],⟨#[(1, 0),(9, 737982280886694996154628),(9, 7730457612560510768619708256160925547612043710),(9, 30600736578578497241040177738775298294950475687458329327892298412418)],#[0,0,244,206]⟩,⟨#[(1, 0),(8, 3272441607629427467957),(9, 8333751532602812004517948738308497199130382697),(9, 40937828367657878521721747201957031008073387796173248430730615101801)],#[0,0,181,197]⟩⟩
private noncomputable def Skip78Band11 : Bundle 9 := ⟨⟨23,22,(-24),(-24),#[22,45,68],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(12, 39991915611790534823225929832),(10, 1119072772842842787597416),(10, 655761600998778404908136)],#[(1, 0),(12, 39991915611790534823225929832),(12, 3168796240408228890874102168285043687627001555508477276368),(1, 0)],3666⟩,⟨#[(12, 38134552094972616286234423300),(10, 1005625188597481692023812),(9, 4240226544377815602692)],#[(1, 0),(12, 38134552094972616286234423300),(12, 3021604815214323035279807128982835529964619743146016469000),(1, 0)],3378⟩⟩,#[⟨23,3,22,(-24),(-24),∅⟩],⟨#[(1, 0),(12, 39991915611790534823225929832),(12, 3168796240408228890874102168285043687627001555508477276368),(12, 251057906673182326770432140832476905808482342762869162106961837101690693577008783175992)],#[0,0,0,3666]⟩,⟨#[(1, 0),(12, 38134552094972616286234423300),(12, 3021604815214323035279807128982835529964619743146016469000),(12, 239396199822291177291158628909835570195149578826472864950870370803788048957378066624524)],#[0,0,0,3378]⟩⟩
private noncomputable def Skip78Band12 : Bundle 9 := ⟨⟨25,20,(-24),(-24),#[24,49,74],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3],⟨#[(9, 4092507488410227930728),(7, 7008515831082014300),(8, 2846680376426832227500)],#[(1, 0),(9, 4092507488410227930728),(9, 19327683982085168720401360391728060402723939),(1, 0)],616⟩,⟨#[(9, 3205331041558784817668),(7, 6935895287088568817),(8, 3217849043316267516353)],#[(1, 0),(9, 3205331041558784817668),(9, 15138111665082530579304883236832374843169813),(1, 0)],540⟩⟩,#[⟨25,3,20,(-24),(-24),∅⟩],⟨#[(1, 0),(9, 4092507488410227930728),(10, 142537036734788675996986170176522452554352873200836),(10, 273125432714459335918997134346760661028338443729651311808877165802047506703)],#[0,0,97,519]⟩,⟨#[(1, 0),(9, 3205331041558784817668),(9, 2160199223207503643402717064327267335199235189),(10, 308331115981561813474161397544644827337214778289353448809056443733869378774)],#[0,0,96,444]⟩⟩
private noncomputable def Skip78Band13 : Bundle 9 := ⟨⟨27,18,(-24),(-24),#[26,53,80],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2],⟨#[(8, 3607439881515964076225),(8, 2651753857718341452173),(8, 3607439881515964076225)],#[(1, 0),(8, 3607439881515964076225),(8, 49599552201380143971894626392361705456013),(1, 0)],388⟩,⟨#[(8, 3681587708722355407031),(8, 2762722832912198187142),(8, 3681659766320688300728)],#[(1, 0),(8, 3681587708722355407031),(8, 56087607815419600816717412116294158301061),(1, 0)],384⟩⟩,#[⟨27,3,18,(-24),(-24),∅⟩],⟨#[(1, 0),(8, 3607439881515964076225),(9, 7554536647173489382002238026001332061061186894),(9, 35886327434891389985166847945788815362314430337843994309020575270222)],#[0,0,193,195]⟩,⟨#[(1, 0),(8, 3681587708722355407031),(9, 7777893314936069192843141773622536961922359101),(9, 38312838851488463484137201363049034287817418655989746593490792537917)],#[0,0,184,200]⟩⟩
private noncomputable def Skip78Band14 : Bundle 9 := ⟨⟨29,28,(-16),(-16),#[28,57],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 48969144382798142050785966675),(11, 313059122522347295229452949504)],#[(1, 0),(12, 48969144382798142050785966675),(1, 0)],3654⟩,⟨#[(12, 47092433329346703529034129412),(11, 170987109371226918972775643)],#[(1, 0),(12, 47092433329346703529034129412),(1, 0)],3565⟩⟩,#[⟨29,2,28,(-16),(-16),∅⟩],⟨#[(1, 0),(12, 48969144382798142050785966675),(12, 6351579321149476280405344891298262378518360008522008619608659)],#[0,0,3654]⟩,⟨#[(1, 0),(12, 47092433329346703529034129412),(12, 3731428307277730256352410192260733615831309532739645330655)],#[0,0,3565]⟩⟩
private noncomputable def Skip78Band15 : Bundle 9 := ⟨⟨31,30,(-16),(-16),#[30,61],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 45099674853472753229237434771),(10, 1078347511527193066994650112)],#[(1, 0),(12, 45099674853472753229237434771),(1, 0)],3342⟩,⟨#[(12, 43222963800021314707485600050),(11, 154053288845809286662577267)],#[(1, 0),(12, 43222963800021314707485600050),(1, 0)],3253⟩⟩,#[⟨31,2,30,(-16),(-16),∅⟩],⟨#[(1, 0),(12, 45099674853472753229237434771),(12, 5597836597569163593587548560355176919351056069489620149627283)],#[0,0,3342]⟩,⟨#[(1, 0),(12, 43222963800021314707485600050),(12, 3424812438270641761853811677353281482871940396107879865765)],#[0,0,3253]⟩⟩
private noncomputable def Skip78Band16 : Bundle 9 := ⟨⟨33,20,(-16),(-16),#[32,65],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(10, 94632248171014534553608),(10, 774374024885917975115784840)],#[(1, 0),(10, 94632248171014534553608),(1, 0)],648⟩,⟨#[(10, 7355277639858716441395200),(10, 774374024885917975109479034)],#[(1, 0),(10, 7355277639858716441395200),(1, 0)],640⟩⟩,#[⟨33,2,20,(-16),(-16),∅⟩],⟨#[(1, 0),(10, 94632248171014534553608),(11, 61333512912733528228781037545669216565395082598162039440)],#[0,0,648]⟩,⟨#[(1, 0),(10, 7355277639858716441395200),(11, 61908479485955241241972449759879986815496824385743245946)],#[0,0,640]⟩⟩
private noncomputable def Skip78Band17 : Bundle 9 := ⟨⟨35,24,(-16),(-16),#[34,69],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2],⟨#[(9, 888913760259548434440),(9, 1475372320398371507519808)],#[(1, 0),(9, 888913760259548434440),(1, 0)],320⟩,⟨#[(9, 29276146764938404216832),(9, 1475372320398096629605682)],#[(1, 0),(9, 29276146764938404216832),(1, 0)],312⟩⟩,#[⟨35,2,24,(-16),(-16),∅⟩],⟨#[(1, 0),(9, 888913760259548434440),(10, 456571531240398261822049230964207939216983930085704)],#[0,0,320]⟩,⟨#[(1, 0),(9, 29276146764938404216832),(10, 465348926133683963797374551823584496192135748798770)],#[0,0,312]⟩⟩
private noncomputable def Skip78Band18 : Bundle 9 := ⟨⟨37,36,(-16),(-16),#[36,73],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2],⟨#[(12, 36741652309247473164999899131),(10, 642737122304994936744479744)],#[(1, 0),(12, 36741652309247473164999899131),(1, 0)],2574⟩,⟨#[(11, 272454199606790277645752218),(10, 806966054980702376210235)],#[(1, 0),(11, 272454199606790277645752218),(1, 0)],2485⟩⟩,#[⟨37,2,36,(-16),(-16),∅⟩],⟨#[(1, 0),(12, 36741652309247473164999899131),(12, 3336865948950700794550240012008173660152422661466960123521019)],#[0,0,2574]⟩,⟨#[(1, 0),(11, 272454199606790277645752218),(12, 2762486953723032040784166410017853268710129936402221390549)],#[0,0,2485]⟩⟩
private noncomputable def Skip78Band19 : Bundle 9 := ⟨⟨39,24,(-16),(-16),#[38,77],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2],⟨#[(10, 113558697803456503193608),(10, 929248829863101570138940168)],#[(1, 0),(10, 113558697803456503193608),(1, 0)],776⟩,⟨#[(10, 6164096524208407310336000),(10, 929248829863101570133683963)],#[(1, 0),(10, 6164096524208407310336000),(1, 0)],768⟩⟩,#[⟨39,2,24,(-16),(-16),∅⟩],⟨#[(1, 0),(10, 113558697803456503193608),(11, 73600215495280225159053044358907352390104447295243911952)],#[0,0,776]⟩,⟨#[(1, 0),(10, 6164096524208407310336000),(11, 74079354306298312073809053957503238024881188932769471227)],#[0,0,768]⟩⟩
private noncomputable def pool : Array (Bundle 9) := #[Skip78Band0,Skip78Band1,Skip78Band2,Skip78Band3,Skip78Band4,Skip78Band5,Skip78Band6,Skip78Band7,Skip78Band8,Skip78Band9,Skip78Band10,Skip78Band11,Skip78Band12,Skip78Band13,Skip78Band14,Skip78Band15,Skip78Band16,Skip78Band17,Skip78Band18,Skip78Band19]
private noncomputable def bank (j : J) := pool[j.val]?.getD Skip78Band0
private noncomputable def base (j : J) := (bank j).base

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem table : ∀ d : Fin (81+1), mass 9 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 82 : ℤ) := by
  apply all_fin; decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem wcheck (i : I) : W i = weight 9 i := (checkRec i).trans (sum_weight table i).symm
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem rcheck : ∀ s : S, R s = radius 9 s := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem emptyOK : ∀ s, free s = decide (¬occupied pins s) := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem different : ∀ i j : J, i ≠ j → Disjoint (bank i).keys (bank j).keys := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item0 : (bank 0).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item1 : (bank 1).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item2 : (bank 2).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item3 : (bank 3).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item4 : (bank 4).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item5 : (bank 5).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item6 : (bank 6).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item7 : (bank 7).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item8 : (bank 8).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item9 : (bank 9).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item10 : (bank 10).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item11 : (bank 11).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item12 : (bank 12).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item13 : (bank 13).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item14 : (bank 14).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item15 : (bank 15).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item16 : (bank 16).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item17 : (bank 17).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item18 : (bank 18).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem item19 : (bank 19).check pins 1 := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem passed (j : J) : (bank j).check pins 1 := by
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

private noncomputable def test := oneRow pins free more 1 W R row col base menu
private noncomputable def page (a : Fin 9) :=
  (List.finRange 9).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines0 : page 0 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines1 : page 1 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines2 : page 2 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines3 : page 3 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines4 : page 4 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines5 : page 5 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines6 : page 6 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines7 : page 7 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
private theorem lines8 : page 8 = true := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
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
set_option maxHeartbeats 12000000 in
private theorem total :
    (∑ i, row i) + (∑ s, col s) +
    (∑ j, ((bank j).base.X.margin + (bank j).base.Y.margin)) <
    1 * (4*((298819:ℤ)+1)) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem cap (q : Label 9 ≃ Cell 9) (h59 : q 59 = (0,0)) (h71 : q 71 = (8,8)) (h79 : q 79 = (0,8)) (h29 : q 29 = (8,6))  :
    siteScore q ≤ 298819 := by
  have present : ∀ i : I, (seat pins i).isSome = true → i ∈ ({59,71,79,29} : Finset I) := by
    decide +kernel
  have obeys : obey pins q := by
    intro i s eq
    have w := present i (by simp [eq])
    simp only [mem_insert,mem_singleton] at w
    rcases w with rfl|rfl|rfl|rfl
    · rw [h59]; exact Option.some.inj ((show seat pins 59 = some (0,0) by decide +kernel).symm.trans eq)
    · rw [h71]; exact Option.some.inj ((show seat pins 71 = some (8,8) by decide +kernel).symm.trans eq)
    · rw [h79]; exact Option.some.inj ((show seat pins 79 = some (0,8) by decide +kernel).symm.trans eq)
    · rw [h29]; exact Option.some.inj ((show seat pins 29 = some (8,6) by decide +kernel).symm.trans eq)
  have rest : ∀ i, more i (q i) = true := by
    exact fun _ => rfl
  apply DiagonalPair.Pack.Nested.cap q 1 (by norm_num) pins obeys bank menu different passed row col _ _ total
  intro i
  exact oneRow_sound _ _ _ _ _ _ _ _ _ _ i q obeys emptyOK (rest i) (wcheck i) (rcheck _) (allRows i)
end DiagonalPair.Pack.Skip78

namespace DiagonalPair
theorem smaller (q : Label 9 ≃ Cell 9) (a : q 59 = (0,0)) (b : q 71 = (8,8))
    (c : q 79 = (0,8)) (d : q 29 = (6,8) ∨ q 29 = (8,6)) :
    siteScore q ≤ 298824 := by
  rcases d with h|h
  · exact Pack.Skip62.cap q a b c h
  exact (Pack.Skip78.cap q a b c h).trans (by decide)
end DiagonalPair

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H4_R1.H2 := by
  intro q a b c _ d _ _
  exact (DiagonalPair.smaller q a b c d).trans (by decide)
