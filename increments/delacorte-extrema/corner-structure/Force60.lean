import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1_H2_R1

/- Delacorte, side 11. Printed label 60 must be in a corner even to tie
the record. The other 120 labels are unrestricted. We verify an integer
price certificate on 21 representatives, including invariance of every
coordinate grant and the forbidden-cell predicate. Credit Liuning Peng
(@Magicalliuning), AI-assisted with Codex. Hall argument adapted from our
#407085 and the variance framework with Antigravity. Nested divisor costs
are also used by Cameron-Lyons in the public Delacorte search. -/
/- Exact Delacorte certificates. Credit @Magicalliuning, AI-assisted.
The divisor variance calculation follows @thehalvo. Coordinate-accounting
precedents include Pavlovsky and @damred. All margins, group memberships,
tables and transitions below are checked inside Lean on the actual board. -/
/-! The integer squared-distance identity used to separate the divisor groups
in the Delacorte score. Each ordered-pair sum is twice the unordered one. -/
namespace Force60Variance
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

end Force60Variance

/-! A radial upper certificate for arbitrary Delacorte squares. Coordinates are doubled so
that the center is integral for both parities of the side length. The divisor decomposition
is the one used in @thehalvo's project notes. -/
namespace Force60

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
  have h := Force60Variance.divisor_variance Finset.univ (fun i : Label n => i.val+1) x y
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

end Force60

namespace Force60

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

end Force60

namespace Force60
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
end Force60
namespace Force60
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

end Force60
namespace Force60.Pack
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
end Force60.Pack

namespace Force60.Pack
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
end Force60.Pack
/- Charges for nested divisor classes. A sequence of free labels may
   close several sums at different prefix lengths. The list of charges
   and the prefix lengths are data that must be verified independently. -/
namespace Force60.Pack.Nested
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
end Force60.Pack.Nested
namespace Force60.Pack.Nested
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
end Force60.Pack.Nested

namespace Force60.Pack.Fold11
open Finset

def fold (i : Fin 11) := min i i.rev
def canon (s : Cell 11) : Cell 11 :=
  if fold s.1 ≤ fold s.2 then (fold s.1,fold s.2) else (fold s.2,fold s.1)

def valid (b : Band 11) : Prop :=
  ∀ k ∈ range b.count, ∀ t : Fin 11,
    get b.X.rows k (fold t).val = get b.X.rows k t.val ∧
    get b.Y.rows k t.val = get b.X.rows k t.val
instance (b : Band 11) : Decidable (valid b) := by unfold valid;infer_instance

theorem grant (b : Band 11) (good : valid b) (i : Label 11) (s : Cell 11) :
    b.grant i (canon s) = b.grant i s := by
  unfold Band.grant
  by_cases h : b.index i < b.count
  · rw [if_pos h,if_pos h]
    have f := good (b.index i) (mem_range.mpr h)
    unfold canon
    split
    · simp only [(f s.1).1,(f (fold s.2)).2,(f s.2).1,(f s.2).2]
    · simp only [(f s.2).1,(f (fold s.1)).2,(f s.1).1,(f s.2).2,add_comm]
  rw [if_neg h,if_neg h]

theorem rad : ∀ s : Cell 11, radius 11 (canon s) = radius 11 s := by decide +kernel

end Force60.Pack.Fold11

namespace Force60.Pack.SymForce11k60d22
open Finset Force60.Pack.Nested

private abbrev I := Label 11
private abbrev S := Cell 11
private abbrev J := Fin 30
def ix (s : S) := 11*s.1.val + s.2.val
private noncomputable def rows : Array ℤ := #[(-9216),(-4416),(-2816),1600,(-1536),12640,(-1056),12640,8064,18656,0,45008,(-288),20288,29632,28352,320,50704,(-288),58192,30272,19008,(-46496),78544,(-5824),16384,23832,59504,(-45792),92336,(-60288),39904,31344,19648,36928,92080,(-47840),20800,34640,96944,(-52584),90992,(-50488),60064,78320,14784,(-10096),100176,9056,62608,33872,61520,(-5792),88144,44080,94192,34944,21872,(-2752),124432,(-9216),(-20768),61520,39952,18656,86320,(-9216),40144,3464,92208,(-9216),106992,(-9216),(-9536),59216,41168,20832,88336,(-9216),99536,24024,3520,(-9216),104496,19744,4096,4872,80416,(-9216),104304,20288,38064,(-8032),5504,18656,106896,(-9216),44848,62416,94704,(-9216),86960,(-9216),81680,100656,6944,(-9216),106400,(-9216),93936,1344,101808,(-9216),89360,11240,44416,65840,9024,21408,106992,0]
private noncomputable def cols : Array ℤ := #[338288,246656,185008,143296,121936,115648,121936,143296,185008,246656,338288,246656,167824,115392,85888,69744,64544,69744,85888,115392,167824,246656,185008,115392,75072,49968,36960,33264,36960,49968,75072,115392,185008,143296,85888,49968,29600,18896,16960,18896,29600,49968,85888,143296,121936,69744,36960,18896,13088,11152,13088,18896,36960,69744,121936,115648,64544,33264,16960,11152,9216,11152,16960,33264,64544,115648,121936,69744,36960,18896,13088,11152,13088,18896,36960,69744,121936,143296,85888,49968,29600,18896,16960,18896,29600,49968,85888,143296,185008,115392,75072,49968,36960,33264,36960,49968,75072,115392,185008,246656,167824,115392,85888,69744,64544,69744,85888,115392,167824,246656,338288,246656,185008,143296,121936,115648,121936,143296,185008,246656,338288]
private noncomputable def weights : Array ℤ := #[121,181,201,241,217,301,223,301,279,325,231,401,229,331,361,357,233,415,229,433,363,341,231,501,297,337,351,439,233,541,211,405,371,341,391,551,229,343,381,541,201,535,205,441,487,335,213,589,307,445,377,445,225,523,407,547,381,349,237,721,121,271,441,405,325,521,121,401,311,547,121,651,121,289,441,403,333,529,121,597,351,261,121,683,329,265,313,501,121,703,331,395,291,273,325,637,121,415,449,553,121,525,121,505,595,285,121,659,121,565,309,603,121,535,327,409,459,297,335,869,231]
private noncomputable def rs : Array ℤ := #[200,164,136,116,104,100,104,116,136,164,200,164,128,100,80,68,64,68,80,100,128,164,136,100,72,52,40,36,40,52,72,100,136,116,80,52,32,20,16,20,32,52,80,116,104,68,40,20,8,4,8,20,40,68,104,100,64,36,16,4,0,4,16,36,64,100,104,68,40,20,8,4,8,20,40,68,104,116,80,52,32,20,16,20,32,52,80,116,136,100,72,52,40,36,40,52,72,100,136,164,128,100,80,68,64,68,80,100,128,164,200,164,136,116,104,100,104,116,136,164,200]
private noncomputable def coeff : Array ℕ := #[0,121,60,80,60,96,40,102,60,78,48,110,40,108,48,64,56,112,36,108,48,60,50,110,40,80,48,72,48,112,32,90,48,60,48,72,36,108,54,72,48,80,24,84,40,48,44,92,32,84,40,64,48,104,36,80,48,72,56,116,32]
private noncomputable def pins : Array (Option S) := #[]
private noncomputable def free (_s : S) : Bool := true
private noncomputable def row (i : I) := rows[i.val]?.getD 0
private noncomputable def col (s : S) := cols[ix s]?.getD 0
private noncomputable def W (i : I) := weights[i.val]?.getD 0
private noncomputable def R (s : S) := rs[ix s]?.getD 0
private noncomputable def more (i : I) (s : S) : Bool := (i != 59 || !([0,10,110,120] : List ℕ).contains (ix s))
private noncomputable def allocation : Array (Array J) := #[#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[],#[0],#[1],#[2],#[3],#[4],#[5],#[6],#[7],#[8],#[9],#[10],#[11],#[12],#[13],#[14],#[15],#[16],#[17],#[18],#[19],#[20],#[21],#[0],#[22],#[1],#[23],#[2],#[24],#[3],#[25],#[4],#[26],#[5],#[27],#[6],#[28],#[7],#[29],#[8],#[],#[9],#[],#[10],#[],#[0,11],#[],#[12],#[1],#[13],#[],#[2,14],#[],#[15],#[3],#[16],#[],#[4,17],#[],#[18],#[5],#[19],#[],#[6,20],#[],#[21],#[7],#[0],#[],#[8,22],#[],#[1],#[9],#[23],#[],#[2,10],#[],#[24],#[11],#[3],#[],#[12,25],#[],#[4],#[13],#[26],#[],#[5,14],#[],#[0,27],#[15],#[6],#[],#[16,28],#[1],#[7],#[17],#[29],#[],#[2,8,18],#[]]
private noncomputable def menu (i : I) := (allocation[i.val]?.getD #[]).toList.toFinset
private noncomputable def SymForce11k60d22Band0 : Bundle 11 := ⟨⟨22,40,(-50),(-50),#[43,87,21,65,109],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5,5,5,5,5,5],⟨#[(10, 872995645212779323131808583434928),(13, 5902544639227739857064241256571677551431920),(12, 753046608251933434802030152197931008),(13, 7797501425241799256523241316732237695948384),(14, 17395642995490470634810766351787932365980971200)],#[(1, 0),(10, 872995645212779323131808583434928),(15, 377987136218488834061725251732105685420334438469034684962892063380889387506547286773596160),(16, 289623572019705948170101703609511139923394806880320737237313928423095842835480465451593057951344672337243334251523383869949190666479823193374720),(16, 423285324716424924671136574850758907321176236677878705639279872517822289574761029608839261671382134791294313374312100022072369396930979340075460732926279037910728131436302769511172570970324992),(1, 0)],24976⟩,⟨#[(10, 872995645212779323131808583434928),(13, 5902544639227739857064241256571677551431920),(12, 753046608251933434802030152197931008),(13, 7797501425241799256523241316732237695948384),(14, 17395642995490470634810766351787932365980971200)],#[(1, 0),(10, 872995645212779323131808583434928),(15, 377987136218488834061725251732105685420334438469034684962892063380889387506547286773596160),(16, 289623572019705948170101703609511139923394806880320737237313928423095842835480465451593057951344672337243334251523383869949190666479823193374720),(16, 423285324716424924671136574850758907321176236677878705639279872517822289574761029608839261671382134791294313374312100022072369396930979340075460732926279037910728131436302769511172570970324992),(1, 0)],24976⟩⟩,#[⟨44,2,80,(-20),(-20),∅⟩,⟨22,5,40,(-50),(-50),∅⟩],⟨#[(1, 0),(10, 872995645212779323131808583434928),(13, 9308967644321366271650394488208971191199941653027962524349360108467733336677421984),(16, 289623572019705948170101703609511139923394806880320737237313928423095842835480465451593057951344672337243334251523383869949190666479823193374720),(16, 26134481917152660707251899128144643176886486921679058591921304798545785970114403990072883478313976315012729656233447492354789044042666294163213885933977398490046798150470524218337066833901321721440),(16, 83218708561816132780787648966256574691006370640870635932824334609947634745068707863628668703849356744699540871835125891145361578185446899112703821346864702491561571372340619191570534294224935775386888558110178664132840638437691604476707750293696)],#[0,0,(-26976),0,5728,46224]⟩,⟨#[(1, 0),(10, 872995645212779323131808583434928),(13, 9308967644321366271650394488208971191199941653027962524349360108467733336677421984),(16, 289623572019705948170101703609511139923394806880320737237313928423095842835480465451593057951344672337243334251523383869949190666479823193374720),(16, 26134481917152660707251899128144643176886486921679058591921304798545785970114403990072883478313976315012729656233447492354789044042666294163213885933977398490046798150470524218337066833901321721440),(16, 83218708561816132780787648966256574691006370640870635932824334609947634745068707863628668703849356744699540871835125891145361578185446899112703821346864702491561571372340619191570534294224935775386888558110178664132840638437691604476707750293696)],#[0,0,(-26976),0,5728,46224]⟩⟩
private noncomputable def SymForce11k60d22Band1 : Bundle 11 := ⟨⟨23,88,(-50),(-50),#[45,91,22,68,114],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5,5,5,5,5,5],⟨#[(12, 937472057529459976445542174467325952),(12, 3786435919477031817539343351637419297568),(15, 777072493346502586698172810981704803970187264),(13, 964469074279145565262399167271544389632),(12, 1291895438890070008418814273387020288)],#[(1, 0),(12, 937472057529459976445542174467325952),(16, 312114453528712539100749170135322335760552052790740794234117072582705293568687290982360609718272),(16, 849812318401797258876037304878580839473366407515328631804008701106466952919190951483956614805467628128940688828054999763719964405584739609608192),(17, 682789866866025588741519690831503025619772940228987448072597624683352843464442700239935003967089808337774183908710777320919447531742965123812921461906106083390175841140600166969831115883952626039305273344),(1, 0)],38440⟩,⟨#[(12, 937472057529459976445542174467325952),(12, 3786435919477031817539343351637419297568),(15, 777072493346502586698172810981704803970187264),(13, 964469074279145565262399167271544389632),(12, 1291895438890070008418814273387020288)],#[(1, 0),(12, 937472057529459976445542174467325952),(16, 312114453528712539100749170135322335760552052790740794234117072582705293568687290982360609718272),(16, 849812318401797258876037304878580839473366407515328631804008701106466952919190951483956614805467628128940688828054999763719964405584739609608192),(17, 682789866866025588741519690831503025619772940228987448072597624683352843464442700239935003967089808337774183908710777320919447531742965123812921461906106083390175841140600166969831115883952626039305273344),(1, 0)],38440⟩⟩,#[⟨46,2,88,(-20),(-20),∅⟩,⟨23,5,88,(-50),(-50),∅⟩],⟨#[(1, 0),(12, 937472057529459976445542174467325952),(13, 5277711325696739288101413311325346885379132730096723744822319255711731349237599008),(16, 849812318401797258876037304878580839473366407515328631804008701106466952919190951483956614805467628128940688828054999763719964405584739609608192),(17, 682789866866025588741519690831503025619772940228987448072597624683352843464442700239935003967089808337774183908710777320919447531742965123812921461906106083390175841140600166969831115883952626039305273344),(17, 1021848072578709111905784955093188559633096367310607991592914874577709473453292294288919260192281004911195628796762434617756608383912883477395358998602912487291836219155006122652438908987394260656197175605045582952867849175983998142851316219553477038178304)],#[0,0,(-32352),0,0,70792]⟩,⟨#[(1, 0),(12, 937472057529459976445542174467325952),(13, 5277711325696739288101413311325346885379132730096723744822319255711731349237599008),(16, 849812318401797258876037304878580839473366407515328631804008701106466952919190951483956614805467628128940688828054999763719964405584739609608192),(17, 682789866866025588741519690831503025619772940228987448072597624683352843464442700239935003967089808337774183908710777320919447531742965123812921461906106083390175841140600166969831115883952626039305273344),(17, 1021848072578709111905784955093188559633096367310607991592914874577709473453292294288919260192281004911195628796762434617756608383912883477395358998602912487291836219155006122652438908987394260656197175605045582952867849175983998142851316219553477038178304)],#[0,0,(-32352),0,0,70792]⟩⟩
private noncomputable def SymForce11k60d22Band2 : Bundle 11 := ⟨⟨24,32,(-50),(-50),#[47,95,23,71,119],∅,#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,3,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,4,5],⟨#[(15, 28226111757967422421813022721747793084582608260416),(14, 19380530449148172703754144767372083991651038800),(13, 8450755799628463798212674963462909495744576),(16, 48733037071946723986376731690726514436249365845672512),(17, 127748525415341802718611054001916589678365082849049136496)],#[(1, 0),(15, 28226111757967422421813022721747793084582608260416),(15, 302390012271079652360555214171389888763827545569659264464089956220964520697563989728559104),(15, 431585447311225329325737971496037210034301648672084466644125754628317897984097772113399774809446499954598630574190943395602118060539904),(15, 615979333880416529486860774657202030914368539843511312791783519453292034870228947651939928831361579418310020470609069416214119041195258971903947453594265634836418173324841153724416),(1, 0)],156416⟩,⟨#[(15, 28226111757967422421813022721747793084582608260416),(14, 19380530449148172703754144767372083991651038800),(13, 8450755799628463798212674963462909495744576),(16, 48733037071946723986376731690726514436249365845672512),(17, 127748525415341802718611054001916589678365082849049136496)],#[(1, 0),(15, 28226111757967422421813022721747793084582608260416),(15, 302390012271079652360555214171389888763827545569659264464089956220964520697563989728559104),(15, 431585447311225329325737971496037210034301648672084466644125754628317897984097772113399774809446499954598630574190943395602118060539904),(15, 615979333880416529486860774657202030914368539843511312791783519453292034870228947651939928831361579418310020470609069416214119041195258971903947453594265634836418173324841153724416),(1, 0)],156416⟩⟩,#[⟨48,2,64,(-20),(-20),∅⟩,⟨24,5,32,(-50),(-50),∅⟩],⟨#[(1, 0),(15, 28226111757967422421813022721747793084582608260416),(16, 71941141104513249170367297311582805181328636824092503109735905856963105514155911913248696167511917456),(15, 18049841611436399811741467913808724354382109331314940359411366586356010965259305198249876612212647129187997036452475466715946255744122230848),(16, 152132679937729768740060764615825456987423830350831660993678330832391174905290192913341338508904987831520001271832830565460221573454066007331478122596162721425287040863661119655945831380772781589056),(17, 640846804381033045326572096528757873438456738103993689369409712235155387315019610657828806285445497223902860034995009628489094020693469556819413244123332945782601818832354958186615363091188755837964562918736377092697114886001462513129664954142045457296178367856)],#[0,0,8080,6208,33344,108784]⟩,⟨#[(1, 0),(15, 28226111757967422421813022721747793084582608260416),(16, 71941141104513249170367297311582805181328636824092503109735905856963105514155911913248696167511917456),(15, 18049841611436399811741467913808724354382109331314940359411366586356010965259305198249876612212647129187997036452475466715946255744122230848),(16, 152132679937729768740060764615825456987423830350831660993678330832391174905290192913341338508904987831520001271832830565460221573454066007331478122596162721425287040863661119655945831380772781589056),(17, 640846804381033045326572096528757873438456738103993689369409712235155387315019610657828806285445497223902860034995009628489094020693469556819413244123332945782601818832354958186615363091188755837964562918736377092697114886001462513129664954142045457296178367856)],#[0,0,8080,6208,33344,108784]⟩⟩
private noncomputable def SymForce11k60d22Band3 : Bundle 11 := ⟨⟨25,80,(-40),(-40),#[49,99,24,74],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(10, 87723426897649015321526272),(14, 15120815893555370473238837987608345386729876064),(14, 709193400029617386285655627011184816029696),(11, 1994511541062360870413234917246830080)],#[(1, 0),(10, 87723426897649015321526272),(15, 377987652268630773254643873409602783927769787319596357479145836480743198721725950926520320),(16, 397088357897070703762895097086371599307496872917517947155472751458525537904566377526915804881968442813672936349477190468398853779995582404755456),(1, 0)],20400⟩,⟨#[(10, 87723426897649015321526272),(14, 15120815893555370473238837987608345386729876064),(14, 709193400029617386285655627011184816029696),(11, 1994511541062360870413234917246830080)],#[(1, 0),(10, 87723426897649015321526272),(15, 377987652268630773254643873409602783927769787319596357479145836480743198721725950926520320),(16, 397088357897070703762895097086371599307496872917517947155472751458525537904566377526915804881968442813672936349477190468398853779995582404755456),(1, 0)],20400⟩⟩,#[⟨50,2,80,(-20),(-20),∅⟩,⟨25,4,80,(-40),(-40),∅⟩],⟨#[(1, 0),(10, 87723426897649015321526272),(14, 21075358481183919810803926831005966841086282983283125371116232478905801222342364810979936),(16, 397088357897070703762895097086371599307496872917517947155472751458525537904566377526915804881968442813672936349477190468398853779995582404755456),(16, 7008596067786579795847170658664279114779413588180516353458905109326670954666104548714548453727186743701313990910117566229996860071614870795051168399761408109793836471820993593917019713042971100672)],#[0,0,(-21152),0,41552]⟩,⟨#[(1, 0),(10, 87723426897649015321526272),(14, 21075358481183919810803926831005966841086282983283125371116232478905801222342364810979936),(16, 397088357897070703762895097086371599307496872917517947155472751458525537904566377526915804881968442813672936349477190468398853779995582404755456),(16, 7008596067786579795847170658664279114779413588180516353458905109326670954666104548714548453727186743701313990910117566229996860071614870795051168399761408109793836471820993593917019713042971100672)],#[0,0,(-21152),0,41552]⟩⟩
private noncomputable def SymForce11k60d22Band4 : Bundle 11 := ⟨⟨26,48,(-40),(-40),#[51,103,25,77],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(10, 1055765093572364995034444225946432),(13, 6359954601136559528846570311833753071784512),(12, 836181690966900979707819685859885056),(13, 9322115325949873704736717511302497028545216)],#[(1, 0),(10, 1055765093572364995034444225946432),(16, 239105974096000766891773119868998413331824836808947830297483400215671848146368364203096444239872),(16, 349453772636905580553883142751071745064338492619344982978503637114601301765653826173640927332382352054981078697852573556073776349035655263158272),(1, 0)],14736⟩,⟨#[(10, 1055765093572364995034444225946432),(13, 6359954601136559528846570311833753071784512),(12, 836181690966900979707819685859885056),(13, 9322115325949873704736717511302497028545216)],#[(1, 0),(10, 1055765093572364995034444225946432),(16, 239105974096000766891773119868998413331824836808947830297483400215671848146368364203096444239872),(16, 349453772636905580553883142751071745064338492619344982978503637114601301765653826173640927332382352054981078697852573556073776349035655263158272),(1, 0)],14736⟩⟩,#[⟨52,2,96,(-20),(-20),∅⟩,⟨26,4,48,(-40),(-40),∅⟩],⟨#[(1, 0),(10, 1055765093572364995034444225946432),(13, 10198368507790981595522414943128375627722453142707966247794627886181302022543054208),(16, 349453772636905580553883142751071745064338492619344982978503637114601301765653826173640927332382352054981078697852573556073776349035655263158272),(16, 31244580823412724300921081971249493203635397899285433551411486209834976938867753410660349698914592943325765708558128541766102309292414518119388470632876998953122005618672512583596520577683050470080)],#[0,0,(-32896),0,47632]⟩,⟨#[(1, 0),(10, 1055765093572364995034444225946432),(13, 10198368507790981595522414943128375627722453142707966247794627886181302022543054208),(16, 349453772636905580553883142751071745064338492619344982978503637114601301765653826173640927332382352054981078697852573556073776349035655263158272),(16, 31244580823412724300921081971249493203635397899285433551411486209834976938867753410660349698914592943325765708558128541766102309292414518119388470632876998953122005618672512583596520577683050470080)],#[0,0,(-32896),0,47632]⟩⟩
private noncomputable def SymForce11k60d22Band5 : Bundle 11 := ⟨⟨27,72,(-40),(-40),#[53,107,26,80],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4],⟨#[(13, 7361969252230744532929207632037600968185120),(12, 5243194348494330230186310881579010527080),(11, 824311044275602999499293228310528),(11, 763434090387434187267441686847488)],#[(1, 0),(13, 7361969252230744532929207632037600968185120),(15, 371023836820103022476048901524820310736930128098699669784518211208268812744518323667468288),(15, 529542915040404601769254803239909856921140110334554525294936403170172147241072569242084067256393660739293696612341508602529285853937664),(1, 0)],11856⟩,⟨#[(13, 7361969252230744532929207632037600968185120),(12, 5243194348494330230186310881579010527080),(11, 824311044275602999499293228310528),(11, 763434090387434187267441686847488)],#[(1, 0),(13, 7361969252230744532929207632037600968185120),(15, 371023836820103022476048901524820310736930128098699669784518211208268812744518323667468288),(15, 529542915040404601769254803239909856921140110334554525294936403170172147241072569242084067256393660739293696612341508602529285853937664),(1, 0)],11856⟩⟩,#[⟨54,2,72,(-20),(-20),∅⟩,⟨27,4,72,(-40),(-40),∅⟩],⟨#[(1, 0),(13, 7361969252230744532929207632037600968185120),(14, 18169007239903566186261462540070065113733558640288822642428197367531185202047950908171400),(15, 529542915040404601769254803239909856921140110334554525294936403170172147241072569242084067256393660739293696612341508602529285853937664),(15, 755788903680205607938530099509192597115457759282249702769220909812975884758927455377241739560418863367534829856701365785038969647879319828188837024971185959178790973825054163861504)],#[0,0,(-19448),0,31304]⟩,⟨#[(1, 0),(13, 7361969252230744532929207632037600968185120),(14, 18169007239903566186261462540070065113733558640288822642428197367531185202047950908171400),(15, 529542915040404601769254803239909856921140110334554525294936403170172147241072569242084067256393660739293696612341508602529285853937664),(15, 755788903680205607938530099509192597115457759282249702769220909812975884758927455377241739560418863367534829856701365785038969647879319828188837024971185959178790973825054163861504)],#[0,0,(-19448),0,31304]⟩⟩
private noncomputable def SymForce11k60d22Band6 : Bundle 11 := ⟨⟨28,48,(-40),(-40),#[55,111,27,83],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4],⟨#[(14, 12489185037048383978828488511638332572546638592),(15, 33889586710664358406378367157245781621305174416576),(11, 121853049434010289728338100879360),(16, 74736348951099712524337235436936351441915587946661824)],#[(1, 0),(14, 12489185037048383978828488511638332572546638592),(16, 239888454519481575487008678052996958205677699498613779084168782222070351274331198962159759392768),(16, 350597369057002160610028402086584514102019253148194064751058549716999897876607584238835559951888446453230234887030127836060209899837850501775360),(1, 0)],83840⟩,⟨#[(14, 12489185037048383978828488511638332572546638592),(15, 33889586710664358406378367157245781621305174416576),(11, 121853049434010289728338100879360),(16, 74736348951099712524337235436936351441915587946661824)],#[(1, 0),(14, 12489185037048383978828488511638332572546638592),(16, 239888454519481575487008678052996958205677699498613779084168782222070351274331198962159759392768),(16, 350597369057002160610028402086584514102019253148194064751058549716999897876607584238835559951888446453230234887030127836060209899837850501775360),(1, 0)],83840⟩⟩,#[⟨56,2,96,(-20),(-20),∅⟩,⟨28,4,48,(-40),(-40),∅⟩],⟨#[(1, 0),(14, 12489185037048383978828488511638332572546638592),(16, 69856388032762912388320618797548328573858238268715821018383295872750465925601619692863365887167594432),(16, 350597369057002160610028402086584514102019253148194064751058549716999897876607584238835559951888446453230234887030127836060209899837850501775360),(17, 256523758909916451079119980734310449688152154542593875784964166007244679212762068272876791160790246329670140342441676575872706103020635852914466297667572779958396600187743479128339870631312539061591626311845824)],#[0,0,(-5696),0,89536]⟩,⟨#[(1, 0),(14, 12489185037048383978828488511638332572546638592),(16, 69856388032762912388320618797548328573858238268715821018383295872750465925601619692863365887167594432),(16, 350597369057002160610028402086584514102019253148194064751058549716999897876607584238835559951888446453230234887030127836060209899837850501775360),(17, 256523758909916451079119980734310449688152154542593875784964166007244679212762068272876791160790246329670140342441676575872706103020635852914466297667572779958396600187743479128339870631312539061591626311845824)],#[0,0,(-5696),0,89536]⟩⟩
private noncomputable def SymForce11k60d22Band7 : Bundle 11 := ⟨⟨29,112,(-40),(-40),#[57,115,28,86],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4],⟨#[(12, 610236263386796857321319307905695744),(12, 2770711007522481541602284894931094046756),(15, 764527643599157945368964901361915945680371712),(13, 956488999002539803368311997070937391104)],#[(1, 0),(12, 610236263386796857321319307905695744),(16, 338710954099765612943185150831613953837128967276464219260662157890927187275514085155726975041536),(17, 448869139294392557040804196343826810226747833392880466896961287692048490848052433742546464782543876238965914113628250531657867958060393641051983466987520),(1, 0)],32028⟩,⟨#[(12, 610236263386796857321319307905695744),(12, 2770711007522481541602284894931094046756),(15, 764527643599157945368964901361915945680371712),(13, 956488999002539803368311997070937391104)],#[(1, 0),(12, 610236263386796857321319307905695744),(16, 338710954099765612943185150831613953837128967276464219260662157890927187275514085155726975041536),(17, 448869139294392557040804196343826810226747833392880466896961287692048490848052433742546464782543876238965914113628250531657867958060393641051983466987520),(1, 0)],32028⟩⟩,#[⟨58,2,112,(-20),(-20),∅⟩,⟨29,4,112,(-40),(-40),∅⟩],⟨#[(1, 0),(12, 610236263386796857321319307905695744),(13, 3861868014392682183875382537497590625409783655219537688213440365818631742144088100),(17, 448869139294392557040804196343826810226747833392880466896961287692048490848052433742546464782543876238965914113628250531657867958060393641051983466987520),(17, 671767533594693483642739996025917077242475885517677047085214183200057961373391319646815428838527922259142610741314035681736439876948271956880233433192049668949167878042182109675874395465676470845410639872)],#[0,0,(-42716),0,74744]⟩,⟨#[(1, 0),(12, 610236263386796857321319307905695744),(13, 3861868014392682183875382537497590625409783655219537688213440365818631742144088100),(17, 448869139294392557040804196343826810226747833392880466896961287692048490848052433742546464782543876238965914113628250531657867958060393641051983466987520),(17, 671767533594693483642739996025917077242475885517677047085214183200057961373391319646815428838527922259142610741314035681736439876948271956880233433192049668949167878042182109675874395465676470845410639872)],#[0,0,(-42716),0,74744]⟩⟩
private noncomputable def SymForce11k60d22Band8 : Bundle 11 := ⟨⟨30,32,(-40),(-40),#[59,119,29,89],∅,#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,2,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,3,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4],⟨#[(16, 74268806157274845866698113819627274928944407776380544),(16, 48896667807168080881717335989274715342490389491778224),(14, 11730907972892304614747061666049981398902120672),(16, 83902973569806564374527479943966988060632434526445632)],#[(1, 0),(16, 74268806157274845866698113819627274928944407776380544),(16, 15670006875278038392597214372849128904144210633426810755890764753718762035944694996145813742445665448),(15, 93492486502869370799340370679274460005525957589695725928150982710486533988932871284311046328077339348195919989206050649469446941756620832),(1, 0)],150096⟩,⟨#[(16, 74268806157274845866698113819627274928944407776380544),(16, 48896667807168080881717335989274715342490389491778224),(14, 11730907972892304614747061666049981398902120672),(16, 83902973569806564374527479943966988060632434526445632)],#[(1, 0),(16, 74268806157274845866698113819627274928944407776380544),(16, 15670006875278038392597214372849128904144210633426810755890764753718762035944694996145813742445665448),(15, 93492486502869370799340370679274460005525957589695725928150982710486533988932871284311046328077339348195919989206050649469446941756620832),(1, 0)],150096⟩⟩,#[⟨60,2,64,(-20),(-20),∅⟩,⟨30,4,32,(-40),(-40),∅⟩],⟨#[(1, 0),(16, 74268806157274845866698113819627274928944407776380544),(17, 188749213329074745301141131689674906821002303677762980789693511309572667240202982880608314892677086630201648),(16, 49174777399389783243625249532484090603133174710979148788843674807048077868042533636103296540457002787183111287716354252631879910884105786858192518536),(17, 288147656288644671546968511014423443825631948875392863374732987025981379943836807223002597285382128955419186545144978577808914857240254133545224589473022813747997793322939471544605497015948475690556497632223328)],#[0,0,51336,15720,83040]⟩,⟨#[(1, 0),(16, 74268806157274845866698113819627274928944407776380544),(17, 188749213329074745301141131689674906821002303677762980789693511309572667240202982880608314892677086630201648),(16, 49174777399389783243625249532484090603133174710979148788843674807048077868042533636103296540457002787183111287716354252631879910884105786858192518536),(17, 288147656288644671546968511014423443825631948875392863374732987025981379943836807223002597285382128955419186545144978577808914857240254133545224589473022813747997793322939471544605497015948475690556497632223328)],#[0,0,51336,15720,83040]⟩⟩
private noncomputable def SymForce11k60d22Band9 : Bundle 11 := ⟨⟨31,120,(-30),(-30),#[30,61,92],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(15, 902520990976051258495167078557866207036833792),(14, 1027723284582176511071618997384816687316992),(14, 782697548312583336162353286460457422159872)],#[(1, 0),(15, 902520990976051258495167078557866207036833792),(16, 675334479383509611078508087870231916178808336058092762619962996776400377215200546412065773846528),(1, 0)],52016⟩,⟨#[(15, 902520990976051258495167078557866207036833792),(14, 1027723284582176511071618997384816687316992),(14, 782697548312583336162353286460457422159872)],#[(1, 0),(15, 902520990976051258495167078557866207036833792),(16, 675334479383509611078508087870231916178808336058092762619962996776400377215200546412065773846528),(1, 0)],52016⟩⟩,#[⟨31,3,120,(-30),(-30),∅⟩],⟨#[(1, 0),(15, 902520990976051258495167078557866207036833792),(16, 675334479383509611078508087870231916178808336058092762619962996776400377215200546412065773846528),(16, 987002447382226233267440113321522558976665226891530622270839708440343869566453230932549633462126472711349073003576358241900261264914360147378176)],#[0,0,0,52016]⟩,⟨#[(1, 0),(15, 902520990976051258495167078557866207036833792),(16, 675334479383509611078508087870231916178808336058092762619962996776400377215200546412065773846528),(16, 987002447382226233267440113321522558976665226891530622270839708440343869566453230932549633462126472711349073003576358241900261264914360147378176)],#[0,0,0,52016]⟩⟩
private noncomputable def SymForce11k60d22Band10 : Bundle 11 := ⟨⟨32,64,(-30),(-30),#[31,63,95],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(13, 6425164855895556356598131080618603030827632),(13, 6392493760743769986859767892306900456952408),(15, 26193640652998827405880721023632934187108220290992)],#[(1, 0),(13, 6425164855895556356598131080618603030827632),(12, 6549143228430325291225356362066879787981915741810989476951100590901636828794),(1, 0)],24776⟩,⟨#[(13, 6425164855895556356598131080618603030827632),(13, 6392493760743769986859767892306900456952408),(15, 26193640652998827405880721023632934187108220290992)],#[(1, 0),(13, 6425164855895556356598131080618603030827632),(12, 6549143228430325291225356362066879787981915741810989476951100590901636828794),(1, 0)],24776⟩⟩,#[⟨32,3,64,(-30),(-30),∅⟩],⟨#[(1, 0),(13, 6425164855895556356598131080618603030827632),(14, 18293179384373178863351714510852071637207849103853265659110952998660583730192552427496648),(15, 64132374449061740774289023616312725215475624263762654495441122288980443619271496428049405944646847982307244193857811335861206643640867575338)],#[0,0,5710,19066]⟩,⟨#[(1, 0),(13, 6425164855895556356598131080618603030827632),(14, 18293179384373178863351714510852071637207849103853265659110952998660583730192552427496648),(15, 64132374449061740774289023616312725215475624263762654495441122288980443619271496428049405944646847982307244193857811335861206643640867575338)],#[0,0,5710,19066]⟩⟩
private noncomputable def SymForce11k60d22Band11 : Bundle 11 := ⟨⟨33,80,(-30),(-30),#[32,65,98],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(11, 1371395333408854652804437635898475552),(10, 893179154785494711280983054320320),(11, 1994430451120243921332724921458820608)],#[(1, 0),(11, 1371395333408854652804437635898475552),(10, 1132289553688718762385674362839803934486395311469730395981480640),(1, 0)],2592⟩,⟨#[(11, 1371395333408854652804437635898475552),(10, 893179154785494711280983054320320),(11, 1994430451120243921332724921458820608)],#[(1, 0),(11, 1371395333408854652804437635898475552),(10, 1132289553688718762385674362839803934486395311469730395981480640),(1, 0)],2592⟩⟩,#[⟨33,3,80,(-30),(-30),∅⟩],⟨#[(1, 0),(11, 1371395333408854652804437635898475552),(11, 2966990164308997885854800062758556201644332401385647534480885690992352),(12, 5261983339892934523529224795147965633886345727464612731631863073712040243031377547501395260601293712282779912384)],#[0,0,1056,1536]⟩,⟨#[(1, 0),(11, 1371395333408854652804437635898475552),(11, 2966990164308997885854800062758556201644332401385647534480885690992352),(12, 5261983339892934523529224795147965633886345727464612731631863073712040243031377547501395260601293712282779912384)],#[0,0,1056,1536]⟩⟩
private noncomputable def SymForce11k60d22Band12 : Bundle 11 := ⟨⟨34,64,(-30),(-30),#[33,67,101],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(11, 1268210389802614584184108056739840),(12, 3488662918628186016518401434141423045184),(13, 7971768541486793129634575935020337057240800)],#[(1, 0),(11, 1268210389802614584184108056739840),(11, 1646231260688644279607891347684954362172549000743173192796549840896),(1, 0)],9968⟩,⟨#[(11, 1268210389802614584184108056739840),(12, 3488662918628186016518401434141423045184),(13, 7971768541486793129634575935020337057240800)],#[(1, 0),(11, 1268210389802614584184108056739840),(11, 1646231260688644279607891347684954362172549000743173192796549840896),(1, 0)],9968⟩⟩,#[⟨34,3,64,(-30),(-30),∅⟩],⟨#[(1, 0),(11, 1268210389802614584184108056739840),(13, 4862460944214720157252596484580179102712526626457114217698687636266012668512569920),(13, 14769660088487782183931165066430609658413316062596717921321998206615674868106910950847746086067362324930695811283606181600)],#[0,0,2624,7344]⟩,⟨#[(1, 0),(11, 1268210389802614584184108056739840),(13, 4862460944214720157252596484580179102712526626457114217698687636266012668512569920),(13, 14769660088487782183931165066430609658413316062596717921321998206615674868106910950847746086067362324930695811283606181600)],#[0,0,2624,7344]⟩⟩
private noncomputable def SymForce11k60d22Band13 : Bundle 11 := ⟨⟨35,96,(-30),(-30),#[34,69,104],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(12, 4839446695524132834711255055297151733304),(14, 15254561831693177628583713549891576257889970880),(15, 30966494231160818484033658662388160338490906662080)],#[(1, 0),(12, 4839446695524132834711255055297151733304),(12, 6333760468747399900690124846566154172270628303299723887267792213694990519808),(1, 0)],32824⟩,⟨#[(12, 4839446695524132834711255055297151733304),(14, 15254561831693177628583713549891576257889970880),(15, 30966494231160818484033658662388160338490906662080)],#[(1, 0),(12, 4839446695524132834711255055297151733304),(12, 6333760468747399900690124846566154172270628303299723887267792213694990519808),(1, 0)],32824⟩⟩,#[⟨35,3,96,(-30),(-30),∅⟩],⟨#[(1, 0),(12, 4839446695524132834711255055297151733304),(14, 28333566929886346905362103878115236249214592155095334589666353988864443742090813534779640),(15, 73500140775455053044117344064050802740708811070803473993442559144523899174902573877680495616589346839358414365840807945339214836487656858304)],#[0,0,11000,21824]⟩,⟨#[(1, 0),(12, 4839446695524132834711255055297151733304),(14, 28333566929886346905362103878115236249214592155095334589666353988864443742090813534779640),(15, 73500140775455053044117344064050802740708811070803473993442559144523899174902573877680495616589346839358414365840807945339214836487656858304)],#[0,0,11000,21824]⟩⟩
private noncomputable def SymForce11k60d22Band14 : Bundle 11 := ⟨⟨36,48,(-30),(-30),#[35,71,107],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3],⟨#[(14, 17663153928741679117078002474822290943018807680),(13, 6011258187890000677747359148877239010988352),(16, 54532346932341122391920348366791682117385124856238528)],#[(1, 0),(14, 17663153928741679117078002474822290943018807680),(13, 8182100657393401827476773072191129843599587173527684823367136764420762847150084416),(1, 0)],49984⟩,⟨#[(14, 17663153928741679117078002474822290943018807680),(13, 6011258187890000677747359148877239010988352),(16, 54532346932341122391920348366791682117385124856238528)],#[(1, 0),(14, 17663153928741679117078002474822290943018807680),(13, 8182100657393401827476773072191129843599587173527684823367136764420762847150084416),(1, 0)],49984⟩⟩,#[⟨36,3,48,(-30),(-30),∅⟩],⟨#[(1, 0),(14, 17663153928741679117078002474822290943018807680),(15, 34809849523052489912339987274344956919635793091626858500087374739459089961732282302363861009088),(16, 130266247191562755191627501244849940758885915409822614663170418295906530656970743874439349273220125708504064545545960596035383512783285427728728236800)],#[0,0,12672,37312]⟩,⟨#[(1, 0),(14, 17663153928741679117078002474822290943018807680),(15, 34809849523052489912339987274344956919635793091626858500087374739459089961732282302363861009088),(16, 130266247191562755191627501244849940758885915409822614663170418295906530656970743874439349273220125708504064545545960596035383512783285427728728236800)],#[0,0,12672,37312]⟩⟩
private noncomputable def SymForce11k60d22Band15 : Bundle 11 := ⟨⟨37,144,(-30),(-30),#[36,73,110],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3],⟨#[(15, 789617343107153281033180613316575000464457728),(14, 807200911191993109958900159858608634593280),(13, 1098075717709324092192675097372064874496)],#[(1, 0),(15, 789617343107153281033180613316575000464457728),(16, 590851945194669726995660920666123938671516905114794393421648957723560763863235731328601552846848),(1, 0)],40216⟩,⟨#[(15, 789617343107153281033180613316575000464457728),(14, 807200911191993109958900159858608634593280),(13, 1098075717709324092192675097372064874496)],#[(1, 0),(15, 789617343107153281033180613316575000464457728),(16, 590851945194669726995660920666123938671516905114794393421648957723560763863235731328601552846848),(1, 0)],40216⟩⟩,#[⟨37,3,144,(-30),(-30),∅⟩],⟨#[(1, 0),(15, 789617343107153281033180613316575000464457728),(16, 590851945194669726995660920666123938671516905114794393421648957723560763863235731328601552846848),(16, 863531085332984282423700919564798409500252529211805529120459820168562413513955607283002119241016067857130251648893135447707990866981949778427904)],#[0,0,0,40216]⟩,⟨#[(1, 0),(15, 789617343107153281033180613316575000464457728),(16, 590851945194669726995660920666123938671516905114794393421648957723560763863235731328601552846848),(16, 863531085332984282423700919564798409500252529211805529120459820168562413513955607283002119241016067857130251648893135447707990866981949778427904)],#[0,0,0,40216]⟩⟩
private noncomputable def SymForce11k60d22Band16 : Bundle 11 := ⟨⟨38,72,(-30),(-30),#[37,75,113],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3],⟨#[(11, 1085559729563819147897752828346368),(12, 3361088167066876444995412188701501557216),(13, 9256802383367469639365991621131928519580304)],#[(1, 0),(11, 1085559729563819147897752828346368),(11, 1409214245273504320409736212512250482064599854894766181329799577600),(1, 0)],10528⟩,⟨#[(11, 1085559729563819147897752828346368),(12, 3361088167066876444995412188701501557216),(13, 9256802383367469639365991621131928519580304)],#[(1, 0),(11, 1085559729563819147897752828346368),(11, 1409214245273504320409736212512250482064599854894766181329799577600),(1, 0)],10528⟩⟩,#[⟨38,3,72,(-30),(-30),∅⟩],⟨#[(1, 0),(11, 1085559729563819147897752828346368),(13, 4684517444010160600755356128694136660345252641028665216342519296775771287897377248),(14, 18413666500003430244922272482736490291035275587013365330363871790799884008875168484727610553769315877785624797816573580093200276112)],#[0,0,2528,8000]⟩,⟨#[(1, 0),(11, 1085559729563819147897752828346368),(13, 4684517444010160600755356128694136660345252641028665216342519296775771287897377248),(14, 18413666500003430244922272482736490291035275587013365330363871790799884008875168484727610553769315877785624797816573580093200276112)],#[0,0,2528,8000]⟩⟩
private noncomputable def SymForce11k60d22Band17 : Bundle 11 := ⟨⟨39,96,(-30),(-30),#[38,77,116],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3],⟨#[(11, 1870109455947701821535624831817188768),(10, 974447442418314437760662016574208),(12, 2807615221349896928197752561918845323328)],#[(1, 0),(11, 1870109455947701821535624831817188768),(10, 1235259326643536915836549542113860688387023905238700467652608768),(1, 0)],3552⟩,⟨#[(11, 1870109455947701821535624831817188768),(10, 974447442418314437760662016574208),(12, 2807615221349896928197752561918845323328)],#[(1, 0),(11, 1870109455947701821535624831817188768),(10, 1235259326643536915836549542113860688387023905238700467652608768),(1, 0)],3552⟩⟩,#[⟨39,3,96,(-30),(-30),∅⟩],⟨#[(1, 0),(11, 1870109455947701821535624831817188768),(12, 3902130277252722880111983720792445009157808745757737749061534710656101976224),(12, 6765426825209669014422362668703731954506283271724430039628079749866988253467294491500676863764684616355967732544)],#[0,0,1440,2112]⟩,⟨#[(1, 0),(11, 1870109455947701821535624831817188768),(12, 3902130277252722880111983720792445009157808745757737749061534710656101976224),(12, 6765426825209669014422362668703731954506283271724430039628079749866988253467294491500676863764684616355967732544)],#[0,0,1440,2112]⟩⟩
private noncomputable def SymForce11k60d22Band18 : Bundle 11 := ⟨⟨40,64,(-30),(-30),#[39,79,119],∅,#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3],⟨#[(13, 10846495217618699299611337736471312846298912),(15, 33706832102284282841411237646967418773417427491904),(13, 8363460060916032660387979825856335864403968)],#[(1, 0),(13, 10846495217618699299611337736471312846298912),(13, 14763498735802877185119192057524300260395854745082727288765782475121326572685238048),(1, 0)],31840⟩,⟨#[(13, 10846495217618699299611337736471312846298912),(15, 33706832102284282841411237646967418773417427491904),(13, 8363460060916032660387979825856335864403968)],#[(1, 0),(13, 10846495217618699299611337736471312846298912),(13, 14763498735802877185119192057524300260395854745082727288765782475121326572685238048),(1, 0)],31840⟩⟩,#[⟨40,3,64,(-30),(-30),∅⟩],⟨#[(1, 0),(13, 10846495217618699299611337736471312846298912),(15, 64339596361402198142312702135844496150861839524198092214940383698565474895104893105559521229664),(14, 38212890380687073884518190086208561243488819523878530165909899461785503410177441217436561550118266771811719218257633002152157263648)],#[0,0,23616,8224]⟩,⟨#[(1, 0),(13, 10846495217618699299611337736471312846298912),(15, 64339596361402198142312702135844496150861839524198092214940383698565474895104893105559521229664),(14, 38212890380687073884518190086208561243488819523878530165909899461785503410177441217436561550118266771811719218257633002152157263648)],#[0,0,23616,8224]⟩⟩
private noncomputable def SymForce11k60d22Band19 : Bundle 11 := ⟨⟨41,160,(-20),(-20),#[40,81],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(15, 895371876253668394359480146302102413695647744),(12, 3828799804908009312021827680022642035520)],#[(1, 0),(15, 895371876253668394359480146302102413695647744),(1, 0)],25204⟩,⟨#[(15, 895371876253668394359480146302102413695647744),(12, 3828799804908009312021827680022642035520)],#[(1, 0),(15, 895371876253668394359480146302102413695647744),(1, 0)],25204⟩⟩,#[⟨41,2,160,(-20),(-20),∅⟩],⟨#[(1, 0),(15, 895371876253668394359480146302102413695647744),(15, 5868120571116847311171984996044936161434029743383214049733847258007492502076950062703061633856)],#[0,0,25204]⟩,⟨#[(1, 0),(15, 895371876253668394359480146302102413695647744),(15, 5868120571116847311171984996044936161434029743383214049733847258007492502076950062703061633856)],#[0,0,25204]⟩⟩
private noncomputable def SymForce11k60d22Band20 : Bundle 11 := ⟨⟨42,48,(-20),(-20),#[41,83],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 10019167836307224110011685849847021907745984),(11, 872427566720543884661663730569183904)],#[(1, 0),(13, 10019167836307224110011685849847021907745984),(1, 0)],8032⟩,⟨#[(13, 10019167836307224110011685849847021907745984),(11, 872427566720543884661663730569183904)],#[(1, 0),(13, 10019167836307224110011685849847021907745984),(1, 0)],8032⟩⟩,#[⟨42,2,48,(-20),(-20),∅⟩],⟨#[(1, 0),(13, 10019167836307224110011685849847021907745984),(14, 15604491734072878292347475972440826548922911462933876669088586759054249845815579792383840)],#[0,0,8032]⟩,⟨#[(1, 0),(13, 10019167836307224110011685849847021907745984),(14, 15604491734072878292347475972440826548922911462933876669088586759054249845815579792383840)],#[0,0,8032]⟩⟩
private noncomputable def SymForce11k60d22Band21 : Bundle 11 := ⟨⟨43,168,(-20),(-20),#[42,85],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(15, 859480370255707441982171202440925110883450880),(12, 4020239795153409777544520401710508542928)],#[(1, 0),(15, 859480370255707441982171202440925110883450880),(1, 0)],24332⟩,⟨#[(15, 859480370255707441982171202440925110883450880),(12, 4020239795153409777544520401710508542928)],#[(1, 0),(15, 859480370255707441982171202440925110883450880),(1, 0)],24332⟩⟩,#[⟨43,2,168,(-20),(-20),∅⟩],⟨#[(1, 0),(15, 859480370255707441982171202440925110883450880),(15, 6161411477731341502119009992075458609612461144717936378259799882638206897211047400542877912016)],#[0,0,24332]⟩,⟨#[(1, 0),(15, 859480370255707441982171202440925110883450880),(15, 6161411477731341502119009992075458609612461144717936378259799882638206897211047400542877912016)],#[0,0,24332]⟩⟩
private noncomputable def SymForce11k60d22Band22 : Bundle 11 := ⟨⟨45,96,(-20),(-20),#[44,89],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 1361648900265516891364943506305846608896),(12, 3318251568401185582636110996561092151744)],#[(1, 0),(12, 1361648900265516891364943506305846608896),(1, 0)],3712⟩,⟨#[(12, 1361648900265516891364943506305846608896),(12, 3318251568401185582636110996561092151744)],#[(1, 0),(12, 1361648900265516891364943506305846608896),(1, 0)],3712⟩⟩,#[⟨45,2,96,(-20),(-20),∅⟩],⟨#[(1, 0),(12, 1361648900265516891364943506305846608896),(13, 6522336942161387851042318455275819023401936271960404056010017825740483134165618112)],#[0,0,3712]⟩,⟨#[(1, 0),(12, 1361648900265516891364943506305846608896),(13, 6522336942161387851042318455275819023401936271960404056010017825740483134165618112)],#[0,0,3712]⟩⟩
private noncomputable def SymForce11k60d22Band23 : Bundle 11 := ⟨⟨47,184,(-20),(-20),#[46,93],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 2275808533744739970118774364423227648771720),(12, 3573598409237325282976188997402676038272)],#[(1, 0),(13, 2275808533744739970118774364423227648771720),(1, 0)],4360⟩,⟨#[(13, 2275808533744739970118774364423227648771720),(12, 3573598409237325282976188997402676038272)],#[(1, 0),(13, 2275808533744739970118774364423227648771720),(1, 0)],4360⟩⟩,#[⟨47,2,184,(-20),(-20),∅⟩],⟨#[(1, 0),(13, 2275808533744739970118774364423227648771720),(13, 8078475897102886465321048399376410286126891462924337077657828731836743045590880520)],#[0,0,4360]⟩,⟨#[(1, 0),(13, 2275808533744739970118774364423227648771720),(13, 8078475897102886465321048399376410286126891462924337077657828731836743045590880520)],#[0,0,4360]⟩⟩
private noncomputable def SymForce11k60d22Band24 : Bundle 11 := ⟨⟨49,168,(-20),(-20),#[48,97],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(13, 111701240689604381627039067992889753600),(13, 6729959818871489958725651908751799214084944)],#[(1, 0),(13, 111701240689604381627039067992889753600),(1, 0)],4944⟩,⟨#[(13, 111701240689604381627039067992889753600),(13, 6729959818871489958725651908751799214084944)],#[(1, 0),(13, 111701240689604381627039067992889753600),(1, 0)],4944⟩⟩,#[⟨49,2,168,(-20),(-20),∅⟩],⟨#[(1, 0),(13, 111701240689604381627039067992889753600),(14, 9605220950683854969419253003223396695284080569276799585812355112030565735995325403632464)],#[0,0,4944]⟩,⟨#[(1, 0),(13, 111701240689604381627039067992889753600),(14, 9605220950683854969419253003223396695284080569276799585812355112030565735995325403632464)],#[0,0,4944]⟩⟩
private noncomputable def SymForce11k60d22Band25 : Bundle 11 := ⟨⟨51,128,(-20),(-20),#[50,101],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(11, 324835538315183273180593157832704),(11, 1994491189395795975189503578571015680)],#[(1, 0),(11, 324835538315183273180593157832704),(1, 0)],1536⟩,⟨#[(11, 324835538315183273180593157832704),(11, 1994491189395795975189503578571015680)],#[(1, 0),(11, 324835538315183273180593157832704),(1, 0)],1536⟩⟩,#[⟨51,2,128,(-20),(-20),∅⟩],⟨#[(1, 0),(11, 324835538315183273180593157832704),(12, 2714760784684126413834640038195721995120080615016830523218883745327381218816)],#[0,0,1536]⟩,⟨#[(1, 0),(11, 324835538315183273180593157832704),(12, 2714760784684126413834640038195721995120080615016830523218883745327381218816)],#[0,0,1536]⟩⟩
private noncomputable def SymForce11k60d22Band26 : Bundle 11 := ⟨⟨53,208,(-20),(-20),#[52,105],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 131883957049489032992728935301120),(12, 4339389534144378459599137023053312560320)],#[(1, 0),(12, 131883957049489032992728935301120),(1, 0)],3264⟩,⟨#[(12, 131883957049489032992728935301120),(12, 4339389534144378459599137023053312560320)],#[(1, 0),(12, 131883957049489032992728935301120),(1, 0)],3264⟩⟩,#[⟨53,2,208,(-20),(-20),∅⟩],⟨#[(1, 0),(12, 131883957049489032992728935301120),(13, 6047864378965126676381521190573234589064649696811052319357769438462318256584133824)],#[0,0,3264]⟩,⟨#[(1, 0),(12, 131883957049489032992728935301120),(13, 6047864378965126676381521190573234589064649696811052319357769438462318256584133824)],#[0,0,3264]⟩⟩
private noncomputable def SymForce11k60d22Band27 : Bundle 11 := ⟨⟨55,160,(-20),(-20),#[54,109],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2],⟨#[(12, 228669010650699584189786841307414528),(12, 4658129009419855388343490948633385438640)],#[(1, 0),(12, 228669010650699584189786841307414528),(1, 0)],3568⟩,⟨#[(12, 228669010650699584189786841307414528),(12, 4658129009419855388343490948633385438640)],#[(1, 0),(12, 228669010650699584189786841307414528),(1, 0)],3568⟩⟩,#[⟨55,2,160,(-20),(-20),∅⟩],⟨#[(1, 0),(12, 228669010650699584189786841307414528),(13, 6492719526431168172797775783346707988856450963809858265568124329168759057267166640)],#[0,0,3568]⟩,⟨#[(1, 0),(12, 228669010650699584189786841307414528),(13, 6492719526431168172797775783346707988856450963809858265568124329168759057267166640)],#[0,0,3568]⟩⟩
private noncomputable def SymForce11k60d22Band28 : Bundle 11 := ⟨⟨57,144,(-20),(-20),#[56,113],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2],⟨#[(12, 241546403364431316314057183092178944),(12, 2914192271156323081414682670649215092880)],#[(1, 0),(12, 241546403364431316314057183092178944),(1, 0)],2360⟩,⟨#[(12, 241546403364431316314057183092178944),(12, 2914192271156323081414682670649215092880)],#[(1, 0),(12, 241546403364431316314057183092178944),(1, 0)],2360⟩⟩,#[⟨57,2,144,(-20),(-20),∅⟩],⟨#[(1, 0),(12, 241546403364431316314057183092178944),(13, 4061724245959176455621118052203053404580597787396083019099059240172343682015365264)],#[0,0,2360]⟩,⟨#[(1, 0),(12, 241546403364431316314057183092178944),(13, 4061724245959176455621118052203053404580597787396083019099059240172343682015365264)],#[0,0,2360]⟩⟩
private noncomputable def SymForce11k60d22Band29 : Bundle 11 := ⟨⟨59,232,(-20),(-20),#[58,117],∅,#[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2],⟨#[(12, 73559648224544706382150420660224),(12, 3701474346984010607326492278030454360800)],#[(1, 0),(12, 73559648224544706382150420660224),(1, 0)],2784⟩,⟨#[(12, 73559648224544706382150420660224),(12, 3701474346984010607326492278030454360800)],#[(1, 0),(12, 73559648224544706382150420660224),(1, 0)],2784⟩⟩,#[⟨59,2,232,(-20),(-20),∅⟩],⟨#[(1, 0),(12, 73559648224544706382150420660224),(13, 5158472544965009332795385257097598101090746922551759570415890632928191560569064160)],#[0,0,2784]⟩,⟨#[(1, 0),(12, 73559648224544706382150420660224),(13, 5158472544965009332795385257097598101090746922551759570415890632928191560569064160)],#[0,0,2784]⟩⟩
private noncomputable def pool : Array (Bundle 11) := #[SymForce11k60d22Band0,SymForce11k60d22Band1,SymForce11k60d22Band2,SymForce11k60d22Band3,SymForce11k60d22Band4,SymForce11k60d22Band5,SymForce11k60d22Band6,SymForce11k60d22Band7,SymForce11k60d22Band8,SymForce11k60d22Band9,SymForce11k60d22Band10,SymForce11k60d22Band11,SymForce11k60d22Band12,SymForce11k60d22Band13,SymForce11k60d22Band14,SymForce11k60d22Band15,SymForce11k60d22Band16,SymForce11k60d22Band17,SymForce11k60d22Band18,SymForce11k60d22Band19,SymForce11k60d22Band20,SymForce11k60d22Band21,SymForce11k60d22Band22,SymForce11k60d22Band23,SymForce11k60d22Band24,SymForce11k60d22Band25,SymForce11k60d22Band26,SymForce11k60d22Band27,SymForce11k60d22Band28,SymForce11k60d22Band29]
private noncomputable def bank (j : J) := pool[j.val]?.getD SymForce11k60d22Band0
private noncomputable def base (j : J) := (bank j).base

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem table : ∀ d : Fin (121+1), mass 11 d.val = (↑(coeff[d.val]?.getD 0) : ℤ) := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem checkRec : ∀ i : I, W i = (partialWeight coeff (i.val+1) 122 : ℤ) := by
  apply all_fin; decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem wcheck (i : I) : W i = weight 11 i := (checkRec i).trans (sum_weight table i).symm
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem rcheck : ∀ s : S, R s = radius 11 s := by decide +kernel
private noncomputable def reps : List S := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4),(1,5),(2,2),(2,3),(2,4),(2,5),(3,3),(3,4),(3,5),(4,4),(4,5),(5,5)]
private noncomputable def test (i : I) : Bool :=
  reps.all fun s => !more i s ||
    decide (4 * (W i * R s) ≤ row i + col s + ∑ j ∈ menu i, (base j).grant i s)
private noncomputable def page (a : Fin 11) :=
  (List.finRange 11).all (fun u => test (finProdFinEquiv (a,u)))
set_option maxRecDepth 80000 in
set_option maxHeartbeats 25000000 in
theorem cap (q : Label 11 ≃ Cell 11)  (m59 : ([0,10,110,120] : List ℕ).contains (ix (q 59)) = false) :
    siteScore q ≤ 1101631 := by
  have different : ∀ i j : J, i ≠ j → Disjoint (bank i).keys (bank j).keys := by decide +kernel
  have item0 : (bank 0).check pins 4 := by decide +kernel
  have item1 : (bank 1).check pins 4 := by decide +kernel
  have item2 : (bank 2).check pins 4 := by decide +kernel
  have item3 : (bank 3).check pins 4 := by decide +kernel
  have item4 : (bank 4).check pins 4 := by decide +kernel
  have item5 : (bank 5).check pins 4 := by decide +kernel
  have item6 : (bank 6).check pins 4 := by decide +kernel
  have item7 : (bank 7).check pins 4 := by decide +kernel
  have item8 : (bank 8).check pins 4 := by decide +kernel
  have item9 : (bank 9).check pins 4 := by decide +kernel
  have item10 : (bank 10).check pins 4 := by decide +kernel
  have item11 : (bank 11).check pins 4 := by decide +kernel
  have item12 : (bank 12).check pins 4 := by decide +kernel
  have item13 : (bank 13).check pins 4 := by decide +kernel
  have item14 : (bank 14).check pins 4 := by decide +kernel
  have item15 : (bank 15).check pins 4 := by decide +kernel
  have item16 : (bank 16).check pins 4 := by decide +kernel
  have item17 : (bank 17).check pins 4 := by decide +kernel
  have item18 : (bank 18).check pins 4 := by decide +kernel
  have item19 : (bank 19).check pins 4 := by decide +kernel
  have item20 : (bank 20).check pins 4 := by decide +kernel
  have item21 : (bank 21).check pins 4 := by decide +kernel
  have item22 : (bank 22).check pins 4 := by decide +kernel
  have item23 : (bank 23).check pins 4 := by decide +kernel
  have item24 : (bank 24).check pins 4 := by decide +kernel
  have item25 : (bank 25).check pins 4 := by decide +kernel
  have item26 : (bank 26).check pins 4 := by decide +kernel
  have item27 : (bank 27).check pins 4 := by decide +kernel
  have item28 : (bank 28).check pins 4 := by decide +kernel
  have item29 : (bank 29).check pins 4 := by decide +kernel
  have passed (j : J) : (bank j).check pins 4 := by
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

  have mirror : ∀ j : J, Fold11.valid (base j) := by decide +kernel
  have priceMirror : ∀ s, col (Fold11.canon s) = col s := by decide +kernel
  have maskMirror : ∀ s,
      ([0,10,110,120] : List ℕ).contains (ix (Fold11.canon s)) =
        ([0,10,110,120] : List ℕ).contains (ix s) := by decide +kernel
  have included : ∀ s : S, Fold11.canon s ∈ reps := by decide +kernel
  have lines0 : page 0 = true := by decide +kernel
  have lines1 : page 1 = true := by decide +kernel
  have lines2 : page 2 = true := by decide +kernel
  have lines3 : page 3 = true := by decide +kernel
  have lines4 : page 4 = true := by decide +kernel
  have lines5 : page 5 = true := by decide +kernel
  have lines6 : page 6 = true := by decide +kernel
  have lines7 : page 7 = true := by decide +kernel
  have lines8 : page 8 = true := by decide +kernel
  have lines9 : page 9 = true := by decide +kernel
  have lines10 : page 10 = true := by decide +kernel
  have allRows (i : I) : test i = true := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m:=11) (n:=11)).surjective i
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
      · exact lines9
      · exact lines10
    exact List.all_eq_true.mp t b (List.mem_finRange b)

  have total :
      (∑ i, row i) + (∑ s, col s) +
      (∑ j, ((bank j).base.X.margin + (bank j).base.Y.margin)) <
      4 * (4*((1101631:ℤ)+1)) := by decide +kernel

  have obeys : obey pins q := by
    intro i s eq
    have miss : ∀ j : I, seat pins j = none := by decide +kernel
    rw [miss] at eq
    contradiction
  have rest : ∀ i, more i (q i) = true := by
    intro i
    by_cases e59 : i = 59
    · subst i; unfold more; rw [m59]; decide +kernel
    simp [more,e59]
  apply Force60.Pack.Nested.cap q 4 (by norm_num) pins obeys bank menu different passed row col _ _ total
  intro i
  have t := List.all_eq_true.mp (allRows i) (Fold11.canon (q i)) (included _)
  have allowed : more i (Fold11.canon (q i)) = true := by
    unfold more
    rw [maskMirror]
    exact rest i
  simp only [allowed,Bool.not_true,Bool.false_or,decide_eq_true_eq,wcheck,rcheck,
    Fold11.rad,priceMirror] at t
  rw [sum_congr rfl (fun j _ => Fold11.grant (base j) (mirror j) i (q i))] at t
  exact t
end Force60.Pack.SymForce11k60d22

namespace Force60
open scoped Classical
open Finset

set_option maxHeartbeats 1200000 in
private theorem hall_of_val_bound (n T : ℕ)
    (x : {i : Fin (n*n) // ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))} → Fin n × Fin n)
    (hx : Function.Injective x)
    (hbound : ∀ q : Fin (n*n) ≃ Fin n × Fin n,
      (∀ i : {i : Fin (n*n) // ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))}, q i.val = x i) →
      OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) ≤ T) :
    let I := Fin (n*n)
    let S := Fin n × Fin n
    let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
    let Wg (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
    let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
    let R := {s // s ∉ Set.range x}
    let P := {i // ¬C i}
    let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ n*n/2
    let X (s : S) : ℤ := s.1.val
    let Y (s : S) : ℤ := s.2.val
    let a (i : Subtype A) (j : Subtype C) := Wg i.val.val j.val - 1
    let w (i : Subtype A) (s : R) :=
      (∑ j, a i j) * ((X s.val)^2 + (Y s.val)^2) -
      2 * (∑ j, a i j * X (x j)) * X s.val -
      2 * (∑ j, a i j * Y (x j)) * Y s.val
    let b (i : Subtype A) := ∑ j, a i j * ((X (x j))^2 + (Y (x j))^2)
    ∃ (L : Subtype A → Finset R) (u : Subtype A → ℤ) (v : R → ℤ),
      (∀ i, (L i).card = Fintype.card (Subtype A) ∧
        ∀ s, s ∉ L i → ∀ t ∈ L i, w i s ≤ w i t) ∧
      (∀ i, ∀ s ∈ L i, w i s ≤ u i + v s) ∧ (∀ s, 0 ≤ v s) ∧
      (∑ s, ∑ t, D s t) +
      (∑ i : {i // C i}, ∑ j : {j // C j}, (Wg i.val j.val - 1) * D (x i) (x j)) +
      2 * ((∑ i, b i) + (∑ i, u i) + ∑ s, v s) < 2*((T:ℤ)+1) := by
  let I := Fin (n*n)
  let S := Fin n × Fin n
  let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
  let Wg (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
  let R := {s // s ∉ Set.range x}
  let P := {i // ¬C i}
  let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ n*n/2
  let X (s : S) : ℤ := s.1.val
  let Y (s : S) : ℤ := s.2.val
  let a (i : Subtype A) (j : Subtype C) := Wg i.val.val j.val - 1
  let w (i : Subtype A) (s : R) :=
    (∑ j, a i j) * ((X s.val)^2 + (Y s.val)^2) -
    2 * (∑ j, a i j * X (x j)) * X s.val -
    2 * (∑ j, a i j * Y (x j)) * Y s.val
  let b (i : Subtype A) := ∑ j, a i j * ((X (x j))^2 + (Y (x j))^2)
  have e : Nonempty (P ≃ R) := by
    have h := Fintype.card_congr (Equiv.ofInjective x hx)
    have size : Fintype.card I = Fintype.card S := Fintype.card_congr
      (finProdFinEquiv (m:=n) (n:=n)).symm
    refine ⟨Fintype.equivOfCardEq ?_⟩
    unfold P R
    rw [Fintype.card_subtype_compl C,Fintype.card_subtype_compl (fun j => j ∈ Set.range x)]
    exact congrArg₂ Nat.sub size h
  let gain (i : P) (s : R) := ∑ j : Subtype C, (Wg i.val j.val - 1) * D s.val (x j)
  have free : ∀ i, ¬A i → ∀ j, gain i j = 0 := by
    intro i hi j
    apply sum_eq_zero
    intro k _
    have ne : i.val ≠ k.val := fun h => i.property (h.symm ▸ k.property)
    have one : Wg i.val k.val = 1 := by
      rcases not_not.mp i.property with u|p
      · simp [Wg,u]
      have low := OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1.common _ _ ne
      have h := (p.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ (k.val.val+1))).resolve_right
        (by intro eq; exact hi ⟨p.one_lt,eq ▸ low⟩)
      unfold Wg; rw [h]; rfl
    rw [one,sub_self,zero_mul]
  have moment (i : Subtype A) (s : R) : gain i.val s = w i s + b i :=
    OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1.single_row (a i) (fun j => X (x j)) (fun j => Y (x j)) (X s.val) (Y s.val)
  obtain ⟨equiv⟩ := e
  apply (OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1.short_iff A gain equiv free w b moment
    ((∑ s, ∑ t, D s t) + (∑ i : Subtype C, ∑ j : Subtype C,
      (Wg i.val j.val - 1) * D (x i) (x j))) (2*((T:ℤ)+1))).mp
  obtain ⟨u, v, f, feas, eqf⟩ := OMA.R_oeis_a261177_R1_H1_R1_H4_R2.prices equiv gain
  let q : I ≃ S := (Equiv.sumCompl C).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective x hx) f).trans (Equiv.sumCompl (fun s => s ∈ Set.range x)))
  have qc (i : Subtype C) : q i.val = x i := by
    rw [show i.val = Equiv.sumCompl C (.inl i) from rfl]
    unfold q; rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  have qp (i : P) : q i.val = (f i).val := by
    rw [show i.val = Equiv.sumCompl C (.inr i) from rfl]
    unfold q; rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  have hval := hbound q qc
  let σ : Equiv.Perm S := q.symm.trans finProdFinEquiv.symm
  have hfn : (fun s : S => (finProdFinEquiv (σ s)).val + 1) = (fun s : S => (q.symm s).val + 1) := by
    funext s; simp [σ]
  have hval' : OMA.S_oeis_a261177.val n (fun s => (finProdFinEquiv (σ s)).val + 1) ≤ T := by
    rwa [hfn]
  have hsum := (OMA.R_oeis_a261177_R1_H1_R1_H4_R2.undo n T σ).mp hval'
  have qeq : finProdFinEquiv.symm.trans σ.symm = q := by
    apply Equiv.ext; intro i; change q (finProdFinEquiv (finProdFinEquiv.symm i)) = q i
    rw [Equiv.apply_symm_apply]
  change (∑ i, ∑ j, Wg i j * D ((finProdFinEquiv.symm.trans σ.symm) i) ((finProdFinEquiv.symm.trans σ.symm) j)) < _ at hsum
  rw [qeq] at hsum
  have ind : ∀ i j : I, ¬C i → ¬C j → i ≠ j → Wg i j = 1 := by
    intro i j ha hb ij
    rcases not_not.mp ha with ha|ha
    · simp [Wg, ha]
    rcases not_not.mp hb with hb|hb
    · simp [Wg, hb]
    have ne : i.val + 1 ≠ j.val + 1 := fun u => ij (Fin.ext (Nat.succ.inj u))
    have w1 : Nat.gcd (i.val + 1) (j.val + 1) = 1 := (Nat.coprime_primes ha hb).mpr ne
    simp [Wg, w1]
  rw [OMA.R_oeis_a261177_R1_H1_R1_H4_R2.expandPairs C Wg D q
    (fun i j => by unfold Wg; rw [Nat.gcd_comm])
    (fun s t => by unfold D; ring) (fun s => by simp [D]) ind] at hsum
  refine ⟨u, v, feas, ?_⟩
  rw [eqf]
  simp only [qc, qp] at hsum
  exact hsum

def corner (s : Cell 11) : Prop :=
  (s.1.val = 0 ∨ s.1.val = 10) ∧ (s.2.val = 0 ∨ s.2.val = 10)

theorem outside (q : Label 11 ≃ Cell 11) (h : ¬corner (q 59)) :
    siteScore q ≤ 1101631 := by
  have mask : ∀ s : Cell 11, ¬corner s →
      ([0,10,110,120] : List ℕ).contains (Pack.SymForce11k60d22.ix s) = false := by
    unfold corner
    decide +kernel
  exact Pack.SymForce11k60d22.cap q (mask _ h)

theorem forced (q : Label 11 ≃ Cell 11) (high : 1101631 < siteScore q) :
    corner (q 59) := by
  by_contra hn
  exact high.not_ge (outside q hn)

set_option maxHeartbeats 1600000 in
theorem solved : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1_H2_R1.H2 := by
  intro x hx _ pin
  let i : {j : Fin (11*11) // ¬(j.val+1 = 1 ∨ Nat.Prime (j.val+1))} := ⟨59, by decide⟩
  have out : ¬corner (x i) := ((pin i).2.1 rfl).1
  apply hall_of_val_bound 11 1101739 x hx
  intro q hq
  have a : q 59 = x i := hq i
  exact (outside q (by rw [a];exact out)).trans (by decide)
end Force60

theorem OMA.solution : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1_H2_R1.H2 := Force60.solved
