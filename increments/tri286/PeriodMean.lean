import IntegerSlope

/-!
The constants on residue classes have mean exactly one. This is the
counting observation of root note 3141498, now derived via the fixed-cut
rate without separate density assumptions on the three streams.
-/
namespace Tri286.Offset
open Finset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

noncomputable def pair (r : ℕ → ℕ) (J C d t : ℕ) :=
  src r J C (t+d)+far r J C t

lemma count_add (f g : ℕ → ℕ) (n : ℕ) :
    count (fun i => f i+g i) n = count f n + count g n := by
  simp [count,sum_add_distrib]

lemma count_same (f g : ℕ → ℕ) (H : ℕ) (h : ∀ i ≥ H, f i=g i) :
    ∃ A : ℤ, ∀ n, |count f n-count g n| ≤ A := by
  let F (i : ℕ) := |count f i-count g i|
  let B := ∑ i ∈ range (H+1), F i
  have hb (n : ℕ) (hn : n ≤ H) : F n ≤ B :=
    single_le_sum (f:=F) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))
  refine ⟨B,fun n => ?_⟩
  rcases le_total n H with hn|hn
  · exact hb n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have he := (shared_tail f g H H (fun i => h (i+H) (by omega)) k).1
  rw [he]
  exact hb H le_rfl

variable {v : ℕ} {r : ℕ → ℕ}

lemma pair_count (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v) (J C d : ℕ)
    (miss : ∀ i, r i+C≠i+J) :
    ∃ A : ℤ, ∀ n, |count (pair r J C d) n-(tilt r n+n)| ≤ A := by
  obtain ⟨H,h⟩ := align hr J C
  obtain ⟨K,hk⟩ := exact_tail_Y r hr J C miss
  let M := fun t => mid r J C (t+d)
  let Y := fun t => far r J C (t+d)
  obtain ⟨A,ha⟩ := count_same (pair r J C d) (fun t => M t+Y t+far r J C t) K (by
    intro i hi
    unfold pair
    have e : src r J C (i+d)=M i+Y i := hk (i+d) (by omega)
    rw [e])
  obtain ⟨_,B,hb⟩ := move_eventual M (mid r 0 0) (fun i => mid_le _ _ _ _)
    (mid_le _ _ _) C (d+J) H (by
      intro i hi
      dsimp [M]
      rw [show i+C+d=i+d+C by omega,← Nat.add_assoc]
      exact (h (i+d) (by omega)).2.1)
  obtain ⟨_,D,hd⟩ := move_eventual Y (far r 0 0) (fun i => far_le _ _ _ _)
    (far_le _ _ _) (2*C) (d+2*J) H (by
      intro i hi
      dsimp [Y]
      rw [show i+2*C+d=i+d+2*C by omega,← Nat.add_assoc]
      exact (h (i+d) (by omega)).2.2)
  obtain ⟨_,E,he⟩ := move_eventual _ _ (far_le r J C) (far_le r 0 0) (2*C) (2*J) H
    (fun i hi => (h i hi).2.2)
  refine ⟨A+B+D+E,fun n => ?_⟩
  have t := ha n
  rw [count_add (fun i => M i+Y i) (far r J C),count_add M Y,abs_le] at t
  have b := abs_le.mp (hb n).1
  have y := abs_le.mp (hd n).1
  have e := abs_le.mp (he n).1
  rw [← at_center hr,abs_le]
  constructor <;> linarith

lemma period_sum (f : ℕ → ℕ) (H d : ℕ)
    (p : ∀ t ≥ H, ∀ k, f (t+k*d)=f t) (k : ℕ) :
    count f (H+k*d) = count f H + (k:ℤ)*(count f (H+d)-count f H) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (∑ i ∈ range d, (f (H+k*d+i):ℤ))=∑ i ∈ range d, (f (H+i):ℤ) := by
      apply sum_congr rfl
      intro i _
      rw [show H+k*d+i=H+i+k*d by omega,p (H+i) (by omega)]
    rw [Nat.succ_mul,← Nat.add_assoc]
    unfold count at *
    rw [sum_range_add _ (H+k*d),e,ih,sum_range_add _ H d]
    push_cast
    linarith

lemma period_exact (f : ℕ → ℕ) (H d : ℕ) (hd : 0<d)
    (p : ∀ t ≥ H, ∀ k, f (t+k*d)=f t)
    (approx : ∀ δ : ℝ, 0<δ → ∃ D : ℝ, ∀ n : ℕ, |(count f n:ℝ)-n| ≤ δ*n+D) :
    count f (H+d)-count f H = d := by
  let δ : ℝ := 1/(2*d)
  have hδ : 0<δ := by dsimp [δ];positivity
  have h₀ : δ*(2*d)=1 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨D,b⟩ := approx δ hδ
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(δ*H+D+|(count f H:ℝ)-H|))
  have e := abs_le.mp (b (H+k*d))
  rw [period_sum f H d p k] at e
  push_cast at e
  have hz := congrArg (fun y : ℝ => y*k) h₀
  have h₁ := abs_le.mp (le_refl |(count f H:ℝ)-H|)
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have h' : (count f (H+d):ℝ)-count f H+1 ≤ d := by
      exact_mod_cast (by omega : count f (H+d)-count f H+1 ≤ (d:ℤ))
    linarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α:=ℝ) k)]
  have h' : (d:ℝ)+1 ≤ (count f (H+d):ℝ)-count f H := by
    exact_mod_cast (by omega : (d:ℤ)+1 ≤ count f (H+d)-count f H)
  linarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α:=ℝ) k)]

theorem balanced_period (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C d : ℕ) (hd : 0<d)
    (miss : ∀ x, r x+C ≠ x+J)
    (other : ∀ x, r x+(C+d) ≠ x+J) :
    ∃ H, (∀ t ≥ H, ∀ k, pair r J C d (t+k*d)=pair r J C d t) ∧
      (∀ x ≥ H, src r J C x=mid r J C x+far r J C x) ∧
      ∀ x ≥ H, count (pair r J C d) (x+d)-count (pair r J C d) x=d := by
  obtain ⟨A,ha⟩ := exact_tail_Y r hr J C miss
  obtain ⟨B,hb⟩ := shifted_tail_Y r hr J C d other
  have per (t : ℕ) (ht : t ≥ A+B) (k : ℕ) : pair r J C d (t+k*d)=pair r J C d t := by
    unfold pair
    rw [show t+k*d+d=t+d+k*d by omega]
    exact difference_Y (src r J C) (mid r J C) (far r J C) (A+B) d
      (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega)) t k ht
  refine ⟨A+B,per,fun x hx => ha x (by omega),fun x hx => ?_⟩
  apply period_exact _ x d hd (fun t ht => per t (by omega))
  intro δ he
  obtain ⟨K,hk⟩ := upper_missing r hr J C miss
  obtain ⟨D,u⟩ := small_tilt r hr K hk δ he
  obtain ⟨R,z⟩ := pair_count hr J C d miss
  refine ⟨R+D,fun n => ?_⟩
  have hz : |(count (pair r J C d) n:ℝ)-((tilt r n:ℝ)+n)| ≤ (R:ℝ) := by exact_mod_cast z n
  have h := abs_le.mp (u n)
  rw [abs_le] at hz ⊢
  constructor <;> linarith

end Tri286.Offset
