import FormalConjectures.ErdosProblems.«66»
import Mathlib

/-! Parity fibers and the carry in ordered additive representation counts. -/

namespace Erdos66BinaryLift
open Filter Finset AdditiveCombinatorics Topology
open scoped Classical

noncomputable def bit (S : Set ℕ) (n : ℕ) : ℝ := if n ∈ S then 1 else 0

def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), f i * g (n-i)

def liftSet (E O : Set ℕ) : Set ℕ := {i | if i % 2 = 0 then i/2 ∈ E else i/2 ∈ O}

theorem rep_eq (S : Set ℕ) (n : ℕ) : (sumRep S n : ℝ) = conv (bit S) (bit S) n := by
  rw [sumRep_def, natCast_card_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i _
  by_cases a : i ∈ S <;> by_cases b : n-i ∈ S <;> simp [bit,a,b]

private theorem split_pairs (v : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (2*n), v j = ∑ i ∈ range n, v (2*i) + ∑ i ∈ range n, v (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i ↦ v (2*i)), sum_range_succ (fun i ↦ v (2*i+1))]
    ring

private theorem even_bit (E O : Set ℕ) (i : ℕ) : bit (liftSet E O) (2*i) = bit E i := by
  simp [bit,liftSet]

private theorem odd_bit (E O : Set ℕ) (i : ℕ) : bit (liftSet E O) (2*i+1) = bit O i := by
  simp [bit,liftSet, Nat.add_div]

private theorem commute (f g : ℕ → ℝ) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  rw [← sum_range_reflect (fun i ↦ f i * g (n-i)) (n+1)]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [show n+1-1-i=n-i by omega, show n-(n-i)=i by omega, mul_comm]

theorem odd_row (E O : Set ℕ) (n : ℕ) :
    (sumRep (liftSet E O) (2*n+1) : ℝ) = 2*conv (bit E) (bit O) n := by
  rw [rep_eq, conv, show 2*n+1+1=2*(n+1) by omega,split_pairs]
  have ev : ∑ i ∈ range (n+1), bit (liftSet E O) (2*i)*bit (liftSet E O) (2*n+1-2*i) =
      conv (bit E) (bit O) n := by
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [show 2*n+1-2*i = 2*(n-i)+1 by omega,even_bit,odd_bit]
  have od : ∑ i ∈ range (n+1), bit (liftSet E O) (2*i+1)*bit (liftSet E O) (2*n+1-(2*i+1)) =
      conv (bit O) (bit E) n := by
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [show 2*n+1-(2*i+1) = 2*(n-i) by omega,odd_bit,even_bit]
  rw [ev,od,commute (bit O)]; ring

theorem even_row (E O : Set ℕ) (n : ℕ) (hn : 0 < n) :
    (sumRep (liftSet E O) (2*n) : ℝ) = conv (bit E) (bit E) n + conv (bit O) (bit O) (n-1) := by
  rw [rep_eq,conv,sum_range_succ,split_pairs]
  unfold conv
  rw [show n-1+1=n by omega, sum_range_succ (fun i ↦ bit E i * bit E (n-i))]
  simp only [Nat.sub_self, even_bit,show bit (liftSet E O) 0=bit E 0 from even_bit E O 0]
  have ev : ∑ i ∈ range n, bit E i*bit (liftSet E O) (2*n-2*i) =
      ∑ i ∈ range n, bit E i * bit E (n-i) := by
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [show 2*n-2*i = 2*(n-i) by omega,even_bit]
  have od : ∑ i ∈ range n, bit (liftSet E O) (2*i+1)*bit (liftSet E O) (2*n-(2*i+1)) =
      ∑ i ∈ range n, bit O i * bit O (n-1-i) := by
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [show 2*n-(2*i+1)=2*(n-1-i)+1 by omega,odd_bit,odd_bit]
  rw [ev,od]; ring

noncomputable def total (E O : Set ℕ) (i : ℕ) := bit E i + bit O i
noncomputable def sign (E O : Set ℕ) (i : ℕ) := bit E i - bit O i

private theorem expand (E O : Set ℕ) (n : ℕ) :
    conv (total E O) (total E O) n = conv (bit E) (bit E) n +
      2*conv (bit E) (bit O) n + conv (bit O) (bit O) n ∧
    conv (sign E O) (sign E O) n = conv (bit E) (bit E) n -
      2*conv (bit E) (bit O) n + conv (bit O) (bit O) n := by
  have h := commute (bit O) (bit E) n
  unfold conv at *
  simp only [total,sign,add_mul,mul_add,sub_mul,mul_sub,sum_add_distrib,sum_sub_distrib]
  constructor <;> linarith

theorem odd_identity (E O : Set ℕ) (n : ℕ) :
    (sumRep (liftSet E O) (2*n+1) : ℝ) =
      (conv (total E O) (total E O) n - conv (sign E O) (sign E O) n)/2 := by
  rw [odd_row]; linarith [(expand E O n).1,(expand E O n).2]

theorem even_identity (E O : Set ℕ) (n : ℕ) (hn : 0<n) :
    (sumRep (liftSet E O) (2*n) : ℝ) =
      (conv (total E O) (total E O) n + conv (sign E O) (sign E O) n)/2 +
        ((sumRep O (n-1) : ℝ) - sumRep O n) := by
  rw [even_row E O n hn,rep_eq O,rep_eq O]; linarith [(expand E O n).1,(expand E O n).2]

private theorem scale_log (b : ℕ) (hb : b ≤ 1) :
    Tendsto (fun n : ℕ ↦ Real.log n / Real.log (↑(2*n+b) : ℝ)) atTop (𝓝 1) := by
  have grow : Tendsto (fun n : ℕ ↦ 2*n+b) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k ↦ ⟨k,fun n hn ↦ by omega⟩
  have infLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp grow)
  have van : Tendsto (fun n : ℕ ↦ Real.log 3 / Real.log (↑(2*n+b) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop infLog
  have lo := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).sub van
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo (tendsto_const_nhds (x := (1:ℝ))) _ _
  all_goals filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  all_goals have hpos : 0 < Real.log (↑(2*n+b) : ℝ) := Real.log_pos (by exact_mod_cast (show 1<2*n+b by omega))
  · apply (le_div_iff₀ hpos).mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hpos.ne']
    have h : Real.log (↑(2*n+b) : ℝ) ≤ Real.log (3*(n:ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show 2*n+b ≤ 3*n by omega))
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    linarith
  · apply (div_le_one hpos).mpr
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show n ≤ 2*n+b by omega))

private theorem parity_limit (r : ℕ → ℝ) (a : ℝ)
    (h : ∀ b : ℕ, b ≤ 1 → Tendsto (fun n : ℕ ↦ r (2*n+b)/Real.log n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ r n/Real.log n) atTop (𝓝 a) := by
  have parts (b : ℕ) (hb : b ≤ 1) : Tendsto (fun n : ℕ ↦ r (2*n+b)/Real.log (↑(2*n+b):ℝ)) atTop (𝓝 a) := by
    have main := (h b hb).mul (scale_log b hb)
    rw [mul_one] at main
    apply main.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hn' : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    field_simp
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp (parts 0 (by decide)) ε hε
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp (parts 1 (by decide)) ε hε
  refine ⟨2*(K+J),fun n hn ↦ ?_⟩
  rcases show n=2*(n/2)+0 ∨ n=2*(n/2)+1 by omega with e|e
  · simpa only [← e] using hK (n/2) (by omega)
  · simpa only [← e] using hJ (n/2) (by omega)

/-- Both fibers can be arbitrary. The signed convolution measures the imbalance
on the odd rows. The other error is the change in the odd fiber's representation count. -/
theorem lift_limit (E O : Set ℕ) (c : ℝ)
    (mean : Tendsto (fun n : ℕ ↦ conv (total E O) (total E O) n / Real.log n) atTop (𝓝 c))
    (balance : Tendsto (fun n : ℕ ↦ conv (sign E O) (sign E O) n / Real.log n) atTop (𝓝 0))
    (carry : Tendsto (fun n : ℕ ↦ ((sumRep O (n-1):ℝ)-sumRep O n)/Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (sumRep (liftSet E O) n:ℝ)/Real.log n) atTop (𝓝 (c/2)) := by
  apply parity_limit
  intro b hb
  rcases show b=0 ∨ b=1 by omega with rfl|rfl
  · have m := ((mean.add balance).div_const 2).add carry
    simp only [add_zero] at m ⊢
    apply m.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [even_identity E O n hn]; ring
  · have m := (mean.sub balance).div_const 2
    rw [sub_zero] at m
    apply m.congr' (.of_forall fun n ↦ by rw [odd_identity]; ring)

/-- The carry cancels between successive coarse rows when summed on a prefix. -/
theorem prefix_carry (E O : Set ℕ) (N : ℕ) :
    ∑ k ∈ range N, ((sumRep (liftSet E O) (2*(k+1)) : ℝ) + sumRep (liftSet E O) (2*(k+1)+1) -
      conv (total E O) (total E O) (k+1)) = (sumRep O 0 : ℝ) - sumRep O N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,even_identity E O (N+1) (by omega),odd_identity]
    simp only [Nat.add_sub_cancel]; ring

private theorem sample_limit (r : ℕ → ℝ) (a : ℝ) (b : ℕ) (hb : b ≤ 1)
    (h : Tendsto (fun n : ℕ ↦ r n / Real.log n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ r (2*n+b) / Real.log n) atTop (𝓝 a) := by
  have grow : Tendsto (fun n : ℕ ↦ 2*n+b) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k ↦ ⟨k,fun n hn ↦ by omega⟩
  have m := (h.comp grow).div (scale_log b hb) one_ne_zero
  rw [div_one] at m
  apply m.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hd : 0 < Real.log (↑(2*n+b):ℝ) := Real.log_pos (by exact_mod_cast (show 1<2*n+b by omega))
  change r (2*n+b) / Real.log (↑(2*n+b):ℝ) / (Real.log n / Real.log (↑(2*n+b):ℝ)) = _
  field_simp

/-- For calibrated total weights, the two error conditions are necessary and sufficient
for this particular binary lift to realize the predicted limit. -/
theorem lift_iff (E O : Set ℕ) (c : ℝ)
    (mean : Tendsto (fun n : ℕ ↦ conv (total E O) (total E O) n / Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (sumRep (liftSet E O) n:ℝ)/Real.log n) atTop (𝓝 (c/2)) ↔
      Tendsto (fun n : ℕ ↦ conv (sign E O) (sign E O) n / Real.log n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ((sumRep O (n-1):ℝ)-sumRep O n)/Real.log n) atTop (𝓝 0) := by
  constructor
  · intro h
    have odd := sample_limit _ _ 1 (by decide) h
    have even := sample_limit _ _ 0 (by decide) h
    simp only [Nat.add_zero] at even
    have m := mean.sub (odd.const_mul 2)
    rw [show c-2*(c/2)=0 by ring] at m
    have bal : Tendsto (fun n : ℕ ↦ conv (sign E O) (sign E O) n / Real.log n) atTop (𝓝 0) :=
      m.congr' (.of_forall fun n ↦ by rw [odd_identity]; ring)
    refine ⟨bal,?_⟩
    have m' := even.sub ((mean.add bal).div_const 2)
    rw [add_zero,sub_self] at m'
    apply m'.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [even_identity E O n hn]; ring
  · rintro ⟨b,h⟩
    exact lift_limit E O c mean b h

theorem original_of_lift (E O : Set ℕ) (c : ℝ) (hc : c ≠ 0)
    (mean : Tendsto (fun n : ℕ ↦ conv (total E O) (total E O) n / Real.log n) atTop (𝓝 c))
    (balance : Tendsto (fun n : ℕ ↦ conv (sign E O) (sign E O) n / Real.log n) atTop (𝓝 0))
    (carry : Tendsto (fun n : ℕ ↦ ((sumRep O (n-1):ℝ)-sumRep O n)/Real.log n) atTop (𝓝 0)) :
    type_of% @Erdos66.erdos_66 := ⟨liftSet E O,c/2,div_ne_zero hc (by norm_num),lift_limit E O c mean balance carry⟩

def move (O : Set ℕ) (k : ℕ) : Set ℕ := {i | k ≤ i ∧ i-k ∈ O}

private def delay (f : ℕ → ℝ) (k i : ℕ) := if k ≤ i then f (i-k) else 0

private theorem bit_move (O : Set ℕ) (k : ℕ) : bit (move O k) = delay (bit O) k := by
  funext i
  by_cases h : k ≤ i <;> simp [bit,move,delay,h]

private theorem conv_delay (f g : ℕ → ℝ) (k n : ℕ) : conv (delay f k) g (n+k) = conv f g n := by
  unfold conv
  rw [show n+k+1=k+(n+1) by omega,sum_range_add]
  have hz : ∑ i ∈ range k, delay f k i * g (n+k-i) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [delay,not_le.mpr (mem_range.mp hi)]
  rw [hz,zero_add]
  apply sum_congr rfl
  intro i _
  simp [delay,show n+k-(k+i)=n-i by omega]

/-- A fixed odd displacement of the odd fiber. The even identity is indexed
at n+d to avoid truncated subtraction at the first d rows. -/
theorem shifted_identities (E O : Set ℕ) (k n : ℕ) :
    let d := 2*k+1
    let A := liftSet E (move O k)
    (sumRep A (2*n+d) : ℝ) = (conv (total E O) (total E O) n - conv (sign E O) (sign E O) n)/2 ∧
    (sumRep A (2*(n+d)) : ℝ) =
      (conv (total E O) (total E O) (n+d) + conv (sign E O) (sign E O) (n+d))/2 +
        ((sumRep O n : ℝ) - sumRep O (n+d)) := by
  dsimp only
  constructor
  · rw [show 2*n+(2*k+1)=2*(n+k)+1 by omega,odd_row,bit_move,commute,
      conv_delay,commute (bit O) (bit E)]
    linarith [(expand E O n).1,(expand E O n).2]
  · rw [even_row _ _ _ (by omega), bit_move,show n+(2*k+1)-1=n+k+k by omega,
      conv_delay,commute (bit O) (delay (bit O) k),conv_delay,rep_eq O,rep_eq O]
    linarith [(expand E O (n+(2*k+1))).1,(expand E O (n+(2*k+1))).2]

private theorem rep_union (S D : Set ℕ) (hd : Disjoint S D) (n : ℕ) :
    (sumRep (S ∪ D) n : ℝ) = (sumRep S n : ℝ)+2*conv (bit S) (bit D) n+sumRep D n := by
  have ht : bit (S ∪ D) = total S D := by
    funext x
    have hx : x ∈ S → x ∈ D → False := fun a b ↦ Set.disjoint_left.mp hd a b
    by_cases a : x ∈ S <;> by_cases b : x ∈ D <;> simp_all [bit,total]
  simp only [rep_eq,ht,(expand S D n).1]

/-- Removing high-row partners leaves exactly a loss in the old base-base rows
and a separate mixed loss, each counted with its correct ordered multiplicity. -/
theorem cut_mixed_identity (B D Z : Set ℕ) (hBD : Disjoint B D) (hZ : Z ⊆ B) (n : ℕ) :
    (sumRep ((B \ Z) ∪ D) n : ℝ) - sumRep (B ∪ D) n +
      ((sumRep B n : ℝ)-sumRep (B \ Z) n) = -2*conv (bit Z) (bit D) n := by
  have ht : bit B = fun x ↦ bit (B \ Z) x + bit Z x := by
    funext x
    have sub : x ∈ Z → x ∈ B := fun hx ↦ hZ hx
    by_cases a : x ∈ B <;> by_cases z : x ∈ Z <;> simp_all [bit]
  have hc : conv (bit B) (bit D) n = conv (bit (B \ Z)) (bit D) n + conv (bit Z) (bit D) n := by
    rw [ht]; simp [conv,add_mul,sum_add_distrib]
  rw [rep_union _ D (hBD.mono_left Set.sdiff_subset),rep_union B D hBD,hc]; ring

/-- Two test rows with unique positive differences cannot both shift back into
that same test set at any common positive displacement. -/
theorem separated_tests (T : Set ℕ) (h : ∀ {a b u v : ℕ}, a ∈ T → b ∈ T → u ∈ T → v ∈ T →
    b < a → v < u → a-b = u-v → a=u) {x y d : ℕ} (hx : x ∈ T) (hy : y ∈ T)
    (hne : x ≠ y) (hd : 0 < d) (dx : d ≤ x) (dy : d ≤ y) : x-d ∉ T ∨ y-d ∉ T := by
  by_contra! fails
  exact hne (h hx fails.1 hy fails.2 (by omega) (by omega) (by omega))

end Erdos66BinaryLift

#print axioms Erdos66BinaryLift.rep_eq
#print axioms Erdos66BinaryLift.odd_row
#print axioms Erdos66BinaryLift.even_row
#print axioms Erdos66BinaryLift.odd_identity
#print axioms Erdos66BinaryLift.even_identity
#print axioms Erdos66BinaryLift.lift_limit
#print axioms Erdos66BinaryLift.original_of_lift

#print axioms Erdos66BinaryLift.prefix_carry
#print axioms Erdos66BinaryLift.lift_iff

#print axioms Erdos66BinaryLift.cut_mixed_identity

#print axioms Erdos66BinaryLift.shifted_identities

#print axioms Erdos66BinaryLift.separated_tests
