import LimitedWindows

/-!
# A bounded reciprocal loss for all prescribed finite runs

Liuning Peng (@Magicalliuning), assisted by OpenAI Codex (GPT-6).
For any guarded stream, the total reciprocal weight of attained x
which fail to start a run of h+1 consecutive values is at most
19200 h². This applies to every finite inventory as well.
-/

namespace Sum301.TenPairs
open OMA.S_oeis_a301743 Sum301.TermDensityDichotomy
open scoped Classical
noncomputable section

def missingNext (a : ℕ → ℕ) (n : ℕ) :=
  (termsBelow a n).filter fun x => ∀ i, a i ≠ x+1

def run (a : ℕ → ℕ) (x h : ℕ) : Prop :=
  ∀ d ≤ h, ∃ i, a i=x+d

theorem first_charge (a : ℕ → ℕ) (n : ℕ) : (missingNext a n).card ≤ loss a n := by
  have dis : Disjoint (starts a n 0) (missingNext a n) := by
    rw [Finset.disjoint_left]
    intro x p q
    obtain ⟨_,i,e⟩ := Finset.mem_filter.mp p
    exact (Finset.mem_filter.mp q).2 i e
  have inc : starts a n 0 ∪ missingNext a n ⊆ termsBelow a n :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have n0 := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dis] at n0
  change (starts a n 0).card + (missingNext a n).card ≤ H a n at n0
  have rest : (∑ i ∈ Finset.range 9, (starts a n (i+1)).card) ≤ 9*H a n :=
    (Finset.sum_le_sum (s:=Finset.range 9)
      (f:=fun i => (starts a n (i+1)).card) (g:=fun _ => H a n)
      (fun _ _ => Finset.card_filter_le _ _)).trans (by simp)
  have eq : pairs a n =
      (∑ i ∈ Finset.range 9, (starts a n (i+1)).card) + (starts a n 0).card :=
    Finset.sum_range_succ' (fun i => (starts a n i).card) 9
  unfold loss
  omega

theorem one_step_sum {a : ℕ → ℕ} (cut : Guarded a 12)
    (S : Finset ℕ) (hit : ∀ x ∈ S, 0 < x ∧ ∃ i, a i=x)
    (miss : ∀ x ∈ S, ∀ i, a i≠x+1) :
    ∑ x ∈ S, (1:ℚ)/x ≤ 19200 := by
  let N := S.sup id + 2
  let f := fun (x n : ℕ) =>
    if x ∈ missingNext a n then (10:ℚ)/10^n else 0
  have pos (x n : ℕ) : 0 ≤ f x n := by unfold f;split <;> positivity
  have base (x : ℕ) (hx : x ∈ S) : (1:ℚ)/x ≤ ∑ n ∈ Finset.range N, f x n := by
    obtain ⟨p,h⟩ := hit x hx
    let k := Nat.log 10 x
    have sp : 10^k ≤ x ∧ x < 10^(k+1) :=
      (Nat.log_eq_iff (.inr ⟨by decide,p.ne'⟩)).mp rfl
    have t : k < 10^k := Nat.lt_pow_self (by decide)
    have b : x ≤ S.sup id := Finset.le_sup (f:=id) hx
    have mem : k+1 ∈ Finset.range N := Finset.mem_range.mpr (by unfold N;omega)
    refine le_trans ?_ (Finset.single_le_sum (f:=f x) (fun n _ => pos _ n) mem)
    have inS : x ∈ missingNext a (k+1) := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr sp.2,h⟩,miss x hx⟩
    unfold f
    rw [if_pos inS,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast sp.1) (by norm_num)
  have bound (n : ℕ) : (∑ x ∈ S, f x n) ≤ 10*((loss a n : ℚ)/10^n) := by
    let U := S.filter (fun x => x ∈ missingNext a n)
    have sub : U ⊆ missingNext a n := fun _ hx => (Finset.mem_filter.mp hx).2
    have c : (U.card : ℚ) ≤ loss a n :=
      by exact_mod_cast (Finset.card_le_card sub).trans (first_charge a n)
    unfold f
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    change (U.card : ℚ)*(10/10^n) ≤ _
    calc
      _ ≤ (loss a n : ℚ)*(10/10^n) := mul_le_mul_of_nonneg_right c (by positivity)
      _ = 10*((loss a n : ℚ)/10^n) := by ring
  calc
    _ ≤ ∑ x ∈ S, ∑ n ∈ Finset.range N, f x n := Finset.sum_le_sum base
    _ = ∑ n ∈ Finset.range N, ∑ x ∈ S, f x n := Finset.sum_comm
    _ ≤ ∑ n ∈ Finset.range N, 10*((loss a n : ℚ)/10^n) :=
      Finset.sum_le_sum (fun n _ => bound n)
    _ ≤ 19200 := by
      rw [←Finset.mul_sum]
      linarith only [summable_loss cut (Finset.range N)]

/-- Any positive base value in S whose next h values are not all present
is charged to a one-step exit within that distance. -/
theorem run_loss {a : ℕ → ℕ} (cut : Guarded a 12)
    (S : Finset ℕ) (hit : ∀ x ∈ S, 0<x ∧ ∃ i, a i=x) (h : ℕ)
    (bad : ∀ x ∈ S, ¬run a x h) :
    ∑ x ∈ S, (1:ℚ)/x ≤ 19200*(h:ℚ)^2 := by
  let B := fun (d x : ℕ) => (∃ i, a i=x+d) ∧ ∀ i, a i ≠ x+d+1
  let f := fun (d x : ℕ) => if B d x then (h:ℚ)/(x+d:ℕ) else 0
  have charge (x : ℕ) (hx : x ∈ S) :
      (1:ℚ)/x ≤ ∑ d ∈ Finset.range h, f d x := by
    have m := bad x hx
    unfold run at m
    push Not at m
    obtain ⟨u,hu,g⟩ := m
    obtain ⟨p,q⟩ := hit x hx
    obtain ⟨d,lt,yes,no⟩ := first_edge (fun z => ∃ i, a i=z) q
      (show ¬ ∃ i, a i=x+u by rintro ⟨i,e⟩;exact g i e)
    have good : B d x := ⟨yes,fun i e => no ⟨i,e⟩⟩
    refine le_trans ?_ (Finset.single_le_sum (f:=fun d => f d x)
      (fun i _ => by unfold f;split <;> positivity) (Finset.mem_range.mpr (lt.trans_le hu)))
    unfold f
    rw [if_pos good,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have t : x+d ≤ h*x := by
      have le := Nat.mul_le_mul_right x (show d+1 ≤ h by omega)
      have z := Nat.le_mul_of_pos_right d p
      rw [Nat.add_mul,one_mul] at le
      omega
    exact_mod_cast t
  have row (d : ℕ) : (∑ x ∈ S, f d x) ≤ (h:ℚ)*19200 := by
    let U := S.filter (B d)
    let T := U.image (fun x => x+d)
    have pos (y : ℕ) (hy : y ∈ T) : 0<y ∧ ∃ i, a i=y := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨sx,q⟩ := Finset.mem_filter.mp hx
      exact ⟨lt_of_lt_of_le (hit x sx).1 (Nat.le_add_right _ _), q.1⟩
    have stop (y : ℕ) (hy : y ∈ T) : ∀ i, a i≠y+1 := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2.2
    have b := one_step_sum cut T pos stop
    have eq : (∑ x ∈ S, f d x) = (h:ℚ)*∑ y ∈ T, (1:ℚ)/y := by
      unfold f T
      rw [←Finset.sum_filter,Finset.sum_image (by
        intro x _ y _ e; exact Nat.add_right_cancel e),Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [eq]
    exact mul_le_mul_of_nonneg_left b (by positivity)
  calc
    _ ≤ ∑ x ∈ S, ∑ d ∈ Finset.range h, f d x := Finset.sum_le_sum charge
    _ = ∑ d ∈ Finset.range h, ∑ x ∈ S, f d x := Finset.sum_comm
    _ ≤ ∑ _d ∈ Finset.range h, (h:ℚ)*19200 := Finset.sum_le_sum (fun d _ => row d)
    _ = 19200*(h:ℚ)^2 := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range];ring

end
end Sum301.TenPairs
