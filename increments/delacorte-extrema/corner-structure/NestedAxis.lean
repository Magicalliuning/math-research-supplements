import PackedPrice
/- Charges for nested divisor classes. A sequence of free labels may
   close several sums at different prefix lengths. The list of charges
   and the prefix lengths are data that must be verified independently. -/
namespace DelacorteRadialBound.Pack.Nested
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
end DelacorteRadialBound.Pack.Nested
#print axioms DelacorteRadialBound.Pack.Nested.axis
#print axioms DelacorteRadialBound.Pack.Nested.Cut.price
