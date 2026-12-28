import OMAStatements.S_oeis_a261177

namespace DelacorteThree
abbrev Cell := Fin 3 × Fin 3
abbrev Index := Fin 9

def metric (x y : Cell) : ℕ :=
  ((((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ)) ^ 2 + (((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ)) ^ 2).toNat

def d (x y : Index) : ℕ := metric (finProdFinEquiv.symm x : Cell) (finProdFinEquiv.symm y : Cell)

private theorem d_self (i : Index) : d i i = 0 := by simp [d, metric]

private theorem d_comm (i j : Index) : d i j = d j i := by
  unfold d metric
  congr 1
  ring

/-- Cells of labels 2, 3, 4, 6, 8, 9, with the remaining three labels contributing only their common baseline. -/
def bonus (a b c t e f : Index) : ℕ :=
  d a c + d a t + d a e + d c t + d c e + d t e +
    2 * d c e + 2 * (d b t + d b f + d t f)

def pattern (a b c t e f : Index) : Prop :=
  d a t = 8 ∧ d c e = 8 ∧ d a b = 1 ∧ d a f = 1

instance (a b c t e f : Index) : Decidable (pattern a b c t e f) := inferInstanceAs
  (Decidable (_ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _))

private def lookup (x y : Index) : ℕ :=
  (#[0, 1, 4, 1, 2, 5, 4, 5, 8, 1, 0, 1, 2, 1, 2, 5, 4, 5, 4, 1, 0, 5, 2, 1, 8, 5, 4, 1, 2, 5, 0, 1, 4, 1, 2, 5, 2, 1, 2, 1, 0, 1, 2, 1, 2, 5, 2, 1, 4, 1, 0, 5, 2, 1, 4, 5, 8, 1, 2, 5, 0, 1, 4, 5, 4, 5, 2, 1, 2, 1, 0, 1, 8, 5, 4, 5, 2, 1, 4, 1, 0] : Array ℕ)[9*x.val+y.val]!

private theorem lookup_ok : ∀ x y : Index, lookup x y = d x y := by decide +kernel

private def check (a b c t e f : Index) : Prop :=
  let g := lookup a c + lookup a t + lookup a e + lookup c t + lookup c e + lookup t e +
    2 * lookup c e + 2 * (lookup b t + lookup b f + lookup t f)
  g ≤ 72 ∧ (g = 72 ↔ lookup a t = 8 ∧ lookup c e = 8 ∧ lookup a b = 1 ∧ lookup a f = 1)

private instance (a b c t e f : Index) : Decidable (check a b c t e f) := by
  unfold check
  infer_instance

private def evenPart (a t c e : Index) : ℕ :=
  lookup a c + lookup a t + lookup a e + lookup c t + lookup c e + lookup t e + 2 * lookup c e

private def active (a t c e : Index) : Prop :=
  40 ≤ evenPart a t c e ∨ lookup a t = 8 ∧ lookup c e = 8

private instance (a t c e : Index) : Decidable (active a t c e) := by unfold active; infer_instance

private theorem tri_bound : ∀ b t f : Index, lookup b t + lookup b f + lookup t f ≤ 16 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem table :
    ∀ a : Index, 
    ∀ t : Index, t ≠ a → 
    ∀ c : Index, c ≠ a → c ≠ t → 
    ∀ e : Index, e ≠ a → e ≠ t → e ≠ c → active a t c e → 
    ∀ b : Index, b ≠ a → b ≠ t → b ≠ c → b ≠ e → 
    ∀ f : Index, f ≠ a → f ≠ t → f ≠ c → f ≠ e → f ≠ b → 
      check a b c t e f := by decide +kernel

theorem classify (a b c t e f : Index) (h : [a,t,c,e,b,f].Nodup) :
    bonus a b c t e f ≤ 72 ∧ (bonus a b c t e f = 72 ↔ pattern a b c t e f) := by
  simp at h
  by_cases ha : active a t c e
  · have hh := table a t (by grind) c (by grind) (by grind)
      e (by grind) (by grind) (by grind) ha b (by grind) (by grind)
      (by grind) (by grind) f (by grind) (by grind) (by grind) (by grind) (by grind)
    simpa only [check, lookup_ok, bonus, pattern] using hh
  · have hb := tri_bound b t f
    simp only [active, evenPart, lookup_ok] at ha
    simp only [lookup_ok] at hb
    unfold bonus pattern
    omega

def pos (f : Cell ≃ Index) (i : Index) : Index := finProdFinEquiv (f.symm i)

private theorem reindex (f : Cell ≃ Index) (g : Cell → Cell → ℕ) :
    (∑ i : Index, ∑ j : Index, g (f.symm i) (f.symm j)) =
      ∑ p : Cell, ∑ q : Cell, g p q := by
  calc
    _ = ∑ i : Index, ∑ q : Cell, g (f.symm i) q := by
      apply Finset.sum_congr rfl
      intro i _
      exact f.symm.sum_comp (g (f.symm i))
    _ = _ := f.symm.sum_comp (fun p => ∑ q : Cell, g p q)

private theorem base_sum : (∑ p : Cell, ∑ q : Cell, metric p q) = 216 := by decide +kernel

private theorem sum9 (g : Index → ℕ) : (∑ i, g i) = (g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + g 8)))))))) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
  rfl

set_option maxHeartbeats 3000000 in
private theorem excess (u : Index → Index) :
    (∑ i : Index, ∑ j : Index, ((i.val + 1).gcd (j.val + 1) - 1) * d (u i) (u j)) =
      2 * bonus (u 1) (u 2) (u 3) (u 5) (u 7) (u 8) := by
  simp only [sum9]
  norm_num [bonus, d_self]
  simp only [d_comm]
  omega

theorem score_eq (f : Cell ≃ Index) : OMA.S_oeis_a261177.val 3 (fun p => (f p).val + 1) =
    108 + bonus (pos f 1) (pos f 2) (pos f 3) (pos f 5) (pos f 7) (pos f 8) := by
  let u := pos f
  have point (i j : Index) : (i.val + 1).gcd (j.val + 1) * d (u i) (u j) =
      d (u i) (u j) + ((i.val + 1).gcd (j.val + 1) - 1) * d (u i) (u j) := by
    have hg : 0 < (i.val + 1).gcd (j.val + 1) := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
    have eq : (1 + ((i.val + 1).gcd (j.val + 1) - 1)) = (i.val + 1).gcd (j.val + 1) := by omega
    nth_rw 1 [← eq]
    ring
  have dist (i j : Index) : d (u i) (u j) = metric (f.symm i) (f.symm j) := by
    simp [u, pos, d]
  have baseline : (∑ i : Index, ∑ j : Index, d (u i) (u j)) = 216 := by
    simp_rw [dist]
    rw [reindex f metric, base_sum]
  have htotal : (∑ p : Cell, ∑ q : Cell, (f p).val.succ.gcd (f q).val.succ * metric p q) =
      216 + 2 * bonus (u 1) (u 2) (u 3) (u 5) (u 7) (u 8) := by
    rw [← reindex f (fun p q => (f p).val.succ.gcd (f q).val.succ * metric p q)]
    simp only [Equiv.apply_symm_apply, ← dist, Nat.succ_eq_add_one, point, Finset.sum_add_distrib]
    rw [baseline, excess]
  change (∑ p : Cell, ∑ q : Cell, (f p).val.succ.gcd (f q).val.succ * metric p q) / 2 = _
  rw [htotal]
  dsimp only [u]
  omega

theorem filling_classification (f : Cell ≃ Index) :
    OMA.S_oeis_a261177.val 3 (fun p => (f p).val + 1) ≤ 180 ∧
    (OMA.S_oeis_a261177.val 3 (fun p => (f p).val + 1) = 180 ↔
      pattern (pos f 1) (pos f 2) (pos f 3) (pos f 5) (pos f 7) (pos f 8)) := by
  have inj : Function.Injective (pos f) := finProdFinEquiv.injective.comp f.symm.injective
  have nd : ([1,5,3,7,2,8] : List Index).Nodup := by decide
  have h := classify (pos f 1) (pos f 2) (pos f 3) (pos f 5) (pos f 7) (pos f 8) (nd.map inj)
  rw [score_eq]
  constructor
  · have hb := h.1
    omega
  · rw [← h.2]
    omega

private def witness : Equiv.Perm Index where
  toFun := ![1,2,3,8,0,4,7,6,5]
  invFun := ![4,0,1,2,5,8,7,6,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The 3-by-3 case of the project's A261177 maximum, classically recorded as 180. -/
theorem exact_three : OMA.S_oeis_a261177.a 3 = 180 := by
  let e : Cell ≃ Index := finProdFinEquiv
  let σ : Equiv.Perm Cell := e.trans (witness.trans e.symm)
  unfold OMA.S_oeis_a261177.a
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro τ _
    exact (filling_classification (τ.trans e)).1
  · apply le_trans _ (Finset.le_sup
      (f := fun τ : Equiv.Perm Cell => OMA.S_oeis_a261177.val 3 (fun p => (e (τ p)).val + 1))
      (Finset.mem_univ σ))
    dsimp only [σ, e]
    decide +kernel

private def cells : List Index := List.finRange 9

/-- Positions in the order of labels 2, 6, 4, 8, 3, 9. -/
def winningPlacements : List (List Index) := do
  let a ← cells
  let t ← cells.filter fun t => decide (d a t = 8)
  let c ← cells
  let e ← cells.filter fun e => decide (d c e = 8)
  let b ← cells.filter fun b => decide (d a b = 1)
  let f ← cells.filter fun f => decide (d a f = 1)
  let v := [a,t,c,e,b,f]
  if v.Nodup then [v] else []

theorem mem_winningPlacements (a b c t e f : Index) :
    [a,t,c,e,b,f] ∈ winningPlacements ↔ [a,t,c,e,b,f].Nodup ∧ pattern a b c t e f := by
  simp [winningPlacements, cells, List.mem_flatMap, List.mem_filter, pattern, List.bind_eq_flatMap]
  aesop

/-- Appending the positions of 1, 5, 7 encodes a completely labeled grid. -/
def winningGrids : List (List Index × List Index) := do
  let v ← winningPlacements
  let remaining := cells.filter fun i => decide (i ∉ v)
  let x ← remaining
  let y ← remaining.filter fun y => decide (y ≠ x)
  let z ← remaining.filter fun z => decide (z ≠ x ∧ z ≠ y)
  return (v, [x,y,z])

theorem mem_winningGrids (v : List Index) (x y z : Index) :
    (v, [x,y,z]) ∈ winningGrids ↔ v ∈ winningPlacements ∧
      x ∉ v ∧ y ∉ v ∧ z ∉ v ∧ y ≠ x ∧ z ≠ x ∧ z ≠ y := by
  simp [winningGrids, cells, List.mem_flatMap, List.mem_filter, List.bind_eq_flatMap]
  aesop

def encode (f : Cell ≃ Index) : List Index × List Index :=
  ([pos f 1, pos f 5, pos f 3, pos f 7, pos f 2, pos f 8], [pos f 0, pos f 4, pos f 6])

theorem maximizing_iff_encoded (f : Cell ≃ Index) :
    OMA.S_oeis_a261177.val 3 (fun p => (f p).val + 1) = 180 ↔ encode f ∈ winningGrids := by
  have inj : Function.Injective (pos f) := finProdFinEquiv.injective.comp f.symm.injective
  have nd : ([0,4,6,1,5,3,7,2,8] : List Index).Nodup := by decide
  have h := nd.map inj
  simp at h
  rw [(filling_classification f).2, encode, mem_winningGrids, mem_winningPlacements]
  simp
  grind

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_counts : winningPlacements.toFinset.card = 16 ∧ winningGrids.toFinset.card = 96 := by
  decide +kernel


#print axioms filling_classification
#print axioms exact_three
#print axioms maximizing_iff_encoded
#print axioms exact_counts
end DelacorteThree

