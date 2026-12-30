import SevenEdgeK3

/-!
Pure-kernel 7D degree-1/degree-2 Bernstein certificate engine (`B1`, `B2`, Karatsuba `mulB1`,
dyadic box splitting, and `CertTree`) for eliminating all 12 canonical 7-edge 5-player tuples
across ALL odd `n = 5 + 2k ≥ 5` (`m = k + 1 ≥ 1`).

All arithmetic checks run via pure kernel reduction (`rfl` / `decide`, NO `native_decide`).
-/

namespace OMA.S_matching_pennies_pairwise_shared_dice.SevenEdgeBern

open Seven BinaryReduction CycleFive K3WGM SixEdge SevenEdgeK3

/-- Degree-1 multilinear Bernstein tree in `n` variables over `ℤ`. -/
inductive B1 : ℕ → Type
  | leaf : ℤ → B1 0
  | node : {n : ℕ} → B1 n → B1 n → B1 (n + 1)

/-- Degree-2 Bernstein tree in `n` variables over `ℤ` in the unnormalized basis
`(1 - x)^2`, `x(1 - x)`, `x^2` (no `1/2` denominators needed!). -/
inductive B2 : ℕ → Type
  | leaf : ℤ → B2 0
  | node : {n : ℕ} → B2 n → B2 n → B2 n → B2 (n + 1)

def constB1 : (n : ℕ) → ℤ → B1 n
  | 0, c => .leaf c
  | n + 1, c => let s := constB1 n c; .node s s

def addB1 : {n : ℕ} → B1 n → B1 n → B1 n
  | 0, .leaf a, .leaf b => .leaf (a + b)
  | _ + 1, .node a0 a1, .node b0 b1 => .node (addB1 a0 b0) (addB1 a1 b1)

def subB1 : {n : ℕ} → B1 n → B1 n → B1 n
  | 0, .leaf a, .leaf b => .leaf (a - b)
  | _ + 1, .node a0 a1, .node b0 b1 => .node (subB1 a0 b0) (subB1 a1 b1)

def scaleB1 : {n : ℕ} → ℤ → B1 n → B1 n
  | 0, s, .leaf a => .leaf (s * a)
  | _ + 1, s, .node a0 a1 => .node (scaleB1 s a0) (scaleB1 s a1)

def addB2 : {n : ℕ} → B2 n → B2 n → B2 n
  | 0, .leaf a, .leaf b => .leaf (a + b)
  | _ + 1, .node a0 a1 a2, .node b0 b1 b2 => .node (addB2 a0 b0) (addB2 a1 b1) (addB2 a2 b2)

def subB2 : {n : ℕ} → B2 n → B2 n → B2 n
  | 0, .leaf a, .leaf b => .leaf (a - b)
  | _ + 1, .node a0 a1 a2, .node b0 b1 b2 => .node (subB2 a0 b0) (subB2 a1 b1) (subB2 a2 b2)

/-- Karatsuba product `B1 n × B1 n → B2 n` (`3^n` scalar multiplications, exact over `ℤ`). -/
def mulB1 : {n : ℕ} → B1 n → B1 n → B2 n
  | 0, .leaf a, .leaf b => .leaf (a * b)
  | _ + 1, .node p0 p1, .node q0 q1 =>
    let m0 := mulB1 p0 q0
    let m1 := mulB1 p1 q1
    let m01 := subB2 (subB2 (mulB1 (addB1 p0 p1) (addB1 q0 q1)) m0) m1
    .node m0 m01 m1

def splitLB1 : {n : ℕ} → Fin n → B1 n → B1 n
  | _ + 1, ⟨0, _⟩, .node p0 p1 => .node (scaleB1 2 p0) (addB1 p0 p1)
  | _ + 1, ⟨k + 1, hk⟩, .node p0 p1 =>
    .node (splitLB1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ p0) (splitLB1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ p1)

def splitRB1 : {n : ℕ} → Fin n → B1 n → B1 n
  | _ + 1, ⟨0, _⟩, .node p0 p1 => .node (addB1 p0 p1) (scaleB1 2 p1)
  | _ + 1, ⟨k + 1, hk⟩, .node p0 p1 =>
    .node (splitRB1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ p0) (splitRB1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ p1)

def mulVarB1 : {n : ℕ} → Fin n → ℤ → ℤ → B1 n → B1 n
  | _ + 1, ⟨0, _⟩, c0, c1, .node p0 p1 => .node (scaleB1 c0 p0) (scaleB1 c1 p1)
  | _ + 1, ⟨k + 1, hk⟩, c0, c1, .node p0 p1 =>
    .node (mulVarB1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ c0 c1 p0)
          (mulVarB1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ c0 c1 p1)

def allLeB1Scaled : {n : ℕ} → ℤ → B1 n → ℤ → B1 n → Bool
  | 0, mA, .leaf a, mB, .leaf b => decide (mA * a ≤ mB * b)
  | _ + 1, mA, .node a0 a1, mB, .node b0 b1 =>
    allLeB1Scaled mA a0 mB b0 && allLeB1Scaled mA a1 mB b1

def allLeB2Const : {n : ℕ} → ℤ → B2 n → ℤ → Bool
  | 0, m, .leaf c, bound => decide (m * c ≤ bound)
  | _ + 1, m, .node r0 r1 r2, bound =>
    allLeB2Const m r0 bound && allLeB2Const m r1 (2 * bound) && allLeB2Const m r2 bound

def allLeB2Diff : {n : ℕ} → ℤ → B2 n → B2 n → Bool
  | 0, m, .leaf a, .leaf b => decide (m * a ≤ b)
  | _ + 1, m, .node a0 a1 a2, .node b0 b1 b2 =>
    allLeB2Diff m a0 b0 && allLeB2Diff m a1 b1 && allLeB2Diff m a2 b2

def maxB1 : {n : ℕ} → B1 n → ℤ
  | 0, .leaf c => c
  | _ + 1, .node p0 p1 => max (maxB1 p0) (maxB1 p1)

def allNonnegB1 : {n : ℕ} → B1 n → Bool
  | 0, .leaf c => decide (0 ≤ c)
  | _ + 1, .node p0 p1 => allNonnegB1 p0 && allNonnegB1 p1

/-- Build a `B1 n` from a boolean predicate on corners `(Fin n → Bool)`. -/
def ofMask : {n : ℕ} → ((Fin n → Bool) → Bool) → B1 n
  | 0, f => .leaf (if f Fin.elim0 then 1 else 0)
  | _ + 1, f =>
    .node (ofMask fun x => f (Fin.cons false x)) (ofMask fun x => f (Fin.cons true x))

/-! ### Real evaluation and algebraic soundness -/

noncomputable def eval1 : {n : ℕ} → B1 n → (Fin n → ℝ) → ℝ
  | 0, .leaf c, _ => (c : ℝ)
  | _ + 1, .node p0 p1, x =>
    (1 - x 0) * eval1 p0 (fun i => x i.succ) + x 0 * eval1 p1 (fun i => x i.succ)

noncomputable def eval2 : {n : ℕ} → B2 n → (Fin n → ℝ) → ℝ
  | 0, .leaf c, _ => (c : ℝ)
  | _ + 1, .node r0 r1 r2, x =>
    (1 - x 0) ^ 2 * eval2 r0 (fun i => x i.succ) +
    x 0 * (1 - x 0) * eval2 r1 (fun i => x i.succ) +
    x 0 ^ 2 * eval2 r2 (fun i => x i.succ)

lemma eval1_const : ∀ (n : ℕ) (c : ℤ) (x : Fin n → ℝ), eval1 (constB1 n c) x = (c : ℝ)
  | 0, _, _ => rfl
  | n + 1, c, x => by
    simp only [constB1, eval1, eval1_const n c]; ring

lemma eval1_add : ∀ {n : ℕ} (p q : B1 n) (x : Fin n → ℝ),
    eval1 (addB1 p q) x = eval1 p x + eval1 q x
  | 0, .leaf a, .leaf b, _ => by simp [addB1, eval1]
  | _ + 1, .node p0 p1, .node q0 q1, x => by
    simp only [addB1, eval1, eval1_add]; ring

lemma eval1_sub : ∀ {n : ℕ} (p q : B1 n) (x : Fin n → ℝ),
    eval1 (subB1 p q) x = eval1 p x - eval1 q x
  | 0, .leaf a, .leaf b, _ => by simp [subB1, eval1]
  | _ + 1, .node p0 p1, .node q0 q1, x => by
    simp only [subB1, eval1, eval1_sub]; ring

lemma eval1_scale : ∀ {n : ℕ} (s : ℤ) (p : B1 n) (x : Fin n → ℝ),
    eval1 (scaleB1 s p) x = (s : ℝ) * eval1 p x
  | 0, s, .leaf a, _ => by simp [scaleB1, eval1]
  | _ + 1, s, .node p0 p1, x => by
    simp only [scaleB1, eval1, eval1_scale]; ring

lemma eval2_add : ∀ {n : ℕ} (p q : B2 n) (x : Fin n → ℝ),
    eval2 (addB2 p q) x = eval2 p x + eval2 q x
  | 0, .leaf a, .leaf b, _ => by simp [addB2, eval2]
  | _ + 1, .node p0 p1 p2, .node q0 q1 q2, x => by
    simp only [addB2, eval2, eval2_add]; ring

lemma eval2_sub : ∀ {n : ℕ} (p q : B2 n) (x : Fin n → ℝ),
    eval2 (subB2 p q) x = eval2 p x - eval2 q x
  | 0, .leaf a, .leaf b, _ => by simp [subB2, eval2]
  | _ + 1, .node p0 p1 p2, .node q0 q1 q2, x => by
    simp only [subB2, eval2, eval2_sub]; ring

lemma eval2_mulB1 : ∀ {n : ℕ} (p q : B1 n) (x : Fin n → ℝ),
    eval2 (mulB1 p q) x = eval1 p x * eval1 q x
  | 0, .leaf a, .leaf b, _ => by simp [mulB1, eval1, eval2]
  | _ + 1, .node p0 p1, .node q0 q1, x => by
    simp only [mulB1, eval1, eval2, eval2_sub, eval2_mulB1, eval1_add]; ring

lemma eval1_nonneg_of_allNonneg : ∀ {n : ℕ} (p : B1 n) (x : Fin n → ℝ),
    (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → allNonnegB1 p = true → 0 ≤ eval1 p x
  | 0, .leaf c, _, _, h => by
    simp only [allNonnegB1, decide_eq_true_eq] at h
    simp only [eval1]; exact_mod_cast h
  | _ + 1, .node p0 p1, x, hx, h => by
    simp only [allNonnegB1, Bool.and_eq_true] at h
    have h0 := eval1_nonneg_of_allNonneg p0 (fun i => x i.succ) (fun i => hx i.succ) h.1
    have h1 := eval1_nonneg_of_allNonneg p1 (fun i => x i.succ) (fun i => hx i.succ) h.2
    have hx0 := (hx 0).1; have hx1 := sub_nonneg.mpr (hx 0).2
    simp only [eval1]; positivity

lemma eval1_le_maxB1 : ∀ {n : ℕ} (p : B1 n) (x : Fin n → ℝ),
    (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → eval1 p x ≤ (maxB1 p : ℝ)
  | 0, .leaf c, _, _ => le_rfl
  | _ + 1, .node p0 p1, x, hx => by
    have h0 := eval1_le_maxB1 p0 (fun i => x i.succ) (fun i => hx i.succ)
    have h1 := eval1_le_maxB1 p1 (fun i => x i.succ) (fun i => hx i.succ)
    have hm0 : (maxB1 p0 : ℝ) ≤ (max (maxB1 p0) (maxB1 p1) : ℤ) := by exact_mod_cast le_max_left _ _
    have hm1 : (maxB1 p1 : ℝ) ≤ (max (maxB1 p0) (maxB1 p1) : ℤ) := by exact_mod_cast le_max_right _ _
    have hx0 := (hx 0).1; have hx1 := sub_nonneg.mpr (hx 0).2
    simp only [eval1, maxB1]
    nlinarith

lemma eval1_le_of_allLeB1Scaled : ∀ {n : ℕ} (mA : ℤ) (a : B1 n) (mB : ℤ) (b : B1 n) (x : Fin n → ℝ),
    (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → allLeB1Scaled mA a mB b = true →
    (mA : ℝ) * eval1 a x ≤ (mB : ℝ) * eval1 b x
  | 0, mA, .leaf a, mB, .leaf b, _, _, h => by
    simp only [allLeB1Scaled, decide_eq_true_eq] at h
    simp only [eval1]; exact_mod_cast h
  | _ + 1, mA, .node a0 a1, mB, .node b0 b1, x, hx, h => by
    simp only [allLeB1Scaled, Bool.and_eq_true] at h
    have h0 := eval1_le_of_allLeB1Scaled mA a0 mB b0 (fun i => x i.succ) (fun i => hx i.succ) h.1
    have h1 := eval1_le_of_allLeB1Scaled mA a1 mB b1 (fun i => x i.succ) (fun i => hx i.succ) h.2
    have hx0 := (hx 0).1; have hx1 := sub_nonneg.mpr (hx 0).2
    simp only [eval1]
    nlinarith

lemma eval2_le_of_allLeB2Const : ∀ {n : ℕ} (m : ℤ) (P : B2 n) (bound : ℤ) (x : Fin n → ℝ),
    (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → allLeB2Const m P bound = true →
    (m : ℝ) * eval2 P x ≤ (bound : ℝ)
  | 0, m, .leaf c, bound, _, _, h => by
    simp only [allLeB2Const, decide_eq_true_eq] at h
    simp only [eval2]; exact_mod_cast h
  | _ + 1, m, .node r0 r1 r2, bound, x, hx, h => by
    simp only [allLeB2Const, Bool.and_eq_true] at h
    have h0 := eval2_le_of_allLeB2Const m r0 bound (fun i => x i.succ) (fun i => hx i.succ) h.1.1
    have h1 := eval2_le_of_allLeB2Const m r1 (2 * bound) (fun i => x i.succ) (fun i => hx i.succ) h.1.2
    have h2 := eval2_le_of_allLeB2Const m r2 bound (fun i => x i.succ) (fun i => hx i.succ) h.2
    have hx0 := (hx 0).1; have hx1 := sub_nonneg.mpr (hx 0).2
    have s0 := mul_le_mul_of_nonneg_left h0 (sq_nonneg (1 - x 0))
    have s1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hx0 hx1)
    have s2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (x 0))
    have hid : (1 - x 0) ^ 2 * (bound : ℝ) + x 0 * (1 - x 0) * ((2 * bound : ℤ) : ℝ) +
        x 0 ^ 2 * (bound : ℝ) = (bound : ℝ) := by push_cast; ring
    simp only [eval2]
    linarith

lemma eval2_le_of_allLeB2Diff : ∀ {n : ℕ} (m : ℤ) (A B : B2 n) (x : Fin n → ℝ),
    (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → allLeB2Diff m A B = true →
    (m : ℝ) * eval2 A x ≤ eval2 B x
  | 0, m, .leaf a, .leaf b, _, _, h => by
    simp only [allLeB2Diff, decide_eq_true_eq] at h
    simp only [eval2]; exact_mod_cast h
  | _ + 1, m, .node a0 a1 a2, .node b0 b1 b2, x, hx, h => by
    simp only [allLeB2Diff, Bool.and_eq_true] at h
    have h0 := eval2_le_of_allLeB2Diff m a0 b0 (fun i => x i.succ) (fun i => hx i.succ) h.1.1
    have h1 := eval2_le_of_allLeB2Diff m a1 b1 (fun i => x i.succ) (fun i => hx i.succ) h.1.2
    have h2 := eval2_le_of_allLeB2Diff m a2 b2 (fun i => x i.succ) (fun i => hx i.succ) h.2
    have hx0 := (hx 0).1; have hx1 := sub_nonneg.mpr (hx 0).2
    have s0 := mul_le_mul_of_nonneg_left h0 (sq_nonneg (1 - x 0))
    have s1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hx0 hx1)
    have s2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (x 0))
    simp only [eval2]
    linarith

lemma eval1_splitLB1 : ∀ {n : ℕ} (k : Fin n) (p : B1 n) (x : Fin n → ℝ),
    eval1 (splitLB1 k p) (Function.update x k (2 * x k)) = 2 * eval1 p x
  | n + 1, ⟨0, h0⟩, .node p0 p1, x => by
    change eval1 (B1.node (scaleB1 2 p0) (addB1 p0 p1)) (Function.update x 0 (2 * x 0)) = 2 * eval1 (B1.node p0 p1) x
    have htail : (fun i : Fin n => Function.update x 0 (2 * x 0) i.succ) = (fun i : Fin n => x i.succ) := by
      funext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
    simp only [eval1, Function.update_self, htail, eval1_scale, eval1_add]
    push_cast; ring
  | n + 1, ⟨k + 1, hk⟩, .node p0 p1, x => by
    let k' : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    change eval1 (B1.node (splitLB1 k' p0) (splitLB1 k' p1)) (Function.update x ⟨k + 1, hk⟩ (2 * x ⟨k + 1, hk⟩)) =
      2 * eval1 (B1.node p0 p1) x
    have hne : (0 : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by intro h; cases h
    have h0 : Function.update x ⟨k + 1, hk⟩ (2 * x ⟨k + 1, hk⟩) 0 = x 0 :=
      Function.update_of_ne hne _ _
    have htail : (fun i : Fin n => Function.update x ⟨k + 1, hk⟩ (2 * x ⟨k + 1, hk⟩) i.succ) =
        Function.update (fun i : Fin n => x i.succ) k' (2 * (fun i : Fin n => x i.succ) k') := by
      funext i
      by_cases hi : i = k'
      · subst hi; simp [k', Fin.succ]
      · have hsi : i.succ ≠ ⟨k + 1, hk⟩ := fun h => hi (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
        rw [Function.update_of_ne hsi, Function.update_of_ne hi]
    simp only [eval1, h0, htail, eval1_splitLB1]; ring

lemma eval1_splitRB1 : ∀ {n : ℕ} (k : Fin n) (p : B1 n) (x : Fin n → ℝ),
    eval1 (splitRB1 k p) (Function.update x k (2 * x k - 1)) = 2 * eval1 p x
  | n + 1, ⟨0, h0⟩, .node p0 p1, x => by
    change eval1 (B1.node (addB1 p0 p1) (scaleB1 2 p1)) (Function.update x 0 (2 * x 0 - 1)) = 2 * eval1 (B1.node p0 p1) x
    have htail : (fun i : Fin n => Function.update x 0 (2 * x 0 - 1) i.succ) = (fun i : Fin n => x i.succ) := by
      funext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
    simp only [eval1, Function.update_self, htail, eval1_scale, eval1_add]
    push_cast; ring
  | n + 1, ⟨k + 1, hk⟩, .node p0 p1, x => by
    let k' : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    change eval1 (B1.node (splitRB1 k' p0) (splitRB1 k' p1)) (Function.update x ⟨k + 1, hk⟩ (2 * x ⟨k + 1, hk⟩ - 1)) =
      2 * eval1 (B1.node p0 p1) x
    have hne : (0 : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by intro h; cases h
    have h0 : Function.update x ⟨k + 1, hk⟩ (2 * x ⟨k + 1, hk⟩ - 1) 0 = x 0 :=
      Function.update_of_ne hne _ _
    have htail : (fun i : Fin n => Function.update x ⟨k + 1, hk⟩ (2 * x ⟨k + 1, hk⟩ - 1) i.succ) =
        Function.update (fun i : Fin n => x i.succ) k' (2 * (fun i : Fin n => x i.succ) k' - 1) := by
      funext i
      by_cases hi : i = k'
      · subst hi; simp [k', Fin.succ]
      · have hsi : i.succ ≠ ⟨k + 1, hk⟩ := fun h => hi (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
        rw [Function.update_of_ne hsi, Function.update_of_ne hi]
    simp only [eval1, h0, htail, eval1_splitRB1]; ring

/-- Syntactic independence of `B1 n` from coordinate `k : Fin n`. -/
def IndepB1 : {n : ℕ} → Fin n → B1 n → Prop
  | _ + 1, ⟨0, _⟩, .node p0 p1 => p0 = p1
  | _ + 1, ⟨k + 1, hk⟩, .node p0 p1 =>
    IndepB1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ p0 ∧ IndepB1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ p1

lemma indepB1_const : ∀ {n : ℕ} (k : Fin n) (c : ℤ), IndepB1 k (constB1 n c)
  | n + 1, ⟨0, _⟩, c => by change constB1 n c = constB1 n c; rfl
  | n + 1, ⟨k + 1, hk⟩, c => by
      change IndepB1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (constB1 n c) ∧
             IndepB1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (constB1 n c)
      exact ⟨indepB1_const ⟨k, Nat.lt_of_succ_lt_succ hk⟩ c,
             indepB1_const ⟨k, Nat.lt_of_succ_lt_succ hk⟩ c⟩

lemma indepB1_mulVarB1 : ∀ {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (c0 c1 : ℤ) (p : B1 n),
    IndepB1 j p → IndepB1 j (mulVarB1 k c0 c1 p)
  | _ + 1, ⟨0, _⟩, ⟨0, _⟩, hjk, _, _, _, _ => (hjk rfl).elim
  | _ + 1, ⟨0, _⟩, ⟨k + 1, hk⟩, _, c0, c1, .node p0 p1, hp => by
    change p0 = p1 at hp; subst hp; rfl
  | _ + 1, ⟨j + 1, hj⟩, ⟨0, _⟩, _, c0, c1, .node p0 p1, hp => by
    rcases hp with ⟨h0, h1⟩
    have hsc : ∀ {m : ℕ} (i : Fin m) (s : ℤ) (q : B1 m), IndepB1 i q → IndepB1 i (scaleB1 s q) := by
      intro m; induction m with
      | zero => intro i; exact i.elim0
      | succ m ih =>
        intro i s q hq
        cases q with | node q0 q1 =>
        cases i using Fin.cases with
        | zero => change q0 = q1 at hq; subst hq; rfl
        | succ i' => exact ⟨ih i' s q0 hq.1, ih i' s q1 hq.2⟩
    exact ⟨hsc _ c0 p0 h0, hsc _ c1 p1 h1⟩
  | _ + 1, ⟨j + 1, hj⟩, ⟨k + 1, hk⟩, hjk, c0, c1, .node p0 p1, hp => by
    have hne : (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin _) ≠ ⟨k, Nat.lt_of_succ_lt_succ hk⟩ :=
      fun h => hjk (Fin.ext (congrArg (· + 1) (congrArg Fin.val h)))
    exact ⟨indepB1_mulVarB1 hne c0 c1 p0 hp.1, indepB1_mulVarB1 hne c0 c1 p1 hp.2⟩

lemma eval1_mulVarB1 : ∀ {n : ℕ} (k : Fin n) (c0 c1 : ℤ) (p : B1 n) (x : Fin n → ℝ),
    IndepB1 k p →
    eval1 (mulVarB1 k c0 c1 p) x = ((1 - x k) * (c0 : ℝ) + x k * (c1 : ℝ)) * eval1 p x
  | n + 1, ⟨0, h0⟩, c0, c1, .node p0 p1, x, hp => by
    change p0 = p1 at hp; subst hp
    change eval1 (B1.node (scaleB1 c0 p0) (scaleB1 c1 p0)) x =
      ((1 - x 0) * (c0 : ℝ) + x 0 * (c1 : ℝ)) * eval1 (B1.node p0 p0) x
    simp only [eval1, eval1_scale]; ring
  | _ + 1, ⟨k + 1, hk⟩, c0, c1, .node p0 p1, x, hp => by
    simp only [mulVarB1, eval1, eval1_mulVarB1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ c0 c1 _ _ hp.1,
      eval1_mulVarB1 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ c0 c1 _ _ hp.2]
    change _ = ((1 - x (Fin.succ ⟨k, Nat.lt_of_succ_lt_succ hk⟩)) * (c0 : ℝ) +
      x (Fin.succ ⟨k, Nat.lt_of_succ_lt_succ hk⟩) * (c1 : ℝ)) * _
    ring

/-- Connects `eval1 (ofMask f) p` to the exact multilinear sum over `Fin n → Bool`! -/
lemma eval1_ofMask : ∀ {n : ℕ} (f : (Fin n → Bool) → Bool) (p : Fin n → ℝ),
    eval1 (ofMask f) p =
      ∑ s : Fin n → Bool, (∏ i : Fin n, if s i then p i else 1 - p i) * (if f s then (1 : ℝ) else 0)
  | 0, f, p => by
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim s Fin.elim0
    rw [huniv, Finset.sum_singleton]
    simp [ofMask, eval1]
  | n + 1, f, p => by
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun ⟨b, t⟩ => Fin.cons b t
        invFun := fun s => (s 0, fun i => s i.succ)
        left_inv := fun ⟨b, t⟩ => by simp
        right_inv := fun s => by ext i; cases i using Fin.cases <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    have hbranch (b : Bool) :
        ∑ t : Fin n → Bool,
          (∏ i : Fin (n + 1), if (Fin.cons b t : Fin (n + 1) → Bool) i then p i else 1 - p i) *
            (if f (Fin.cons b t) then (1 : ℝ) else 0) =
        (if b then p 0 else 1 - p 0) *
          ∑ t : Fin n → Bool, (∏ i : Fin n, if t i then p i.succ else 1 - p i.succ) *
            (if f (Fin.cons b t) then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
      rw [Fin.prod_univ_succ]; simp [mul_assoc]
    simp only [e, Equiv.coe_fn_mk]
    rw [hbranch false, hbranch true]
    simp only [ofMask, eval1, eval1_ofMask, Bool.false_eq_true, ↓reduceIte]
    ring

/-! ### Dyadic `Box7`, `K3Wit`, `CertTree`, and pure-kernel `checkTree` -/

structure Box7 where
  lo : Fin 7 → ℤ
  sh : Fin 7 → ℕ
  depth : ℕ

def rootBox : Box7 :=
  { lo := fun _ => 0, sh := fun _ => 0, depth := 0 }

def splitBoxL (b : Box7) (k : Fin 7) : Box7 :=
  { lo := Function.update b.lo k (2 * b.lo k)
    sh := Function.update b.sh k (b.sh k + 1)
    depth := b.depth + 1 }

def splitBoxR (b : Box7) (k : Fin 7) : Box7 :=
  { lo := Function.update b.lo k (2 * b.lo k + 1)
    sh := Function.update b.sh k (b.sh k + 1)
    depth := b.depth + 1 }

/-- Exact map from local box coordinates `t ∈ [0, 1]^7` to global coordinates `p ∈ [0, 1]^7`. -/
noncomputable def boxCoord (b : Box7) (t : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  ((b.lo i : ℝ) + t i) / (2 : ℝ) ^ (b.sh i)

structure K3Wit where
  a : Fin 7
  ai : Bool
  x0 : Fin 7
  x0i : Bool
  x1 : Fin 7
  x1i : Bool
  x2 : Fin 7
  x2i : Bool
  isT : Bool

def K3Wit.distinct (w : K3Wit) : Bool :=
  decide (w.a ≠ w.x0 ∧ w.a ≠ w.x1 ∧ w.a ≠ w.x2 ∧ w.x0 ≠ w.x1 ∧ w.x0 ≠ w.x2 ∧ w.x1 ≠ w.x2)

/-- Endpoints `(c0, c1)` of `D_i * y_i(t_i)` on box `b`, where `y_i = if inv then 1 - x_i else x_i`. -/
def witEnds (b : Box7) (i : Fin 7) (inv : Bool) : ℤ × ℤ :=
  let D : ℤ := (2 : ℤ) ^ (b.sh i)
  let v0 : ℤ := b.lo i
  if inv then (D - v0, D - v0 - 1) else (v0, v0 + 1)

def buildK3And (b : Box7) (w : K3Wit) : B1 7 :=
  let rem := b.depth - (b.sh w.a + b.sh w.x0 + b.sh w.x1 + b.sh w.x2)
  let sc : ℤ := (2 : ℤ) ^ rem
  let wa := witEnds b w.a w.ai
  let w0 := witEnds b w.x0 w.x0i
  let w1 := witEnds b w.x1 w.x1i
  let w2 := witEnds b w.x2 w.x2i
  constB1 7 sc
    |> mulVarB1 w.a wa.1 wa.2
    |> mulVarB1 w.x0 w0.1 w0.2
    |> mulVarB1 w.x1 w1.1 w1.2
    |> mulVarB1 w.x2 w2.1 w2.2

def buildK3Tri (b : Box7) (w : K3Wit) : B1 7 :=
  let rem := b.depth - (b.sh w.a + b.sh w.x0 + b.sh w.x1 + b.sh w.x2)
  let sc : ℤ := (2 : ℤ) ^ rem
  let Da : ℤ := (2 : ℤ) ^ (b.sh w.a)
  let D0 : ℤ := (2 : ℤ) ^ (b.sh w.x0)
  let D1 : ℤ := (2 : ℤ) ^ (b.sh w.x1)
  let D2 : ℤ := (2 : ℤ) ^ (b.sh w.x2)
  let wa := witEnds b w.a w.ai
  let w0 := witEnds b w.x0 w.x0i
  let w1 := witEnds b w.x1 w.x1i
  let w2 := witEnds b w.x2 w.x2i
  let base := mulVarB1 w.a (Da - wa.1) (Da - wa.2) (constB1 7 sc)
  let t0 := scaleB1 (D0 * D1 * D2) base
  let t01 := scaleB1 D2 (base |> mulVarB1 w.x0 w0.1 w0.2 |> mulVarB1 w.x1 w1.1 w1.2)
  let t02 := scaleB1 D1 (base |> mulVarB1 w.x0 w0.1 w0.2 |> mulVarB1 w.x2 w2.1 w2.2)
  let t12 := scaleB1 D0 (base |> mulVarB1 w.x1 w1.1 w1.2 |> mulVarB1 w.x2 w2.1 w2.2)
  let t012 := scaleB1 2 (base |> mulVarB1 w.x0 w0.1 w0.2 |> mulVarB1 w.x1 w1.1 w1.2 |> mulVarB1 w.x2 w2.1 w2.2)
  addB1 (subB1 (subB1 (subB1 t0 t01) t02) t12) t012

inductive CertTree
  | split (k : Fin 7) (L R : CertTree)
  | fastHT
  | deg2HT
  | strict (w : K3Wit)
  | secant (w : K3Wit)

/-- Pure-kernel certificate checker for `B1 7` polynomials `(H, T)` on a dyadic box. -/
def checkTree : CertTree → Box7 → B1 7 → B1 7 → Bool
  | .split k L R, b, H, T =>
    checkTree L (splitBoxL b k) (splitLB1 k H) (splitLB1 k T) &&
    checkTree R (splitBoxR b k) (splitRB1 k H) (splitRB1 k T)
  | .fastHT, b, H, T =>
    let scale2 : ℤ := (4 : ℤ) ^ b.depth
    decide (maxB1 H * maxB1 T * 1000000 ≤ 19329 * scale2)
  | .deg2HT, b, H, T =>
    let scale2 : ℤ := (4 : ℤ) ^ b.depth
    allLeB2Const 1000000 (mulB1 H T) (19329 * scale2)
  | .strict w, b, H, T =>
    if !w.distinct then false else
    let Hand := buildK3And b w
    let Htri := buildK3Tri b w
    let sideAnd := if w.isT then T else H
    allLeB1Scaled 1 sideAnd 1 Hand &&
    allLeB2Diff 1 (mulB1 H T) (mulB1 Hand Htri)
  | .secant w, b, H, T =>
    if !w.distinct then false else
    let Hand := buildK3And b w
    let Htri := buildK3Tri b w
    let sideTri := if w.isT then H else T
    if !allLeB1Scaled 1 Htri 2 sideTri then false else
    let HT := mulB1 H T
    allLeB2Diff 1 HT (mulB1 Hand Htri) &&
    allLeB2Diff 16 HT (mulB1 Hand (addB1 (scaleB1 15 Htri) sideTri))

/-! ### Box invariant and full soundness theorem `checkTree_sound` -/

private def BoxInv (b : Box7) : Prop :=
  (∑ i : Fin 7, b.sh i) = b.depth ∧ ∀ i : Fin 7, 0 ≤ b.lo i ∧ b.lo i < (2 : ℤ) ^ (b.sh i)

private lemma rootBox_inv : BoxInv rootBox := by
  refine ⟨by simp [rootBox], fun _ => by simp [rootBox]⟩

private lemma splitBoxL_inv {b : Box7} (hb : BoxInv b) (k : Fin 7) : BoxInv (splitBoxL b k) := by
  constructor
  · have hsum : ∑ i : Fin 7, Function.update b.sh k (b.sh k + 1) i = (∑ i : Fin 7, b.sh i) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ b.sh (Finset.mem_univ k)]
      simp only [Function.update_self]
      have hrest : ∑ x ∈ Finset.univ.erase k, Function.update b.sh k (b.sh k + 1) x =
          ∑ x ∈ Finset.univ.erase k, b.sh x :=
        Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
      rw [hrest]; omega
    simp only [splitBoxL, hsum, hb.1]
  · intro i; simp only [splitBoxL]
    by_cases hi : i = k
    · subst hi; simp only [Function.update_self, pow_succ]
      have := hb.2 i; omega
    · simp only [Function.update_of_ne hi]; exact hb.2 i

private lemma splitBoxR_inv {b : Box7} (hb : BoxInv b) (k : Fin 7) : BoxInv (splitBoxR b k) := by
  constructor
  · have hsum : ∑ i : Fin 7, Function.update b.sh k (b.sh k + 1) i = (∑ i : Fin 7, b.sh i) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ b.sh (Finset.mem_univ k)]
      simp only [Function.update_self]
      have hrest : ∑ x ∈ Finset.univ.erase k, Function.update b.sh k (b.sh k + 1) x =
          ∑ x ∈ Finset.univ.erase k, b.sh x :=
        Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
      rw [hrest]; omega
    simp only [splitBoxR, hsum, hb.1]
  · intro i; simp only [splitBoxR]
    by_cases hi : i = k
    · subst hi; simp only [Function.update_self, pow_succ]
      have := hb.2 i; omega
    · simp only [Function.update_of_ne hi]; exact hb.2 i

private lemma boxCoord_mem_Icc {b : Box7} (hb : BoxInv b) {t : Fin 7 → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (i : Fin 7) :
    boxCoord b t i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold boxCoord
  have hD : (0 : ℝ) < (2 : ℝ) ^ (b.sh i) := by positivity
  have hlo0 : (0 : ℝ) ≤ (b.lo i : ℝ) := by exact_mod_cast (hb.2 i).1
  have hlo1 : (b.lo i : ℝ) + 1 ≤ (2 : ℝ) ^ (b.sh i) := by
    have : b.lo i + 1 ≤ (2 : ℤ) ^ (b.sh i) := by have := (hb.2 i).2; omega
    exact_mod_cast this
  constructor
  · exact div_nonneg (by linarith [(ht i).1]) hD.le
  · rw [div_le_one hD]; linarith [(ht i).2]

private lemma eval_witEnds (b : Box7) (i : Fin 7) (inv : Bool) (t : Fin 7 → ℝ) :
    (1 - t i) * ((witEnds b i inv).1 : ℝ) + t i * ((witEnds b i inv).2 : ℝ) =
      (2 : ℝ) ^ (b.sh i) * (if inv then 1 - boxCoord b t i else boxCoord b t i) := by
  have hD : (2 : ℝ) ^ (b.sh i) ≠ 0 := by positivity
  unfold witEnds boxCoord
  cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> field_simp [hD] <;> ring

private lemma sum4_le_depth {b : Box7} (hb : BoxInv b) {w : K3Wit} (hd : w.distinct = true) :
    b.sh w.a + b.sh w.x0 + b.sh w.x1 + b.sh w.x2 ≤ b.depth := by
  simp only [K3Wit.distinct, decide_eq_true_eq] at hd
  rcases hd with ⟨h0, h1, h2, h3, h4, h5⟩
  let S : Finset (Fin 7) := {w.a, w.x0, w.x1, w.x2}
  have hle : ∑ i ∈ S, b.sh i ≤ ∑ i : Fin 7, b.sh i :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hS : ∑ i ∈ S, b.sh i = b.sh w.a + b.sh w.x0 + b.sh w.x1 + b.sh w.x2 := by
    simp only [S]
    rw [Finset.sum_insert (by simp [h0, h1, h2]),
        Finset.sum_insert (by simp [h3, h4]),
        Finset.sum_insert (by simp [h5]),
        Finset.sum_singleton]; omega
  have := hb.1; omega

private lemma eval1_buildK3And {b : Box7} (hb : BoxInv b) {w : K3Wit} (hd : w.distinct = true)
    (t : Fin 7 → ℝ) :
    eval1 (buildK3And b w) t =
      (2 : ℝ) ^ b.depth *
        ((if w.ai then 1 - boxCoord b t w.a else boxCoord b t w.a) *
         ((if w.x0i then 1 - boxCoord b t w.x0 else boxCoord b t w.x0) *
          (if w.x1i then 1 - boxCoord b t w.x1 else boxCoord b t w.x1) *
          (if w.x2i then 1 - boxCoord b t w.x2 else boxCoord b t w.x2))) := by
  have hle := sum4_le_depth hb hd
  simp only [K3Wit.distinct, decide_eq_true_eq] at hd
  rcases hd with ⟨h0, h1, h2, h3, h4, h5⟩
  unfold buildK3And
  set rem := b.depth - (b.sh w.a + b.sh w.x0 + b.sh w.x1 + b.sh w.x2)
  set sc : ℤ := (2 : ℤ) ^ rem
  have hi_a : IndepB1 w.a (constB1 7 sc) := indepB1_const w.a sc
  have hi_0 : IndepB1 w.x0 (mulVarB1 w.a (witEnds b w.a w.ai).1 (witEnds b w.a w.ai).2 (constB1 7 sc)) :=
    indepB1_mulVarB1 h0.symm _ _ _ (indepB1_const w.x0 sc)
  have hi_1 : IndepB1 w.x1
      (mulVarB1 w.x0 (witEnds b w.x0 w.x0i).1 (witEnds b w.x0 w.x0i).2
        (mulVarB1 w.a (witEnds b w.a w.ai).1 (witEnds b w.a w.ai).2 (constB1 7 sc))) :=
    indepB1_mulVarB1 h3.symm _ _ _ (indepB1_mulVarB1 h1.symm _ _ _ (indepB1_const w.x1 sc))
  have hi_2 : IndepB1 w.x2
      (mulVarB1 w.x1 (witEnds b w.x1 w.x1i).1 (witEnds b w.x1 w.x1i).2
        (mulVarB1 w.x0 (witEnds b w.x0 w.x0i).1 (witEnds b w.x0 w.x0i).2
          (mulVarB1 w.a (witEnds b w.a w.ai).1 (witEnds b w.a w.ai).2 (constB1 7 sc)))) :=
    indepB1_mulVarB1 h5.symm _ _ _ (indepB1_mulVarB1 h4.symm _ _ _
      (indepB1_mulVarB1 h2.symm _ _ _ (indepB1_const w.x2 sc)))
  rw [eval1_mulVarB1 _ _ _ _ _ hi_2, eval1_mulVarB1 _ _ _ _ _ hi_1,
      eval1_mulVarB1 _ _ _ _ _ hi_0, eval1_mulVarB1 _ _ _ _ _ hi_a, eval1_const]
  rw [eval_witEnds, eval_witEnds, eval_witEnds, eval_witEnds]
  have hpow : (2 : ℝ) ^ rem * (2 : ℝ) ^ (b.sh w.a) * (2 : ℝ) ^ (b.sh w.x0) *
      (2 : ℝ) ^ (b.sh w.x1) * (2 : ℝ) ^ (b.sh w.x2) = (2 : ℝ) ^ b.depth := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  have hsc : (sc : ℝ) = (2 : ℝ) ^ rem := by simp [sc]
  rw [hsc]
  linear_combination
    ((if w.ai then 1 - boxCoord b t w.a else boxCoord b t w.a) *
     (if w.x0i then 1 - boxCoord b t w.x0 else boxCoord b t w.x0) *
     (if w.x1i then 1 - boxCoord b t w.x1 else boxCoord b t w.x1) *
     (if w.x2i then 1 - boxCoord b t w.x2 else boxCoord b t w.x2)) * hpow

private lemma eval1_buildK3Tri {b : Box7} (hb : BoxInv b) {w : K3Wit} (hd : w.distinct = true)
    (t : Fin 7 → ℝ) :
    eval1 (buildK3Tri b w) t =
      (2 : ℝ) ^ b.depth *
        ((1 - (if w.ai then 1 - boxCoord b t w.a else boxCoord b t w.a)) *
         triT (if w.x0i then 1 - boxCoord b t w.x0 else boxCoord b t w.x0)
              (if w.x1i then 1 - boxCoord b t w.x1 else boxCoord b t w.x1)
              (if w.x2i then 1 - boxCoord b t w.x2 else boxCoord b t w.x2)) := by
  have hle := sum4_le_depth hb hd
  simp only [K3Wit.distinct, decide_eq_true_eq] at hd
  rcases hd with ⟨h0, h1, h2, h3, h4, h5⟩
  unfold buildK3Tri
  dsimp only
  set rem := b.depth - (b.sh w.a + b.sh w.x0 + b.sh w.x1 + b.sh w.x2)
  set sc : ℤ := (2 : ℤ) ^ rem
  set Da : ℤ := (2 : ℤ) ^ (b.sh w.a)
  set D0 : ℤ := (2 : ℤ) ^ (b.sh w.x0)
  set D1 : ℤ := (2 : ℤ) ^ (b.sh w.x1)
  set D2 : ℤ := (2 : ℤ) ^ (b.sh w.x2)
  set base := mulVarB1 w.a (Da - (witEnds b w.a w.ai).1) (Da - (witEnds b w.a w.ai).2) (constB1 7 sc)
  have hbase_eval : eval1 base t =
      (2 : ℝ) ^ rem * (2 : ℝ) ^ (b.sh w.a) *
        (1 - (if w.ai then 1 - boxCoord b t w.a else boxCoord b t w.a)) := by
    unfold base
    rw [eval1_mulVarB1 _ _ _ _ _ (indepB1_const w.a sc), eval1_const]
    have hwa := eval_witEnds b w.a w.ai t
    have hsc : (sc : ℝ) = (2 : ℝ) ^ rem := by simp [sc]
    have hDa : (Da : ℝ) = (2 : ℝ) ^ (b.sh w.a) := by simp [Da]
    push_cast; rw [hsc, hDa]; linear_combination -(2 : ℝ) ^ rem * hwa
  have hi0 : IndepB1 w.x0 base := indepB1_mulVarB1 h0.symm _ _ _ (indepB1_const w.x0 sc)
  have hi1 : IndepB1 w.x1 base := indepB1_mulVarB1 h1.symm _ _ _ (indepB1_const w.x1 sc)
  have hi2 : IndepB1 w.x2 base := indepB1_mulVarB1 h2.symm _ _ _ (indepB1_const w.x2 sc)
  have hi01 : IndepB1 w.x1 (mulVarB1 w.x0 (witEnds b w.x0 w.x0i).1 (witEnds b w.x0 w.x0i).2 base) :=
    indepB1_mulVarB1 h3.symm _ _ _ hi1
  have hi02 : IndepB1 w.x2 (mulVarB1 w.x0 (witEnds b w.x0 w.x0i).1 (witEnds b w.x0 w.x0i).2 base) :=
    indepB1_mulVarB1 h4.symm _ _ _ hi2
  have hi12 : IndepB1 w.x2 (mulVarB1 w.x1 (witEnds b w.x1 w.x1i).1 (witEnds b w.x1 w.x1i).2 base) :=
    indepB1_mulVarB1 h5.symm _ _ _ hi2
  have hi012 : IndepB1 w.x2
      (mulVarB1 w.x1 (witEnds b w.x1 w.x1i).1 (witEnds b w.x1 w.x1i).2
        (mulVarB1 w.x0 (witEnds b w.x0 w.x0i).1 (witEnds b w.x0 w.x0i).2 base)) :=
    indepB1_mulVarB1 h5.symm _ _ _ hi02
  simp only [eval1_add, eval1_sub, eval1_scale,
    eval1_mulVarB1 _ _ _ _ _ hi012,
    eval1_mulVarB1 _ _ _ _ _ hi01,
    eval1_mulVarB1 _ _ _ _ _ hi02,
    eval1_mulVarB1 _ _ _ _ _ hi12,
    eval1_mulVarB1 _ _ _ _ _ hi0,
    eval1_mulVarB1 _ _ _ _ _ hi1,
    eval_witEnds, hbase_eval]
  have hpow : (2 : ℝ) ^ rem * (2 : ℝ) ^ (b.sh w.a) * (2 : ℝ) ^ (b.sh w.x0) *
      (2 : ℝ) ^ (b.sh w.x1) * (2 : ℝ) ^ (b.sh w.x2) = (2 : ℝ) ^ b.depth := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  have hD0 : (D0 : ℝ) = (2 : ℝ) ^ (b.sh w.x0) := by simp [D0]
  have hD1 : (D1 : ℝ) = (2 : ℝ) ^ (b.sh w.x1) := by simp [D1]
  have hD2 : (D2 : ℝ) = (2 : ℝ) ^ (b.sh w.x2) := by simp [D2]
  unfold triT
  push_cast; rw [hD0, hD1, hD2, ← hpow]; ring

private lemma checkTree_sound_aux :
    ∀ (tr : CertTree) (box : Box7) (H T : B1 7),
      BoxInv box →
      checkTree tr box H T = true →
      ∀ (t : Fin 7 → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ {m k : ℕ} (_hmk : m = k + 1) (_hm : 0 < m) {w : ℝ} {b : I},
        IsGreatest (groupPairsValues m) w →
        0 ≤ eval1 H t → 0 ≤ eval1 T t →
        min ((b : ℝ) ^ k * (eval1 H t / (2 : ℝ) ^ box.depth))
            ((1 - (b : ℝ)) ^ k * (eval1 T t / (2 : ℝ) ^ box.depth)) ≤ w
  | .split ax L R, box, H, T, hinv, hchk, t, ht, m, k, hmk, hm, w, b, hw, hH0, hT0 => by
    simp only [checkTree, Bool.and_eq_true] at hchk
    by_cases hhalf : t ax ≤ 1 / 2
    · let tL := Function.update t ax (2 * t ax)
      have htL : ∀ i, tL i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
        by_cases hi : i = ax
        · subst hi; simp only [tL, Function.update_self]; constructor <;> linarith [(ht i).1]
        · simp only [tL, Function.update_of_ne hi]; exact ht i
      have hHL : eval1 (splitLB1 ax H) tL = 2 * eval1 H t := eval1_splitLB1 ax H t
      have hTL : eval1 (splitLB1 ax T) tL = 2 * eval1 T t := eval1_splitLB1 ax T t
      have hrec := checkTree_sound_aux L (splitBoxL box ax) (splitLB1 ax H) (splitLB1 ax T)
        (splitBoxL_inv hinv ax) hchk.1 tL htL hmk hm (b := b) hw (by linarith) (by linarith)
      have hd : (2 : ℝ) ^ (splitBoxL box ax).depth = 2 * (2 : ℝ) ^ box.depth := by
        simp [splitBoxL, pow_succ, mul_comm]
      rw [hHL, hTL, hd] at hrec
      have hpos : (2 : ℝ) ^ box.depth ≠ 0 := by positivity
      rwa [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
           mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at hrec
    · push Not at hhalf
      let tR := Function.update t ax (2 * t ax - 1)
      have htR : ∀ i, tR i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
        by_cases hi : i = ax
        · subst hi; simp only [tR, Function.update_self]; constructor <;> linarith [(ht i).2]
        · simp only [tR, Function.update_of_ne hi]; exact ht i
      have hHR : eval1 (splitRB1 ax H) tR = 2 * eval1 H t := eval1_splitRB1 ax H t
      have hTR : eval1 (splitRB1 ax T) tR = 2 * eval1 T t := eval1_splitRB1 ax T t
      have hrec := checkTree_sound_aux R (splitBoxR box ax) (splitRB1 ax H) (splitRB1 ax T)
        (splitBoxR_inv hinv ax) hchk.2 tR htR hmk hm (b := b) hw (by linarith) (by linarith)
      have hd : (2 : ℝ) ^ (splitBoxR box ax).depth = 2 * (2 : ℝ) ^ box.depth := by
        simp [splitBoxR, pow_succ, mul_comm]
      rw [hHR, hTR, hd] at hrec
      rwa [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
           mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at hrec
  | .fastHT, box, H, T, _, hchk, t, ht, m, k, hmk, _, w, b, hw, hH0, hT0 => by
    simp only [checkTree, decide_eq_true_eq] at hchk
    have hD : (0 : ℝ) < (2 : ℝ) ^ box.depth := by positivity
    have hHle := eval1_le_maxB1 H t ht
    have hTle := eval1_le_maxB1 T t ht
    have hprod_int : (maxB1 H : ℝ) * (maxB1 T : ℝ) * 1000000 ≤ 19329 * (4 : ℝ) ^ box.depth := by
      exact_mod_cast hchk
    have hprod : eval1 H t * eval1 T t ≤ (19329 / 1000000 : ℝ) * ((2 : ℝ) ^ box.depth) ^ 2 := by
      have h4 : (4 : ℝ) ^ box.depth = ((2 : ℝ) ^ box.depth) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hm := mul_le_mul hHle hTle hT0 (hH0.trans hHle)
      rw [h4] at hprod_int; linarith
    have hHT : (eval1 H t / (2 : ℝ) ^ box.depth) * (eval1 T t / (2 : ℝ) ^ box.depth) ≤ 19329 / 1000000 := by
      rw [div_mul_div_comm, ← sq, div_le_iff₀ (sq_pos_of_pos hD)]; exact hprod
    exact (mul_le_19329_lt hmk hw (div_nonneg hH0 hD.le) (div_nonneg hT0 hD.le) hHT).le
  | .deg2HT, box, H, T, _, hchk, t, ht, m, k, hmk, _, w, b, hw, hH0, hT0 => by
    simp only [checkTree] at hchk
    have hD : (0 : ℝ) < (2 : ℝ) ^ box.depth := by positivity
    have hle := eval2_le_of_allLeB2Const 1000000 (mulB1 H T) (19329 * (4 : ℤ) ^ box.depth) t ht hchk
    rw [eval2_mulB1] at hle
    have h4 : (4 : ℝ) ^ box.depth = ((2 : ℝ) ^ box.depth) ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    push_cast at hle; rw [h4] at hle
    have hHT : (eval1 H t / (2 : ℝ) ^ box.depth) * (eval1 T t / (2 : ℝ) ^ box.depth) ≤ 19329 / 1000000 := by
      rw [div_mul_div_comm, ← sq, div_le_iff₀ (sq_pos_of_pos hD)]; linarith
    exact (mul_le_19329_lt hmk hw (div_nonneg hH0 hD.le) (div_nonneg hT0 hD.le) hHT).le
  | .strict wit, box, H, T, hinv, hchk, t, ht, m, k, hmk, hm, w, b, hw, hH0, hT0 => by
    simp only [checkTree] at hchk
    by_cases hd : wit.distinct = true
    · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      have hD : (0 : ℝ) < (2 : ℝ) ^ box.depth := by positivity
      have hD2 : (0 : ℝ) < ((2 : ℝ) ^ box.depth) ^ 2 := sq_pos_of_pos hD
      set ya := if wit.ai then 1 - boxCoord box t wit.a else boxCoord box t wit.a
      set y0 := if wit.x0i then 1 - boxCoord box t wit.x0 else boxCoord box t wit.x0
      set y1 := if wit.x1i then 1 - boxCoord box t wit.x1 else boxCoord box t wit.x1
      set y2 := if wit.x2i then 1 - boxCoord box t wit.x2 else boxCoord box t wit.x2
      have hmem (i : Fin 7) (inv : Bool) : (if inv then 1 - boxCoord box t i else boxCoord box t i) ∈ Set.Icc (0 : ℝ) 1 := by
        have h := boxCoord_mem_Icc hinv ht i
        cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact h
        · exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
      have hya := hmem wit.a wit.ai; have hy0 := hmem wit.x0 wit.x0i
      have hy1 := hmem wit.x1 wit.x1i; have hy2 := hmem wit.x2 wit.x2i
      have hAnd := eval1_buildK3And hinv hd t
      have hTri := eval1_buildK3Tri hinv hd t
      have hHT_raw := eval2_le_of_allLeB2Diff 1 (mulB1 H T) (mulB1 (buildK3And box wit) (buildK3Tri box wit)) t ht hchk.2
      rw [eval2_mulB1, eval2_mulB1, hAnd, hTri] at hHT_raw
      push_cast at hHT_raw; rw [one_mul] at hHT_raw
      have hHT : (eval1 H t / (2 : ℝ) ^ box.depth) * (eval1 T t / (2 : ℝ) ^ box.depth) ≤
          (ya * (y0 * y1 * y2)) * ((1 - ya) * triT y0 y1 y2) := by
        rw [div_mul_div_comm, ← sq, div_le_iff₀ hD2]
        have heq : (2 : ℝ) ^ box.depth * (ya * (y0 * y1 * y2)) *
            ((2 : ℝ) ^ box.depth * ((1 - ya) * triT y0 y1 y2)) =
            (ya * (y0 * y1 * y2)) * ((1 - ya) * triT y0 y1 y2) * ((2 : ℝ) ^ box.depth) ^ 2 := by ring
        linarith
      have hSide_raw := eval1_le_of_allLeB1Scaled 1 (if wit.isT then T else H) 1 (buildK3And box wit) t ht hchk.1
      rw [hAnd] at hSide_raw
      push_cast at hSide_raw; rw [one_mul, one_mul] at hSide_raw
      cases hisT : wit.isT
      · simp only [hisT, Bool.false_eq_true, ↓reduceIte] at hSide_raw
        have hdomH : eval1 H t / (2 : ℝ) ^ box.depth ≤ ya * (y0 * y1 * y2) := by
          rw [div_le_iff₀ hD]; linarith
        exact wgm_dom_floorPay_le hmk hm hw (div_nonneg hH0 hD.le) (div_nonneg hT0 hD.le)
          hya hy0 hy1 hy2 hdomH hHT
      · simp only [hisT, ↓reduceIte] at hSide_raw
        have hdomT : eval1 T t / (2 : ℝ) ^ box.depth ≤ ya * (y0 * y1 * y2) := by
          rw [div_le_iff₀ hD]; linarith
        let b' : I := ⟨1 - (b : ℝ), sub_nonneg.mpr b.property.2, sub_le_self _ b.property.1⟩
        have hsw := wgm_dom_floorPay_le hmk hm hw (b := b') (div_nonneg hT0 hD.le) (div_nonneg hH0 hD.le)
          hya hy0 hy1 hy2 hdomT (by linarith)
        have hrew : min ((b' : ℝ) ^ k * (eval1 T t / (2 : ℝ) ^ box.depth))
            ((1 - (b' : ℝ)) ^ k * (eval1 H t / (2 : ℝ) ^ box.depth)) =
            min ((b : ℝ) ^ k * (eval1 H t / (2 : ℝ) ^ box.depth))
            ((1 - (b : ℝ)) ^ k * (eval1 T t / (2 : ℝ) ^ box.depth)) := by
          dsimp only [b']; rw [show (1 : ℝ) - (1 - (b : ℝ)) = (b : ℝ) by ring, min_comm]
        rwa [hrew] at hsw
    · simp [hd] at hchk
  | .secant wit, box, H, T, hinv, hchk, t, ht, m, k, hmk, hm, w, b, hw, hH0, hT0 => by
    simp only [checkTree] at hchk
    by_cases hd : wit.distinct = true
    · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hlo : allLeB1Scaled 1 (buildK3Tri box wit) 2 (if wit.isT then H else T) = true
      · simp only [hlo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        have hD : (0 : ℝ) < (2 : ℝ) ^ box.depth := by positivity
        have hD2 : (0 : ℝ) < ((2 : ℝ) ^ box.depth) ^ 2 := sq_pos_of_pos hD
        set ya := if wit.ai then 1 - boxCoord box t wit.a else boxCoord box t wit.a
        set y0 := if wit.x0i then 1 - boxCoord box t wit.x0 else boxCoord box t wit.x0
        set y1 := if wit.x1i then 1 - boxCoord box t wit.x1 else boxCoord box t wit.x1
        set y2 := if wit.x2i then 1 - boxCoord box t wit.x2 else boxCoord box t wit.x2
        have hmem (i : Fin 7) (inv : Bool) : (if inv then 1 - boxCoord box t i else boxCoord box t i) ∈ Set.Icc (0 : ℝ) 1 := by
          have h := boxCoord_mem_Icc hinv ht i
          cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact h
          · exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
        have hya := hmem wit.a wit.ai; have hy0 := hmem wit.x0 wit.x0i
        have hy1 := hmem wit.x1 wit.x1i; have hy2 := hmem wit.x2 wit.x2i
        have hAnd := eval1_buildK3And hinv hd t
        have hTri := eval1_buildK3Tri hinv hd t
        have hlo_raw := eval1_le_of_allLeB1Scaled 1 (buildK3Tri box wit) 2 (if wit.isT then H else T) t ht hlo
        rw [hTri] at hlo_raw
        push_cast at hlo_raw; rw [one_mul] at hlo_raw
        have hHT_raw := eval2_le_of_allLeB2Diff 1 (mulB1 H T) (mulB1 (buildK3And box wit) (buildK3Tri box wit)) t ht hchk.1
        rw [eval2_mulB1, eval2_mulB1, hAnd, hTri] at hHT_raw
        push_cast at hHT_raw; rw [one_mul] at hHT_raw
        have hSec_raw := eval2_le_of_allLeB2Diff 16 (mulB1 H T)
          (mulB1 (buildK3And box wit) (addB1 (scaleB1 15 (buildK3Tri box wit)) (if wit.isT then H else T))) t ht hchk.2
        rw [eval2_mulB1, eval2_mulB1, eval1_add, eval1_scale, hAnd, hTri] at hSec_raw
        push_cast at hSec_raw
        have hHT : (eval1 H t / (2 : ℝ) ^ box.depth) * (eval1 T t / (2 : ℝ) ^ box.depth) ≤
            (ya * (y0 * y1 * y2)) * ((1 - ya) * triT y0 y1 y2) := by
          rw [div_mul_div_comm, ← sq, div_le_iff₀ hD2]
          have heq : (2 : ℝ) ^ box.depth * (ya * (y0 * y1 * y2)) *
              ((2 : ℝ) ^ box.depth * ((1 - ya) * triT y0 y1 y2)) =
              (ya * (y0 * y1 * y2)) * ((1 - ya) * triT y0 y1 y2) * ((2 : ℝ) ^ box.depth) ^ 2 := by ring
          linarith
        cases hisT : wit.isT
        · simp only [hisT, Bool.false_eq_true, ↓reduceIte] at hlo_raw hSec_raw
          have hlo' : (1 - ya) * triT y0 y1 y2 ≤ 2 * (eval1 T t / (2 : ℝ) ^ box.depth) := by
            rw [← mul_div_assoc, le_div_iff₀ hD]; linarith
          have hsec' : 16 * ((eval1 H t / (2 : ℝ) ^ box.depth) * (eval1 T t / (2 : ℝ) ^ box.depth)) ≤
              (ya * (y0 * y1 * y2)) * (15 * ((1 - ya) * triT y0 y1 y2) + eval1 T t / (2 : ℝ) ^ box.depth) := by
            have hmul : 16 * ((eval1 H t / (2 : ℝ) ^ box.depth) * (eval1 T t / (2 : ℝ) ^ box.depth)) *
                ((2 : ℝ) ^ box.depth) ^ 2 = 16 * (eval1 H t * eval1 T t) := by
              field_simp [hD.ne']
            have hrhs : (ya * (y0 * y1 * y2)) * (15 * ((1 - ya) * triT y0 y1 y2) + eval1 T t / (2 : ℝ) ^ box.depth) *
                ((2 : ℝ) ^ box.depth) ^ 2 =
                (2 : ℝ) ^ box.depth * (ya * (y0 * y1 * y2)) *
                  (15 * ((2 : ℝ) ^ box.depth * ((1 - ya) * triT y0 y1 y2)) + eval1 T t) := by
              field_simp [hD.ne']
            exact le_of_mul_le_mul_right (by rw [hmul, hrhs]; exact hSec_raw) hD2
          exact wgm_secant_floorPay_le hmk hm hw (div_nonneg hH0 hD.le) (div_nonneg hT0 hD.le)
            hya hy0 hy1 hy2 hlo' hHT hsec'
        · simp only [hisT, ↓reduceIte] at hlo_raw hSec_raw
          have hlo' : (1 - ya) * triT y0 y1 y2 ≤ 2 * (eval1 H t / (2 : ℝ) ^ box.depth) := by
            rw [← mul_div_assoc, le_div_iff₀ hD]; linarith
          have hsec' : 16 * ((eval1 H t / (2 : ℝ) ^ box.depth) * (eval1 T t / (2 : ℝ) ^ box.depth)) ≤
              (ya * (y0 * y1 * y2)) * (15 * ((1 - ya) * triT y0 y1 y2) + eval1 H t / (2 : ℝ) ^ box.depth) := by
            have hmul : 16 * ((eval1 H t / (2 : ℝ) ^ box.depth) * (eval1 T t / (2 : ℝ) ^ box.depth)) *
                ((2 : ℝ) ^ box.depth) ^ 2 = 16 * (eval1 H t * eval1 T t) := by
              field_simp [hD.ne']
            have hrhs : (ya * (y0 * y1 * y2)) * (15 * ((1 - ya) * triT y0 y1 y2) + eval1 H t / (2 : ℝ) ^ box.depth) *
                ((2 : ℝ) ^ box.depth) ^ 2 =
                (2 : ℝ) ^ box.depth * (ya * (y0 * y1 * y2)) *
                  (15 * ((2 : ℝ) ^ box.depth * ((1 - ya) * triT y0 y1 y2)) + eval1 H t) := by
              field_simp [hD.ne']
            exact le_of_mul_le_mul_right (by rw [hmul, hrhs]; exact hSec_raw) hD2
          exact wgm_secant_floorPay_le_swap hmk hm hw (div_nonneg hH0 hD.le) (div_nonneg hT0 hD.le)
            hya hy0 hy1 hy2 hlo' hHT hsec'
      · simp [hlo] at hchk
    · simp [hd] at hchk

/-- Master pure-kernel soundness theorem for `CertTree`:
if `checkTree tr rootBox H T = true`, `allNonnegB1 H = true`, and `allNonnegB1 T = true`,
then for ALL `p ∈ [0, 1]^7`, ALL `m = k + 1 ≥ 1`, and ALL `b ∈ [0, 1]`,
`min (b^k * eval1 H p) ((1 - b)^k * eval1 T p) ≤ w_m`. -/
theorem checkTree_sound (tr : CertTree) (H T : B1 7)
    (hchk : checkTree tr rootBox H T = true)
    (hHn : allNonnegB1 H = true) (hTn : allNonnegB1 T = true)
    (p : Fin 7 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {m k : ℕ} (hmk : m = k + 1) (hm : 0 < m) {w : ℝ} {b : I}
    (hw : IsGreatest (groupPairsValues m) w) :
    min ((b : ℝ) ^ k * eval1 H p) ((1 - (b : ℝ)) ^ k * eval1 T p) ≤ w := by
  have h := checkTree_sound_aux tr rootBox H T rootBox_inv hchk p hp hmk hm (b := b) hw
    (eval1_nonneg_of_allNonneg H p hp hHn) (eval1_nonneg_of_allNonneg T p hp hTn)
  simpa [rootBox] using h

end OMA.S_matching_pennies_pairwise_shared_dice.SevenEdgeBern
