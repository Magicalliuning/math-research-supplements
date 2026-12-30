import sos.CertBridge

/-!
# Fast Kernel-Friendly SOS Certificate Engine (`IntTree` + Witness-Verified `KeyTree` + Pure-`Nat` `dotList`)

Provides a 50–100× faster, O(log T)-memory pure-kernel (`decide +kernel`, zero `native_decide`)
verifier for unconditional zero-derivative integer SOS certificates directly on
`Clone2.Physical.omega2`:
1. `IntTree`: fixed-depth binary tree accumulator (O(d) updates instead of O(T) `Array` copying,
   plus O(2^d) pointwise `merge` enabling independent chunk verification).
2. `ValTree`: fixed-depth balanced lookup tree for canonical tags `TagN`.
3. `KeyTree` / `CertTree`: 16-bucket BST (indexed by `4 * x + y`) mapping packed `axesTag`
   keys directly to `(canonIdx, sign)`, verified once via 1-step `applyOrbitWit` witnesses.
4. `FastBlock`: structural-recursion `List ℤ` dot product (`dotList`) and wire-aware `relOrbitN`,
   proved unconditionally sound via `symMom_sos_col_nonneg` and `omega2_le_of_fast_cert`.
-/

noncomputable section
namespace Clone2.SOS.Fast

open Matrix Clone2.Physical Clone2.SOS
open scoped ComplexOrder BigOperators InnerProductSpace

/-! ### 1. Fixed-depth binary tree accumulator `IntTree` and lookup tree `ValTree` -/

inductive IntTree where
  | empty
  | leaf (v : ℤ)
  | node (l r : IntTree)
  deriving DecidableEq

def IntTree.zero : ℕ → IntTree
  | 0 => .leaf 0
  | d + 1 => let z := IntTree.zero d; .node z z

def IntTree.wf : ℕ → IntTree → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | d + 1, .node l r => l.wf d ∧ r.wf d
  | _, _ => False

def IntTree.add : ℕ → ℕ → ℤ → IntTree → IntTree
  | 0, _, c, .empty => .leaf c
  | d + 1, k, c, .empty =>
    if k % 2 == 0 then .node ((IntTree.empty).add d (k / 2) c) .empty
    else .node .empty ((IntTree.empty).add d (k / 2) c)
  | 0, _, c, .leaf v => .leaf (v + c)
  | d + 1, k, c, .node l r =>
    if k % 2 == 0 then .node (l.add d (k / 2) c) r
    else .node l (r.add d (k / 2) c)
  | _, _, _, t => t

def IntTree.merge : IntTree → IntTree → IntTree
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (a + b)
  | .node l1 r1, .node l2 r2 => .node (l1.merge l2) (r1.merge r2)
  | t, _ => t

def IntTree.get : ℕ → ℕ → IntTree → ℤ
  | _, _, .empty => 0
  | 0, _, .leaf v => v
  | d + 1, k, .node l r =>
    if k % 2 == 0 then l.get d (k / 2) else r.get d (k / 2)
  | _, _, _ => 0

def IntTree.l1Skip01 : ℕ → ℕ → ℕ → IntTree → ℤ
  | _, _, _, .empty => 0
  | 0, base, _, .leaf v => if 2 ≤ base then |v| else 0
  | d + 1, base, stride, .node l r =>
    l.l1Skip01 d base (2 * stride) + r.l1Skip01 d (base + stride) (2 * stride)
  | _, _, _, _ => 0

def IntTree.eval (f : ℕ → ℝ) : ℕ → ℕ → ℕ → IntTree → ℝ
  | _, _, _, .empty => 0
  | 0, base, _, .leaf v => (v : ℝ) * f base
  | d + 1, base, stride, .node l r =>
    l.eval f d base (2 * stride) + r.eval f d (base + stride) (2 * stride)
  | _, _, _, _ => 0

theorem IntTree.wf_empty (d : ℕ) : IntTree.empty.wf d := by
  cases d <;> trivial

theorem IntTree.eval_empty (f : ℕ → ℝ) (d base stride : ℕ) :
    IntTree.empty.eval f d base stride = 0 := by
  cases d <;> rfl

theorem IntTree.merge_empty_right (t : IntTree) : t.merge .empty = t := by
  cases t <;> rfl

theorem IntTree.wf_zero (d : ℕ) : (IntTree.zero d).wf d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

theorem IntTree.eval_zero (f : ℕ → ℝ) (d base stride : ℕ) :
    (IntTree.zero d).eval f d base stride = 0 := by
  induction d generalizing base stride with
  | zero => simp [IntTree.zero, IntTree.eval]
  | succ d ih => simp [IntTree.zero, IntTree.eval, ih]

theorem IntTree.wf_add (d k : ℕ) (c : ℤ) (t : IntTree) (ht : t.wf d) :
    (t.add d k c).wf d := by
  induction d generalizing k t with
  | zero =>
    cases t with
    | empty => trivial
    | leaf v => trivial
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | empty =>
      simp only [IntTree.add]
      split_ifs
      · exact ⟨ih (k / 2) .empty (wf_empty d), wf_empty d⟩
      · exact ⟨wf_empty d, ih (k / 2) .empty (wf_empty d)⟩
    | leaf _ => cases ht
    | node l r =>
      simp only [IntTree.add]
      split_ifs
      · exact ⟨ih (k / 2) l ht.1, ht.2⟩
      · exact ⟨ht.1, ih (k / 2) r ht.2⟩

theorem IntTree.eval_add (f : ℕ → ℝ) (d k : ℕ) (c : ℤ) (t : IntTree)
    (ht : t.wf d) (hk : k < 2 ^ d) (base stride : ℕ) :
    (t.add d k c).eval f d base stride =
      t.eval f d base stride + (c : ℝ) * f (base + k * stride) := by
  induction d generalizing k t base stride with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    cases t with
    | empty => simp [IntTree.add, IntTree.eval]
    | leaf v =>
      simp only [IntTree.add, IntTree.eval, Int.cast_add, zero_mul, add_zero]
      ring
    | node _ _ => cases ht
  | succ d ih =>
    have hk2 : k / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    cases t with
    | empty =>
      simp only [IntTree.add]
      by_cases hev : (k % 2 == 0) = true
      · rw [if_pos hev]
        have hmod : k % 2 = 0 := by simpa using hev
        have hkeq : k = 2 * (k / 2) := by omega
        simp only [IntTree.eval]
        rw [ih (k / 2) .empty (wf_empty d) hk2 base (2 * stride)]
        have hidx : base + k / 2 * (2 * stride) = base + k * stride := by
          calc base + k / 2 * (2 * stride) = base + (2 * (k / 2)) * stride := by ring
            _ = base + k * stride := by rw [← hkeq]
        rw [hidx, eval_empty]; ring
      · rw [if_neg hev]
        have hmod : k % 2 = 1 := by
          have : ¬ k % 2 = 0 := by simpa using hev
          omega
        have hkeq : k = 2 * (k / 2) + 1 := by omega
        simp only [IntTree.eval]
        rw [ih (k / 2) .empty (wf_empty d) hk2 (base + stride) (2 * stride)]
        have hidx : base + stride + k / 2 * (2 * stride) = base + k * stride := by
          calc base + stride + k / 2 * (2 * stride)
              = base + (2 * (k / 2) + 1) * stride := by ring
            _ = base + k * stride := by rw [← hkeq]
        rw [hidx, eval_empty]; ring
    | leaf _ => cases ht
    | node l r =>
      simp only [IntTree.add]
      by_cases hev : (k % 2 == 0) = true
      · rw [if_pos hev]
        have hmod : k % 2 = 0 := by simpa using hev
        have hkeq : k = 2 * (k / 2) := by omega
        simp only [IntTree.eval]
        rw [ih (k / 2) l ht.1 hk2 base (2 * stride)]
        have hidx : base + k / 2 * (2 * stride) = base + k * stride := by
          calc base + k / 2 * (2 * stride) = base + (2 * (k / 2)) * stride := by ring
            _ = base + k * stride := by rw [← hkeq]
        rw [hidx]; ring
      · rw [if_neg hev]
        have hmod : k % 2 = 1 := by
          have : ¬ k % 2 = 0 := by simpa using hev
          omega
        have hkeq : k = 2 * (k / 2) + 1 := by omega
        simp only [IntTree.eval]
        rw [ih (k / 2) r ht.2 hk2 (base + stride) (2 * stride)]
        have hidx : base + stride + k / 2 * (2 * stride) = base + k * stride := by
          calc base + stride + k / 2 * (2 * stride)
              = base + (2 * (k / 2) + 1) * stride := by ring
            _ = base + k * stride := by rw [← hkeq]
        rw [hidx]; ring

theorem IntTree.wf_merge (d : ℕ) (t1 t2 : IntTree) (h1 : t1.wf d) (h2 : t2.wf d) :
    (t1.merge t2).wf d := by
  induction d generalizing t1 t2 with
  | zero =>
    cases t1 <;> cases t2 <;> simp_all [IntTree.wf, IntTree.merge]
  | succ d ih =>
    cases t1 <;> cases t2 <;> try (simp [IntTree.wf] at h1 h2)
    · exact h2
    · exact h2
    · exact h1
    · exact ⟨ih _ _ h1.1 h2.1, ih _ _ h1.2 h2.2⟩

theorem IntTree.eval_merge (f : ℕ → ℝ) (d base stride : ℕ) (t1 t2 : IntTree)
    (h1 : t1.wf d) (h2 : t2.wf d) :
    (t1.merge t2).eval f d base stride =
      t1.eval f d base stride + t2.eval f d base stride := by
  induction d generalizing t1 t2 base stride with
  | zero =>
    cases t1 <;> cases t2 <;> try (simp [IntTree.wf] at h1 h2)
    · simp [IntTree.merge, IntTree.eval]
    · simp [IntTree.merge, IntTree.eval]
    · simp [IntTree.merge, IntTree.eval]
    · simp only [IntTree.merge, IntTree.eval, Int.cast_add]; ring
  | succ d ih =>
    cases t1 <;> cases t2 <;> try (simp [IntTree.wf] at h1 h2)
    · simp [IntTree.merge, IntTree.eval]
    · simp [IntTree.merge, IntTree.eval]
    · simp [IntTree.merge, IntTree.eval]
    · simp only [IntTree.merge, IntTree.eval]
      rw [ih _ _ _ _ h1.1 h2.1, ih _ _ _ _ h1.2 h2.2]; ring

theorem IntTree.eval_le_l1 (f : ℕ → ℝ) (B : ℝ)
    (hf : ∀ k, 2 ≤ k → |f k| ≤ B) (d base stride : ℕ) (t : IntTree)
    (ht : t.wf d) (hbase : 2 ≤ base) :
    t.eval f d base stride ≤ (t.l1Skip01 d base stride : ℝ) * B := by
  induction d generalizing base stride t with
  | zero =>
    cases t with
    | empty => simp [IntTree.eval, IntTree.l1Skip01]
    | leaf v =>
      simp only [IntTree.eval, IntTree.l1Skip01, hbase, ↓reduceIte, Int.cast_abs]
      calc (v : ℝ) * f base ≤ |(v : ℝ) * f base| := le_abs_self _
        _ = |(v : ℝ)| * |f base| := abs_mul _ _
        _ ≤ |(v : ℝ)| * B := mul_le_mul_of_nonneg_left (hf base hbase) (abs_nonneg _)
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | empty => simp [IntTree.eval, IntTree.l1Skip01]
    | leaf _ => cases ht
    | node l r =>
      simp only [IntTree.eval, IntTree.l1Skip01, Int.cast_add, add_mul]
      exact add_le_add (ih base (2 * stride) l ht.1 hbase)
        (ih (base + stride) (2 * stride) r ht.2 (by omega))

theorem IntTree.eval_le_max_add_l1 (f : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d) (t : IntTree) (ht : t.wf d)
    (hf0 : 0 ≤ f 0) (hf1 : 0 ≤ f 1) (hf : ∀ k, 2 ≤ k → |f k| ≤ f 0 + f 1) :
    t.eval f d 0 1 ≤
      ((max (t.get d 0) (t.get d 1) + t.l1Skip01 d 0 1 : ℤ) : ℝ) * (f 0 + f 1) := by
  have hdecomp : ∀ (m : ℕ) (base stride : ℕ) (tr : IntTree),
      tr.wf m → (base = 0 ∨ base = 1) → 2 ≤ stride →
      tr.eval f m base stride - (tr.get m 0 : ℝ) * f base ≤
        (tr.l1Skip01 m base stride : ℝ) * (f 0 + f 1) := by
    intro m; induction m with
    | zero =>
      intro base stride tr htr hbase _
      cases tr with
      | empty => simp [IntTree.eval, IntTree.get, IntTree.l1Skip01]
      | leaf v =>
        have hnot : ¬ 2 ≤ base := by omega
        simp [IntTree.eval, IntTree.get, IntTree.l1Skip01, hnot]
      | node _ _ => cases htr
    | succ m ih =>
      intro base stride tr htr hbase hstr
      cases tr with
      | empty => simp [IntTree.eval, IntTree.get, IntTree.l1Skip01]
      | leaf _ => cases htr
      | node l r =>
        have hl := ih base (2 * stride) l htr.1 hbase (by omega)
        have hr := IntTree.eval_le_l1 f (f 0 + f 1) hf m (base + stride) (2 * stride) r htr.2 (by omega)
        simp only [IntTree.eval, IntTree.get, IntTree.l1Skip01, Nat.zero_mod, beq_self_eq_true,
          ↓reduceIte, Nat.zero_div, Int.cast_add, add_mul]
        linarith
  cases d with
  | zero => omega
  | succ d' =>
    cases t with
    | empty => simp [IntTree.eval, IntTree.get, IntTree.l1Skip01]
    | leaf _ => cases ht
    | node l r =>
      have hl := hdecomp d' 0 2 l ht.1 (Or.inl rfl) (by omega)
      have hr := hdecomp d' 1 2 r ht.2 (Or.inr rfl) (by omega)
      set a := l.get d' 0
      set b := r.get d' 0
      have ha_le : (a : ℝ) ≤ (max a b : ℤ) := by exact_mod_cast le_max_left a b
      have hb_le : (b : ℝ) ≤ (max a b : ℤ) := by exact_mod_cast le_max_right a b
      have hab : (a : ℝ) * f 0 + (b : ℝ) * f 1 ≤ ((max a b : ℤ) : ℝ) * (f 0 + f 1) := by
        nlinarith
      have h1d : (1 : ℕ) / 2 = 0 := by decide
      simp only [IntTree.eval, IntTree.get, IntTree.l1Skip01, Nat.zero_mod, beq_self_eq_true,
        ↓reduceIte, Nat.one_mod, Nat.reduceBEq, Bool.false_eq_true, h1d,
        zero_add, Int.cast_add, add_mul]
      linarith

/-! ### 2. Balanced lookup tree `ValTree` for canonical tags -/

abbrev TagN := ℕ × ℕ × List ℕ × List ℕ

inductive ValTree (α : Type) where
  | leaf (v : α)
  | node (l r : ValTree α)
  deriving DecidableEq

def ValTree.get {α : Type} [Inhabited α] : ℕ → ℕ → ValTree α → α
  | 0, _, .leaf v => v
  | d + 1, k, .node l r =>
    if k % 2 == 0 then l.get d (k / 2) else r.get d (k / 2)
  | _, _, _ => default

def evalTagN {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (t : TagN) : ℝ :=
  if h : t.1 < 4 ∧ t.2.1 < 4 then
    symMom U V ψ ⟨t.1, h.1⟩ ⟨t.2.1, h.2⟩ t.2.2.1 t.2.2.2
  else 0

/-! ### 3. Pure-`Nat` Pauli-word primitives & exact bridges to `Symmetry.lean` -/

def perm3N : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 1 => 1 | 1, 2 => 3 | 1, 3 => 2
  | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 3
  | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 1
  | 4, 1 => 3 | 4, 2 => 1 | 4, 3 => 2
  | _, 1 => 3 | _, 2 => 2 | _, 3 => 1
  | _, _ => 0

def relabelLN (p q l : ℕ) : ℕ :=
  16 * (l / 16) + 4 * perm3N p ((l % 16) / 4) + perm3N q (l % 4)

def relabelWN (p q : ℕ) : List ℕ → List ℕ
  | [] => []
  | l :: ls => relabelLN p q l :: relabelWN p q ls

def chargeWN : List ℕ → ℕ
  | [] => 0
  | l :: ls => (l % 16) ^^^ chargeWN ls

def pSign1N (i j : ℕ) : ℤ :=
  if i == 0 || j == 0 || i == j then 1 else -1

def sign16N (m n : ℕ) : ℤ :=
  pSign1N (m / 4) (n / 4) * pSign1N (m % 4) (n % 4)

def joinConsN (u : ℕ) : List ℕ → List ℕ
  | [] => [u]
  | v :: vs =>
    if u / 16 == v / 16 then
      let p := (u % 16) ^^^ (v % 16)
      if p == 0 then vs else (16 * (u / 16) + p) :: vs
    else u :: v :: vs

def joinWN : List ℕ → List ℕ → List ℕ
  | [], b => b
  | u :: us, b => joinConsN u (joinWN us b)

def swap4N : ℕ → ℕ | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
def pswap4N : ℕ → ℕ | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0

def copySwapWN : List ℕ → List ℕ
  | [] => []
  | l :: ls => (16 * swap4N ((l / 16) % 4) + 4 * (l % 4) + ((l % 16) / 4)) :: copySwapWN ls

def playerSwapWN : List ℕ → List ℕ
  | [] => []
  | l :: ls => (16 * pswap4N ((l / 16) % 4) + (l % 16)) :: playerSwapWN ls

def stripBN (x y : ℕ) (a b : List ℕ) : List ℕ × List ℕ × ℤ :=
  let a1 := match a with | l :: ls => if l / 16 == x then ls else a | [] => []
  let b1 := match b.reverse with | l :: ls => if l / 16 == y then ls.reverse else b | [] => []
  let (a2, s1) := match a1.reverse with
    | l :: ls => if l / 16 == y then (ls.reverse, sign16N (l % 16) (chargeWN b1)) else (a1, 1)
    | [] => ([], 1)
  let (b2, s2) := match b1 with
    | l :: ls => if l / 16 == x then (ls, sign16N (chargeWN a2) (l % 16)) else (b1, 1)
    | [] => ([], 1)
  (a2, b2, s1 * s2)

def scanAxis (a0 b0 v : ℕ) : ℕ × ℕ :=
  if v == 0 then (a0, b0)
  else if a0 == 0 then (v, b0)
  else if v != a0 && b0 == 0 then (a0, v)
  else (a0, b0)

def scanBoth (s : (ℕ × ℕ) × (ℕ × ℕ)) : List ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | [] => s
  | l :: ls =>
    let m := l % 16
    scanBoth (scanAxis s.1.1 s.1.2 (m / 4), scanAxis s.2.1 s.2.2 (m % 4)) ls

def permForPairN : ℕ → ℕ → ℕ
  | 1, 3 => 1 | 2, 0 => 2 | 2, 1 => 2 | 2, 3 => 4 | 3, 0 => 5 | 3, 1 => 3 | 3, 2 => 5 | _, _ => 0

def axesPermN (a b : List ℕ) : ℕ × ℕ :=
  let s := scanBoth (scanBoth ((0, 0), (0, 0)) a) b
  (permForPairN s.1.1 s.1.2, permForPairN s.2.1 s.2.2)

/-! Exact correspondence lemmas linking pure-`Nat` primitives to `Symmetry.lean` / `CertBridge.lean`. -/

theorem perm3N_eq (p : Fin 6) (i : Fin 4) : perm3N p.val i.val = (perm3 p i).val := by
  revert p i; decide

theorem relabelLN_eq (p q : Fin 6) (l : ℕ) :
    relabelLN p.val q.val l = relabelLetter p q l := by
  unfold relabelLN relabelLetter relabelMask letterMask slot0 slot1
  have h1 : perm3N p.val ((l % 16) / 4) = (perm3 p ⟨(l % 16) / 4, by omega⟩).val :=
    perm3N_eq p ⟨(l % 16) / 4, by omega⟩
  have h2 : perm3N q.val (l % 4) = (perm3 q ⟨(l % 16) % 4, by omega⟩).val := by
    have : l % 4 = (l % 16) % 4 := by omega
    rw [this]; exact perm3N_eq q ⟨(l % 16) % 4, by omega⟩
  simp only [h1, h2]
  omega

theorem relabelWN_eq (p q : Fin 6) (w : List ℕ) :
    relabelWN p.val q.val w = relabelW p q w := by
  induction w with
  | nil => rfl
  | cons l ls ih => simp [relabelWN, relabelW, relabelLN_eq, ih]

theorem chargeWN_eq (w : List ℕ) : chargeWN w = (chargeW w).val := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    simp only [chargeWN, chargeW, letterMask, ih]
    have hxor : ∀ a b : Fin 16, (xor16 a b).val = a.val ^^^ b.val := by decide
    exact (hxor ⟨l % 16, Nat.mod_lt _ (by decide)⟩ (chargeW ls)).symm

theorem sign16N_eq (m n : Fin 16) : sign16N m.val n.val = sign16 m n := by
  revert m n; decide

theorem joinWN_eq (a b : List ℕ) : joinWN a b = joinW a b := by
  induction a with
  | nil => rfl
  | cons u us ih =>
    simp only [joinWN, joinW, ih]
    cases h : joinW us b with
    | nil => rfl
    | cons v vs =>
      simp only [joinConsN, joinCons]
      split_ifs <;> simp_all

theorem swap4N_eq (x : Fin 4) : swap4N x.val = (swapFin4 x).val := by
  fin_cases x <;> decide

theorem pswap4N_eq (x : Fin 4) : pswap4N x.val = (pswapFin4 x).val := by
  fin_cases x <;> decide

theorem copySwapWN_eq (w : List ℕ) : copySwapWN w = copySwapW w := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    simp only [copySwapWN, copySwapW, copySwapLetter, swapMask, letterChal, letterMask,
      slot0, slot1, List.map_cons, ih]
    have hx : swap4N ((l / 16) % 4) = (swapFin4 ⟨(l / 16) % 4, by omega⟩).val :=
      swap4N_eq ⟨(l / 16) % 4, by omega⟩
    have hm : l % 4 = (l % 16) % 4 := by omega
    rw [hx, hm]
    congr 1; omega

theorem playerSwapWN_eq (w : List ℕ) : playerSwapWN w = playerSwapW w := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    simp only [playerSwapWN, playerSwapW, playerSwapLetter, letterChal, List.map_cons, ih]
    have hx : pswap4N ((l / 16) % 4) = (pswapFin4 ⟨(l / 16) % 4, by omega⟩).val :=
      pswap4N_eq ⟨(l / 16) % 4, by omega⟩
    rw [hx]

theorem stripBN_eq (x y : Fin 4) (a b : List ℕ) :
    stripBN x.val y.val a b = stripBoundary x y a b := by
  have h1 : (match a with | l :: ls => if l / 16 == x.val then ls else a | [] => []) =
      stripHeadA x a := by
    unfold stripHeadA; cases a <;> simp
  have h2 : (match b.reverse with | l :: ls => if l / 16 == y.val then ls.reverse else b | [] => []) =
      stripLastB y b := by
    unfold stripLastB; cases b.reverse <;> simp
  have h3 : ∀ (a1 b1 : List ℕ),
      (match a1.reverse with
        | l :: ls => if l / 16 == y.val then (ls.reverse, sign16N (l % 16) (chargeWN b1)) else (a1, 1)
        | [] => ([], 1)) = stripLastA y a1 b1 := by
    intro a1 b1; unfold stripLastA
    cases a1.reverse with
    | nil => rfl
    | cons l ls =>
      simp only [beq_iff_eq, chargeWN_eq]
      split_ifs
      · congr 1; exact sign16N_eq (letterMask l) (chargeW b1)
      · rfl
  have h4 : ∀ (a2 b1 : List ℕ),
      (match b1 with
        | l :: ls => if l / 16 == x.val then (ls, sign16N (chargeWN a2) (l % 16)) else (b1, 1)
        | [] => ([], 1)) = stripHeadB x a2 b1 := by
    intro a2 b1; unfold stripHeadB
    cases b1 with
    | nil => rfl
    | cons l ls =>
      simp only [beq_iff_eq, chargeWN_eq]
      split_ifs
      · congr 1; exact sign16N_eq (chargeW a2) (letterMask l)
      · rfl
  unfold stripBN stripBoundary
  dsimp only
  rw [h1, h2, h3, h4]

/-! ### 4. Injective word packing (`packWord`, `packAB`) and witness-verified `KeyTree` -/

def packWord : List ℕ → ℕ
  | [] => 0
  | l :: ls => packWord ls * 64 + l

def packAB (a b : List ℕ) : ℕ :=
  packWord a * 16777216 + packWord b

def wordBounded (w : List ℕ) : Bool :=
  w.all (fun l => 0 < l && l < 64)

theorem packWord_lt (w : List ℕ) (hb : wordBounded w = true) :
    packWord w < 64 ^ w.length := by
  induction w with
  | nil => simp [packWord]
  | cons l ls ih =>
    simp only [wordBounded, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hls := ih hb.2
    simp only [packWord, List.length_cons, pow_succ]
    omega

theorem packWord_eq_zero_iff (w : List ℕ) (hb : wordBounded w = true) :
    packWord w = 0 ↔ w = [] := by
  cases w with
  | nil => simp [packWord]
  | cons l ls =>
    simp only [wordBounded, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [packWord, List.cons_ne_nil, iff_false]
    omega

theorem packWord_injective {w1 w2 : List ℕ}
    (h1 : wordBounded w1 = true) (h2 : wordBounded w2 = true)
    (heq : packWord w1 = packWord w2) : w1 = w2 := by
  induction w1 generalizing w2 with
  | nil =>
    have : packWord w2 = 0 := by simpa [packWord] using heq.symm
    exact ((packWord_eq_zero_iff w2 h2).mp this).symm
  | cons l1 ls1 ih =>
    simp only [wordBounded, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h1
    cases w2 with
    | nil => simp only [packWord] at heq; omega
    | cons l2 ls2 =>
      simp only [wordBounded, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h2
      simp only [packWord] at heq
      have hl : l1 = l2 := by omega
      have hls : packWord ls1 = packWord ls2 := by omega
      rw [hl, ih h1.2 h2.2 hls]

theorem packAB_injective {a1 b1 a2 b2 : List ℕ}
    (ha1 : wordBounded a1 = true) (hb1 : wordBounded b1 = true) (hl1 : b1.length ≤ 4)
    (ha2 : wordBounded a2 = true) (hb2 : wordBounded b2 = true) (hl2 : b2.length ≤ 4)
    (heq : packAB a1 b1 = packAB a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have h1 : packWord b1 < 16777216 :=
    (packWord_lt b1 hb1).trans_le (Nat.pow_le_pow_right (by decide) hl1)
  have h2 : packWord b2 < 16777216 :=
    (packWord_lt b2 hb2).trans_le (Nat.pow_le_pow_right (by decide) hl2)
  unfold packAB at heq
  have ha : packWord a1 = packWord a2 := by omega
  have hb : packWord b1 = packWord b2 := by omega
  exact ⟨packWord_injective ha1 ha2 ha, packWord_injective hb1 hb2 hb⟩

theorem wordBounded_of_validA {w : List ℕ} (h : validWordA w = true) : wordBounded w = true := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    simp only [validWordA, validLetterA, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [wordBounded, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, ih h.2⟩

theorem wordBounded_of_validB {w : List ℕ} (h : validWordB w = true) : wordBounded w = true := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    simp only [validWordB, validLetterB, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [wordBounded, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, ih h.2⟩

/-- 1-step orbit witness application: `wcode = 36 * sw + 6 * p + q`. -/
def applyOrbitWit (wcode x y : ℕ) (a b : List ℕ) : TagN × ℤ :=
  let sw := wcode / 36
  let p := (wcode / 6) % 6
  let q := wcode % 6
  let flip := sign16N (chargeWN a) (chargeWN b)
  let (x1, y1, a1, b1, s1) :=
    match sw with
    | 0 => (x, y, a, b, (1 : ℤ))
    | 1 => (y, x, a.reverse, b.reverse, flip)
    | 2 => (swap4N x, swap4N y, copySwapWN a, copySwapWN b, 1)
    | 3 => (swap4N y, swap4N x, (copySwapWN a).reverse, (copySwapWN b).reverse, flip)
    | 4 => (pswap4N x, pswap4N y, playerSwapWN b, playerSwapWN a, flip)
    | 5 => (pswap4N y, pswap4N x, (playerSwapWN b).reverse, (playerSwapWN a).reverse, 1)
    | 6 => (swap4N (pswap4N x), swap4N (pswap4N y),
            copySwapWN (playerSwapWN b), copySwapWN (playerSwapWN a), flip)
    | _ => (swap4N (pswap4N y), swap4N (pswap4N x),
            (copySwapWN (playerSwapWN b)).reverse, (copySwapWN (playerSwapWN a)).reverse, 1)
  ((x1, y1, relabelWN p q a1, relabelWN p q b1), s1)

private theorem chargeW_copySwapW (w : List ℕ) : chargeW (copySwapW w) = swapMask (chargeW w) := by
  induction w with
  | nil => decide
  | cons l ls ih =>
    change chargeW (copySwapLetter l :: copySwapW ls) = swapMask (xor16 (letterMask l) (chargeW ls))
    simp only [chargeW, ih]
    have hsm : letterMask (copySwapLetter l) = swapMask (letterMask l) := by
      ext; simp only [letterMask, copySwapLetter]
      have hlt := (swapMask ⟨l % 16, Nat.mod_lt _ (by decide)⟩).isLt
      omega
    rw [hsm]
    have hxor : ∀ a b : Fin 16, xor16 (swapMask a) (swapMask b) = swapMask (xor16 a b) := by decide
    exact hxor _ _

private theorem chargeW_playerSwapW (w : List ℕ) : chargeW (playerSwapW w) = chargeW w := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    change chargeW (playerSwapLetter l :: playerSwapW ls) = _
    simp only [chargeW, ih]
    have hlm : letterMask (playerSwapLetter l) = letterMask l := by
      ext; simp only [letterMask, playerSwapLetter]; omega
    rw [hlm]

private theorem sign16_swapMask (a b : Fin 16) : sign16 (swapMask a) (swapMask b) = sign16 a b := by
  revert a b; decide

private theorem sign16_comm_fast (a b : Fin 16) : sign16 a b = sign16 b a := by
  revert a b; decide

private theorem sign16_sq_fast (a b : Fin 16) : ((sign16 a b : ℤ) : ℝ) * ((sign16 a b : ℤ) : ℝ) = 1 := by
  have h : sign16 a b * sign16 a b = 1 := by revert a b; decide
  exact_mod_cast h

theorem symMom_eq_applyOrbitWit {dA dB : ℕ}
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (wcode : ℕ) (x y : Fin 4) (a b : List ℕ) :
    let res := applyOrbitWit wcode x.val y.val a b
    symMom U V ψ x y a b = (res.2 : ℝ) * evalTagN U V ψ res.1 := by
  dsimp only [applyOrbitWit]
  set p : Fin 6 := ⟨(wcode / 6) % 6, Nat.mod_lt _ (by decide)⟩
  set q : Fin 6 := ⟨wcode % 6, Nat.mod_lt _ (by decide)⟩
  have hflip : sign16N (chargeWN a) (chargeWN b) = sign16 (chargeW a) (chargeW b) := by
    rw [chargeWN_eq, chargeWN_eq, sign16N_eq]
  have hbase : ∀ (x1 y1 : Fin 4) (a1 b1 : List ℕ),
      evalTagN U V ψ (x1.val, y1.val, relabelWN p.val q.val a1, relabelWN p.val q.val b1) =
        symMom U V ψ x1 y1 a1 b1 := by
    intro x1 y1 a1 b1
    unfold evalTagN
    rw [dif_pos ⟨x1.isLt, y1.isLt⟩, relabelWN_eq p q a1, relabelWN_eq p q b1, symMom_relabel]
  rcases hsw : wcode / 36 with _ | _ | _ | _ | _ | _ | _ | n <;> simp only []
  · rw [hbase x y a b]; simp
  · rw [hbase y x a.reverse b.reverse, hflip, symMom_rev, ← mul_assoc, sign16_sq_fast, one_mul]
  · rw [swap4N_eq x, swap4N_eq y, copySwapWN_eq, copySwapWN_eq,
        hbase (swapFin4 x) (swapFin4 y) (copySwapW a) (copySwapW b), symMom_copySwap]
    simp
  · rw [swap4N_eq x, swap4N_eq y, copySwapWN_eq, copySwapWN_eq,
        hbase (swapFin4 y) (swapFin4 x) (copySwapW a).reverse (copySwapW b).reverse, hflip,
        symMom_rev, chargeW_copySwapW, chargeW_copySwapW, sign16_swapMask, symMom_copySwap,
        ← mul_assoc, sign16_sq_fast, one_mul]
  · rw [pswap4N_eq x, pswap4N_eq y, playerSwapWN_eq, playerSwapWN_eq,
        hbase (pswapFin4 x) (pswapFin4 y) (playerSwapW b) (playerSwapW a), hflip,
        symMom_playerSwap, ← mul_assoc, sign16_sq_fast, one_mul]
  · rw [pswap4N_eq x, pswap4N_eq y, playerSwapWN_eq, playerSwapWN_eq,
        hbase (pswapFin4 y) (pswapFin4 x) (playerSwapW b).reverse (playerSwapW a).reverse,
        symMom_rev, chargeW_playerSwapW, chargeW_playerSwapW, sign16_comm_fast,
        symMom_playerSwap, Int.cast_one, one_mul, ← mul_assoc, sign16_sq_fast, one_mul]
  · rw [pswap4N_eq x, pswap4N_eq y, swap4N_eq (pswapFin4 x), swap4N_eq (pswapFin4 y),
        playerSwapWN_eq, playerSwapWN_eq, copySwapWN_eq, copySwapWN_eq,
        hbase (swapFin4 (pswapFin4 x)) (swapFin4 (pswapFin4 y))
          (copySwapW (playerSwapW b)) (copySwapW (playerSwapW a)), hflip,
        symMom_copySwap, symMom_playerSwap, ← mul_assoc, sign16_sq_fast, one_mul]
  · rw [pswap4N_eq x, pswap4N_eq y, swap4N_eq (pswapFin4 x), swap4N_eq (pswapFin4 y),
        playerSwapWN_eq, playerSwapWN_eq, copySwapWN_eq, copySwapWN_eq,
        hbase (swapFin4 (pswapFin4 y)) (swapFin4 (pswapFin4 x))
          (copySwapW (playerSwapW b)).reverse (copySwapW (playerSwapW a)).reverse,
        symMom_rev, chargeW_copySwapW, chargeW_copySwapW, sign16_swapMask,
        chargeW_playerSwapW, chargeW_playerSwapW, sign16_comm_fast,
        symMom_copySwap, symMom_playerSwap, Int.cast_one, one_mul, ← mul_assoc, sign16_sq_fast, one_mul]

/-! ### 5. Witness-verified 16-bucket `KeyTree` (`CertTree`) -/

inductive KeyTree where
  | empty
  | node (key cidx : ℕ) (sgn : ℤ) (l r : KeyTree)
  deriving DecidableEq

def KeyTree.find (target : ℕ) : KeyTree → Option (ℕ × ℤ)
  | .empty => none
  | .node k cidx sgn l r =>
    if target == k then some (cidx, sgn)
    else if target < k then l.find target
    else r.find target

inductive CertTree where
  | empty
  | node (a b : List ℕ) (cidx : ℕ) (sgn : ℤ) (wcode : ℕ) (l r : CertTree)

def CertTree.toKeyTree : CertTree → KeyTree
  | .empty => .empty
  | .node a b cidx sgn _ l r => .node (packAB a b) cidx sgn l.toKeyTree r.toKeyTree

def antiZeroN (x y : ℕ) (a b : List ℕ) : Bool :=
  if h : x < 4 ∧ y < 4 then
    let xf : Fin 4 := ⟨x, h.1⟩
    (x == y) && ((a.isEmpty && ((chargeWN b &&& allowedA xf) != 0)) ||
                 (b.isEmpty && ((chargeWN a &&& allowedB xf) != 0)))
  else false

def checkCertTree (x y d : ℕ) (tagVT : ValTree TagN) : CertTree → Bool
  | .empty => true
  | .node a b cidx sgn wcode l r =>
    validWordA a && validWordB b && (b.length ≤ 4) && (cidx < 2 ^ d) &&
    (if sgn == 0 then
      antiZeroN x y a b || (applyOrbitWit wcode x y a b == ((x, y, a, b), -1))
    else
      (sgn == 1 || sgn == -1) &&
      (applyOrbitWit wcode x y a b == (tagVT.get d cidx, sgn))) &&
    checkCertTree x y d tagVT l && checkCertTree x y d tagVT r

theorem keyTree_find_sound {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB))
    (x y : Fin 4) (d : ℕ) (tagVT : ValTree TagN) (ct : CertTree)
    (hchk : checkCertTree x.val y.val d tagVT ct = true)
    (a b : List ℕ) (ha : validWordA a = true) (hb : validWordB b = true) (hbl : b.length ≤ 4)
    {cidx : ℕ} {sgn : ℤ}
    (hfind : ct.toKeyTree.find (packAB a b) = some (cidx, sgn)) :
    cidx < 2 ^ d ∧
    symMom U V ψ x y a b = (sgn : ℝ) * evalTagN U V ψ (tagVT.get d cidx) := by
  induction ct with
  | empty => simp [CertTree.toKeyTree, KeyTree.find] at hfind
  | node an bn ci sg wc l r ihl ihr =>
    simp only [checkCertTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨han, hbn⟩, hbnl⟩, hci⟩, hwit⟩, hl_chk⟩, hr_chk⟩ := hchk
    simp only [CertTree.toKeyTree, KeyTree.find] at hfind
    by_cases heq : (packAB a b == packAB an bn) = true
    · rw [if_pos heq] at hfind
      simp only [Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl⟩
      have hpk : packAB a b = packAB an bn := by simpa using heq
      obtain ⟨rfl, rfl⟩ := packAB_injective (wordBounded_of_validA ha) (wordBounded_of_validB hb) hbl
        (wordBounded_of_validA han) (wordBounded_of_validB hbn) hbnl hpk
      refine ⟨hci, ?_⟩
      by_cases hsg0 : (sg == 0) = true
      · rw [if_pos hsg0] at hwit
        have hsg : sg = 0 := by simpa using hsg0
        subst hsg
        simp only [Int.cast_zero, zero_mul]
        rw [Bool.or_eq_true] at hwit
        rcases hwit with hanti | hneg
        · unfold antiZeroN at hanti
          rw [dif_pos ⟨x.isLt, y.isLt⟩] at hanti
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
            chargeWN_eq] at hanti
          have hxy : x = y := Fin.ext hanti.1
          subst hxy
          rcases hanti.2 with ⟨ha0, hne⟩ | ⟨hb0, hne⟩
          · cases a with
            | nil => exact symMom_zero_of_antiA hU hV ψ x b hne
            | cons _ _ => simp at ha0
          · cases b with
            | nil => exact symMom_zero_of_antiB hU hV ψ x a hne
            | cons _ _ => simp at hb0
        · have heq_w : applyOrbitWit wc x.val y.val a b = ((x.val, y.val, a, b), -1) := by
            simpa using hneg
          have hmom := symMom_eq_applyOrbitWit U V ψ wc x y a b
          rw [heq_w] at hmom
          dsimp only at hmom
          unfold evalTagN at hmom
          rw [dif_pos ⟨x.isLt, y.isLt⟩] at hmom
          simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hmom
          linarith
      · rw [if_neg hsg0] at hwit
        rw [Bool.and_eq_true] at hwit
        have heq_w : applyOrbitWit wc x.val y.val a b = (tagVT.get d ci, sg) := by
          simpa using hwit.2
        have hmom := symMom_eq_applyOrbitWit U V ψ wc x y a b
        rw [heq_w] at hmom
        exact hmom
    · rw [if_neg heq] at hfind
      split_ifs at hfind
      · exact ihl hl_chk hfind
      · exact ihr hr_chk hfind

/-! ### 6. Fast `List ℤ` dot product and wire-aware `relOrbitN` -/

def dotList : List ℤ → List ℤ → ℤ → ℤ
  | a :: as, b :: bs, acc => dotList as bs (acc + a * b)
  | _, _, acc => acc

theorem dotList_acc (u v : List ℤ) (acc : ℤ) :
    dotList u v acc = acc + dotList u v 0 := by
  induction u generalizing v acc with
  | nil => simp [dotList]
  | cons a as ih =>
    cases v with
    | nil => simp [dotList]
    | cons b bs =>
      simp only [dotList, zero_add]
      rw [ih bs (acc + a * b), ih bs (a * b)]; ring

theorem dotList_eq_sum {rank : ℕ} (u v : List ℤ) (hu : u.length = rank) (hv : v.length = rank) :
    (dotList u v 0 : ℝ) =
      ∑ c : Fin rank, ((u.getD c.val 0 : ℤ) : ℝ) * ((v.getD c.val 0 : ℤ) : ℝ) := by
  induction rank generalizing u v with
  | zero => cases u <;> cases v <;> simp_all [dotList]
  | succ r ih =>
    cases u with
    | nil => simp at hu
    | cons a as =>
      cases v with
      | nil => simp at hv
      | cons b bs =>
        simp only [dotList, zero_add, dotList_acc as bs (a * b), Int.cast_add, Int.cast_mul]
        rw [Fin.sum_univ_succ]
        simp only [List.getD_eq_getElem?_getD, Fin.val_zero, List.getElem?_cons_zero, Option.getD_some,
          Fin.val_succ, List.getElem?_cons_succ]
        congr 1
        exact ih as bs (by simpa using hu) (by simpa using hv)

def correlFastN (f1 f2 p : ℕ) : ℤ :=
  if h : f1 < 4 ∧ f2 < 4 ∧ p < 6 then
    correlFast ⟨f1, h.1⟩ ⟨f2, h.2.1⟩ ⟨p, h.2.2⟩
  else 0

def addOrbN (k : List ℕ × List ℕ) (w : ℤ) : List ((List ℕ × List ℕ) × ℤ) → List ((List ℕ × List ℕ) × ℤ)
  | [] => [(k, w)]
  | (k', w') :: rest => if k == k' then (k', w' + w) :: rest else (k', w') :: addOrbN k w rest

def wire0Unused (w : List ℕ) : Bool := w.all (fun l => (l % 16) / 4 == 0)
def wire1Unused (w : List ℕ) : Bool := w.all (fun l => l % 4 == 0)

def correlSumN (f1 f2 : ℕ) : ℤ :=
  correlFastN f1 f2 0 + correlFastN f1 f2 1 + correlFastN f1 f2 2 +
  correlFastN f1 f2 3 + correlFastN f1 f2 4 + correlFastN f1 f2 5

def relOrbitN (f1 f2 g1 g2 : ℕ) (aj bj : List ℕ) : List ((List ℕ × List ℕ) × ℤ) :=
  let u0 := wire0Unused aj && wire0Unused bj
  let u1 := wire1Unused aj && wire1Unused bj
  if u0 && u1 then
    let w := correlSumN f1 f2 * correlSumN g1 g2
    if w == 0 then [] else [((aj, bj), w)]
  else if u0 then
    let sp := correlSumN f1 f2
    if sp == 0 then [] else
    ([0, 1, 2, 3, 4, 5] : List ℕ).foldl (fun acc q =>
      let w := sp * correlFastN g1 g2 q
      if w == 0 then acc else addOrbN (relabelWN 0 q aj, relabelWN 0 q bj) w acc) []
  else if u1 then
    let sq := correlSumN g1 g2
    if sq == 0 then [] else
    ([0, 1, 2, 3, 4, 5] : List ℕ).foldl (fun acc p =>
      let w := correlFastN f1 f2 p * sq
      if w == 0 then acc else addOrbN (relabelWN p 0 aj, relabelWN p 0 bj) w acc) []
  else
    ([0, 1, 2, 3, 4, 5] : List ℕ).foldl (fun acc p =>
      let wp := correlFastN f1 f2 p
      if wp == 0 then acc else
      ([0, 1, 2, 3, 4, 5] : List ℕ).foldl (fun acc2 q =>
        let w := wp * correlFastN g1 g2 q
        if w == 0 then acc2 else addOrbN (relabelWN p q aj, relabelWN p q bj) w acc2) acc) []

private theorem relabelWN_p_indep {w : List ℕ} (hu : wire0Unused w = true) (p q : ℕ) :
    relabelWN p q w = relabelWN 0 q w := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    simp only [wire0Unused, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hu
    simp only [relabelWN, relabelLN, hu.1, perm3N, ih hu.2]

private theorem relabelWN_q_indep {w : List ℕ} (hu : wire1Unused w = true) (p q : ℕ) :
    relabelWN p q w = relabelWN p 0 w := by
  induction w with
  | nil => rfl
  | cons l ls ih =>
    simp only [wire1Unused, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hu
    simp only [relabelWN, relabelLN, hu.1, perm3N, ih hu.2]

private theorem eval_addOrbN (F : List ℕ × List ℕ → ℝ) (k : List ℕ × List ℕ) (w : ℤ)
    (l : List ((List ℕ × List ℕ) × ℤ)) :
    ((addOrbN k w l).map fun e => (e.2 : ℝ) * F e.1).sum =
      (l.map fun e => (e.2 : ℝ) * F e.1).sum + (w : ℝ) * F k := by
  induction l with
  | nil => simp [addOrbN]
  | cons e rest ih =>
    rcases e with ⟨k', w'⟩
    simp only [addOrbN]
    by_cases hk : (k == k') = true
    · rw [if_pos hk]
      have hkeq : k = k' := by simpa using hk
      subst hkeq; simp only [List.map_cons, List.sum_cons, Int.cast_add]; ring
    · rw [if_neg hk]; simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem sum_fin6_eq (g : Fin 6 → ℝ) :
    ∑ p : Fin 6, g p = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
  rw [Fin.sum_univ_six]

private theorem foldl_six_sum {α : Type*} (step : α → ℕ → α) (eval : α → ℝ) (g : Fin 6 → ℝ)
    (hstep : ∀ (k : Fin 6) (acc : α), eval (step acc k.val) = eval acc + g k) (init : α) :
    eval (([0, 1, 2, 3, 4, 5] : List ℕ).foldl step init) = eval init + ∑ k : Fin 6, g k := by
  simp only [List.foldl_cons, List.foldl_nil]
  rw [show (5 : ℕ) = (5 : Fin 6).val from rfl, hstep 5,
      show (4 : ℕ) = (4 : Fin 6).val from rfl, hstep 4,
      show (3 : ℕ) = (3 : Fin 6).val from rfl, hstep 3,
      show (2 : ℕ) = (2 : Fin 6).val from rfl, hstep 2,
      show (1 : ℕ) = (1 : Fin 6).val from rfl, hstep 1,
      show (0 : ℕ) = (0 : Fin 6).val from rfl, hstep 0, sum_fin6_eq]; ring

private theorem foldl_six_inv {α : Type*} (step : α → ℕ → α) (P : α → Prop)
    (hstep : ∀ (k : Fin 6) (acc : α), P acc → P (step acc k.val)) (init : α) (h0 : P init) :
    P (([0, 1, 2, 3, 4, 5] : List ℕ).foldl step init) := by
  simp only [List.foldl_cons, List.foldl_nil]
  exact hstep 5 _ (hstep 4 _ (hstep 3 _ (hstep 2 _ (hstep 1 _ (hstep 0 _ h0)))))

theorem eval_relOrbitN (F : List ℕ × List ℕ → ℝ) (f1 f2 g1 g2 : Fin 4) (aj bj : List ℕ) :
    ((relOrbitN f1.val f2.val g1.val g2.val aj bj).map fun e => (e.2 : ℝ) * F e.1).sum =
      ∑ p : Fin 6, ∑ q : Fin 6,
        ((correlC f1 f2 p * correlC g1 g2 q : ℤ) : ℝ) * F (relabelW p q aj, relabelW p q bj) := by
  let ev : List ((List ℕ × List ℕ) × ℤ) → ℝ := fun l => (l.map fun e => (e.2 : ℝ) * F e.1).sum
  have hcf : ∀ (a b : Fin 4) (p : Fin 6), correlFastN a.val b.val p.val = correlC a b p := by
    intro a b p; unfold correlFastN; rw [dif_pos ⟨a.isLt, b.isLt, p.isLt⟩, correlFast_eq]
  have hcsum : ∀ (a b : Fin 4), (correlSumN a.val b.val : ℝ) = ∑ p : Fin 6, (correlC a b p : ℝ) := by
    intro a b; unfold correlSumN
    have h0 := hcf a b 0; have h1 := hcf a b 1; have h2 := hcf a b 2
    have h3 := hcf a b 3; have h4 := hcf a b 4; have h5 := hcf a b 5
    rw [sum_fin6_eq]
    change ((correlFastN a.val b.val (0 : Fin 6).val + correlFastN a.val b.val (1 : Fin 6).val +
      correlFastN a.val b.val (2 : Fin 6).val + correlFastN a.val b.val (3 : Fin 6).val +
      correlFastN a.val b.val (4 : Fin 6).val + correlFastN a.val b.val (5 : Fin 6).val : ℤ) : ℝ) = _
    rw [h0, h1, h2, h3, h4, h5]; push_cast; ring
  have hfold_q : ∀ (sp : ℤ) (p : Fin 6) (init : List ((List ℕ × List ℕ) × ℤ)),
      ev (([0, 1, 2, 3, 4, 5] : List ℕ).foldl (fun acc q =>
        let w := sp * correlFastN g1.val g2.val q
        if w == 0 then acc else addOrbN (relabelWN p.val q aj, relabelWN p.val q bj) w acc) init) =
      ev init +
      ∑ q : Fin 6, ((sp * correlC g1 g2 q : ℤ) : ℝ) * F (relabelW p q aj, relabelW p q bj) := by
    intro sp p init
    refine foldl_six_sum _ ev _ (fun q acc => ?_) init
    dsimp only [ev]
    rw [hcf g1 g2 q, relabelWN_eq p q aj, relabelWN_eq p q bj]
    by_cases h0 : (sp * correlC g1 g2 q == 0) = true
    · rw [if_pos h0]; have : sp * correlC g1 g2 q = 0 := by simpa using h0
      simp [this]
    · rw [if_neg h0, eval_addOrbN]
  have hrel00 : ∀ w, relabelWN 0 0 w = w := fun w => by
    rw [show (0 : ℕ) = (0 : Fin 6).val from rfl, relabelWN_eq (0 : Fin 6) (0 : Fin 6), relabelW_zero]
  have hrel0q : ∀ (q : Fin 6) w, relabelWN 0 q.val w = relabelW 0 q w := fun q w => by
    rw [show (0 : ℕ) = (0 : Fin 6).val from rfl, relabelWN_eq (0 : Fin 6) q]
  have hrelp0 : ∀ (p : Fin 6) w, relabelWN p.val 0 w = relabelW p 0 w := fun p w => by
    rw [show (0 : ℕ) = (0 : Fin 6).val from rfl, relabelWN_eq p (0 : Fin 6)]
  change ev (relOrbitN f1.val f2.val g1.val g2.val aj bj) = _
  unfold relOrbitN
  by_cases hu0 : (wire0Unused aj && wire0Unused bj) = true
  · by_cases hu1 : (wire1Unused aj && wire1Unused bj) = true
    · rw [if_pos (by simp [hu0, hu1])]
      simp only [Bool.and_eq_true] at hu0 hu1
      have hconst : ∀ p q : Fin 6, (relabelW p q aj, relabelW p q bj) = (aj, bj) := by
        intro p q
        rw [← relabelWN_eq, ← relabelWN_eq,
            relabelWN_p_indep hu0.1, relabelWN_q_indep hu1.1, hrel00,
            relabelWN_p_indep hu0.2, relabelWN_q_indep hu1.2, hrel00]
      have hrhs : (∑ p : Fin 6, ∑ q : Fin 6,
          ((correlC f1 f2 p * correlC g1 g2 q : ℤ) : ℝ) * F (relabelW p q aj, relabelW p q bj)) =
          ((correlSumN f1.val f2.val * correlSumN g1.val g2.val : ℤ) : ℝ) * F (aj, bj) := by
        simp_rw [hconst, Int.cast_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hcsum]
      rw [hrhs]
      by_cases hw0 : (correlSumN f1.val f2.val * correlSumN g1.val g2.val == 0) = true
      · rw [if_pos hw0]; have : correlSumN f1.val f2.val * correlSumN g1.val g2.val = 0 := by simpa using hw0
        simp [ev, this]
      · rw [if_neg hw0]; simp [ev]
    · rw [if_neg (by simp [hu0, hu1]), if_pos hu0]
      simp only [Bool.and_eq_true] at hu0
      have hconst : ∀ p q : Fin 6, (relabelW p q aj, relabelW p q bj) = (relabelW 0 q aj, relabelW 0 q bj) := by
        intro p q
        rw [← relabelWN_eq, ← relabelWN_eq, relabelWN_p_indep hu0.1, relabelWN_p_indep hu0.2,
            hrel0q q aj, hrel0q q bj]
      have hrhs : (∑ p : Fin 6, ∑ q : Fin 6,
          ((correlC f1 f2 p * correlC g1 g2 q : ℤ) : ℝ) * F (relabelW p q aj, relabelW p q bj)) =
          ∑ q : Fin 6, ((correlSumN f1.val f2.val * correlC g1 g2 q : ℤ) : ℝ) *
            F (relabelW 0 q aj, relabelW 0 q bj) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp_rw [hconst, Int.cast_mul, mul_assoc, ← Finset.sum_mul, hcsum]
      rw [hrhs]
      by_cases hsp : (correlSumN f1.val f2.val == 0) = true
      · rw [if_pos hsp]; have h0 : correlSumN f1.val f2.val = 0 := by simpa using hsp
        simp [ev, h0]
      · rw [if_neg hsp]
        have hfl := foldl_six_sum
          (fun acc q => let w := correlSumN f1.val f2.val * correlFastN g1.val g2.val q
                        if w == 0 then acc else addOrbN (relabelWN 0 q aj, relabelWN 0 q bj) w acc)
          ev (fun q => ((correlSumN f1.val f2.val * correlC g1 g2 q : ℤ) : ℝ) * F (relabelW 0 q aj, relabelW 0 q bj))
          (fun q acc => by
            dsimp only [ev]
            rw [hcf g1 g2 q, hrel0q q aj, hrel0q q bj]
            by_cases h0 : (correlSumN f1.val f2.val * correlC g1 g2 q == 0) = true
            · rw [if_pos h0]; have : correlSumN f1.val f2.val * correlC g1 g2 q = 0 := by simpa using h0
              simp [this]
            · rw [if_neg h0, eval_addOrbN]) []
        rw [hfl]; simp [ev]
  · by_cases hu1 : (wire1Unused aj && wire1Unused bj) = true
    · rw [if_neg (by simp [hu0]), if_neg hu0, if_pos hu1]
      simp only [Bool.and_eq_true] at hu1
      have hconst : ∀ p q : Fin 6, (relabelW p q aj, relabelW p q bj) = (relabelW p 0 aj, relabelW p 0 bj) := by
        intro p q
        rw [← relabelWN_eq, ← relabelWN_eq, relabelWN_q_indep hu1.1, relabelWN_q_indep hu1.2,
            hrelp0 p aj, hrelp0 p bj]
      have hrhs : (∑ p : Fin 6, ∑ q : Fin 6,
          ((correlC f1 f2 p * correlC g1 g2 q : ℤ) : ℝ) * F (relabelW p q aj, relabelW p q bj)) =
          ∑ p : Fin 6, ((correlC f1 f2 p * correlSumN g1.val g2.val : ℤ) : ℝ) *
            F (relabelW p 0 aj, relabelW p 0 bj) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp_rw [hconst, Int.cast_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hcsum]
      rw [hrhs]
      by_cases hsq : (correlSumN g1.val g2.val == 0) = true
      · rw [if_pos hsq]; have h0 : correlSumN g1.val g2.val = 0 := by simpa using hsq
        simp [ev, h0]
      · rw [if_neg hsq]
        have hfl := foldl_six_sum
          (fun acc p => let w := correlFastN f1.val f2.val p * correlSumN g1.val g2.val
                        if w == 0 then acc else addOrbN (relabelWN p 0 aj, relabelWN p 0 bj) w acc)
          ev (fun p => ((correlC f1 f2 p * correlSumN g1.val g2.val : ℤ) : ℝ) * F (relabelW p 0 aj, relabelW p 0 bj))
          (fun p acc => by
            dsimp only [ev]
            rw [hcf f1 f2 p, hrelp0 p aj, hrelp0 p bj]
            by_cases h0 : (correlC f1 f2 p * correlSumN g1.val g2.val == 0) = true
            · rw [if_pos h0]; have : correlC f1 f2 p * correlSumN g1.val g2.val = 0 := by simpa using h0
              simp [this]
            · rw [if_neg h0, eval_addOrbN]) []
        rw [hfl]; simp [ev]
    · rw [if_neg (by simp [hu0]), if_neg hu0, if_neg hu1]
      have hfl := foldl_six_sum
        (fun acc p =>
          let wp := correlFastN f1.val f2.val p
          if wp == 0 then acc else
          ([0, 1, 2, 3, 4, 5] : List ℕ).foldl (fun acc2 q =>
            let w := wp * correlFastN g1.val g2.val q
            if w == 0 then acc2 else addOrbN (relabelWN p q aj, relabelWN p q bj) w acc2) acc)
        ev (fun p => ∑ q : Fin 6, ((correlC f1 f2 p * correlC g1 g2 q : ℤ) : ℝ) * F (relabelW p q aj, relabelW p q bj))
        (fun p acc => by
          dsimp only
          rw [hcf f1 f2 p]
          by_cases h0 : (correlC f1 f2 p == 0) = true
          · rw [if_pos h0]; have hc0 : correlC f1 f2 p = 0 := by simpa using h0
            simp [hc0]
          · rw [if_neg h0, hfold_q (correlC f1 f2 p) p acc]) []
      rw [hfl]; simp [ev]

theorem valid_relOrbitN (f1 f2 g1 g2 : Fin 4) {aj bj : List ℕ}
    (ha : validWordA aj = true) (hb : validWordB bj = true) :
    ∀ e ∈ relOrbitN f1.val f2.val g1.val g2.val aj bj,
      validWordA e.1.1 = true ∧ validWordB e.1.2 = true ∧
      e.1.1.length = aj.length ∧ e.1.2.length = bj.length := by
  let P : List ((List ℕ × List ℕ) × ℤ) → Prop := fun l =>
    ∀ e ∈ l, validWordA e.1.1 = true ∧ validWordB e.1.2 = true ∧
      e.1.1.length = aj.length ∧ e.1.2.length = bj.length
  have hv : ∀ (p q : Fin 6), validWordA (relabelWN p.val q.val aj) = true ∧
      validWordB (relabelWN p.val q.val bj) = true ∧
      (relabelWN p.val q.val aj).length = aj.length ∧ (relabelWN p.val q.val bj).length = bj.length := by
    intro p q
    rw [relabelWN_eq p q aj, relabelWN_eq p q bj]
    exact ⟨validWordA_relabelW p q aj ha, validWordB_relabelW p q bj hb,
      by simp [relabelW], by simp [relabelW]⟩
  have hadd : ∀ {k : List ℕ × List ℕ} {w : ℤ} {l : List ((List ℕ × List ℕ) × ℤ)},
      (validWordA k.1 = true ∧ validWordB k.2 = true ∧ k.1.length = aj.length ∧ k.2.length = bj.length) →
      P l → P (addOrbN k w l) := by
    intro k w l hk hl
    induction l with
    | nil => intro e he; simp [addOrbN] at he; subst he; exact hk
    | cons x xs ih =>
      rcases x with ⟨k', w'⟩; simp only [addOrbN]
      by_cases hkk : (k == k') = true
      · rw [if_pos hkk]; intro e he; rcases List.mem_cons.mp he with rfl | hm
        · exact hl (k', w') (List.mem_cons_self ..)
        · exact hl e (List.mem_cons_of_mem _ hm)
      · rw [if_neg hkk]; intro e he; rcases List.mem_cons.mp he with rfl | hm
        · exact hl (k', w') (List.mem_cons_self ..)
        · exact ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) e hm
  have hfq : ∀ (sp : ℤ) (p : Fin 6) (init : List ((List ℕ × List ℕ) × ℤ)),
      P init →
      P (([0, 1, 2, 3, 4, 5] : List ℕ).foldl (fun acc q =>
        let w := sp * correlFastN g1.val g2.val q
        if w == 0 then acc else addOrbN (relabelWN p.val q aj, relabelWN p.val q bj) w acc) init) := by
    intro sp p init hi
    refine foldl_six_inv _ P (fun q acc ha' => ?_) init hi
    dsimp only
    by_cases hw : (sp * correlFastN g1.val g2.val q.val == 0) = true
    · rw [if_pos hw]; exact ha'
    · rw [if_neg hw]; exact hadd (hv p q) ha'
  change P (relOrbitN f1.val f2.val g1.val g2.val aj bj)
  unfold relOrbitN
  by_cases hu0 : (wire0Unused aj && wire0Unused bj) = true
  · by_cases hu1 : (wire1Unused aj && wire1Unused bj) = true
    · rw [if_pos (by simp [hu0, hu1])]
      by_cases hw : (correlSumN f1.val f2.val * correlSumN g1.val g2.val == 0) = true
      · rw [if_pos hw]; intro e he; simp at he
      · rw [if_neg hw]; intro e he; simp at he; subst he; exact ⟨ha, hb, rfl, rfl⟩
    · rw [if_neg (by simp [hu0, hu1]), if_pos hu0]
      by_cases hsp : (correlSumN f1.val f2.val == 0) = true
      · rw [if_pos hsp]; intro e he; simp at he
      · rw [if_neg hsp]; exact hfq _ 0 [] (by simp [P])
  · by_cases hu1 : (wire1Unused aj && wire1Unused bj) = true
    · rw [if_neg (by simp [hu0]), if_neg hu0, if_pos hu1]
      by_cases hsq : (correlSumN g1.val g2.val == 0) = true
      · rw [if_pos hsq]; intro e he; simp at he
      · rw [if_neg hsq]
        refine foldl_six_inv _ P (fun p acc ha' => ?_) [] (by simp [P])
        dsimp only
        by_cases hw : (correlFastN f1.val f2.val p.val * correlSumN g1.val g2.val == 0) = true
        · rw [if_pos hw]; exact ha'
        · rw [if_neg hw]; exact hadd (hv p 0) ha'
    · rw [if_neg (by simp [hu0]), if_neg hu0, if_neg hu1]
      refine foldl_six_inv _ P (fun p acc ha' => ?_) [] (by simp [P])
      dsimp only
      by_cases hwp : (correlFastN f1.val f2.val p.val == 0) = true
      · rw [if_pos hwp]; exact ha'
      · rw [if_neg hwp]; exact hfq _ p acc ha'

/-! ### 7. Fast Block Structure, Structural-Recursion Accumulator, and Soundness -/

structure FastRow where
  x : ℕ
  a : List ℕ
  b : List ℕ
  f : ℕ
  g : ℕ
  fac : List ℤ
  deriving DecidableEq

def FastRow.valid (rank : ℕ) (r : FastRow) : Bool :=
  (r.x < 4) && (r.f < 4) && (r.g < 4) &&
  validWordA r.a && validWordB r.b && (r.b.length ≤ 2) && (r.fac.length == rank)

private theorem FastRow.valid_x {rank : ℕ} {r : FastRow} (h : r.valid rank = true) : r.x < 4 := by
  simp only [FastRow.valid, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.1

private theorem FastRow.valid_f {rank : ℕ} {r : FastRow} (h : r.valid rank = true) : r.f < 4 := by
  simp only [FastRow.valid, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1.2

private theorem FastRow.valid_g {rank : ℕ} {r : FastRow} (h : r.valid rank = true) : r.g < 4 := by
  simp only [FastRow.valid, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.2

private theorem FastRow.valid_fac {rank : ℕ} {r : FastRow} (h : r.valid rank = true) : r.fac.length = rank := by
  simp only [FastRow.valid, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

structure FastBlock where
  rank : ℕ
  rows : List FastRow

def FastBlock.valid (blk : FastBlock) : Bool :=
  blk.rows.all (FastRow.valid blk.rank)

def addRawMoment (d : ℕ) (buckets : ℕ → KeyTree) (x y : ℕ) (a b : List ℕ) (coeff : ℤ)
    (acc : IntTree) : Option IntTree :=
  let (a2, b2, s_strip) := stripBN x y a b
  let (p, q) := axesPermN a2 b2
  let a3 := relabelWN p q a2
  let b3 := relabelWN p q b2
  match (buckets (4 * x + y)).find (packAB a3 b3) with
  | none => none
  | some (cidx, s_canon) =>
    let c := coeff * s_strip * s_canon
    if c == 0 then some acc else some (acc.add d cidx c)

def addPairOrbit (d : ℕ) (buckets : ℕ → KeyTree) (ri rj : FastRow) (mult : ℤ)
    (acc : IntTree) : Option IntTree :=
  let dp := dotList ri.fac rj.fac 0
  if dp == 0 then some acc
  else
    let coeff := mult * dp
    let orb := relOrbitN ri.f rj.f ri.g rj.g rj.a rj.b
    orb.foldlM (fun t entry =>
      let ((aj, bj), w) := entry
      if w == 0 then some t
      else
        let e := joinWN ri.a.reverse aj
        let f := joinWN ri.b.reverse bj
        let s_join := sign16N (chargeWN ri.b) (chargeWN e)
        addRawMoment d buckets ri.x rj.x e f (coeff * w * s_join) t) acc

def addRowAgainst (d : ℕ) (buckets : ℕ → KeyTree) (ri : FastRow) (prev : List FastRow)
    (acc : IntTree) : Option IntTree := do
  let acc1 ← addPairOrbit d buckets ri ri 4 acc
  prev.foldlM (fun t rj => addPairOrbit d buckets ri rj 8 t) acc1

def addChunkRows (d : ℕ) (buckets : ℕ → KeyTree) :
    List FastRow → List FastRow → IntTree → Option (IntTree × List FastRow)
  | [], prev, acc => some (acc, prev)
  | ri :: rest, prev, acc => do
    let acc1 ← addRowAgainst d buckets ri prev acc
    addChunkRows d buckets rest (ri :: prev) acc1

def evalFastBlock (d : ℕ) (buckets : ℕ → KeyTree) (rows : List FastRow) : Option IntTree := do
  let (t, _) ← addChunkRows d buckets rows [] (IntTree.zero d)
  return t

def evalFastObj (d : ℕ) (buckets : ℕ → KeyTree) (scale : ℕ) : Option IntTree :=
  let sc2 : ℤ := (scale : ℤ) ^ 2
  ([0, 1, 2, 3] : List ℕ).foldlM (fun t x =>
    ([0, 1, 2, 3] : List ℕ).foldlM (fun t2 y =>
      addRawMoment d buckets x y [] [] sc2 t2) t) (IntTree.zero d)

def evalFastBlockS (d : ℕ) (buckets : ℕ → KeyTree) (rows : List FastRow) : Option IntTree := do
  let (t, _) ← addChunkRows d buckets rows [] .empty
  return t

def evalFastObjS (d : ℕ) (buckets : ℕ → KeyTree) (scale : ℕ) : Option IntTree :=
  let sc2 : ℤ := (scale : ℤ) ^ 2
  ([0, 1, 2, 3] : List ℕ).foldlM (fun t x =>
    ([0, 1, 2, 3] : List ℕ).foldlM (fun t2 y =>
      addRawMoment d buckets x y [] [] sc2 t2) t) .empty

/-! ### 8. Soundness of `addRawMoment`, `addChunkRows`, `evalFastBlock`, and `omega2_le_of_fast_cert` -/

private theorem length_joinConsN_le (u : ℕ) (w : List ℕ) : (joinConsN u w).length ≤ w.length + 1 := by
  cases w with
  | nil => simp [joinConsN]
  | cons v vs => simp only [joinConsN]; split_ifs <;> (simp; try omega)

private theorem length_joinWN_le (a b : List ℕ) : (joinWN a b).length ≤ a.length + b.length := by
  induction a with
  | nil => simp [joinWN]
  | cons u us ih =>
    simp only [joinWN, List.length_cons]
    have := length_joinConsN_le u (joinWN us b)
    omega

private theorem stripBoundary_valid_len (x y : Fin 4) {a b : List ℕ}
    (ha : validWordA a = true) (hb : validWordB b = true) :
    let res := stripBoundary x y a b
    validWordA res.1 = true ∧ validWordB res.2.1 = true ∧ res.2.1.length ≤ b.length := by
  have ha1 : validWordA (stripHeadA x a) = true := by
    unfold stripHeadA; cases a with
    | nil => exact ha
    | cons l ls =>
      dsimp only; split_ifs
      · simp only [validWordA, List.all_cons, Bool.and_eq_true] at ha; exact ha.2
      · exact ha
  have hb1 : validWordB (stripLastB y b) = true ∧ (stripLastB y b).length ≤ b.length := by
    unfold stripLastB
    cases hr : b.reverse with
    | nil => rw [List.reverse_eq_nil_iff.mp hr]; exact ⟨rfl, by simp⟩
    | cons l rs =>
      dsimp only
      have hbe : b = rs.reverse ++ [l] := by have := congrArg List.reverse hr; simpa using this
      split_ifs
      · rw [hbe] at hb ⊢
        simp only [validWordB, List.all_append, Bool.and_eq_true] at hb
        exact ⟨hb.1, by simp⟩
      · exact ⟨hb, le_refl _⟩
  have ha2 : validWordA (stripLastA y (stripHeadA x a) (stripLastB y b)).1 = true := by
    generalize stripHeadA x a = a1 at ha1
    unfold stripLastA
    cases hr : a1.reverse with
    | nil => exact rfl
    | cons l rs =>
      dsimp only
      have hae : a1 = rs.reverse ++ [l] := by have := congrArg List.reverse hr; simpa using this
      split_ifs
      · rw [hae] at ha1; simp only [validWordA, List.all_append, Bool.and_eq_true] at ha1; exact ha1.1
      · exact ha1
  have hb2 : validWordB (stripHeadB x (stripLastA y (stripHeadA x a) (stripLastB y b)).1 (stripLastB y b)).1 = true ∧
      (stripHeadB x (stripLastA y (stripHeadA x a) (stripLastB y b)).1 (stripLastB y b)).1.length ≤ b.length := by
    have hb1v := hb1.1; have hb1l := hb1.2
    generalize stripLastB y b = b1 at hb1v hb1l
    unfold stripHeadB; cases b1 with
    | nil => exact ⟨hb1v, hb1l⟩
    | cons l ls =>
      dsimp only; split_ifs
      · simp only [validWordB, List.all_cons, Bool.and_eq_true] at hb1v
        exact ⟨hb1v.2, Nat.le_trans (by simp) hb1l⟩
      · exact ⟨hb1v, hb1l⟩
  exact ⟨ha2, hb2.1, hb2.2⟩

theorem addRawMoment_sound {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB))
    (d : ℕ) (tagVT : ValTree TagN) (certs : ℕ → CertTree)
    (hcerts : ∀ x y : Fin 4, checkCertTree x.val y.val d tagVT (certs (4 * x.val + y.val)) = true)
    (x y : Fin 4) (a b : List ℕ) (ha : validWordA a = true) (hb : validWordB b = true)
    (hbl : b.length ≤ 4) (coeff : ℤ) (acc acc' : IntTree) (hwf : acc.wf d)
    (hres : addRawMoment d (fun i => (certs i).toKeyTree) x.val y.val a b coeff acc = some acc') :
    acc'.wf d ∧
    acc'.eval (fun k => evalTagN U V ψ (tagVT.get d k)) d 0 1 =
      acc.eval (fun k => evalTagN U V ψ (tagVT.get d k)) d 0 1 +
      (coeff : ℝ) * symMom U V ψ x y a b := by
  unfold addRawMoment at hres
  rw [stripBN_eq x y a b] at hres
  set sb := stripBoundary x y a b
  have hsb_v := stripBoundary_valid_len x y ha hb
  have hpf : ∀ a b, permForPairN a b < 6 := fun a b => by
    unfold permForPairN; split <;> decide
  have hp_lt : (axesPermN sb.1 sb.2.1).1 < 6 := hpf _ _
  have hq_lt : (axesPermN sb.1 sb.2.1).2 < 6 := hpf _ _
  set pf : Fin 6 := ⟨(axesPermN sb.1 sb.2.1).1, hp_lt⟩
  set qf : Fin 6 := ⟨(axesPermN sb.1 sb.2.1).2, hq_lt⟩
  dsimp only at hres
  rw [relabelWN_eq pf qf sb.1, relabelWN_eq pf qf sb.2.1] at hres
  cases hfind : (certs (4 * x.val + y.val)).toKeyTree.find
      (packAB (relabelW pf qf sb.1) (relabelW pf qf sb.2.1)) with
  | none => simp [hfind] at hres
  | some cs =>
    rcases cs with ⟨cidx, s_canon⟩
    simp only [hfind] at hres
    have hrel_va := validWordA_relabelW pf qf sb.1 hsb_v.1
    have hrel_vb := validWordB_relabelW pf qf sb.2.1 hsb_v.2.1
    have hrel_bl : (relabelW pf qf sb.2.1).length ≤ 4 := by
      simp only [relabelW, List.length_map]; exact hsb_v.2.2.trans hbl
    obtain ⟨hcidx, hmom_rel⟩ := keyTree_find_sound hU hV ψ x y d tagVT (certs (4 * x.val + y.val))
      (hcerts x y) _ _ hrel_va hrel_vb hrel_bl hfind
    have hmom_sb : symMom U V ψ x y a b =
        ((sb.2.2 * s_canon : ℤ) : ℝ) * evalTagN U V ψ (tagVT.get d cidx) := by
      have h1 := symMom_stripBoundary hU hV ψ x y a b ha hb
      dsimp only at h1
      rw [h1, ← symMom_relabel U V ψ x y sb.1 sb.2.1 pf qf, hmom_rel, Int.cast_mul]; ring
    by_cases hc0 : (coeff * sb.2.2 * s_canon == 0) = true
    · rw [if_pos hc0] at hres
      simp only [Option.some.injEq] at hres; subst hres
      have hz : coeff * sb.2.2 * s_canon = 0 := by simpa using hc0
      refine ⟨hwf, ?_⟩
      rw [hmom_sb]
      have : (coeff : ℝ) * (((sb.2.2 * s_canon : ℤ) : ℝ) * evalTagN U V ψ (tagVT.get d cidx)) =
          ((coeff * sb.2.2 * s_canon : ℤ) : ℝ) * evalTagN U V ψ (tagVT.get d cidx) := by
        push_cast; ring
      rw [this, hz]; simp
    · rw [if_neg hc0] at hres
      simp only [Option.some.injEq] at hres; subst hres
      refine ⟨IntTree.wf_add d cidx _ acc hwf, ?_⟩
      rw [IntTree.eval_add _ d cidx _ acc hwf hcidx 0 1, zero_add, mul_one, hmom_sb]
      push_cast; ring

theorem addPairOrbit_sound {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB))
    (d : ℕ) (tagVT : ValTree TagN) (certs : ℕ → CertTree)
    (hcerts : ∀ x y : Fin 4, checkCertTree x.val y.val d tagVT (certs (4 * x.val + y.val)) = true)
    (rank : ℕ) (ri rj : FastRow) (hri : ri.valid rank = true) (hrj : rj.valid rank = true)
    (mult : ℤ) (acc acc' : IntTree) (hwf : acc.wf d)
    (hres : addPairOrbit d (fun i => (certs i).toKeyTree) ri rj mult acc = some acc') :
    acc'.wf d ∧
    acc'.eval (fun k => evalTagN U V ψ (tagVT.get d k)) d 0 1 =
      acc.eval (fun k => evalTagN U V ψ (tagVT.get d k)) d 0 1 +
      (mult : ℝ) * (dotList ri.fac rj.fac 0 : ℝ) *
        ∑ p : Fin 6, ∑ q : Fin 6,
          ((correlC ⟨ri.f, FastRow.valid_f hri⟩ ⟨rj.f, FastRow.valid_f hrj⟩ p *
            correlC ⟨ri.g, FastRow.valid_g hri⟩ ⟨rj.g, FastRow.valid_g hrj⟩ q : ℤ) : ℝ) *
          symEntry U V ψ
            (⟨ri.x, FastRow.valid_x hri⟩, ri.a, ri.b)
            (⟨rj.x, FastRow.valid_x hrj⟩,
              relabelW p q rj.a, relabelW p q rj.b) := by
  simp only [FastRow.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hri hrj
  obtain ⟨⟨⟨⟨⟨⟨hrix, hrif⟩, hrig⟩, hria⟩, hrib⟩, hribl⟩, hrifac⟩ := hri
  obtain ⟨⟨⟨⟨⟨⟨hrjx, hrjf⟩, hrjg⟩, hrja⟩, hrjb⟩, hrjbl⟩, hrjfac⟩ := hrj
  let xi : Fin 4 := ⟨ri.x, hrix⟩; let xj : Fin 4 := ⟨rj.x, hrjx⟩
  let fi : Fin 4 := ⟨ri.f, hrif⟩; let fj : Fin 4 := ⟨rj.f, hrjf⟩
  let gi : Fin 4 := ⟨ri.g, hrig⟩; let gj : Fin 4 := ⟨rj.g, hrjg⟩
  unfold addPairOrbit at hres
  by_cases hdp0 : (dotList ri.fac rj.fac 0 == 0) = true
  · rw [if_pos hdp0] at hres
    simp only [Option.some.injEq] at hres; subst hres
    have hd : dotList ri.fac rj.fac 0 = 0 := by simpa using hdp0
    simp [hwf, hd]
  · rw [if_neg hdp0] at hres
    set coeff := mult * dotList ri.fac rj.fac 0
    have hfold : ∀ (l : List ((List ℕ × List ℕ) × ℤ)) (t0 tF : IntTree),
        t0.wf d →
        (∀ e ∈ l, validWordA e.1.1 = true ∧ validWordB e.1.2 = true ∧ e.1.2.length ≤ 2) →
        l.foldlM (fun t entry =>
          let ((aj, bj), w) := entry
          if w == 0 then some t
          else
            let e := joinWN ri.a.reverse aj
            let f := joinWN ri.b.reverse bj
            let s_join := sign16N (chargeWN ri.b) (chargeWN e)
            addRawMoment d (fun i => (certs i).toKeyTree) ri.x rj.x e f (coeff * w * s_join) t) t0 = some tF →
        tF.wf d ∧
        tF.eval (fun k => evalTagN U V ψ (tagVT.get d k)) d 0 1 =
          t0.eval (fun k => evalTagN U V ψ (tagVT.get d k)) d 0 1 +
          (coeff : ℝ) * (l.map fun e => (e.2 : ℝ) * symEntry U V ψ (xi, ri.a, ri.b) (xj, e.1.1, e.1.2)).sum := by
      intro l; induction l with
      | nil =>
        intro t0 tF hwf0 _ h
        simp only [List.foldlM_nil, pure, Option.some.injEq] at h
        subst h; simp [hwf0]
      | cons e es ih =>
        intro t0 tF hwf0 hvl h
        rcases e with ⟨⟨aj, bj⟩, w⟩
        have hev := hvl ((aj, bj), w) (List.mem_cons_self ..)
        have hesv : ∀ z ∈ es, validWordA z.1.1 = true ∧ validWordB z.1.2 = true ∧ z.1.2.length ≤ 2 :=
          fun z hz => hvl z (List.mem_cons_of_mem _ hz)
        simp only [List.foldlM_cons, bind] at h
        by_cases hw0 : (w == 0) = true
        · rw [if_pos hw0] at h
          have hwz : w = 0 := by simpa using hw0
          obtain ⟨hwfF, hevF⟩ := ih t0 tF hwf0 hesv h
          refine ⟨hwfF, ?_⟩
          rw [hevF, List.map_cons, List.sum_cons, hwz]; simp
        · rw [if_neg hw0] at h
          cases h1 : addRawMoment d (fun i => (certs i).toKeyTree) ri.x rj.x
              (joinWN ri.a.reverse aj) (joinWN ri.b.reverse bj)
              (coeff * w * sign16N (chargeWN ri.b) (chargeWN (joinWN ri.a.reverse aj))) t0 with
          | none => simp [h1] at h
          | some t1 =>
            simp only [h1] at h
            have he_v : validWordA (joinWN ri.a.reverse aj) = true := by
              rw [joinWN_eq]; exact validWordA_joinW _ _ (validWordA_reverse ri.a hria) hev.1
            have hf_v : validWordB (joinWN ri.b.reverse bj) = true := by
              rw [joinWN_eq]; exact validWordB_joinW _ _ (validWordB_reverse ri.b hrib) hev.2.1
            have hf_len : (joinWN ri.b.reverse bj).length ≤ 4 := by
              have hbj_len : bj.length ≤ 2 := hev.2.2
              have := length_joinWN_le ri.b.reverse bj
              simp only [List.length_reverse] at this; omega
            obtain ⟨hwf1, hev1⟩ := addRawMoment_sound hU hV ψ d tagVT certs hcerts xi xj
              (joinWN ri.a.reverse aj) (joinWN ri.b.reverse bj) he_v hf_v hf_len _ t0 t1 hwf0 h1
            obtain ⟨hwfF, hevF⟩ := ih t1 tF hwf1 hesv h
            refine ⟨hwfF, ?_⟩
            rw [hevF, hev1, List.map_cons, List.sum_cons]
            have hse : symEntry U V ψ (xi, ri.a, ri.b) (xj, aj, bj) =
                (sign16N (chargeWN ri.b) (chargeWN (joinWN ri.a.reverse aj)) : ℝ) *
                  symMom U V ψ xi xj (joinWN ri.a.reverse aj) (joinWN ri.b.reverse bj) := by
              unfold symEntry
              rw [joinWN_eq, joinWN_eq, chargeWN_eq, chargeWN_eq, sign16N_eq]
            rw [hse]; push_cast; ring
    have horb_v : ∀ e ∈ relOrbitN ri.f rj.f ri.g rj.g rj.a rj.b,
        validWordA e.1.1 = true ∧ validWordB e.1.2 = true ∧ e.1.2.length ≤ 2 := by
      intro e he
      have h' := valid_relOrbitN fi fj gi gj hrja hrjb e he
      exact ⟨h'.1, h'.2.1, by omega⟩
    obtain ⟨hwfF, hevF⟩ := hfold _ acc acc' hwf horb_v hres
    refine ⟨hwfF, ?_⟩
    rw [hevF, eval_relOrbitN (fun ab => symEntry U V ψ (xi, ri.a, ri.b) (xj, ab.1, ab.2)) fi fj gi gj]
    simp only [coeff, Int.cast_mul]; ring

theorem addChunkRows_append (d : ℕ) (buckets : ℕ → KeyTree) (c1 c2 prev : List FastRow)
    (acc acc1 acc2 : IntTree) (prev1 prev2 : List FastRow)
    (h1 : addChunkRows d buckets c1 prev acc = some (acc1, prev1))
    (h2 : addChunkRows d buckets c2 prev1 acc1 = some (acc2, prev2)) :
    addChunkRows d buckets (c1 ++ c2) prev acc = some (acc2, prev2) := by
  induction c1 generalizing prev acc with
  | nil =>
    simp only [addChunkRows, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons ri rest ih =>
    simp only [List.cons_append, addChunkRows, bind] at h1 ⊢
    cases ha : addRowAgainst d buckets ri prev acc with
    | none => simp [ha] at h1
    | some acc' => simp only [ha] at h1; exact ih (ri :: prev) acc' h1

theorem addRawMoment_shift (d : ℕ) (buckets : ℕ → KeyTree) (x y : ℕ) (a b : List ℕ) (coeff : ℤ)
    (t0 t1 t' : IntTree) (h0 : t0.wf d) (h1 : t1.wf d)
    (h : addRawMoment d buckets x y a b coeff t1 = some t') :
    addRawMoment d buckets x y a b coeff (t0.merge t1) = some (t0.merge t') := by
  have hadd_merge : ∀ (m k : ℕ) (c : ℤ) (u v : IntTree), u.wf m → v.wf m →
      (u.merge v).add m k c = u.merge (v.add m k c) := by
    intro m; induction m with
    | zero =>
      intro k c u v hu hv; cases u <;> cases v <;> try (simp [IntTree.wf] at hu hv)
      · rfl
      · rfl
      · rfl
      · simp only [IntTree.merge, IntTree.add]; congr 1; ring
    | succ m ih =>
      intro k c u v hu hv; cases u <;> cases v <;> try (simp [IntTree.wf] at hu hv)
      · rfl
      · rfl
      · simp only [IntTree.merge, IntTree.add]
        split_ifs
        · simp [IntTree.merge, IntTree.merge_empty_right, ← ih (k / 2) c _ .empty hu.1 (IntTree.wf_empty m)]
        · simp [IntTree.merge, IntTree.merge_empty_right, ← ih (k / 2) c _ .empty hu.2 (IntTree.wf_empty m)]
      · simp only [IntTree.merge, IntTree.add]
        split_ifs
        · simp [IntTree.merge, ih (k / 2) c _ _ hu.1 hv.1]
        · simp [IntTree.merge, ih (k / 2) c _ _ hu.2 hv.2]
  unfold addRawMoment at h ⊢
  dsimp only at h ⊢
  cases hf : (buckets (4 * x + y)).find _ with
  | none => simp [hf] at h
  | some cs =>
    rcases cs with ⟨cidx, sgn⟩
    simp only [hf] at h ⊢
    by_cases hc : (coeff * (stripBN x y a b).2.2 * sgn == 0) = true
    · rw [if_pos hc] at h ⊢; simp only [Option.some.injEq] at h ⊢; rw [h]
    · rw [if_neg hc] at h ⊢; simp only [Option.some.injEq] at h ⊢; rw [← h, hadd_merge d cidx _ t0 t1 h0 h1]

theorem addPairOrbit_shift (d : ℕ) (buckets : ℕ → KeyTree) (ri rj : FastRow) (mult : ℤ)
    (t0 t1 t' : IntTree) (h0 : t0.wf d) (h1 : t1.wf d)
    (h : addPairOrbit d buckets ri rj mult t1 = some t') :
    t'.wf d ∧ addPairOrbit d buckets ri rj mult (t0.merge t1) = some (t0.merge t') := by
  have hwf_raw : ∀ x y a b c u v, u.wf d → addRawMoment d buckets x y a b c u = some v → v.wf d := by
    intro x y a b c u v hu hr; unfold addRawMoment at hr; dsimp only at hr
    generalize packAB
      (relabelWN (axesPermN (stripBN x y a b).1 (stripBN x y a b).2.1).1
        (axesPermN (stripBN x y a b).1 (stripBN x y a b).2.1).2 (stripBN x y a b).1)
      (relabelWN (axesPermN (stripBN x y a b).1 (stripBN x y a b).2.1).1
        (axesPermN (stripBN x y a b).1 (stripBN x y a b).2.1).2 (stripBN x y a b).2.1) = key at hr
    cases hf : (buckets (4 * x + y)).find key with
    | none => simp [hf] at hr
    | some cs =>
      simp only [hf] at hr
      split_ifs at hr
      · simp only [Option.some.injEq] at hr; subst hr; exact hu
      · simp only [Option.some.injEq] at hr; subst hr; exact IntTree.wf_add d cs.1 _ u hu
  unfold addPairOrbit at h ⊢
  by_cases hdp : (dotList ri.fac rj.fac 0 == 0) = true
  · rw [if_pos hdp] at h ⊢; simp only [Option.some.injEq] at h; subst h; exact ⟨h1, rfl⟩
  · rw [if_neg hdp] at h ⊢
    have hfold : ∀ (l : List ((List ℕ × List ℕ) × ℤ)) (u v : IntTree),
        u.wf d →
        l.foldlM (fun t entry =>
          let ((aj, bj), w) := entry
          if w == 0 then some t
          else addRawMoment d buckets ri.x rj.x (joinWN ri.a.reverse aj) (joinWN ri.b.reverse bj)
            (mult * dotList ri.fac rj.fac 0 * w * sign16N (chargeWN ri.b) (chargeWN (joinWN ri.a.reverse aj))) t) u = some v →
        v.wf d ∧
        l.foldlM (fun t entry =>
          let ((aj, bj), w) := entry
          if w == 0 then some t
          else addRawMoment d buckets ri.x rj.x (joinWN ri.a.reverse aj) (joinWN ri.b.reverse bj)
            (mult * dotList ri.fac rj.fac 0 * w * sign16N (chargeWN ri.b) (chargeWN (joinWN ri.a.reverse aj))) t) (t0.merge u) = some (t0.merge v) := by
      intro l; induction l with
      | nil => intro u v hu hl; simp only [List.foldlM_nil, pure, Option.some.injEq] at hl; subst hl; exact ⟨hu, rfl⟩
      | cons e es ih =>
        intro u v hu hl
        rcases e with ⟨⟨aj, bj⟩, w⟩
        simp only [List.foldlM_cons, bind] at hl ⊢
        by_cases hw : (w == 0) = true
        · rw [if_pos hw] at hl ⊢; exact ih u v hu hl
        · rw [if_neg hw] at hl ⊢
          generalize mult * dotList ri.fac rj.fac 0 * w *
            sign16N (chargeWN ri.b) (chargeWN (joinWN ri.a.reverse aj)) = c_raw at hl ⊢
          cases hr : addRawMoment d buckets ri.x rj.x (joinWN ri.a.reverse aj) (joinWN ri.b.reverse bj) c_raw u with
          | none => simp only [hr, Option.bind_none] at hl; cases hl
          | some u1 =>
            simp only [hr, Option.bind_some] at hl
            have hu1 := hwf_raw _ _ _ _ _ u u1 hu hr
            rw [addRawMoment_shift d buckets _ _ _ _ _ t0 u u1 h0 hu hr, Option.bind_some]
            exact ih u1 v hu1 hl
    exact hfold _ t1 t' h1 h

theorem addRowAgainst_shift (d : ℕ) (buckets : ℕ → KeyTree) (ri : FastRow) (prev : List FastRow)
    (t0 t1 t' : IntTree) (h0 : t0.wf d) (h1 : t1.wf d)
    (h : addRowAgainst d buckets ri prev t1 = some t') :
    t'.wf d ∧ addRowAgainst d buckets ri prev (t0.merge t1) = some (t0.merge t') := by
  unfold addRowAgainst at h ⊢
  simp only [bind] at h ⊢
  cases hd1 : addPairOrbit d buckets ri ri 4 t1 with
  | none => simp [hd1] at h
  | some ta =>
    simp only [hd1] at h
    obtain ⟨hta, hsh1⟩ := addPairOrbit_shift d buckets ri ri 4 t0 t1 ta h0 h1 hd1
    rw [hsh1]
    have hfold : ∀ (l : List FastRow) (u v : IntTree), u.wf d →
        l.foldlM (fun t rj => addPairOrbit d buckets ri rj 8 t) u = some v →
        v.wf d ∧ l.foldlM (fun t rj => addPairOrbit d buckets ri rj 8 t) (t0.merge u) = some (t0.merge v) := by
      intro l; induction l with
      | nil => intro u v hu hl; simp only [List.foldlM_nil, pure, Option.some.injEq] at hl; subst hl; exact ⟨hu, rfl⟩
      | cons rj rs ih =>
        intro u v hu hl
        simp only [List.foldlM_cons, bind] at hl ⊢
        cases hp : addPairOrbit d buckets ri rj 8 u with
        | none => simp [hp] at hl
        | some u1 =>
          simp only [hp] at hl
          obtain ⟨hu1, hsh⟩ := addPairOrbit_shift d buckets ri rj 8 t0 u u1 h0 hu hp
          rw [hsh]; exact ih u1 v hu1 hl
    exact hfold prev ta t' hta h

theorem addChunkRows_shift (d : ℕ) (buckets : ℕ → KeyTree) (chunk prev : List FastRow)
    (t0 t1 t' : IntTree) (prev' : List FastRow) (h0 : t0.wf d) (h1 : t1.wf d)
    (h : addChunkRows d buckets chunk prev t1 = some (t', prev')) :
    t'.wf d ∧ addChunkRows d buckets chunk prev (t0.merge t1) = some (t0.merge t', prev') := by
  induction chunk generalizing prev t1 with
  | nil =>
    simp only [addChunkRows, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨h1, rfl⟩
  | cons ri rest ih =>
    simp only [addChunkRows, bind] at h ⊢
    cases hr : addRowAgainst d buckets ri prev t1 with
    | none => simp [hr] at h
    | some ta =>
      simp only [hr] at h
      obtain ⟨hta, hsh⟩ := addRowAgainst_shift d buckets ri prev t0 t1 ta h0 h1 hr
      rw [hsh]; exact ih (ri :: prev) ta hta h

def IntTree.dense : ℕ → IntTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.dense d ∧ r.dense d
  | _, _ => False

theorem IntTree.dense_zero (d : ℕ) : (IntTree.zero d).dense d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

theorem IntTree.dense_add (d k : ℕ) (c : ℤ) (t : IntTree) (ht : t.dense d) :
    (t.add d k c).dense d := by
  induction d generalizing k t with
  | zero =>
    cases t with
    | leaf _ => trivial
    | _ => cases ht
  | succ d ih =>
    cases t with
    | node l r =>
      simp only [IntTree.add]
      split_ifs
      · exact ⟨ih (k / 2) l ht.1, ht.2⟩
      · exact ⟨ht.1, ih (k / 2) r ht.2⟩
    | _ => cases ht

theorem merge_zero_right (d : ℕ) (t : IntTree) (ht : t.dense d) : t.merge (IntTree.zero d) = t := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf v => simp [IntTree.zero, IntTree.merge]
    | _ => cases ht
  | succ d ih =>
    cases t with
    | node l r => simp only [IntTree.zero, IntTree.merge, ih l ht.1, ih r ht.2]
    | _ => cases ht

private theorem addChunkRows_dense (d : ℕ) (buckets : ℕ → KeyTree) (chunk prev : List FastRow)
    (t1 t' : IntTree) (prev' : List FastRow) (h1 : t1.dense d)
    (h : addChunkRows d buckets chunk prev t1 = some (t', prev')) : t'.dense d := by
  have hraw : ∀ x y a b c u v, u.dense d → addRawMoment d buckets x y a b c u = some v → v.dense d := by
    intro x y a b c u v hu hr; unfold addRawMoment at hr; dsimp only at hr
    generalize packAB _ _ = key at hr
    cases hf : (buckets (4 * x + y)).find key with
    | none => simp [hf] at hr
    | some cs =>
      simp only [hf] at hr
      split_ifs at hr <;> simp only [Option.some.injEq] at hr <;> subst hr
      · exact hu
      · exact IntTree.dense_add d cs.1 _ u hu
  have hpair : ∀ ri rj mult u v, u.dense d → addPairOrbit d buckets ri rj mult u = some v → v.dense d := by
    intro ri rj mult u v hu hp; unfold addPairOrbit at hp
    by_cases hdp : (dotList ri.fac rj.fac 0 == 0) = true
    · rw [if_pos hdp] at hp; simp only [Option.some.injEq] at hp; subst hp; exact hu
    · rw [if_neg hdp] at hp
      have hfold : ∀ (l : List ((List ℕ × List ℕ) × ℤ)) (a b : IntTree), a.dense d →
          l.foldlM (fun t entry =>
            let ((aj, bj), w) := entry
            if w == 0 then some t
            else addRawMoment d buckets ri.x rj.x (joinWN ri.a.reverse aj) (joinWN ri.b.reverse bj)
              (mult * dotList ri.fac rj.fac 0 * w * sign16N (chargeWN ri.b) (chargeWN (joinWN ri.a.reverse aj))) t) a = some b →
          b.dense d := by
        intro l; induction l with
        | nil => intro a b ha hl; simp only [List.foldlM_nil, pure, Option.some.injEq] at hl; subst hl; exact ha
        | cons e es ih =>
          intro a b ha hl; rcases e with ⟨⟨aj, bj⟩, w⟩; simp only [List.foldlM_cons, bind] at hl
          by_cases hw : (w == 0) = true
          · rw [if_pos hw] at hl; exact ih a b ha hl
          · rw [if_neg hw] at hl
            generalize mult * dotList ri.fac rj.fac 0 * w *
              sign16N (chargeWN ri.b) (chargeWN (joinWN ri.a.reverse aj)) = c_raw at hl
            cases hr : addRawMoment d buckets ri.x rj.x (joinWN ri.a.reverse aj) (joinWN ri.b.reverse bj) c_raw a with
            | none => simp only [hr, Option.bind_none] at hl; cases hl
            | some a1 => simp only [hr, Option.bind_some] at hl; exact ih a1 b (hraw _ _ _ _ _ a a1 ha hr) hl
      exact hfold _ u v hu hp
  have hrow : ∀ ri pr u v, u.dense d → addRowAgainst d buckets ri pr u = some v → v.dense d := by
    intro ri pr u v hu hr; unfold addRowAgainst at hr; simp only [bind] at hr
    cases hd1 : addPairOrbit d buckets ri ri 4 u with
    | none => simp [hd1] at hr
    | some u1 =>
      simp only [hd1] at hr
      have hu1 := hpair ri ri 4 u u1 hu hd1
      have hfold : ∀ (l : List FastRow) (a b : IntTree), a.dense d →
          l.foldlM (fun t rj => addPairOrbit d buckets ri rj 8 t) a = some b → b.dense d := by
        intro l; induction l with
        | nil => intro a b ha hl; simp only [List.foldlM_nil, pure, Option.some.injEq] at hl; subst hl; exact ha
        | cons rj rs ih =>
          intro a b ha hl; simp only [List.foldlM_cons, bind] at hl
          cases hp : addPairOrbit d buckets ri rj 8 a with
          | none => simp [hp] at hl
          | some a1 => simp only [hp] at hl; exact ih a1 b (hpair ri rj 8 a a1 ha hp) hl
      exact hfold pr u1 v hu1 hr
  induction chunk generalizing prev t1 with
  | nil => simp only [addChunkRows, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h1
  | cons ri rest ih =>
    simp only [addChunkRows, bind] at h
    cases hr : addRowAgainst d buckets ri prev t1 with
    | none => simp [hr] at h
    | some ta => simp only [hr] at h; exact ih (ri :: prev) ta (hrow ri prev t1 ta h1 hr) h

theorem addChunkRows_append_merge (d : ℕ) (buckets : ℕ → KeyTree) (c1 c2 prev : List FastRow)
    (d1 d2 : IntTree) (prev1 prev2 : List FastRow)
    (h1 : addChunkRows d buckets c1 prev (IntTree.zero d) = some (d1, prev1))
    (h2 : addChunkRows d buckets c2 prev1 (IntTree.zero d) = some (d2, prev2)) :
    addChunkRows d buckets (c1 ++ c2) prev (IntTree.zero d) = some (d1.merge d2, prev2) := by
  have hd1_wf : d1.wf d := (addChunkRows_shift d buckets c1 prev (IntTree.zero d) (IntTree.zero d) d1 prev1
    (IntTree.wf_zero d) (IntTree.wf_zero d) h1).1
  have hd1_dense : d1.dense d := addChunkRows_dense d buckets c1 prev (IntTree.zero d) d1 prev1 (IntTree.dense_zero d) h1
  have h2' := (addChunkRows_shift d buckets c2 prev1 d1 (IntTree.zero d) d2 prev2 hd1_wf (IntTree.wf_zero d) h2).2
  rw [merge_zero_right d d1 hd1_dense] at h2'
  exact addChunkRows_append d buckets c1 c2 prev (IntTree.zero d) d1 (d1.merge d2) prev1 prev2 h1 h2'

theorem addChunkRows_append_merge_sparse (d : ℕ) (buckets : ℕ → KeyTree) (c1 c2 prev : List FastRow)
    (d1 d2 : IntTree) (prev1 prev2 : List FastRow)
    (h1 : addChunkRows d buckets c1 prev .empty = some (d1, prev1))
    (h2 : addChunkRows d buckets c2 prev1 .empty = some (d2, prev2)) :
    addChunkRows d buckets (c1 ++ c2) prev .empty = some (d1.merge d2, prev2) := by
  have hd1_wf : d1.wf d := (addChunkRows_shift d buckets c1 prev .empty .empty d1 prev1
    (IntTree.wf_empty d) (IntTree.wf_empty d) h1).1
  have h2' := (addChunkRows_shift d buckets c2 prev1 d1 .empty d2 prev2 hd1_wf (IntTree.wf_empty d) h2).2
  rw [IntTree.merge_empty_right d1] at h2'
  exact addChunkRows_append d buckets c1 c2 prev .empty d1 (d1.merge d2) prev1 prev2 h1 h2'

private theorem symEntry_comm_fast {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB)) (u v : Fin 4 × List ℕ × List ℕ) :
    symEntry U V ψ u v = symEntry U V ψ v u := by
  have hraw : ∀ {d1 d2 : ℕ} (U' : Challenge → Matrix (Reg d1) (Reg d1) ℂ)
      (V' : Challenge → Matrix (Reg d2) (Reg d2) ℂ)
      (_ : ∀ c, U' c ∈ Matrix.unitaryGroup (Reg d1) ℂ)
      (_ : ∀ c, V' c ∈ Matrix.unitaryGroup (Reg d2) ℂ)
      (φ : EuclideanSpace ℂ (Idx d1 d2)) (p q : Fin 6),
      (sign16 (chargeW u.2.2) (chargeW (joinW u.2.1.reverse v.2.1)) : ℝ) *
        rawMom U' V' φ u.1 v.1 (relabelW p q (joinW u.2.1.reverse v.2.1))
          (relabelW p q (joinW u.2.2.reverse v.2.2)) =
      (sign16 (chargeW v.2.2) (chargeW (joinW v.2.1.reverse u.2.1)) : ℝ) *
        rawMom U' V' φ v.1 u.1 (relabelW p q (joinW v.2.1.reverse u.2.1))
          (relabelW p q (joinW v.2.2.reverse u.2.2)) := by
    intro d1 d2 U' V' hU' hV' φ p q
    have h1 := rawMom_inner_word hU' hV' φ u.1 v.1
      (relabelW p q u.2.1) (relabelW p q u.2.2) (relabelW p q v.2.1) (relabelW p q v.2.2)
    have h2 := rawMom_inner_word hU' hV' φ v.1 u.1
      (relabelW p q v.2.1) (relabelW p q v.2.2) (relabelW p q u.2.1) (relabelW p q u.2.2)
    have hconj : (⟪(evalWordA U' (relabelW p q u.2.1) * evalWordB V' (relabelW p q u.2.2)).toEuclideanLin (gVec U' V' φ u.1),
        (evalWordA U' (relabelW p q v.2.1) * evalWordB V' (relabelW p q v.2.2)).toEuclideanLin (gVec U' V' φ v.1)⟫_ℂ).re =
      (⟪(evalWordA U' (relabelW p q v.2.1) * evalWordB V' (relabelW p q v.2.2)).toEuclideanLin (gVec U' V' φ v.1),
        (evalWordA U' (relabelW p q u.2.1) * evalWordB V' (relabelW p q u.2.2)).toEuclideanLin (gVec U' V' φ u.1)⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [← relabelW_reverse, ← relabelW_joinW, ← relabelW_reverse, ← relabelW_joinW,
        chargeW_relabelW, chargeW_relabelW, sign16_relabelMask] at h1 h2
    linarith
  unfold symEntry symMom v4Mom
  rw [mul_left_comm, mul_left_comm (sign16 _ _ : ℝ)]
  apply congrArg ((1 / 36 : ℝ) * ·)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_left_comm, mul_left_comm (sign16 _ _ : ℝ)]
  apply congrArg ((1 / 4 : ℝ) * ·)
  have h1 := hraw U V hU hV ψ p q
  have h2 := hraw (copySwapU U) (copySwapV V) (copySwapU_unitary hU) (copySwapV_unitary hV) (copySwapPsi ψ) p q
  have h3 := hraw (playerSwapU V) (playerSwapV U) (playerSwapU_unitary hV) (playerSwapV_unitary hU) (playerSwapPsi ψ) p q
  have h4 := hraw (copySwapU (playerSwapU V)) (copySwapV (playerSwapV U))
    (copySwapU_unitary (playerSwapU_unitary hV)) (copySwapV_unitary (playerSwapV_unitary hU))
    (copySwapPsi (playerSwapPsi ψ)) p q
  linarith

set_option maxHeartbeats 400000 in
theorem evalFastBlock_nonneg {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB))
    (d : ℕ) (tagVT : ValTree TagN) (certs : ℕ → CertTree)
    (hcerts : ∀ x y : Fin 4, checkCertTree x.val y.val d tagVT (certs (4 * x.val + y.val)) = true)
    (blk : FastBlock) (hval : blk.valid = true) (resT : IntTree)
    (heval : evalFastBlock d (fun i => (certs i).toKeyTree) blk.rows = some resT) :
    resT.wf d ∧
    0 ≤ resT.eval (fun k => evalTagN U V ψ (tagVT.get d k)) d 0 1 := by
  let M : ℕ → ℝ := fun k => evalTagN U V ψ (tagVT.get d k)
  let n := blk.rows.length
  have hrow_v : ∀ i : Fin n, (blk.rows[i]).valid blk.rank = true := by
    intro i; simp only [FastBlock.valid, List.all_eq_true] at hval
    exact hval _ (List.getElem_mem i.isLt)
  have hrow_f : ∀ i : Fin n, blk.rows[i].f < 4 := fun i => FastRow.valid_f (hrow_v i)
  have hrow_g : ∀ i : Fin n, blk.rows[i].g < 4 := fun i => FastRow.valid_g (hrow_v i)
  have hrow_x : ∀ i : Fin n, blk.rows[i].x < 4 := fun i => FastRow.valid_x (hrow_v i)
  have hrow_fac : ∀ i : Fin n, blk.rows[i].fac.length = blk.rank := fun i => FastRow.valid_fac (hrow_v i)
  let Sij : Fin n → Fin n → ℝ := fun i j =>
    ∑ p : Fin 6, ∑ q : Fin 6,
      ((correlC ⟨blk.rows[i].f, hrow_f i⟩ ⟨blk.rows[j].f, hrow_f j⟩ p *
        correlC ⟨blk.rows[i].g, hrow_g i⟩ ⟨blk.rows[j].g, hrow_g j⟩ q : ℤ) : ℝ) *
      symEntry U V ψ (⟨blk.rows[i].x, hrow_x i⟩, blk.rows[i].a, blk.rows[i].b)
        (⟨blk.rows[j].x, hrow_x j⟩, relabelW p q blk.rows[j].a, relabelW p q blk.rows[j].b)
  let Dval : Fin n → Fin n → ℝ := fun i j =>
    4 * (dotList blk.rows[i].fac blk.rows[j].fac 0 : ℝ)
  let pairVal (ri rj : FastRow) (hi : ri.valid blk.rank = true) (hj : rj.valid blk.rank = true) (mult : ℤ) : ℝ :=
    (mult : ℝ) * (dotList ri.fac rj.fac 0 : ℝ) *
    ∑ p : Fin 6, ∑ q : Fin 6,
      ((correlC ⟨ri.f, FastRow.valid_f hi⟩ ⟨rj.f, FastRow.valid_f hj⟩ p *
        correlC ⟨ri.g, FastRow.valid_g hi⟩ ⟨rj.g, FastRow.valid_g hj⟩ q : ℤ) : ℝ) *
      symEntry U V ψ
        (⟨ri.x, FastRow.valid_x hi⟩, ri.a, ri.b)
        (⟨rj.x, FastRow.valid_x hj⟩, relabelW p q rj.a, relabelW p q rj.b)
  have hsum_cons : ∀ (a : FastRow) (as : List FastRow) (f : Fin (a :: as).length → ℝ),
      (∑ k : Fin (a :: as).length, f k) =
      f ⟨0, Nat.zero_lt_succ _⟩ + ∑ k : Fin as.length, f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ :=
    fun _ as f => Fin.sum_univ_succ (n := as.length) f
  have hrec : ∀ (l prev : List FastRow) (t0 tF : IntTree) (prevF : List FastRow),
      t0.wf d → (hl : ∀ r ∈ l, r.valid blk.rank = true) → (hp : ∀ r ∈ prev, r.valid blk.rank = true) →
      addChunkRows d (fun i => (certs i).toKeyTree) l prev t0 = some (tF, prevF) →
      tF.wf d ∧
      tF.eval M d 0 1 = t0.eval M d 0 1 +
        ∑ i : Fin l.length,
          (pairVal l[i] l[i] (hl _ (List.getElem_mem i.isLt)) (hl _ (List.getElem_mem i.isLt)) 4 +
           (∑ j : Fin l.length, if j.val < i.val then
             pairVal l[i] l[j] (hl _ (List.getElem_mem i.isLt)) (hl _ (List.getElem_mem j.isLt)) 8 else 0) +
           ∑ k : Fin prev.length,
             pairVal l[i] prev[k] (hl _ (List.getElem_mem i.isLt)) (hp _ (List.getElem_mem k.isLt)) 8) := by
    intro l; induction l with
    | nil =>
      intro prev t0 tF prevF hwf0 _ _ h
      simp only [addChunkRows, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp [hwf0]
    | cons ri rest ih =>
      intro prev t0 tF prevF hwf0 hl hp h
      have hri_v : ri.valid blk.rank = true := hl ri (List.mem_cons_self ..)
      have hrest_v : ∀ r ∈ rest, r.valid blk.rank = true := fun r hr => hl r (List.mem_cons_of_mem _ hr)
      have hprev'_v : ∀ r ∈ ri :: prev, r.valid blk.rank = true := by
        intro r hr; rcases List.mem_cons.mp hr with rfl | hm; exact hri_v; exact hp r hm
      simp only [addChunkRows, bind] at h
      cases hrow : addRowAgainst d (fun i => (certs i).toKeyTree) ri prev t0 with
      | none => simp [hrow] at h
      | some t1 =>
        simp only [hrow] at h
        unfold addRowAgainst at hrow; simp only [bind] at hrow
        cases hdiag : addPairOrbit d (fun i => (certs i).toKeyTree) ri ri 4 t0 with
        | none => simp [hdiag] at hrow
        | some td =>
          simp only [hdiag] at hrow
          obtain ⟨hwfd, hevd⟩ := addPairOrbit_sound hU hV ψ d tagVT certs hcerts blk.rank ri ri hri_v hri_v 4 t0 td hwf0 hdiag
          have hfp : ∀ (ps : List FastRow) (u v : IntTree), u.wf d → (hps : ∀ r ∈ ps, r.valid blk.rank = true) →
              ps.foldlM (fun t rj => addPairOrbit d (fun i => (certs i).toKeyTree) ri rj 8 t) u = some v →
              v.wf d ∧ v.eval M d 0 1 = u.eval M d 0 1 +
                ∑ k : Fin ps.length, pairVal ri ps[k] hri_v (hps _ (List.getElem_mem k.isLt)) 8 := by
            intro ps; induction ps with
            | nil => intro u v hu _ hfl; simp only [List.foldlM_nil, pure, Option.some.injEq] at hfl; subst hfl; simp [hu]
            | cons rj rs ihrs =>
              intro u v hu hps hfl
              have hrj_v := hps rj (List.mem_cons_self ..)
              have hrs_v : ∀ r ∈ rs, r.valid blk.rank = true := fun r hr => hps r (List.mem_cons_of_mem _ hr)
              simp only [List.foldlM_cons, bind] at hfl
              cases ho : addPairOrbit d (fun i => (certs i).toKeyTree) ri rj 8 u with
              | none => simp [ho] at hfl
              | some u1 =>
                simp only [ho] at hfl
                obtain ⟨hu1, hev1⟩ := addPairOrbit_sound hU hV ψ d tagVT certs hcerts blk.rank ri rj hri_v hrj_v 8 u u1 hu ho
                have hpair1 : u1.eval M d 0 1 = u.eval M d 0 1 + pairVal ri rj hri_v hrj_v 8 := hev1
                obtain ⟨hv, hevv⟩ := ihrs u1 v hu1 hrs_v hfl
                refine ⟨hv, ?_⟩
                rw [hevv, hpair1, hsum_cons rj rs]
                simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ]
                ring
          obtain ⟨hwf1, hev1⟩ := hfp prev td t1 hwfd hp hrow
          have hdiag1 : td.eval M d 0 1 = t0.eval M d 0 1 + pairVal ri ri hri_v hri_v 4 := hevd
          obtain ⟨hwfF, hevF⟩ := ih (ri :: prev) t1 tF prevF hwf1 hrest_v hprev'_v h
          refine ⟨hwfF, ?_⟩
          rw [hevF, hev1, hdiag1, hsum_cons ri rest]
          simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
            Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
          have hshift : ∀ i : Fin rest.length,
              (∑ j : Fin (ri :: rest).length, if j.val < i.val + 1 then
                pairVal rest[i] (ri :: rest)[j] (hrest_v _ (List.getElem_mem i.isLt)) (hl _ (List.getElem_mem j.isLt)) 8 else 0) +
              (∑ k : Fin prev.length,
                pairVal rest[i] prev[k] (hrest_v _ (List.getElem_mem i.isLt)) (hp _ (List.getElem_mem k.isLt)) 8) =
              (∑ j : Fin rest.length, if j.val < i.val then
                pairVal rest[i] rest[j] (hrest_v _ (List.getElem_mem i.isLt)) (hrest_v _ (List.getElem_mem j.isLt)) 8 else 0) +
              (∑ k : Fin (ri :: prev).length,
                pairVal rest[i] (ri :: prev)[k] (hrest_v _ (List.getElem_mem i.isLt)) (hprev'_v _ (List.getElem_mem k.isLt)) 8) := by
            intro i
            rw [hsum_cons ri rest, hsum_cons ri prev]
            simp only [Fin.getElem_fin, Nat.zero_lt_succ, ↓reduceIte,
              Nat.succ_lt_succ_iff, List.getElem_cons_zero, List.getElem_cons_succ]
            ring
          have hsum_eq : ∑ i : Fin rest.length,
              (pairVal rest[i] rest[i] (hrest_v _ (List.getElem_mem i.isLt)) (hrest_v _ (List.getElem_mem i.isLt)) 4 +
                (∑ j : Fin (ri :: rest).length, if j.val < i.val + 1 then
                  pairVal rest[i] (ri :: rest)[j] (hrest_v _ (List.getElem_mem i.isLt)) (hl _ (List.getElem_mem j.isLt)) 8 else 0) +
                ∑ k : Fin prev.length,
                  pairVal rest[i] prev[k] (hrest_v _ (List.getElem_mem i.isLt)) (hp _ (List.getElem_mem k.isLt)) 8) =
              ∑ i : Fin rest.length,
              (pairVal rest[i] rest[i] (hrest_v _ (List.getElem_mem i.isLt)) (hrest_v _ (List.getElem_mem i.isLt)) 4 +
                (∑ j : Fin rest.length, if j.val < i.val then
                  pairVal rest[i] rest[j] (hrest_v _ (List.getElem_mem i.isLt)) (hrest_v _ (List.getElem_mem j.isLt)) 8 else 0) +
                ∑ k : Fin (ri :: prev).length,
                  pairVal rest[i] (ri :: prev)[k] (hrest_v _ (List.getElem_mem i.isLt)) (hprev'_v _ (List.getElem_mem k.isLt)) 8) := by
            refine Finset.sum_congr rfl fun i _ => by linarith [hshift i]
          simp only [Fin.getElem_fin] at hsum_eq
          rw [← hsum_eq]; ring
  unfold evalFastBlock at heval
  simp only [bind, pure] at heval
  cases hc : addChunkRows d (fun i => (certs i).toKeyTree) blk.rows [] (IntTree.zero d) with
  | none => simp [hc] at heval
  | some p =>
    rcases p with ⟨tF, prevF⟩
    simp only [hc, Option.bind_some, Option.some.injEq] at heval
    subst heval
    have hall : ∀ r ∈ blk.rows, r.valid blk.rank = true := by
      simp only [FastBlock.valid, List.all_eq_true] at hval; exact hval
    obtain ⟨hwfF, hevF⟩ := hrec blk.rows [] (IntTree.zero d) tF prevF (IntTree.wf_zero d) hall (by simp) hc
    refine ⟨hwfF, ?_⟩
    rw [hevF, IntTree.eval_zero, zero_add]
    have hSij_symm : ∀ i j : Fin n, Sij i j = Sij j i := by
      intro i j; unfold Sij
      let inv6E : Fin 6 ≃ Fin 6 :=
        ⟨inv6, inv6, fun p => by fin_cases p <;> decide, fun p => by fin_cases p <;> decide⟩
      refine (Equiv.sum_comp inv6E _).symm.trans ?_
      refine Finset.sum_congr rfl fun p _ => ?_
      refine (Equiv.sum_comp inv6E _).symm.trans ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [inv6E, Equiv.coe_fn_mk]
      have hcsw : ∀ (f1 f2 : Fin 4) (r : Fin 6), correlC f1 f2 (inv6 r) = correlC f2 f1 r := by
        decide
      rw [hcsw, hcsw]
      apply congrArg (_ * ·)
      have hse_rel : ∀ (p q : Fin 6) (u v : Fin 4 × List ℕ × List ℕ),
          symEntry U V ψ (u.1, relabelW p q u.2.1, relabelW p q u.2.2)
            (v.1, relabelW p q v.2.1, relabelW p q v.2.2) = symEntry U V ψ u v := by
        intro p q u v; unfold symEntry
        rw [← relabelW_reverse, ← relabelW_joinW, ← relabelW_reverse, ← relabelW_joinW,
            chargeW_relabelW, chargeW_relabelW, sign16_relabelMask, symMom_relabel]
      rw [← hse_rel p q]
      dsimp only
      rw [← relabelW_mul6, ← relabelW_mul6, mul6_inv6_right, mul6_inv6_right,
          relabelW_zero, relabelW_zero, symEntry_comm_fast hU hV]
    have hDval_symm : ∀ i j : Fin n, Dval i j = Dval j i := by
      intro i j; unfold Dval
      rw [dotList_eq_sum _ _ (hrow_fac i) (hrow_fac j), dotList_eq_sum _ _ (hrow_fac j) (hrow_fac i)]
      apply congrArg (4 * ·); refine Finset.sum_congr rfl fun c _ => mul_comm _ _
    have htri : ∑ i : Fin n,
        (pairVal blk.rows[i] blk.rows[i] (hall _ (List.getElem_mem i.isLt)) (hall _ (List.getElem_mem i.isLt)) 4 +
         (∑ j : Fin n, if j.val < i.val then
           pairVal blk.rows[i] blk.rows[j] (hall _ (List.getElem_mem i.isLt)) (hall _ (List.getElem_mem j.isLt)) 8 else 0) +
         ∑ k : Fin ([] : List FastRow).length,
           pairVal blk.rows[i] ([] : List FastRow)[k] (hall _ (List.getElem_mem i.isLt)) (absurd k.isLt (Nat.not_lt_zero _)) 8) =
        ∑ i : Fin n, ∑ j : Fin n, Dval i j * Sij i j := by
      have hsplit : ∀ i : Fin n,
          (pairVal blk.rows[i] blk.rows[i] (hall _ (List.getElem_mem i.isLt)) (hall _ (List.getElem_mem i.isLt)) 4 +
           (∑ j : Fin n, if j.val < i.val then
             pairVal blk.rows[i] blk.rows[j] (hall _ (List.getElem_mem i.isLt)) (hall _ (List.getElem_mem j.isLt)) 8 else 0) +
           ∑ k : Fin ([] : List FastRow).length,
             pairVal blk.rows[i] ([] : List FastRow)[k] (hall _ (List.getElem_mem i.isLt)) (absurd k.isLt (Nat.not_lt_zero _)) 8) =
          (∑ j : Fin n, if j.val = i.val then Dval i j * Sij i j else 0) +
          (∑ j : Fin n, if j.val < i.val then Dval i j * Sij i j else 0) +
          (∑ j : Fin n, if j.val < i.val then Dval i j * Sij i j else 0) := by
        intro i
        have h0 : (∑ k : Fin ([] : List FastRow).length,
            pairVal blk.rows[i] ([] : List FastRow)[k] (hall _ (List.getElem_mem i.isLt)) (absurd k.isLt (Nat.not_lt_zero _)) 8) = 0 :=
          Fin.sum_univ_zero _
        rw [h0, add_zero]
        have hdiag : (∑ j : Fin n, if j.val = i.val then Dval i j * Sij i j else 0) =
            pairVal blk.rows[i] blk.rows[i] (hall _ (List.getElem_mem i.isLt)) (hall _ (List.getElem_mem i.isLt)) 4 := by
          have : ∀ j : Fin n, (if j.val = i.val then Dval i j * Sij i j else 0) =
              if j = i then Dval i j * Sij i j else 0 := fun j => by
            by_cases h : j = i
            · subst h; simp
            · have h2 : j.val ≠ i.val := fun hv => h (Fin.ext hv)
              simp [h, h2]
          simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
        rw [hdiag, add_assoc, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · change (8 : ℝ) * _ * _ = (4 * _) * _ + (4 * _) * _; ring
        · simp
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap : (∑ i : Fin n, ∑ j : Fin n, if j.val < i.val then Dval i j * Sij i j else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then Dval i j * Sij i j else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hDval_symm j i, hSij_symm j i]
      conv_lhs => arg 2; rw [hswap]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j.val i.val with hlt | heq | hgt
      · have h1 : ¬ j.val = i.val := by omega
        have h2 : ¬ i.val < j.val := by omega
        simp [hlt, h1, h2]
      · simp [heq]
      · have h1 : ¬ j.val = i.val := by omega
        have h2 : ¬ j.val < i.val := by omega
        simp [hgt, h1, h2]
    rw [htri]
    have hpull : ∀ i j : Fin n,
        Dval i j * Sij i j =
        4 * ∑ c : Fin blk.rank,
          (((blk.rows[i].fac.getD c.val 0 * blk.rows[j].fac.getD c.val 0 : ℤ) : ℝ) * Sij i j) := by
      intro i j; unfold Dval
      rw [dotList_eq_sum _ _ (hrow_fac i) (hrow_fac j), mul_assoc, Finset.sum_mul]
      apply congrArg (4 * ·)
      refine Finset.sum_congr rfl fun c _ => by push_cast; ring
    simp_rw [hpull, ← Finset.mul_sum]
    have hcomm : (4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ c : Fin blk.rank,
        (((blk.rows[i].fac.getD c.val 0 * blk.rows[j].fac.getD c.val 0 : ℤ) : ℝ) * Sij i j) =
        4 * ∑ c : Fin blk.rank, ∑ i : Fin n, ∑ j : Fin n,
          (((blk.rows[i].fac.getD c.val 0 * blk.rows[j].fac.getD c.val 0 : ℤ) : ℝ) * Sij i j) := by
      apply congrArg (4 * ·)
      calc ∑ i, ∑ j, ∑ c, _ = ∑ i, ∑ c, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ c, ∑ i, ∑ j, _ := Finset.sum_comm
    rw [hcomm]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ => ?_)
    exact symMom_sos_col_nonneg hU hV ψ
      (fun i : Fin n => (⟨blk.rows[i].x, hrow_x i⟩, blk.rows[i].a, blk.rows[i].b))
      (fun i => ⟨blk.rows[i].f, hrow_f i⟩)
      (fun i => ⟨blk.rows[i].g, hrow_g i⟩)
      (fun i => blk.rows[i].fac.getD c.val 0)

theorem evalFastObj_sound {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB))
    (d : ℕ) (tagVT : ValTree TagN) (certs : ℕ → CertTree)
    (hcerts : ∀ x y : Fin 4, checkCertTree x.val y.val d tagVT (certs (4 * x.val + y.val)) = true)
    (scale : ℕ) (objT : IntTree)
    (hobj : evalFastObj d (fun i => (certs i).toKeyTree) scale = some objT) :
    objT.wf d ∧
    objT.eval (fun k => evalTagN U V ψ (tagVT.get d k)) d 0 1 =
      ((scale : ℝ) ^ 2) * ∑ x : Fin 4, ∑ y : Fin 4, symMom U V ψ x y [] [] := by
  let M : ℕ → ℝ := fun k => evalTagN U V ψ (tagVT.get d k)
  unfold evalFastObj at hobj
  have hfold4 : ∀ (step : IntTree → ℕ → Option IntTree) (g : Fin 4 → ℝ),
      (∀ (k : Fin 4) (a b : IntTree), a.wf d → step a k.val = some b →
        b.wf d ∧ b.eval M d 0 1 = a.eval M d 0 1 + g k) →
      ∀ (u v : IntTree), u.wf d → ([0, 1, 2, 3] : List ℕ).foldlM step u = some v →
        v.wf d ∧ v.eval M d 0 1 = u.eval M d 0 1 + ∑ k : Fin 4, g k := by
    intro step g hst u v hu h
    simp only [List.foldlM_cons, List.foldlM_nil, bind, pure] at h
    cases h0 : step u 0 with
    | none => simp only [h0, Option.bind_none] at h; cases h
    | some t0 =>
      simp only [h0, Option.bind_some] at h
      cases h1 : step t0 1 with
      | none => simp only [h1, Option.bind_none] at h; cases h
      | some t1 =>
        simp only [h1, Option.bind_some] at h
        cases h2 : step t1 2 with
        | none => simp only [h2, Option.bind_none] at h; cases h
        | some t2 =>
          simp only [h2, Option.bind_some] at h
          cases h3 : step t2 3 with
          | none => simp only [h3, Option.bind_none] at h; cases h
          | some t3 =>
            simp only [h3, Option.bind_some, Option.some.injEq] at h; subst h
            obtain ⟨w0, e0⟩ := hst 0 u t0 hu h0
            obtain ⟨w1, e1⟩ := hst 1 t0 t1 w0 h1
            obtain ⟨w2, e2⟩ := hst 2 t1 t2 w1 h2
            obtain ⟨w3, e3⟩ := hst 3 t2 t3 w2 h3
            refine ⟨w3, ?_⟩
            rw [e3, e2, e1, e0, Fin.sum_univ_four]; ring
  have hinner : ∀ (x : Fin 4) (u v : IntTree), u.wf d →
      ([0, 1, 2, 3] : List ℕ).foldlM (fun t2 y =>
        addRawMoment d (fun i => (certs i).toKeyTree) x.val y [] [] ((scale : ℤ) ^ 2) t2) u = some v →
      v.wf d ∧ v.eval M d 0 1 = u.eval M d 0 1 + ((scale : ℝ) ^ 2) * ∑ y : Fin 4, symMom U V ψ x y [] [] := by
    intro x u v hu h
    obtain ⟨wv, ev⟩ := hfold4
      (fun t2 y => addRawMoment d (fun i => (certs i).toKeyTree) x.val y [] [] ((scale : ℤ) ^ 2) t2)
      (fun y => ((scale : ℝ) ^ 2) * symMom U V ψ x y [] [])
      (fun y a b ha hr => by
        obtain ⟨hb, hev⟩ := addRawMoment_sound hU hV ψ d tagVT certs hcerts x y [] [] rfl rfl (by decide) _ a b ha hr
        refine ⟨hb, ?_⟩; simpa using hev) u v hu h
    refine ⟨wv, ?_⟩; rw [ev, Finset.mul_sum]
  obtain ⟨wf, ef⟩ := hfold4
    (fun t1 x => ([0, 1, 2, 3] : List ℕ).foldlM
      (fun t2 y => addRawMoment d (fun i => (certs i).toKeyTree) x y [] [] ((scale : ℤ) ^ 2) t2) t1)
    (fun x => ((scale : ℝ) ^ 2) * ∑ y : Fin 4, symMom U V ψ x y [] [])
    hinner (IntTree.zero d) objT (IntTree.wf_zero d) hobj
  refine ⟨wf, ?_⟩; rw [ef, IntTree.eval_zero, zero_add, Finset.mul_sum]

/-- **Master Fast Unconditional Upper Bound Theorem on `Clone2.Physical.omega2`**. -/
theorem omega2_le_of_fast_cert
    (d : ℕ) (hd : 1 ≤ d) (scale : ℕ) (hscale : 0 < scale)
    (tagVT : ValTree TagN) (certs : ℕ → CertTree)
    (hcerts : ∀ x y : Fin 4, checkCertTree x.val y.val d tagVT (certs (4 * x.val + y.val)) = true)
    (ht0 : tagVT.get d 0 = (0, 0, [], []))
    (ht1 : tagVT.get d 1 = (1, 1, [], []))
    (objT : IntTree) (hobj : evalFastObj d (fun i => (certs i).toKeyTree) scale = some objT)
    (blocks : List (FastBlock × IntTree))
    (hblks : ∀ p ∈ blocks, p.1.valid = true ∧
      evalFastBlock d (fun i => (certs i).toKeyTree) p.1.rows = some p.2)
    (finalT : IntTree)
    (hmerge : blocks.foldl (fun acc p => acc.merge p.2) objT = finalT)
    (upper : ℝ) (hupper_nn : 0 ≤ upper)
    (hub : ((max (finalT.get d 0) (finalT.get d 1) + finalT.l1Skip01 d 0 1 : ℤ) : ℝ) /
      (8 * (scale : ℝ) ^ 2) ≤ upper) :
    Clone2.Physical.omega2 ≤ upper := by
  have hs_eq : (4 + (16 * upper - 4)) / 16 = upper := by ring
  rw [← hs_eq, omega2_le_iff_gameBound, gameBound_iff_pure]
  intro dA dB _ _ U V hU hV ψ hψ
  rw [hs_eq]
  let M : ℕ → ℝ := fun k => evalTagN U V ψ (tagVT.get d k)
  let p : ℝ := (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re
  have hp_nn : 0 ≤ p := by
    change 0 ≤ (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re
    rw [payoff_eq_sum_norm_sq hU hV]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨hobj_wf, hobj_ev⟩ := evalFastObj_sound hU hV ψ d tagVT certs hcerts scale objT hobj
  have hfold : ∀ (bs : List (FastBlock × IntTree)) (acc : IntTree),
      acc.wf d → (∀ q ∈ bs, q.1.valid = true ∧ evalFastBlock d (fun i => (certs i).toKeyTree) q.1.rows = some q.2) →
      (bs.foldl (fun a q => a.merge q.2) acc).wf d ∧
      acc.eval M d 0 1 ≤ (bs.foldl (fun a q => a.merge q.2) acc).eval M d 0 1 := by
    intro bs; induction bs with
    | nil => intro acc hwf _; exact ⟨hwf, le_refl _⟩
    | cons q qs ih =>
      intro acc hwf hbs
      have hq := hbs q (List.mem_cons_self ..)
      have hqs : ∀ z ∈ qs, z.1.valid = true ∧ evalFastBlock d (fun i => (certs i).toKeyTree) z.1.rows = some z.2 :=
        fun z hz => hbs z (List.mem_cons_of_mem _ hz)
      obtain ⟨hq_wf, hq_nn⟩ := evalFastBlock_nonneg hU hV ψ d tagVT certs hcerts q.1 hq.1 q.2 hq.2
      have hm_wf := IntTree.wf_merge d acc q.2 hwf hq_wf
      obtain ⟨hf_wf, hf_le⟩ := ih (acc.merge q.2) hm_wf hqs
      refine ⟨hf_wf, ?_⟩
      simp only [List.foldl_cons]
      have hstep : acc.eval M d 0 1 ≤ (acc.merge q.2).eval M d 0 1 := by
        rw [IntTree.eval_merge M d 0 1 acc q.2 hwf hq_wf]; linarith
      exact hstep.trans hf_le
  obtain ⟨hfinal_wf, hge⟩ := hfold blocks objT hobj_wf hblks
  rw [hmerge] at hfinal_wf hge
  have hlb : 16 * (scale : ℝ) ^ 2 * p ^ 2 ≤ finalT.eval M d 0 1 := by
    have hcs := symMom_cauchy_schwarz hU hV ψ hψ
    have h1 : 16 * (scale : ℝ) ^ 2 * p ^ 2 ≤ objT.eval M d 0 1 := by
      rw [hobj_ev]; nlinarith [sq_nonneg (scale : ℝ)]
    exact h1.trans hge
  have hM0 : M 0 = symMom U V ψ 0 0 [] [] := by simp [M, ht0, evalTagN]
  have hM1 : M 1 = symMom U V ψ 1 1 [] [] := by simp [M, ht1, evalTagN]
  have hM0_nn : 0 ≤ M 0 := by rw [hM0]; exact symMom_00_nonneg U V ψ
  have hM1_nn : 0 ≤ M 1 := by rw [hM1]; exact symMom_11_nonneg U V ψ
  have hM_abs : ∀ k, 2 ≤ k → |M k| ≤ M 0 + M 1 := by
    intro k _
    rw [hM0, hM1]; unfold M evalTagN
    split_ifs with h
    · exact symMom_abs_le hU hV ψ ⟨_, h.1⟩ ⟨_, h.2⟩ _ _
    · rw [abs_zero]; exact add_nonneg (symMom_00_nonneg U V ψ) (symMom_11_nonneg U V ψ)
  have hub_eval := IntTree.eval_le_max_add_l1 M d hd finalT hfinal_wf hM0_nn hM1_nn hM_abs
  rw [hM0, hM1, symMom_00_add_11 hU hV ψ] at hub_eval
  have hsc_pos : (0 : ℝ) < (scale : ℝ) ^ 2 := by positivity
  have hbound : 16 * (scale : ℝ) ^ 2 * p ^ 2 ≤
      ((max (finalT.get d 0) (finalT.get d 1) + finalT.l1Skip01 d 0 1 : ℤ) : ℝ) * (2 * p) :=
    hlb.trans hub_eval
  have hlin : ((max (finalT.get d 0) (finalT.get d 1) + finalT.l1Skip01 d 0 1 : ℤ) : ℝ) ≤
      upper * (8 * (scale : ℝ) ^ 2) := (div_le_iff₀ (by positivity)).mp hub
  by_cases hp0 : p = 0
  · change p ≤ upper; rw [hp0]; exact hupper_nn
  · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
    have hmul : 16 * (scale : ℝ) ^ 2 * p ^ 2 ≤ upper * (8 * (scale : ℝ) ^ 2) * (2 * p) :=
      hbound.trans (mul_le_mul_of_nonneg_right hlin (by linarith))
    have hfact : 16 * (scale : ℝ) ^ 2 * p * (p - upper) ≤ 0 := by linarith
    have hpos : 0 < 16 * (scale : ℝ) ^ 2 * p := by positivity
    have hsub : p - upper ≤ 0 := nonpos_of_mul_nonpos_right hfact hpos
    change p ≤ upper; linarith

/-- Wrapper accepting precomputed `KeyTree` buckets so `CertTree.toKeyTree` is evaluated once per bucket
    instead of on every lookup during kernel reduction. -/
theorem omega2_le_of_fast_cert_keyed
    (d : ℕ) (hd : 1 ≤ d) (scale : ℕ) (hscale : 0 < scale)
    (tagVT : ValTree TagN) (certs : ℕ → CertTree) (buckets : ℕ → KeyTree)
    (hbuckets : (fun i => (certs i).toKeyTree) = buckets)
    (hcerts : ∀ x y : Fin 4, checkCertTree x.val y.val d tagVT (certs (4 * x.val + y.val)) = true)
    (ht0 : tagVT.get d 0 = (0, 0, [], []))
    (ht1 : tagVT.get d 1 = (1, 1, [], []))
    (objT : IntTree) (hobj : evalFastObj d buckets scale = some objT)
    (blocks : List (FastBlock × IntTree))
    (hblks : ∀ p ∈ blocks, p.1.valid = true ∧
      evalFastBlock d buckets p.1.rows = some p.2)
    (finalT : IntTree)
    (hmerge : blocks.foldl (fun acc p => acc.merge p.2) objT = finalT)
    (upper : ℝ) (hupper_nn : 0 ≤ upper)
    (hub : ((max (finalT.get d 0) (finalT.get d 1) + finalT.l1Skip01 d 0 1 : ℤ) : ℝ) /
      (8 * (scale : ℝ) ^ 2) ≤ upper) :
    Clone2.Physical.omega2 ≤ upper := by
  subst hbuckets
  exact omega2_le_of_fast_cert d hd scale hscale tagVT certs hcerts ht0 ht1 objT hobj
    blocks hblks finalT hmerge upper hupper_nn hub

/-- Sparse-tree (`IntTree.empty`) counterpart of `evalFastBlock_nonneg` via `addChunkRows_shift`. -/
theorem evalFastBlockS_nonneg {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB))
    (d : ℕ) (tagVT : ValTree TagN) (certs : ℕ → CertTree)
    (hcerts : ∀ x y : Fin 4, checkCertTree x.val y.val d tagVT (certs (4 * x.val + y.val)) = true)
    (blk : FastBlock) (hval : blk.valid = true) (resT : IntTree)
    (heval : evalFastBlockS d (fun i => (certs i).toKeyTree) blk.rows = some resT) :
    resT.wf d ∧
    0 ≤ resT.eval (fun k => evalTagN U V ψ (tagVT.get d k)) d 0 1 := by
  unfold evalFastBlockS at heval
  simp only [bind, pure] at heval
  cases hc : addChunkRows d (fun i => (certs i).toKeyTree) blk.rows [] .empty with
  | none => simp [hc] at heval
  | some p =>
    rcases p with ⟨tF, prevF⟩
    simp only [hc, Option.bind_some, Option.some.injEq] at heval
    subst heval
    have hsh := addChunkRows_shift d (fun i => (certs i).toKeyTree) blk.rows []
      (IntTree.zero d) .empty tF prevF (IntTree.wf_zero d) (IntTree.wf_empty d) hc
    rw [IntTree.merge_empty_right] at hsh
    have hdense : evalFastBlock d (fun i => (certs i).toKeyTree) blk.rows =
        some ((IntTree.zero d).merge tF) := by
      unfold evalFastBlock; simp [bind, pure, hsh.2]
    obtain ⟨_, hnn⟩ := evalFastBlock_nonneg hU hV ψ d tagVT certs hcerts blk hval _ hdense
    rw [IntTree.eval_merge _ d 0 1 (IntTree.zero d) tF (IntTree.wf_zero d) hsh.1,
        IntTree.eval_zero, zero_add] at hnn
    exact ⟨hsh.1, hnn⟩

/-- Sparse-tree (`IntTree.empty`) counterpart of `evalFastObj_sound`. -/
theorem evalFastObjS_sound {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ c, U c ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ c, V c ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (ψ : EuclideanSpace ℂ (Idx dA dB))
    (d : ℕ) (tagVT : ValTree TagN) (certs : ℕ → CertTree)
    (hcerts : ∀ x y : Fin 4, checkCertTree x.val y.val d tagVT (certs (4 * x.val + y.val)) = true)
    (scale : ℕ) (objT : IntTree)
    (hobj : evalFastObjS d (fun i => (certs i).toKeyTree) scale = some objT) :
    objT.wf d ∧
    objT.eval (fun k => evalTagN U V ψ (tagVT.get d k)) d 0 1 =
      ((scale : ℝ) ^ 2) * ∑ x : Fin 4, ∑ y : Fin 4, symMom U V ψ x y [] [] := by
  let M : ℕ → ℝ := fun k => evalTagN U V ψ (tagVT.get d k)
  unfold evalFastObjS at hobj
  have hfold4 : ∀ (step : IntTree → ℕ → Option IntTree) (g : Fin 4 → ℝ),
      (∀ (k : Fin 4) (a b : IntTree), a.wf d → step a k.val = some b →
        b.wf d ∧ b.eval M d 0 1 = a.eval M d 0 1 + g k) →
      ∀ (u v : IntTree), u.wf d → ([0, 1, 2, 3] : List ℕ).foldlM step u = some v →
        v.wf d ∧ v.eval M d 0 1 = u.eval M d 0 1 + ∑ k : Fin 4, g k := by
    intro step g hst u v hu h
    simp only [List.foldlM_cons, List.foldlM_nil, bind, pure] at h
    cases h0 : step u 0 with
    | none => simp only [h0, Option.bind_none] at h; cases h
    | some t0 =>
      simp only [h0, Option.bind_some] at h
      cases h1 : step t0 1 with
      | none => simp only [h1, Option.bind_none] at h; cases h
      | some t1 =>
        simp only [h1, Option.bind_some] at h
        cases h2 : step t1 2 with
        | none => simp only [h2, Option.bind_none] at h; cases h
        | some t2 =>
          simp only [h2, Option.bind_some] at h
          cases h3 : step t2 3 with
          | none => simp only [h3, Option.bind_none] at h; cases h
          | some t3 =>
            simp only [h3, Option.bind_some, Option.some.injEq] at h; subst h
            obtain ⟨w0, e0⟩ := hst 0 u t0 hu h0
            obtain ⟨w1, e1⟩ := hst 1 t0 t1 w0 h1
            obtain ⟨w2, e2⟩ := hst 2 t1 t2 w1 h2
            obtain ⟨w3, e3⟩ := hst 3 t2 t3 w2 h3
            refine ⟨w3, ?_⟩
            rw [e3, e2, e1, e0, Fin.sum_univ_four]; ring
  have hinner : ∀ (x : Fin 4) (u v : IntTree), u.wf d →
      ([0, 1, 2, 3] : List ℕ).foldlM (fun t2 y =>
        addRawMoment d (fun i => (certs i).toKeyTree) x.val y [] [] ((scale : ℤ) ^ 2) t2) u = some v →
      v.wf d ∧ v.eval M d 0 1 = u.eval M d 0 1 + ((scale : ℝ) ^ 2) * ∑ y : Fin 4, symMom U V ψ x y [] [] := by
    intro x u v hu h
    obtain ⟨wv, ev⟩ := hfold4
      (fun t2 y => addRawMoment d (fun i => (certs i).toKeyTree) x.val y [] [] ((scale : ℤ) ^ 2) t2)
      (fun y => ((scale : ℝ) ^ 2) * symMom U V ψ x y [] [])
      (fun y a b ha hr => by
        obtain ⟨hb, hev⟩ := addRawMoment_sound hU hV ψ d tagVT certs hcerts x y [] [] rfl rfl (by decide) _ a b ha hr
        refine ⟨hb, ?_⟩; simpa using hev) u v hu h
    refine ⟨wv, ?_⟩; rw [ev, Finset.mul_sum]
  obtain ⟨wf, ef⟩ := hfold4
    (fun t1 x => ([0, 1, 2, 3] : List ℕ).foldlM
      (fun t2 y => addRawMoment d (fun i => (certs i).toKeyTree) x y [] [] ((scale : ℤ) ^ 2) t2) t1)
    (fun x => ((scale : ℝ) ^ 2) * ∑ y : Fin 4, symMom U V ψ x y [] [])
    hinner .empty objT (IntTree.wf_empty d) hobj
  refine ⟨wf, ?_⟩; rw [ef, IntTree.eval_empty, zero_add, Finset.mul_sum]

/-- Master Fast Sparse-Tree Unconditional Upper Bound Theorem on `Clone2.Physical.omega2`. -/
theorem omega2_le_of_fast_cert_sparse
    (d : ℕ) (hd : 1 ≤ d) (scale : ℕ) (hscale : 0 < scale)
    (tagVT : ValTree TagN) (certs : ℕ → CertTree) (buckets : ℕ → KeyTree)
    (hbuckets : (fun i => (certs i).toKeyTree) = buckets)
    (hcerts : ∀ x y : Fin 4, checkCertTree x.val y.val d tagVT (certs (4 * x.val + y.val)) = true)
    (ht0 : tagVT.get d 0 = (0, 0, [], []))
    (ht1 : tagVT.get d 1 = (1, 1, [], []))
    (objT : IntTree) (hobj : evalFastObjS d buckets scale = some objT)
    (blocks : List (FastBlock × IntTree))
    (hblks : ∀ p ∈ blocks, p.1.valid = true ∧
      evalFastBlockS d buckets p.1.rows = some p.2)
    (finalT : IntTree)
    (hmerge : blocks.foldl (fun acc p => acc.merge p.2) objT = finalT)
    (upper : ℝ) (hupper_nn : 0 ≤ upper)
    (hub : ((max (finalT.get d 0) (finalT.get d 1) + finalT.l1Skip01 d 0 1 : ℤ) : ℝ) /
      (8 * (scale : ℝ) ^ 2) ≤ upper) :
    Clone2.Physical.omega2 ≤ upper := by
  subst hbuckets
  have hs_eq : (4 + (16 * upper - 4)) / 16 = upper := by ring
  rw [← hs_eq, omega2_le_iff_gameBound, gameBound_iff_pure]
  intro dA dB _ _ U V hU hV ψ hψ
  rw [hs_eq]
  let M : ℕ → ℝ := fun k => evalTagN U V ψ (tagVT.get d k)
  let p : ℝ := (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re
  have hp_nn : 0 ≤ p := by
    change 0 ≤ (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re
    rw [payoff_eq_sum_norm_sq hU hV]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨hobj_wf, hobj_ev⟩ := evalFastObjS_sound hU hV ψ d tagVT certs hcerts scale objT hobj
  have hfold : ∀ (bs : List (FastBlock × IntTree)) (acc : IntTree),
      acc.wf d → (∀ q ∈ bs, q.1.valid = true ∧ evalFastBlockS d (fun i => (certs i).toKeyTree) q.1.rows = some q.2) →
      (bs.foldl (fun a q => a.merge q.2) acc).wf d ∧
      acc.eval M d 0 1 ≤ (bs.foldl (fun a q => a.merge q.2) acc).eval M d 0 1 := by
    intro bs; induction bs with
    | nil => intro acc hwf _; exact ⟨hwf, le_refl _⟩
    | cons q qs ih =>
      intro acc hwf hbs
      have hq := hbs q (List.mem_cons_self ..)
      have hqs : ∀ z ∈ qs, z.1.valid = true ∧ evalFastBlockS d (fun i => (certs i).toKeyTree) z.1.rows = some z.2 :=
        fun z hz => hbs z (List.mem_cons_of_mem _ hz)
      obtain ⟨hq_wf, hq_nn⟩ := evalFastBlockS_nonneg hU hV ψ d tagVT certs hcerts q.1 hq.1 q.2 hq.2
      have hm_wf := IntTree.wf_merge d acc q.2 hwf hq_wf
      obtain ⟨hf_wf, hf_le⟩ := ih (acc.merge q.2) hm_wf hqs
      refine ⟨hf_wf, ?_⟩
      simp only [List.foldl_cons]
      have hstep : acc.eval M d 0 1 ≤ (acc.merge q.2).eval M d 0 1 := by
        rw [IntTree.eval_merge M d 0 1 acc q.2 hwf hq_wf]; linarith
      exact hstep.trans hf_le
  obtain ⟨hfinal_wf, hge⟩ := hfold blocks objT hobj_wf hblks
  rw [hmerge] at hfinal_wf hge
  have hlb : 16 * (scale : ℝ) ^ 2 * p ^ 2 ≤ finalT.eval M d 0 1 := by
    have hcs := symMom_cauchy_schwarz hU hV ψ hψ
    have h1 : 16 * (scale : ℝ) ^ 2 * p ^ 2 ≤ objT.eval M d 0 1 := by
      rw [hobj_ev]; nlinarith [sq_nonneg (scale : ℝ)]
    exact h1.trans hge
  have hM0 : M 0 = symMom U V ψ 0 0 [] [] := by simp [M, ht0, evalTagN]
  have hM1 : M 1 = symMom U V ψ 1 1 [] [] := by simp [M, ht1, evalTagN]
  have hM0_nn : 0 ≤ M 0 := by rw [hM0]; exact symMom_00_nonneg U V ψ
  have hM1_nn : 0 ≤ M 1 := by rw [hM1]; exact symMom_11_nonneg U V ψ
  have hM_abs : ∀ k, 2 ≤ k → |M k| ≤ M 0 + M 1 := by
    intro k _
    rw [hM0, hM1]; unfold M evalTagN
    split_ifs with h
    · exact symMom_abs_le hU hV ψ ⟨_, h.1⟩ ⟨_, h.2⟩ _ _
    · rw [abs_zero]; exact add_nonneg (symMom_00_nonneg U V ψ) (symMom_11_nonneg U V ψ)
  have hub_eval := IntTree.eval_le_max_add_l1 M d hd finalT hfinal_wf hM0_nn hM1_nn hM_abs
  rw [hM0, hM1, symMom_00_add_11 hU hV ψ] at hub_eval
  have hsc_pos : (0 : ℝ) < (scale : ℝ) ^ 2 := by positivity
  have hbound : 16 * (scale : ℝ) ^ 2 * p ^ 2 ≤
      ((max (finalT.get d 0) (finalT.get d 1) + finalT.l1Skip01 d 0 1 : ℤ) : ℝ) * (2 * p) :=
    hlb.trans hub_eval
  have hlin : ((max (finalT.get d 0) (finalT.get d 1) + finalT.l1Skip01 d 0 1 : ℤ) : ℝ) ≤
      upper * (8 * (scale : ℝ) ^ 2) := (div_le_iff₀ (by positivity)).mp hub
  by_cases hp0 : p = 0
  · change p ≤ upper; rw [hp0]; exact hupper_nn
  · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
    have hmul : 16 * (scale : ℝ) ^ 2 * p ^ 2 ≤ upper * (8 * (scale : ℝ) ^ 2) * (2 * p) :=
      hbound.trans (mul_le_mul_of_nonneg_right hlin (by linarith))
    have hfact : 16 * (scale : ℝ) ^ 2 * p * (p - upper) ≤ 0 := by linarith
    have hpos : 0 < 16 * (scale : ℝ) ^ 2 * p := by positivity
    have hsub : p - upper ≤ 0 := nonpos_of_mul_nonpos_right hfact hpos
    change p ≤ upper; linarith

end Clone2.SOS.Fast
