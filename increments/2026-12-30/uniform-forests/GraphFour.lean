import SeparatedFour

/-!
# Bridging `SimpleGraph` spanning forests to Titov's `Part4` algebra

Connects `Part4.Delta_mixture_nonneg` and `threeTerminal_ineq` / `threeTerminal_linear`
directly to finite `SimpleGraph` spanning-forest counts (`Z P B` with forced forest `P`
whose marked edges `e = {t₀, t₁}` and `f = {t₂, t₃}` lie in 4 distinct `P`-components).

Proves:
- `acyclic_iff_card_add_comp`: `F` is acyclic iff `|F| + |cc(F)| = |V|` (with `≥` always).
- `basisPart_mul_glued`: forest gluing at 4 distinct terminals matches `Part4.mul`.
- `partVec_append_glued`: `partVec (E₁ ++ E₂) = Part4.mul (partVec E₁) (partVec E₂)`
  whenever `E₁` and `E₂` are edge-disjoint and meet only at `{t₀, t₁, t₂, t₃}`.
- `Delta_partVec_eq_forest`: `0 ≤ Part4.Delta (partVec E t₀ t₁ t₂ t₃)` iff
  `w(all) * w(all ∪ {e, f}) ≤ w(all ∪ {e}) * w(all ∪ {f})`.
- `GoodPiece_of_graph_piece`: every `(0,1)`-piece, `(2,3)`-piece, `≤3`-terminal piece,
  and `(0,1,h)+(2,3,h)` private-vertex join yields a `GoodPiece` (after stripping `(0,1)`
  and `(2,3)` marked factors).

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
-/

namespace ForestStability

open SimpleGraph

/-- Finite inductive index of the 15 partitions of `{0, 1, 2, 3}`. -/
inductive P4 : Type
  | c1 | e12 | e34 | e13 | e14 | e23 | e24
  | t1 | t2 | t3 | t4 | r0 | rp | rm | u
  deriving DecidableEq, Repr

namespace P4

def all : List P4 :=
  [c1, e12, e34, e13, e14, e23, e24, t1, t2, t3, t4, r0, rp, rm, u]

lemma mem_all (p : P4) : p ∈ all := by cases p <;> simp [all]

/-- Rank = `4 - (# blocks)`. -/
def rank : P4 → ℕ
  | c1 => 0
  | e12 | e34 | e13 | e14 | e23 | e24 => 1
  | t1 | t2 | t3 | t4 | r0 | rp | rm => 2
  | u => 3

/-- Number of blocks on `{0, 1, 2, 3}`. -/
def blocks : P4 → ℕ := fun p => 4 - p.rank

/-- Equivalence relation on `Fin 4` encoded as a Boolean predicate. -/
def rel : P4 → Fin 4 → Fin 4 → Bool
  | c1,  i, j => i == j
  | e12, i, j => i == j || (i == 0 && j == 1) || (i == 1 && j == 0)
  | e34, i, j => i == j || (i == 2 && j == 3) || (i == 3 && j == 2)
  | e13, i, j => i == j || (i == 0 && j == 2) || (i == 2 && j == 0)
  | e14, i, j => i == j || (i == 0 && j == 3) || (i == 3 && j == 0)
  | e23, i, j => i == j || (i == 1 && j == 2) || (i == 2 && j == 1)
  | e24, i, j => i == j || (i == 1 && j == 3) || (i == 3 && j == 1)
  | t1,  i, j => i == j || (i != 0 && j != 0)
  | t2,  i, j => i == j || (i != 1 && j != 1)
  | t3,  i, j => i == j || (i != 2 && j != 2)
  | t4,  i, j => i == j || (i != 3 && j != 3)
  | r0,  i, j => (i.val / 2) == (j.val / 2)
  | rp,  i, j => (i.val % 2) == (j.val % 2)
  | rm,  i, j => ((i == 0 || i == 3) == (j == 0 || j == 3))
  | u,   _, _ => true

/-- Classify any Boolean relation on `Fin 4` into `P4` by matching `rel`. -/
def classify (r01 r02 r03 r12 r13 r23 : Bool) : P4 :=
  if r01 then
    if r02 then
      if r03 then u else t4
    else if r03 then t3 else if r23 then r0 else e12
  else if r02 then
    if r03 then t2 else if r13 then rp else e13
  else if r03 then
    if r12 then rm else e14
  else if r12 then
    if r13 then t1 else e23
  else if r13 then e24
  else if r23 then e34
  else c1

/-- 4-step transitive closure of `p.rel ∨ q.rel` on `Fin 4` (sufficient for 4 elements). -/
def joinStep (r : Fin 4 → Fin 4 → Bool) (i j : Fin 4) : Bool :=
  r i j || [0, 1, 2, 3].any (fun k : Fin 4 => r i k && r k j)

def joinRel (p q : P4) (i j : Fin 4) : Bool :=
  let r0 (a b : Fin 4) := p.rel a b || q.rel a b
  let r1 := joinStep r0
  let r2 := joinStep r1
  joinStep r2 i j

def join (p q : P4) : P4 :=
  let r := joinRel p q
  classify (r 0 1) (r 0 2) (r 0 3) (r 1 2) (r 1 3) (r 2 3)

def mulOpt (p q : P4) : Option P4 :=
  let r := join p q
  if p.rank + q.rank == r.rank then some r else none

def toPart4 : P4 → Part4
  | c1  => { c1  := 1 }
  | e12 => { e12 := 1 }
  | e34 => { e34 := 1 }
  | e13 => { e13 := 1 }
  | e14 => { e14 := 1 }
  | e23 => { e23 := 1 }
  | e24 => { e24 := 1 }
  | t1  => { t1  := 1 }
  | t2  => { t2  := 1 }
  | t3  => { t3  := 1 }
  | t4  => { t4  := 1 }
  | r0  => { r0  := 1 }
  | rp  => { rp  := 1 }
  | rm  => { rm  := 1 }
  | u   => { u   := 1 }

/-- `Nat`-valued coordinate vector of `Part4` for fast `decide` checking of `mulOpt`. -/
@[ext]
private structure Part4N where
  c1  : ℕ := 0
  e12 : ℕ := 0
  e34 : ℕ := 0
  e13 : ℕ := 0
  e14 : ℕ := 0
  e23 : ℕ := 0
  e24 : ℕ := 0
  t1  : ℕ := 0
  t2  : ℕ := 0
  t3  : ℕ := 0
  t4  : ℕ := 0
  r0  : ℕ := 0
  rp  : ℕ := 0
  rm  : ℕ := 0
  u   : ℕ := 0
  deriving DecidableEq

private def Part4N.toPart4 (a : Part4N) : Part4 where
  c1 := a.c1; e12 := a.e12; e34 := a.e34; e13 := a.e13; e14 := a.e14
  e23 := a.e23; e24 := a.e24; t1 := a.t1; t2 := a.t2; t3 := a.t3; t4 := a.t4
  r0 := a.r0; rp := a.rp; rm := a.rm; u := a.u

private def Part4N.mul (a b : Part4N) : Part4N where
  c1  := a.c1 * b.c1
  e12 := a.c1 * b.e12 + a.e12 * b.c1
  e34 := a.c1 * b.e34 + a.e34 * b.c1
  e13 := a.c1 * b.e13 + a.e13 * b.c1
  e14 := a.c1 * b.e14 + a.e14 * b.c1
  e23 := a.c1 * b.e23 + a.e23 * b.c1
  e24 := a.c1 * b.e24 + a.e24 * b.c1
  t1  := a.c1 * b.t1 + a.t1 * b.c1 + a.e23 * b.e24 + a.e24 * b.e23 +
         a.e23 * b.e34 + a.e34 * b.e23 + a.e24 * b.e34 + a.e34 * b.e24
  t2  := a.c1 * b.t2 + a.t2 * b.c1 + a.e13 * b.e14 + a.e14 * b.e13 +
         a.e13 * b.e34 + a.e34 * b.e13 + a.e14 * b.e34 + a.e34 * b.e14
  t3  := a.c1 * b.t3 + a.t3 * b.c1 + a.e12 * b.e14 + a.e14 * b.e12 +
         a.e12 * b.e24 + a.e24 * b.e12 + a.e14 * b.e24 + a.e24 * b.e14
  t4  := a.c1 * b.t4 + a.t4 * b.c1 + a.e12 * b.e13 + a.e13 * b.e12 +
         a.e12 * b.e23 + a.e23 * b.e12 + a.e13 * b.e23 + a.e23 * b.e13
  r0  := a.c1 * b.r0 + a.r0 * b.c1 + a.e12 * b.e34 + a.e34 * b.e12
  rp  := a.c1 * b.rp + a.rp * b.c1 + a.e13 * b.e24 + a.e24 * b.e13
  rm  := a.c1 * b.rm + a.rm * b.c1 + a.e14 * b.e23 + a.e23 * b.e14
  u   := a.c1 * b.u + a.u * b.c1 +
         a.e12 * (b.t1 + b.t2 + b.rp + b.rm) + (a.t1 + a.t2 + a.rp + a.rm) * b.e12 +
         a.e34 * (b.t3 + b.t4 + b.rp + b.rm) + (a.t3 + a.t4 + a.rp + a.rm) * b.e34 +
         a.e13 * (b.t1 + b.t3 + b.r0 + b.rm) + (a.t1 + a.t3 + a.r0 + a.rm) * b.e13 +
         a.e14 * (b.t1 + b.t4 + b.r0 + b.rp) + (a.t1 + a.t4 + a.r0 + a.rp) * b.e14 +
         a.e23 * (b.t2 + b.t3 + b.r0 + b.rp) + (a.t2 + a.t3 + a.r0 + a.rp) * b.e23 +
         a.e24 * (b.t2 + b.t4 + b.r0 + b.rm) + (a.t2 + a.t4 + a.r0 + a.rm) * b.e24

private def toPart4N : P4 → Part4N
  | c1  => { c1  := 1 }
  | e12 => { e12 := 1 }
  | e34 => { e34 := 1 }
  | e13 => { e13 := 1 }
  | e14 => { e14 := 1 }
  | e23 => { e23 := 1 }
  | e24 => { e24 := 1 }
  | t1  => { t1  := 1 }
  | t2  => { t2  := 1 }
  | t3  => { t3  := 1 }
  | t4  => { t4  := 1 }
  | r0  => { r0  := 1 }
  | rp  => { rp  := 1 }
  | rm  => { rm  := 1 }
  | u   => { u   := 1 }

private lemma toPart4N_cast (p : P4) : (toPart4N p).toPart4 = p.toPart4 := by
  cases p <;> simp [toPart4N, Part4N.toPart4, toPart4]

private lemma Part4N_mul_cast (a b : Part4N) :
    (a.mul b).toPart4 = Part4.mul a.toPart4 b.toPart4 := by
  ext <;> dsimp [Part4N.mul, Part4N.toPart4, Part4.mul] <;> push_cast <;> ring

private lemma mulN_check :
    all.all (fun p => all.all (fun q =>
      (toPart4N p).mul (toPart4N q) ==
        match mulOpt p q with | some r => toPart4N r | none => {})) = true := by
  decide

lemma mul_toPart4 (p q : P4) :
    Part4.mul p.toPart4 q.toPart4 =
      match mulOpt p q with | some r => r.toPart4 | none => Part4.zero := by
  have h := mulN_check
  rw [List.all_eq_true] at h
  have hp := h p (mem_all p)
  rw [List.all_eq_true] at hp
  have hq := beq_iff_eq.mp (hp q (mem_all q))
  rw [← toPart4N_cast p, ← toPart4N_cast q, ← Part4N_mul_cast, hq]
  cases mulOpt p q with
  | none => ext <;> simp [Part4N.toPart4, Part4.zero]
  | some r => exact toPart4N_cast r

private lemma join_rel_check :
    all.all (fun p => all.all (fun q =>
      [0, 1, 2, 3].all (fun i : Fin 4 => [0, 1, 2, 3].all (fun j : Fin 4 =>
        (join p q).rel i j == joinRel p q i j)))) = true := by
  decide

private lemma join_rel_symm_check :
    all.all (fun p => all.all (fun q =>
      [0, 1, 2, 3].all (fun i : Fin 4 => [0, 1, 2, 3].all (fun j : Fin 4 =>
        joinRel p q i j == joinRel p q j i)))) = true := by
  decide

private lemma join_rel_trans_check :
    all.all (fun p => all.all (fun q =>
      [0, 1, 2, 3].all (fun i : Fin 4 => [0, 1, 2, 3].all (fun j : Fin 4 =>
        [0, 1, 2, 3].all (fun k : Fin 4 =>
          !(joinRel p q i j && joinRel p q j k) || joinRel p q i k))))) = true := by
  decide

private lemma rel_eq_check :
    all.all (fun p => all.all (fun q =>
      !([0, 1, 2, 3].all (fun i : Fin 4 => [0, 1, 2, 3].all (fun j : Fin 4 =>
        p.rel i j == q.rel i j))) || (p == q))) = true := by
  decide

private lemma rel_refl_check :
    all.all (fun p => [0, 1, 2, 3].all (fun i : Fin 4 => p.rel i i)) = true := by
  decide

private lemma rel_symm_check :
    all.all (fun p => [0, 1, 2, 3].all (fun i : Fin 4 => [0, 1, 2, 3].all (fun j : Fin 4 =>
      !(p.rel i j) || p.rel j i))) = true := by
  decide

private lemma rel_trans_check :
    all.all (fun p => [0, 1, 2, 3].all (fun i : Fin 4 => [0, 1, 2, 3].all (fun j : Fin 4 =>
      [0, 1, 2, 3].all (fun k : Fin 4 => !(p.rel i j && p.rel j k) || p.rel i k)))) = true := by
  decide

private lemma mem_fin4 (i : Fin 4) : i ∈ ([0, 1, 2, 3] : List (Fin 4)) := by
  fin_cases i <;> simp

lemma rel_join_eq (p q : P4) (i j : Fin 4) : (join p q).rel i j = joinRel p q i j := by
  have h := join_rel_check
  rw [List.all_eq_true] at h
  have hp := h p (mem_all p); rw [List.all_eq_true] at hp
  have hq := hp q (mem_all q); rw [List.all_eq_true] at hq
  have hi := hq i (mem_fin4 i); rw [List.all_eq_true] at hi
  exact beq_iff_eq.mp (hi j (mem_fin4 j))

lemma eq_of_rel_eq {p q : P4} (h : ∀ i j : Fin 4, p.rel i j = q.rel i j) : p = q := by
  have hc := rel_eq_check
  rw [List.all_eq_true] at hc
  have hp := hc p (mem_all p); rw [List.all_eq_true] at hp
  have hq := hp q (mem_all q)
  have hall : ([0, 1, 2, 3] : List (Fin 4)).all (fun i =>
      ([0, 1, 2, 3] : List (Fin 4)).all (fun j => p.rel i j == q.rel i j)) = true := by
    rw [List.all_eq_true]; intro i _; rw [List.all_eq_true]; intro j _
    exact beq_iff_eq.mpr (h i j)
  rw [hall] at hq; simpa using hq

lemma joinRel_eq_eqvGen (p q : P4) (i j : Fin 4) :
    joinRel p q i j = true ↔ Relation.EqvGen (fun a b : Fin 4 => p.rel a b = true ∨ q.rel a b = true) i j := by
  constructor
  · intro h
    have hstep (r : Fin 4 → Fin 4 → Bool)
        (hr : ∀ a b, r a b = true → Relation.EqvGen (fun x y : Fin 4 => p.rel x y = true ∨ q.rel x y = true) a b)
        (a b : Fin 4) (hab : joinStep r a b = true) :
        Relation.EqvGen (fun x y : Fin 4 => p.rel x y = true ∨ q.rel x y = true) a b := by
      dsimp [joinStep] at hab
      rcases Bool.or_eq_true_iff.mp hab with h1 | h2
      · exact hr a b h1
      · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true, or_false] at h2
        rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Relation.EqvGen.trans _ _ _ (hr a 0 h1) (hr 0 b h2)
        · exact Relation.EqvGen.trans _ _ _ (hr a 1 h1) (hr 1 b h2)
        · exact Relation.EqvGen.trans _ _ _ (hr a 2 h1) (hr 2 b h2)
        · exact Relation.EqvGen.trans _ _ _ (hr a 3 h1) (hr 3 b h2)
    have h0 (a b : Fin 4) (hab : (p.rel a b || q.rel a b) = true) :
        Relation.EqvGen (fun x y : Fin 4 => p.rel x y = true ∨ q.rel x y = true) a b :=
      Relation.EqvGen.rel a b (Bool.or_eq_true_iff.mp hab)
    exact hstep _ (hstep _ (hstep _ h0)) i j h
  · intro h
    induction h with
    | rel a b hab =>
      have hm : (p.rel a b || q.rel a b) = true := Bool.or_eq_true_iff.mpr hab
      have hmono (r : Fin 4 → Fin 4 → Bool) (x y : Fin 4) (hr : r x y = true) :
          joinStep r x y = true := by dsimp [joinStep]; simp [hr]
      exact hmono _ a b (hmono _ a b (hmono _ a b hm))
    | refl a =>
      have hr : p.rel a a = true := by
        have hc := rel_refl_check; rw [List.all_eq_true] at hc
        have hp := hc p (mem_all p); rw [List.all_eq_true] at hp
        exact hp a (mem_fin4 a)
      have hmono (r : Fin 4 → Fin 4 → Bool) (x y : Fin 4) (h' : r x y = true) :
          joinStep r x y = true := by dsimp [joinStep]; simp [h']
      exact hmono _ a a (hmono _ a a (hmono _ a a (by simp [hr])))
    | symm a b _ ih =>
      have hc := join_rel_symm_check; rw [List.all_eq_true] at hc
      have hp := hc p (mem_all p); rw [List.all_eq_true] at hp
      have hq := hp q (mem_all q); rw [List.all_eq_true] at hq
      have hi := hq a (mem_fin4 a); rw [List.all_eq_true] at hi
      exact (beq_iff_eq.mp (hi b (mem_fin4 b))).symm.trans ih
    | trans a b c _ _ ih1 ih2 =>
      have hc := join_rel_trans_check; rw [List.all_eq_true] at hc
      have hp := hc p (mem_all p); rw [List.all_eq_true] at hp
      have hq := hp q (mem_all q); rw [List.all_eq_true] at hq
      have hi := hq a (mem_fin4 a); rw [List.all_eq_true] at hi
      have hj := hi b (mem_fin4 b); rw [List.all_eq_true] at hj
      have hk := hj c (mem_fin4 c)
      simp only [ih1, ih2, Bool.and_self, Bool.not_true, Bool.false_or] at hk
      exact hk

end P4

section GraphBridge
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Classify the connectivity partition of 4 vertices `(t₀, t₁, t₂, t₃)` in `G`. -/
noncomputable def p4OfGraph (G : SimpleGraph V) (t : Fin 4 → V) : P4 := by
  classical
  exact P4.classify
    (decide (G.Reachable (t 0) (t 1)))
    (decide (G.Reachable (t 0) (t 2)))
    (decide (G.Reachable (t 0) (t 3)))
    (decide (G.Reachable (t 1) (t 2)))
    (decide (G.Reachable (t 1) (t 3)))
    (decide (G.Reachable (t 2) (t 3)))

lemma p4OfGraph_rel (G : SimpleGraph V) (t : Fin 4 → V) (i j : Fin 4) :
    (p4OfGraph G t).rel i j = true ↔ G.Reachable (t i) (t j) := by
  classical
  unfold p4OfGraph P4.classify
  by_cases h01 : G.Reachable (t 0) (t 1) <;>
  by_cases h02 : G.Reachable (t 0) (t 2) <;>
  by_cases h03 : G.Reachable (t 0) (t 3) <;>
  by_cases h12 : G.Reachable (t 1) (t 2) <;>
  by_cases h13 : G.Reachable (t 1) (t 3) <;>
  by_cases h23 : G.Reachable (t 2) (t 3) <;>
  first
  | (exfalso; exact h12 (h01.symm.trans h02))
  | (exfalso; exact h13 (h01.symm.trans h03))
  | (exfalso; exact h23 (h02.symm.trans h03))
  | (exfalso; exact h02 (h01.trans h12))
  | (exfalso; exact h03 (h01.trans h13))
  | (exfalso; exact h03 (h02.trans h23))
  | (exfalso; exact h01 (h02.trans h12.symm))
  | (exfalso; exact h01 (h03.trans h13.symm))
  | (exfalso; exact h02 (h03.trans h23.symm))
  | (exfalso; exact h23 (h12.symm.trans h13))
  | (exfalso; exact h12 (h13.trans h23.symm))
  | (exfalso; exact h13 (h12.trans h23))
  | (fin_cases i <;> fin_cases j <;>
      simp [P4.rel, h01, h02, h03, h12, h13, h23,
        show G.Reachable (t 1) (t 0) ↔ G.Reachable (t 0) (t 1) from ⟨.symm, .symm⟩,
        show G.Reachable (t 2) (t 0) ↔ G.Reachable (t 0) (t 2) from ⟨.symm, .symm⟩,
        show G.Reachable (t 3) (t 0) ↔ G.Reachable (t 0) (t 3) from ⟨.symm, .symm⟩,
        show G.Reachable (t 2) (t 1) ↔ G.Reachable (t 1) (t 2) from ⟨.symm, .symm⟩,
        show G.Reachable (t 3) (t 1) ↔ G.Reachable (t 1) (t 3) from ⟨.symm, .symm⟩,
        show G.Reachable (t 3) (t 2) ↔ G.Reachable (t 2) (t 3) from ⟨.symm, .symm⟩,
        Reachable.refl])

/-- Exact Euler-characteristic bound and acyclicity characterization:
    for any loop-free finite edge set `F`, `|V| ≤ |F| + |cc(F)|`, with equality
    iff `fromEdgeSet F` is acyclic. -/
theorem card_le_and_acyclic_iff (F : Finset (Sym2 V))
    (hloop : ∀ e ∈ F, ¬ e.IsDiag) :
    Fintype.card V ≤ F.card + (compSets (F : Set (Sym2 V))).card ∧
    ((fromEdgeSet (F : Set (Sym2 V))).IsAcyclic ↔
      F.card + (compSets (F : Set (Sym2 V))).card = Fintype.card V) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, compSets_empty, Finset.card_empty, Finset.card_image_of_injective _
      (fun a b h => Finset.singleton_injective h), Finset.card_univ, zero_add]
    exact ⟨le_rfl, ⟨fun _ => rfl, fun _ => by
      rw [fromEdgeSet_empty]; exact isAcyclic_bot⟩⟩
  | @insert e F he ih =>
    have hloopF : ∀ e' ∈ F, ¬ e'.IsDiag := fun e' h => hloop e' (Finset.mem_insert_of_mem h)
    obtain ⟨hleF, hiffF⟩ := ih hloopF
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa using hloop s(u, v) (Finset.mem_insert_self _ _)
      have hcard_ins : (insert s(u, v) F).card = F.card + 1 := Finset.card_insert_of_notMem he
      have heq_sup : fromEdgeSet (insert s(u, v) F : Finset (Sym2 V)) =
          fromEdgeSet (F : Set (Sym2 V)) ⊔ SimpleGraph.edge u v := by
        rw [Finset.coe_insert, show insert s(u, v) (F : Set (Sym2 V)) = (F : Set (Sym2 V)) ∪ {s(u, v)}
          by ext x; simp, fromEdgeSet_union]
        rfl
      by_cases hreach : (fromEdgeSet (F : Set (Sym2 V))).Reachable u v
      · have hcs_same : compSets (insert s(u, v) F : Finset (Sym2 V)) =
            compSets (F : Set (Sym2 V)) := by
          ext C; simp only [compSets_mem_iff]
          refine exists_congr fun x => by
            have hreq : ∀ a b, (fromEdgeSet (insert s(u, v) F : Finset (Sym2 V))).Reachable a b ↔
                (fromEdgeSet (F : Set (Sym2 V))).Reachable a b := fun a b => by
              constructor
              · intro ⟨w⟩; induction w with
                | nil => exact .rfl
                | @cons x₁ x₂ _ hadj _ ihw =>
                  obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj _).mp hadj
                  rcases Finset.mem_insert.mp hmem with heq_e | hF'
                  · rcases Sym2.eq_iff.mp heq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact hreach.trans ihw
                    · exact hreach.symm.trans ihw
                  · exact (Adj.reachable ((fromEdgeSet_adj _).mpr ⟨hF', hne⟩)).trans ihw
              · intro hr
                exact hr.mono (fromEdgeSet_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
            have hceq : compOf ((insert s(u, v) F : Finset (Sym2 V)) : Set (Sym2 V)) x =
                compOf (F : Set (Sym2 V)) x := by ext y; simp only [mem_compOf, hreq]
            rw [hceq]
        rw [hcs_same, hcard_ins]
        have hnot_ac : ¬ (fromEdgeSet ((insert s(u, v) F : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic := by
          intro hac
          rw [heq_sup, isAcyclic_sup_fromEdgeSet_iff] at hac
          rcases hac.2 hreach with rfl | hadj
          · exact huv rfl
          · exact he ((fromEdgeSet_adj _).mp hadj).1
        refine ⟨by omega, ⟨fun h => (hnot_ac h).elim, fun h => by omega⟩⟩
      · have hcs_disj := compSets_insert_disjoint (F : Set (Sym2 V)) huv hreach
        simp only [Finset.coe_insert] at hcs_disj ⊢
        let Cu := compOf (F : Set (Sym2 V)) u
        let Cv := compOf (F : Set (Sym2 V)) v
        have hCu : Cu ∈ compSets (F : Set (Sym2 V)) := compSets_mem_iff.mpr ⟨u, rfl⟩
        have hCv : Cv ∈ compSets (F : Set (Sym2 V)) := compSets_mem_iff.mpr ⟨v, rfl⟩
        have hne : Cu ≠ Cv := fun eq => hreach (compOf_eq_iff.mp eq)
        have hnot_in : Cu ∪ Cv ∉ ((compSets (F : Set (Sym2 V))).erase Cu).erase Cv := by
          intro hm
          have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
          have hneCu := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1
          exact hneCu (compSets_eq_of_mem hmem (Finset.mem_union_left _ (self_mem_compOf _ _)) ▸
            (compSets_eq_of_mem hCu (self_mem_compOf _ _)).symm)
        have hcard_cs : (compSets (insert s(u, v) (F : Set (Sym2 V)))).card + 1 =
            (compSets (F : Set (Sym2 V))).card := by
          rw [hcs_disj, Finset.card_insert_of_notMem hnot_in,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hCv⟩),
            Finset.card_erase_of_mem hCu]
          have h2le : 2 ≤ (compSets (F : Set (Sym2 V))).card :=
            Finset.one_lt_card.mpr ⟨Cu, hCu, Cv, hCv, hne⟩
          omega
        have hsum_eq : (insert s(u, v) F).card + (compSets (insert s(u, v) (F : Set (Sym2 V)))).card =
            F.card + (compSets (F : Set (Sym2 V))).card := by omega
        have hac_iff : (fromEdgeSet (insert s(u, v) (F : Set (Sym2 V)))).IsAcyclic ↔
            (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic := by
          rw [show insert s(u, v) (F : Set (Sym2 V)) = (F : Set (Sym2 V)) ∪ {s(u, v)}
            by ext x; simp, fromEdgeSet_union]
          change (fromEdgeSet (F : Set (Sym2 V)) ⊔ SimpleGraph.edge u v).IsAcyclic ↔ _
          rw [isAcyclic_sup_fromEdgeSet_iff]
          exact ⟨fun h => h.1, fun h => ⟨h, fun hr => (hreach hr).elim⟩⟩
        rw [hsum_eq, hac_iff]
        exact ⟨hleF, hiffF⟩

/-- Component-count formula for the union of two disjoint forests meeting only at `T = {t₀, t₁, t₂, t₃}`:
    the union is acyclic iff the `P4` join of their terminal partitions is rank-additive! -/
theorem basisPart_mul_glued (F₁ F₂ : Finset (Sym2 V)) (S₁ S₂ : Finset V) (t : Fin 4 → V)
    (ht : Function.Injective t)
    (hloop₁ : ∀ e ∈ F₁, ¬ e.IsDiag) (hloop₂ : ∀ e ∈ F₂, ¬ e.IsDiag)
    (hac₁ : (fromEdgeSet (F₁ : Set (Sym2 V))).IsAcyclic)
    (hac₂ : (fromEdgeSet (F₂ : Set (Sym2 V))).IsAcyclic)
    (hdisjE : Disjoint F₁ F₂)
    (hS12 : Disjoint S₁ S₂)
    (hS1T : ∀ i : Fin 4, t i ∉ S₁) (hS2T : ∀ i : Fin 4, t i ∉ S₂)
    (hsupp₁ : ∀ e ∈ F₁, ∀ v ∈ e, v ∈ S₁ ∨ ∃ i, v = t i)
    (hsupp₂ : ∀ e ∈ F₂, ∀ v ∈ e, v ∈ S₂ ∨ ∃ i, v = t i) :
    let p := p4OfGraph (fromEdgeSet (F₁ : Set (Sym2 V))) t
    let q := p4OfGraph (fromEdgeSet (F₂ : Set (Sym2 V))) t
    ((fromEdgeSet ((F₁ ∪ F₂ : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic →
      (p4OfGraph (fromEdgeSet ((F₁ ∪ F₂ : Finset (Sym2 V)) : Set (Sym2 V))) t).toPart4 =
        Part4.mul p.toPart4 q.toPart4) ∧
    (¬ (fromEdgeSet ((F₁ ∪ F₂ : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic →
      Part4.mul p.toPart4 q.toPart4 = Part4.zero) := by
  classical
  intro p q
  let T : Finset V := Finset.univ.image t
  let H : Finset (Sym2 V) := F₁ ∪ F₂
  let r := p4OfGraph (fromEdgeSet (H : Set (Sym2 V))) t
  have hT_card : T.card = 4 := by
    rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
  have hreach_H_iff (i j : Fin 4) :
      (fromEdgeSet (H : Set (Sym2 V))).Reachable (t i) (t j) ↔
      Relation.EqvGen (fun a b : Fin 4 => p.rel a b = true ∨ q.rel a b = true) i j := by
    constructor
    · -- Induct on a walk in `H` from `t i` to `t j`, recording each visit to `T`!
      intro ⟨w⟩
      have hwalk : ∀ {a b : V} (q₀ : (fromEdgeSet (H : Set (Sym2 V))).Walk a b),
          ∀ i₀ j₀ : Fin 4, a = t i₀ → b = t j₀ →
            Relation.EqvGen (fun x y : Fin 4 => p.rel x y = true ∨ q.rel x y = true) i₀ j₀ := by
        intro a b q₀
        -- Strong induction on walk length: split at the first return to `T` after leaving `t i₀`!
        induction hlen : q₀.length using Nat.strong_induction_on generalizing a b with
        | _ n ih =>
          intro i₀ j₀ ha hb
          cases q₀ with
          | nil =>
            have : i₀ = j₀ := ht (ha.symm.trans hb)
            subst this; exact Relation.EqvGen.refl _
          | @cons _ x _ hadj rest =>
            -- Walk inside `S₁` or `S₂` stays in `F₁` or `F₂` until the next vertex in `T`!
            have hnext : ∀ {y z : V} (w₁ : (fromEdgeSet (H : Set (Sym2 V))).Walk y z),
                z = t j₀ → y ∈ S₁ → ∃ k : Fin 4, (fromEdgeSet (F₁ : Set (Sym2 V))).Reachable y (t k) ∧
                  ∃ w₂ : (fromEdgeSet (H : Set (Sym2 V))).Walk (t k) (t j₀), w₂.length ≤ w₁.length := by
              intro y z w₁ hz hy
              induction w₁ with
              | nil => subst hz; exact (hS1T j₀ hy).elim
              | @cons y₁ y₂ _ hstep rest' ihw =>
                obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj _).mp hstep
                have hF1 : s(y₁, y₂) ∈ F₁ := by
                  rcases Finset.mem_union.mp hmem with h1 | h2
                  · exact h1
                  · rcases hsupp₂ _ h2 y₁ (Sym2.mem_mk_left _ _) with hS2 | ⟨k, hk⟩
                    · exact (Finset.disjoint_left.mp hS12 hy hS2).elim
                    · exact (hS1T k (hk ▸ hy)).elim
                have h12 : (fromEdgeSet (F₁ : Set (Sym2 V))).Adj y₁ y₂ :=
                  (fromEdgeSet_adj _).mpr ⟨hF1, hne⟩
                rcases hsupp₁ _ hF1 y₂ (Sym2.mem_mk_right _ _) with h2S1 | ⟨k, rfl⟩
                · obtain ⟨k, hr, w₂, hle⟩ := ihw hz h2S1
                  exact ⟨k, h12.reachable.trans hr, w₂, by simp; omega⟩
                · exact ⟨k, h12.reachable, hz ▸ rest', by subst hz; simp⟩
            have hnext₂ : ∀ {y z : V} (w₁ : (fromEdgeSet (H : Set (Sym2 V))).Walk y z),
                z = t j₀ → y ∈ S₂ → ∃ k : Fin 4, (fromEdgeSet (F₂ : Set (Sym2 V))).Reachable y (t k) ∧
                  ∃ w₂ : (fromEdgeSet (H : Set (Sym2 V))).Walk (t k) (t j₀), w₂.length ≤ w₁.length := by
              intro y z w₁ hz hy
              induction w₁ with
              | nil => subst hz; exact (hS2T j₀ hy).elim
              | @cons y₁ y₂ _ hstep rest' ihw =>
                obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj _).mp hstep
                have hF2 : s(y₁, y₂) ∈ F₂ := by
                  rcases Finset.mem_union.mp hmem with h1 | h2
                  · rcases hsupp₁ _ h1 y₁ (Sym2.mem_mk_left _ _) with hS1 | ⟨k, hk⟩
                    · exact (Finset.disjoint_left.mp hS12 hS1 hy).elim
                    · exact (hS2T k (hk ▸ hy)).elim
                  · exact h2
                have h12 : (fromEdgeSet (F₂ : Set (Sym2 V))).Adj y₁ y₂ :=
                  (fromEdgeSet_adj _).mpr ⟨hF2, hne⟩
                rcases hsupp₂ _ hF2 y₂ (Sym2.mem_mk_right _ _) with h2S2 | ⟨k, rfl⟩
                · obtain ⟨k, hr, w₂, hle⟩ := ihw hz h2S2
                  exact ⟨k, h12.reachable.trans hr, w₂, by simp; omega⟩
                · exact ⟨k, h12.reachable, hz ▸ rest', by subst hz; simp⟩
            subst ha hb
            obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj _).mp hadj
            rcases Finset.mem_union.mp hmem with hF1 | hF2
            · have h0x : (fromEdgeSet (F₁ : Set (Sym2 V))).Adj (t i₀) x :=
                (fromEdgeSet_adj _).mpr ⟨hF1, hne⟩
              rcases hsupp₁ _ hF1 x (Sym2.mem_mk_right _ _) with hxS1 | ⟨k, rfl⟩
              · obtain ⟨k, hr, w₂, hle⟩ := hnext rest rfl hxS1
                have hpk : p.rel i₀ k = true := (p4OfGraph_rel _ t i₀ k).mpr (h0x.reachable.trans hr)
                have hrest := ih w₂.length (by simp at hlen; omega) w₂ rfl k j₀ rfl rfl
                exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hpk)) hrest
              · have hpk : p.rel i₀ k = true := (p4OfGraph_rel _ t i₀ k).mpr h0x.reachable
                have hrest := ih rest.length (by simp at hlen; omega) rest rfl k j₀ rfl rfl
                exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hpk)) hrest
            · have h0x : (fromEdgeSet (F₂ : Set (Sym2 V))).Adj (t i₀) x :=
                (fromEdgeSet_adj _).mpr ⟨hF2, hne⟩
              rcases hsupp₂ _ hF2 x (Sym2.mem_mk_right _ _) with hxS2 | ⟨k, rfl⟩
              · obtain ⟨k, hr, w₂, hle⟩ := hnext₂ rest rfl hxS2
                have hqk : q.rel i₀ k = true := (p4OfGraph_rel _ t i₀ k).mpr (h0x.reachable.trans hr)
                have hrest := ih w₂.length (by simp at hlen; omega) w₂ rfl k j₀ rfl rfl
                exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr hqk)) hrest
              · have hqk : q.rel i₀ k = true := (p4OfGraph_rel _ t i₀ k).mpr h0x.reachable
                have hrest := ih rest.length (by simp at hlen; omega) rest rfl k j₀ rfl rfl
                exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr hqk)) hrest
      exact hwalk w i j rfl rfl
    · intro h
      induction h with
      | rel a b hab =>
        rcases hab with h1 | h2
        · exact ((p4OfGraph_rel _ t a b).mp h1).mono
            (fromEdgeSet_mono (Finset.coe_subset.mpr Finset.subset_union_left))
        · exact ((p4OfGraph_rel _ t a b).mp h2).mono
            (fromEdgeSet_mono (Finset.coe_subset.mpr Finset.subset_union_right))
      | refl _ => exact .rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hr_eq : r = P4.join p q := by
    apply P4.eq_of_rel_eq
    intro i j
    rw [P4.rel_join_eq]
    apply Bool.eq_iff_iff.mpr
    rw [p4OfGraph_rel, P4.joinRel_eq_eqvGen, hreach_H_iff]
  -- Count connected components of `F₁`, `F₂`, `H` partitioned into `T`-touching and non-`T`-touching!
  have hcomp_blocks (A : Finset (Sym2 V)) :
      ((compSets (A : Set (Sym2 V))).filter fun C => (C ∩ T).Nonempty).card =
        (p4OfGraph (fromEdgeSet (A : Set (Sym2 V))) t).blocks := by
    let pA := p4OfGraph (fromEdgeSet (A : Set (Sym2 V))) t
    let rep (i : Fin 4) : Fin 4 :=
      if pA.rel 0 i then 0 else if pA.rel 1 i then 1 else if pA.rel 2 i then 2 else 3
    have hcard_p4 (p0 : P4) :
        (Finset.univ.image fun i : Fin 4 =>
          if p0.rel 0 i then (0 : Fin 4) else if p0.rel 1 i then 1 else if p0.rel 2 i then 2 else 3).card =
          p0.blocks := by cases p0 <;> decide
    have hcard_eq : (Finset.univ.image rep).card = pA.blocks := hcard_p4 pA
    rw [← hcard_eq]
    refine Finset.card_bij (fun C _ =>
      if t 0 ∈ C then 0 else if t 1 ∈ C then 1 else if t 2 ∈ C then 2 else 3)
      ?_ ?_ ?_
    · intro C hC
      obtain ⟨hCcs, hneT⟩ := Finset.mem_filter.mp hC
      obtain ⟨v, hv⟩ := hneT
      obtain ⟨hvC, hvT⟩ := Finset.mem_inter.mp hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvT
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      have hCeq : C = compOf (A : Set (Sym2 V)) (t i) := (compSets_eq_of_mem hCcs hvC).symm
      have hm (j : Fin 4) : t j ∈ C ↔ pA.rel j i = true := by
        rw [hCeq, mem_compOf, p4OfGraph_rel]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      dsimp only [rep]; simp only [hm]
    · intro C₁ h₁ C₂ h₂ heq
      obtain ⟨hC₁, hneT₁⟩ := Finset.mem_filter.mp h₁
      obtain ⟨hC₂, hneT₂⟩ := Finset.mem_filter.mp h₂
      obtain ⟨v₁, hv₁'⟩ := hneT₁
      obtain ⟨hv₁, hvT₁⟩ := Finset.mem_inter.mp hv₁'
      obtain ⟨v₂, hv₂'⟩ := hneT₂
      obtain ⟨hv₂, hvT₂⟩ := Finset.mem_inter.mp hv₂'
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hvT₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hvT₂
      have hnot_empty (C : Finset V) (i : Fin 4) (hi : t i ∈ C) :
          t (if t 0 ∈ C then 0 else if t 1 ∈ C then 1 else if t 2 ∈ C then 2 else 3) ∈ C := by
        by_cases h0 : t 0 ∈ C; · simpa [h0]
        by_cases h1 : t 1 ∈ C; · simpa [h0, h1]
        by_cases h2 : t 2 ∈ C; · simpa [h0, h1, h2]
        have h3 : i = 3 := by
          fin_cases i
          · exact (h0 hi).elim
          · exact (h1 hi).elim
          · exact (h2 hi).elim
          · rfl
        subst h3; simpa [h0, h1, h2] using hi
      have h1m := hnot_empty C₁ i₁ hv₁
      have h2m := hnot_empty C₂ i₂ hv₂
      rw [heq] at h1m
      exact (compSets_eq_of_mem hC₁ h1m).symm.trans (compSets_eq_of_mem hC₂ h2m)
    · intro k hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      let C := compOf (A : Set (Sym2 V)) (t i)
      refine ⟨C, Finset.mem_filter.mpr ⟨compSets_mem_iff.mpr ⟨t i, rfl⟩,
        ⟨t i, Finset.mem_inter.mpr ⟨self_mem_compOf _ _, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩⟩⟩, ?_⟩
      have hm (j : Fin 4) : t j ∈ C ↔ pA.rel j i = true := by
        rw [mem_compOf, p4OfGraph_rel]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      dsimp only [rep]; simp only [hm]
  have hcomp_split (A : Finset (Sym2 V)) :
      (compSets (A : Set (Sym2 V))).card =
        (p4OfGraph (fromEdgeSet (A : Set (Sym2 V))) t).blocks +
        ((compSets (A : Set (Sym2 V))).filter fun C => ¬ (C ∩ T).Nonempty).card := by
    rw [← hcomp_blocks A]
    exact (Finset.card_filter_add_card_filter_not _).symm
  -- Non-T-touching components of H are disjoint union of non-T-touching components of F₁ (in S₁), F₂ (in S₂), and singletons outside S₁∪S₂∪T!
  have hno_cross (A : Finset (Sym2 V)) (S : Finset V) (hST : ∀ i, t i ∉ S)
      (hsupp : ∀ e ∈ A, ∀ v ∈ e, v ∈ S ∨ ∃ i, v = t i)
      (x : V) (hx : x ∉ S) (hxT : x ∉ T) :
      compOf (A : Set (Sym2 V)) x = {x} := by
    ext y; rw [mem_compOf, Finset.mem_singleton]
    constructor
    · intro ⟨w⟩; cases w with
      | nil => rfl
      | @cons _ z _ hadj _ =>
        obtain ⟨hmem, _⟩ := (fromEdgeSet_adj _).mp hadj
        rcases hsupp _ hmem x (Sym2.mem_mk_left _ _) with hS | ⟨i, rfl⟩
        · exact (hx hS).elim
        · exact (hxT (Finset.mem_image_of_mem t (Finset.mem_univ i))).elim
    · intro hy; subst hy; exact .rfl
  let O := Finset.univ \ (S₁ ∪ S₂ ∪ T)
  have hnonT_sub (A : Finset (Sym2 V)) (S : Finset V) (hST : ∀ i, t i ∉ S)
      (hsupp : ∀ e ∈ A, ∀ v ∈ e, v ∈ S ∨ ∃ i, v = t i)
      (C : Finset V) (hC : C ∈ compSets (A : Set (Sym2 V))) (hnoT : ¬ (C ∩ T).Nonempty) :
      (C ⊆ S) ∨ (∃ x, x ∉ S ∧ x ∉ T ∧ C = {x}) := by
    obtain ⟨x, rfl⟩ := compSets_mem_iff.mp hC
    by_cases hxS : x ∈ S
    · left; intro y hy
      have ⟨w⟩ : (fromEdgeSet (A : Set (Sym2 V))).Reachable x y := mem_compOf.mp hy
      have hstay : ∀ {a b : V} (q₀ : (fromEdgeSet (A : Set (Sym2 V))).Walk a b),
          a ∈ compOf (A : Set (Sym2 V)) x → a ∈ S → b ∈ S := by
        intro a b q₀ ha haS
        induction q₀ with
        | nil => exact haS
        | @cons x₁ x₂ _ hadj _ ihw =>
          obtain ⟨hmem, _⟩ := (fromEdgeSet_adj _).mp hadj
          rcases hsupp _ hmem x₂ (Sym2.mem_mk_right _ _) with h2S | ⟨i, rfl⟩
          · exact ihw (mem_compOf.mpr ((mem_compOf.mp ha).trans hadj.reachable)) h2S
          · exact (hnoT ⟨t i, Finset.mem_inter.mpr ⟨mem_compOf.mpr
              ((mem_compOf.mp ha).trans hadj.reachable),
              Finset.mem_image_of_mem t (Finset.mem_univ i)⟩⟩).elim
      exact hstay w (self_mem_compOf _ _) hxS
    · right
      have hxT : x ∉ T := fun hm => hnoT ⟨x, Finset.mem_inter.mpr ⟨self_mem_compOf _ _, hm⟩⟩
      exact ⟨x, hxS, hxT, hno_cross A S hST hsupp x hxS hxT⟩
  have hstay_S1 (C : Finset V) (hC : C ∈ compSets (F₁ : Set (Sym2 V))) (hsub : C ⊆ S₁) :
      C ∈ compSets (H : Set (Sym2 V)) ∧ ¬ (C ∩ T).Nonempty := by
    obtain ⟨x, rfl⟩ := compSets_mem_iff.mp hC
    have heq : compOf (H : Set (Sym2 V)) x = compOf (F₁ : Set (Sym2 V)) x := by
      ext y; simp only [mem_compOf]
      constructor
      · intro ⟨w⟩
        have hwk : ∀ {a b : V} (q₀ : (fromEdgeSet (H : Set (Sym2 V))).Walk a b),
            a ∈ compOf (F₁ : Set (Sym2 V)) x → (fromEdgeSet (F₁ : Set (Sym2 V))).Reachable a b := by
          intro a b q₀ ha; induction q₀ with
          | nil => exact .rfl
          | @cons a₁ a₂ _ hadj _ ihw =>
            obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj _).mp hadj
            have haS1 : a₁ ∈ S₁ := hsub ha
            rcases Finset.mem_union.mp hmem with h1 | h2
            · have ha12 : (fromEdgeSet (F₁ : Set (Sym2 V))).Adj a₁ a₂ := (fromEdgeSet_adj _).mpr ⟨h1, hne⟩
              exact ha12.reachable.trans (ihw (mem_compOf.mpr ((mem_compOf.mp ha).trans ha12.reachable)))
            · rcases hsupp₂ _ h2 a₁ (Sym2.mem_mk_left _ _) with hS2 | ⟨i, rfl⟩
              · exact (Finset.disjoint_left.mp hS12 haS1 hS2).elim
              · exact (hS1T i haS1).elim
        exact hwk w (self_mem_compOf _ _)
      · intro hr; exact hr.mono (fromEdgeSet_mono (Finset.coe_subset.mpr Finset.subset_union_left))
    refine ⟨compSets_mem_iff.mpr ⟨x, heq⟩, fun ⟨v, hv⟩ => ?_⟩
    obtain ⟨hvC, hvT⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvT
    exact hS1T i (hsub hvC)
  have hstay_S2 (C : Finset V) (hC : C ∈ compSets (F₂ : Set (Sym2 V))) (hsub : C ⊆ S₂) :
      C ∈ compSets (H : Set (Sym2 V)) ∧ ¬ (C ∩ T).Nonempty := by
    obtain ⟨x, rfl⟩ := compSets_mem_iff.mp hC
    have heq : compOf (H : Set (Sym2 V)) x = compOf (F₂ : Set (Sym2 V)) x := by
      ext y; simp only [mem_compOf]
      constructor
      · intro ⟨w⟩
        have hwk : ∀ {a b : V} (q₀ : (fromEdgeSet (H : Set (Sym2 V))).Walk a b),
            a ∈ compOf (F₂ : Set (Sym2 V)) x → (fromEdgeSet (F₂ : Set (Sym2 V))).Reachable a b := by
          intro a b q₀ ha; induction q₀ with
          | nil => exact .rfl
          | @cons a₁ a₂ _ hadj _ ihw =>
            obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj _).mp hadj
            have haS2 : a₁ ∈ S₂ := hsub ha
            rcases Finset.mem_union.mp hmem with h1 | h2
            · rcases hsupp₁ _ h1 a₁ (Sym2.mem_mk_left _ _) with hS1 | ⟨i, rfl⟩
              · exact (Finset.disjoint_left.mp hS12 hS1 haS2).elim
              · exact (hS2T i haS2).elim
            · have ha12 : (fromEdgeSet (F₂ : Set (Sym2 V))).Adj a₁ a₂ := (fromEdgeSet_adj _).mpr ⟨h2, hne⟩
              exact ha12.reachable.trans (ihw (mem_compOf.mpr ((mem_compOf.mp ha).trans ha12.reachable)))
        exact hwk w (self_mem_compOf _ _)
      · intro hr; exact hr.mono (fromEdgeSet_mono (Finset.coe_subset.mpr Finset.subset_union_right))
    refine ⟨compSets_mem_iff.mpr ⟨x, heq⟩, fun ⟨v, hv⟩ => ?_⟩
    obtain ⟨hvC, hvT⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvT
    exact hS2T i (hsub hvC)
  let c₁ := ((compSets (F₁ : Set (Sym2 V))).filter fun C => C ⊆ S₁).card
  let c₂ := ((compSets (F₂ : Set (Sym2 V))).filter fun C => C ⊆ S₂).card
  have hsing_card (S : Finset V) :
      (S.image fun x : V => ({x} : Finset V)).card = S.card :=
    Finset.card_image_of_injective _ Finset.singleton_injective
  have hcc1 : ((compSets (F₁ : Set (Sym2 V))).filter fun C => ¬ (C ∩ T).Nonempty).card =
      c₁ + S₂.card + O.card := by
    have heq : (compSets (F₁ : Set (Sym2 V))).filter (fun C => ¬ (C ∩ T).Nonempty) =
        ((compSets (F₁ : Set (Sym2 V))).filter fun C => C ⊆ S₁) ∪
        ((S₂ ∪ O).image fun x : V => ({x} : Finset V)) := by
      ext C; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hC, hnoT⟩
        rcases hnonT_sub F₁ S₁ hS1T hsupp₁ C hC hnoT with hsub | ⟨x, hx1, hxT, rfl⟩
        · exact Or.inl ⟨hC, hsub⟩
        · right; refine ⟨x, ?_, rfl⟩
          by_cases hx2 : x ∈ S₂
          · exact Or.inl hx2
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hx1, hx2, hxT]⟩)
      · rintro (⟨hC, hsub⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨hC, fun ⟨v, hv⟩ => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
            exact hS1T i (hsub (Finset.mem_inter.mp hv).1)⟩
        · have hx1 : x ∉ S₁ := by
            rcases hx with h2 | hO
            · exact fun h1 => Finset.disjoint_left.mp hS12 h1 h2
            · have := (Finset.mem_sdiff.mp hO).2; simp at this; exact this.1
          have hxT : x ∉ T := by
            rcases hx with h2 | hO
            · intro ht'; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht'; exact hS2T i h2
            · have := (Finset.mem_sdiff.mp hO).2; simp at this; exact this.2.2
          exact ⟨compSets_mem_iff.mpr ⟨x, hno_cross F₁ S₁ hS1T hsupp₁ x hx1 hxT⟩,
            by simp [hxT]⟩
    have hdj : Disjoint ((compSets (F₁ : Set (Sym2 V))).filter fun C => C ⊆ S₁)
        ((S₂ ∪ O).image fun x : V => ({x} : Finset V)) := by
      refine Finset.disjoint_left.mpr fun C h1 h2 => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
      have hx1 : x ∈ S₁ := (Finset.mem_filter.mp h1).2 (Finset.mem_singleton_self x)
      rcases Finset.mem_union.mp hx with h2' | hO
      · exact Finset.disjoint_left.mp hS12 hx1 h2'
      · have := (Finset.mem_sdiff.mp hO).2; simp [hx1] at this
    have hdj2O : Disjoint S₂ O := by
      refine Finset.disjoint_left.mpr fun x h2 hO => ?_
      have := (Finset.mem_sdiff.mp hO).2; simp [h2] at this
    rw [heq, Finset.card_union_of_disjoint hdj, hsing_card, Finset.card_union_of_disjoint hdj2O]
    dsimp [c₁]; omega
  have hcc2 : ((compSets (F₂ : Set (Sym2 V))).filter fun C => ¬ (C ∩ T).Nonempty).card =
      c₂ + S₁.card + O.card := by
    have heq : (compSets (F₂ : Set (Sym2 V))).filter (fun C => ¬ (C ∩ T).Nonempty) =
        ((compSets (F₂ : Set (Sym2 V))).filter fun C => C ⊆ S₂) ∪
        ((S₁ ∪ O).image fun x : V => ({x} : Finset V)) := by
      ext C; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hC, hnoT⟩
        rcases hnonT_sub F₂ S₂ hS2T hsupp₂ C hC hnoT with hsub | ⟨x, hx2, hxT, rfl⟩
        · exact Or.inl ⟨hC, hsub⟩
        · right; refine ⟨x, ?_, rfl⟩
          by_cases hx1 : x ∈ S₁
          · exact Or.inl hx1
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hx1, hx2, hxT]⟩)
      · rintro (⟨hC, hsub⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨hC, fun ⟨v, hv⟩ => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
            exact hS2T i (hsub (Finset.mem_inter.mp hv).1)⟩
        · have hx2 : x ∉ S₂ := by
            rcases hx with h1 | hO
            · exact fun h2 => Finset.disjoint_left.mp hS12 h1 h2
            · have := (Finset.mem_sdiff.mp hO).2; simp at this; exact this.2.1
          have hxT : x ∉ T := by
            rcases hx with h1 | hO
            · intro ht'; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht'; exact hS1T i h1
            · have := (Finset.mem_sdiff.mp hO).2; simp at this; exact this.2.2
          exact ⟨compSets_mem_iff.mpr ⟨x, hno_cross F₂ S₂ hS2T hsupp₂ x hx2 hxT⟩,
            by simp [hxT]⟩
    have hdj : Disjoint ((compSets (F₂ : Set (Sym2 V))).filter fun C => C ⊆ S₂)
        ((S₁ ∪ O).image fun x : V => ({x} : Finset V)) := by
      refine Finset.disjoint_left.mpr fun C h1 h2 => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
      have hx2 : x ∈ S₂ := (Finset.mem_filter.mp h1).2 (Finset.mem_singleton_self x)
      rcases Finset.mem_union.mp hx with h1' | hO
      · exact Finset.disjoint_left.mp hS12 h1' hx2
      · have := (Finset.mem_sdiff.mp hO).2; simp [hx2] at this
    have hdj1O : Disjoint S₁ O := by
      refine Finset.disjoint_left.mpr fun x h1 hO => ?_
      have := (Finset.mem_sdiff.mp hO).2; simp [h1] at this
    rw [heq, Finset.card_union_of_disjoint hdj, hsing_card, Finset.card_union_of_disjoint hdj1O]
    dsimp [c₂]; omega
  have hccH : ((compSets (H : Set (Sym2 V))).filter fun C => ¬ (C ∩ T).Nonempty).card =
      c₁ + c₂ + O.card := by
    have heq : (compSets (H : Set (Sym2 V))).filter (fun C => ¬ (C ∩ T).Nonempty) =
        (((compSets (F₁ : Set (Sym2 V))).filter fun C => C ⊆ S₁) ∪
         ((compSets (F₂ : Set (Sym2 V))).filter fun C => C ⊆ S₂)) ∪
        (O.image fun x : V => ({x} : Finset V)) := by
      ext C; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hC, hnoT⟩
        obtain ⟨x, rfl⟩ := compSets_mem_iff.mp hC
        by_cases hx1 : x ∈ S₁
        · have hsub : compOf (H : Set (Sym2 V)) x ⊆ S₁ := by
            intro y hy; have ⟨w⟩ := mem_compOf.mp hy
            have hstay : ∀ {a b : V} (q₀ : (fromEdgeSet (H : Set (Sym2 V))).Walk a b),
                a ∈ compOf (H : Set (Sym2 V)) x → a ∈ S₁ → b ∈ S₁ := by
              intro a b q₀ ha ha1
              induction q₀ with
              | nil => exact ha1
              | @cons a₁ a₂ _ hadj _ ihw =>
                obtain ⟨hmem, _⟩ := (fromEdgeSet_adj _).mp hadj
                rcases Finset.mem_union.mp hmem with h1 | h2
                · rcases hsupp₁ _ h1 a₂ (Sym2.mem_mk_right _ _) with hS | ⟨i, rfl⟩
                  · exact ihw (mem_compOf.mpr ((mem_compOf.mp ha).trans hadj.reachable)) hS
                  · exact (hnoT ⟨t i, Finset.mem_inter.mpr ⟨mem_compOf.mpr
                      ((mem_compOf.mp ha).trans hadj.reachable),
                      Finset.mem_image_of_mem t (Finset.mem_univ i)⟩⟩).elim
                · rcases hsupp₂ _ h2 a₁ (Sym2.mem_mk_left _ _) with hS2 | ⟨i, rfl⟩
                  · exact (Finset.disjoint_left.mp hS12 ha1 hS2).elim
                  · exact (hS1T i ha1).elim
            exact hstay w (self_mem_compOf _ _) hx1
          have hmemF1 : compOf (H : Set (Sym2 V)) x ∈ compSets (F₁ : Set (Sym2 V)) := by
            have heq' : compOf (F₁ : Set (Sym2 V)) x = compOf (H : Set (Sym2 V)) x := by
              ext y; simp only [mem_compOf]; constructor
              · intro hr; exact hr.mono (fromEdgeSet_mono (Finset.coe_subset.mpr Finset.subset_union_left))
              · intro ⟨w⟩
                have hwk : ∀ {a b : V} (q₀ : (fromEdgeSet (H : Set (Sym2 V))).Walk a b),
                    a ∈ compOf (H : Set (Sym2 V)) x → (fromEdgeSet (F₁ : Set (Sym2 V))).Reachable a b := by
                  intro a b q₀ ha; induction q₀ with
                  | nil => exact .rfl
                  | @cons a₁ a₂ _ hadj _ ihw =>
                    obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj _).mp hadj
                    have haS1 : a₁ ∈ S₁ := hsub ha
                    rcases Finset.mem_union.mp hmem with h1 | h2
                    · exact (Adj.reachable ((fromEdgeSet_adj _).mpr ⟨h1, hne⟩)).trans
                        (ihw (mem_compOf.mpr ((mem_compOf.mp ha).trans hadj.reachable)))
                    · rcases hsupp₂ _ h2 a₁ (Sym2.mem_mk_left _ _) with hS2 | ⟨i, rfl⟩
                      · exact (Finset.disjoint_left.mp hS12 haS1 hS2).elim
                      · exact (hS1T i haS1).elim
                exact hwk w (self_mem_compOf _ _)
            exact compSets_mem_iff.mpr ⟨x, heq'⟩
          exact Or.inl (Or.inl ⟨hmemF1, hsub⟩)
        · by_cases hx2 : x ∈ S₂
          · have hsub : compOf (H : Set (Sym2 V)) x ⊆ S₂ := by
              intro y hy; have ⟨w⟩ := mem_compOf.mp hy
              have hstay : ∀ {a b : V} (q₀ : (fromEdgeSet (H : Set (Sym2 V))).Walk a b),
                  a ∈ compOf (H : Set (Sym2 V)) x → a ∈ S₂ → b ∈ S₂ := by
                intro a b q₀ ha ha2
                induction q₀ with
                | nil => exact ha2
                | @cons a₁ a₂ _ hadj _ ihw =>
                  obtain ⟨hmem, _⟩ := (fromEdgeSet_adj _).mp hadj
                  rcases Finset.mem_union.mp hmem with h1 | h2
                  · rcases hsupp₁ _ h1 a₁ (Sym2.mem_mk_left _ _) with hS1 | ⟨i, rfl⟩
                    · exact (Finset.disjoint_left.mp hS12 hS1 ha2).elim
                    · exact (hS2T i ha2).elim
                  · rcases hsupp₂ _ h2 a₂ (Sym2.mem_mk_right _ _) with hS | ⟨i, rfl⟩
                    · exact ihw (mem_compOf.mpr ((mem_compOf.mp ha).trans hadj.reachable)) hS
                    · exact (hnoT ⟨t i, Finset.mem_inter.mpr ⟨mem_compOf.mpr
                        ((mem_compOf.mp ha).trans hadj.reachable),
                        Finset.mem_image_of_mem t (Finset.mem_univ i)⟩⟩).elim
              exact hstay w (self_mem_compOf _ _) hx2
            have hmemF2 : compOf (H : Set (Sym2 V)) x ∈ compSets (F₂ : Set (Sym2 V)) := by
              have heq' : compOf (F₂ : Set (Sym2 V)) x = compOf (H : Set (Sym2 V)) x := by
                ext y; simp only [mem_compOf]; constructor
                · intro hr; exact hr.mono (fromEdgeSet_mono (Finset.coe_subset.mpr Finset.subset_union_right))
                · intro ⟨w⟩
                  have hwk : ∀ {a b : V} (q₀ : (fromEdgeSet (H : Set (Sym2 V))).Walk a b),
                      a ∈ compOf (H : Set (Sym2 V)) x → (fromEdgeSet (F₂ : Set (Sym2 V))).Reachable a b := by
                    intro a b q₀ ha; induction q₀ with
                    | nil => exact .rfl
                    | @cons a₁ a₂ _ hadj _ ihw =>
                      obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj _).mp hadj
                      have haS2 : a₁ ∈ S₂ := hsub ha
                      rcases Finset.mem_union.mp hmem with h1 | h2
                      · rcases hsupp₁ _ h1 a₁ (Sym2.mem_mk_left _ _) with hS1 | ⟨i, rfl⟩
                        · exact (Finset.disjoint_left.mp hS12 hS1 haS2).elim
                        · exact (hS2T i haS2).elim
                      · exact (Adj.reachable ((fromEdgeSet_adj _).mpr ⟨h2, hne⟩)).trans
                          (ihw (mem_compOf.mpr ((mem_compOf.mp ha).trans hadj.reachable)))
                  exact hwk w (self_mem_compOf _ _)
              exact compSets_mem_iff.mpr ⟨x, heq'⟩
            exact Or.inl (Or.inr ⟨hmemF2, hsub⟩)
          · have hxT : x ∉ T := fun hm => hnoT ⟨x, Finset.mem_inter.mpr ⟨self_mem_compOf _ _, hm⟩⟩
            have hsing : compOf (H : Set (Sym2 V)) x = {x} := by
              ext y; rw [mem_compOf, Finset.mem_singleton]; constructor
              · intro ⟨w⟩; cases w with
                | nil => rfl
                | @cons _ z _ hadj _ =>
                  obtain ⟨hmem, _⟩ := (fromEdgeSet_adj _).mp hadj
                  rcases Finset.mem_union.mp hmem with h1 | h2
                  · rcases hsupp₁ _ h1 x (Sym2.mem_mk_left _ _) with hS | ⟨i, rfl⟩
                    · exact (hx1 hS).elim
                    · exact (hxT (Finset.mem_image_of_mem t (Finset.mem_univ i))).elim
                  · rcases hsupp₂ _ h2 x (Sym2.mem_mk_left _ _) with hS | ⟨i, rfl⟩
                    · exact (hx2 hS).elim
                    · exact (hxT (Finset.mem_image_of_mem t (Finset.mem_univ i))).elim
              · intro hy; subst hy; exact .rfl
            exact Or.inr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hx1, hx2, hxT]⟩, hsing.symm⟩
      · rintro ((⟨hC, hsub⟩ | ⟨hC, hsub⟩) | ⟨x, hO, rfl⟩)
        · exact hstay_S1 C hC hsub
        · exact hstay_S2 C hC hsub
        · have hx := (Finset.mem_sdiff.mp hO).2; simp only [Finset.mem_union, not_or] at hx
          have hsing : compOf (H : Set (Sym2 V)) x = {x} := by
            ext y; rw [mem_compOf, Finset.mem_singleton]; constructor
            · intro ⟨w⟩; cases w with
              | nil => rfl
              | @cons _ z _ hadj _ =>
                obtain ⟨hmem, _⟩ := (fromEdgeSet_adj _).mp hadj
                rcases Finset.mem_union.mp hmem with h1 | h2
                · rcases hsupp₁ _ h1 x (Sym2.mem_mk_left _ _) with hS | ⟨i, rfl⟩
                  · exact (hx.1.1 hS).elim
                  · exact (hx.2 (Finset.mem_image_of_mem t (Finset.mem_univ i))).elim
                · rcases hsupp₂ _ h2 x (Sym2.mem_mk_left _ _) with hS | ⟨i, rfl⟩
                  · exact (hx.1.2 hS).elim
                  · exact (hx.2 (Finset.mem_image_of_mem t (Finset.mem_univ i))).elim
            · intro hy; subst hy; exact .rfl
          exact ⟨compSets_mem_iff.mpr ⟨x, hsing⟩, by simp [hx.2]⟩
    have hdj12 : Disjoint ((compSets (F₁ : Set (Sym2 V))).filter fun C => C ⊆ S₁)
        ((compSets (F₂ : Set (Sym2 V))).filter fun C => C ⊆ S₂) := by
      refine Finset.disjoint_left.mpr fun C h1 h2 => ?_
      obtain ⟨x, hx⟩ := compSets_nonempty (Finset.mem_filter.mp h1).1
      exact Finset.disjoint_left.mp hS12 ((Finset.mem_filter.mp h1).2 hx) ((Finset.mem_filter.mp h2).2 hx)
    have hdjO : Disjoint (((compSets (F₁ : Set (Sym2 V))).filter fun C => C ⊆ S₁) ∪
        ((compSets (F₂ : Set (Sym2 V))).filter fun C => C ⊆ S₂))
        (O.image fun x : V => ({x} : Finset V)) := by
      refine Finset.disjoint_left.mpr fun C h12 hO => ?_
      obtain ⟨x, hxO, rfl⟩ := Finset.mem_image.mp hO
      have hx := (Finset.mem_sdiff.mp hxO).2; simp only [Finset.mem_union, not_or] at hx
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hx.1.1 ((Finset.mem_filter.mp h1).2 (Finset.mem_singleton_self x))
      · exact hx.1.2 ((Finset.mem_filter.mp h2).2 (Finset.mem_singleton_self x))
    rw [heq, Finset.card_union_of_disjoint hdjO, Finset.card_union_of_disjoint hdj12, hsing_card]
  have hV_eq : Fintype.card V = S₁.card + S₂.card + 4 + O.card := by
    have hsub : S₁ ∪ S₂ ∪ T ⊆ Finset.univ := Finset.subset_univ _
    have hcard_u : (S₁ ∪ S₂ ∪ T).card + O.card = Fintype.card V := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hsub, Finset.card_univ]
    have hdj12T : Disjoint (S₁ ∪ S₂) T := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_right.mpr fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hS1T i,
        Finset.disjoint_right.mpr fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hS2T i⟩
    rw [Finset.card_union_of_disjoint hdj12T, Finset.card_union_of_disjoint hS12, hT_card] at hcard_u
    omega
  have hloopH : ∀ e ∈ H, ¬ e.IsDiag := fun e he =>
    (Finset.mem_union.mp he).elim (hloop₁ e) (hloop₂ e)
  have he1 : F₁.card + (compSets (F₁ : Set (Sym2 V))).card = Fintype.card V :=
    (card_le_and_acyclic_iff F₁ hloop₁).2.mp hac₁
  have he2 : F₂.card + (compSets (F₂ : Set (Sym2 V))).card = Fintype.card V :=
    (card_le_and_acyclic_iff F₂ hloop₂).2.mp hac₂
  have hH_iff := (card_le_and_acyclic_iff H hloopH).2
  have hcardH : H.card = F₁.card + F₂.card := Finset.card_union_of_disjoint hdisjE
  have hs1 := hcomp_split F₁; rw [hcc1] at hs1
  have hs2 := hcomp_split F₂; rw [hcc2] at hs2
  have hsH := hcomp_split H; rw [hccH] at hsH
  have hrk_iff : p.rank + q.rank = r.rank ↔ (fromEdgeSet (H : Set (Sym2 V))).IsAcyclic := by
    rw [hH_iff]
    dsimp only [P4.blocks] at hs1 hs2 hsH
    change (compSets (F₁ : Set (Sym2 V))).card = 4 - p.rank + (c₁ + S₂.card + O.card) at hs1
    change (compSets (F₂ : Set (Sym2 V))).card = 4 - q.rank + (c₂ + S₁.card + O.card) at hs2
    change (compSets (H : Set (Sym2 V))).card = 4 - r.rank + (c₁ + c₂ + O.card) at hsH
    have hpr : p.rank ≤ 4 := by cases p <;> decide
    have hqr : q.rank ≤ 4 := by cases q <;> decide
    have hrr : r.rank ≤ 4 := by cases r <;> decide
    omega
  rw [P4.mul_toPart4]
  dsimp only [P4.mulOpt]
  rw [← hr_eq]
  constructor
  · intro hacH
    have hrk : (p.rank + q.rank == r.rank) = true := beq_iff_eq.mpr (hrk_iff.mpr hacH)
    rw [if_pos hrk]
  · intro hnacH
    have hrk : (p.rank + q.rank == r.rank) ≠ true := fun h => hnacH (hrk_iff.mp (beq_iff_eq.mp h))
    rw [if_neg hrk]

end GraphBridge

end ForestStability
