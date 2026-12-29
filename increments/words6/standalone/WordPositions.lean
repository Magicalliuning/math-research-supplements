import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.ENat.Lattice

/-!
Ordinary graph words and ordered occurrence positions.
Liuning Peng (Magicalliuning), with AI assistance from OpenAI Codex.
The list convention follows the LTS statement wp-bipartite-graph.
This lemma concerns every finite simple graph and every multiplicity.
-/

namespace WordPositions
abbrev Col := ℕ → ℕ

def Runs (k B : ℕ) (x : Col) :=
  ∀ i : Fin k, x i.val < B ∧ (i.val+1 < k → x i.val < x (i.val+1))

def Apart (k : ℕ) (x y : Col) :=
  ∀ i j : Fin k, x i.val ≠ y j.val

def Starts (k : ℕ) (x y : Col) :=
  ∀ i : Fin k, x i.val < y i.val ∧ (i.val+1 < k → y i.val < x (i.val+1))

def Alternates (k : ℕ) (x y : Col) := Starts k x y ∨ Starts k y x

section Order
variable {V : Type} {k B : ℕ} {x : Col}
theorem Runs.strict (h : Runs k B x) {i j : ℕ} (lt : i < j) (hj : j < k) : x i < x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have xj : x j < x (j+1) := (h ⟨j,by omega⟩).2 hj
    by_cases e : i = j
    · subst i; exact xj
    exact lt_trans (ih (by omega) (by omega)) xj

def Together (G : V → V → Prop) (k B : ℕ) (Z : V → Col) :=
  (∀ a, Runs k B (Z a)) ∧ ∀ a b, a ≠ b →
    Apart k (Z a) (Z b) ∧ (G a b ↔ Alternates k (Z a) (Z b))

abbrev Places (V : Type) [Fintype V] (k : ℕ) := V × Fin k ≃ Fin (Fintype.card V * k)

variable [Fintype V]

def Before (p : Places V k) (a b : V) :=
  ∀ i : Fin k, p (a,i) < p (b,i) ∧
    ∀ j : Fin k, j.val = i.val+1 → p (b,i) < p (a,j)

def Packed (G : V → V → Prop) (k : ℕ) :=
  ∃ p : Places V k, (∀ a, StrictMono fun i => p (a,i)) ∧
    ∀ a b, a ≠ b → (G a b ↔ Before p a b ∨ Before p b a)

theorem starts_iff {Z : V → Col} {p : Places V k}
    (cmp : ∀ (a b : V) (i j : Fin k), p (a,i) < p (b,j) ↔ Z a i.val < Z b j.val)
    (a b : V) : Starts k (Z a) (Z b) ↔ Before p a b := by
  constructor
  · intro h i
    refine ⟨(cmp _ _ _ _).mpr (h i).1,fun j e => (cmp _ _ _ _).mpr ?_⟩
    rw [e]
    exact (h i).2 (e ▸ j.isLt)
  · intro h i
    exact ⟨(cmp _ _ _ _).mp (h i).1,fun hi =>
      (cmp b a i ⟨i.val+1,hi⟩).mp ((h i).2 ⟨_,hi⟩ rfl)⟩

theorem Together.pack {G : V → V → Prop} {Z : V → Col} (h : Together G k B Z) :
    Packed G k := by
  let q : V × Fin k → ℕ := fun z => Z z.1 z.2.val
  have inj : Function.Injective q := by
    rintro ⟨x,i⟩ ⟨y,j⟩ hq
    change Z x i.val = Z y j.val at hq
    by_cases ne : x = y
    · subst y
      have hi : StrictMono (fun t : Fin k => Z x t.val) :=
        fun u v huv => (h.1 x).strict huv v.isLt
      exact congrArg (fun t => (x,t)) (hi.injective hq)
    exact ((h.2 x y ne).1 i j hq).elim
  let s := Finset.univ.image q
  have card : s.card = Fintype.card V * k := by
    unfold s
    rw [Finset.card_image_of_injective _ inj]
    simp
  let pos : V × Fin k → s := fun z => ⟨q z,Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩
  let e := (s.orderIsoOfFin card).symm
  let g := fun z => e (pos z)
  have bij : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card g).mpr
    refine ⟨fun u v he => inj (congrArg Subtype.val (e.injective he)),by simp⟩
  let p := Equiv.ofBijective g bij
  have cmp : ∀ (a b : V) (i j : Fin k), p (a,i) < p (b,j) ↔ Z a i.val < Z b j.val :=
    fun a b i j => e.lt_iff_lt (x := pos (a,i)) (y := pos (b,j))
  refine ⟨p,fun a i j hij => (cmp _ _ _ _).mpr ((h.1 a).strict hij j.isLt),fun a b ne => ?_⟩
  exact (h.2 a b ne).2.trans (or_congr (starts_iff cmp a b) (starts_iff cmp b a))

end Order

section Prefixes
variable {V : Type} [DecidableEq V]

def projection (w : List V) (a b : V) := w.filter fun x => decide (x = a ∨ x = b)

def Alternate (w : List V) (a b : V) : Prop :=
  List.IsChain (· ≠ ·) (projection w a b)

def countAt (w : List V) (a : V) (t : ℕ) := (w.take t).count a

def Ahead (w : List V) (a b : V) : Prop :=
  ∀ t, countAt w b t ≤ countAt w a t ∧ countAt w a t ≤ countAt w b t + 1

theorem swap (w : List V) (a b : V) : projection w b a = projection w a b := by
  unfold projection
  congr 1
  funext x
  simp only [or_comm]

theorem ahead_cons {a b c : V} (w : List V) :
    Ahead (c::w) a b ↔
    ∀ t, countAt w b t + (if c=b then 1 else 0) ≤ countAt w a t + (if c=a then 1 else 0) ∧
         countAt w a t + (if c=a then 1 else 0) ≤ countAt w b t + (if c=b then 1 else 0) + 1 := by
  constructor
  · intro h t
    simpa only [countAt,List.take_succ_cons,List.count_cons,beq_iff_eq] using h (t+1)
  · intro h
    rintro (_|t)
    · simp [countAt]
    simpa only [countAt,List.take_succ_cons,List.count_cons,beq_iff_eq] using h t

theorem ahead_iff (w : List V) {a b : V} (ne : a ≠ b) :
    Ahead w a b ↔ List.IsChain (· ≠ ·) (b :: projection w a b) := by
  induction w generalizing a b with
  | nil => simp [Ahead,countAt,projection]
  | cons c w ih =>
    rw [ahead_cons]
    have step : projection (c::w) a b =
        if c = a ∨ c = b then c :: projection w a b else projection w a b := by
      simp [projection,List.filter_cons]
    rw [step]
    by_cases ca : c = a
    · subst c
      simp only [ne,true_or,↓reduceIte,Nat.add_zero,List.isChain_cons_cons]
      rw [and_iff_right ne.symm,← swap w a b, ← ih ne.symm]
      unfold Ahead
      apply forall_congr'
      intro t
      omega
    by_cases cb : c = b
    · subst c
      simp only [ca,or_true,↓reduceIte,Nat.add_zero,List.isChain_cons_cons,ne_eq,
        not_true_eq_false,false_and,iff_false]
      intro h
      have z := (h 0).1
      simp [countAt] at z
    simp only [ca,cb,or_false,↓reduceIte,Nat.add_zero]
    exact ih ne

theorem alternate_iff (w : List V) {a b : V} (ne : a ≠ b) :
    Alternate w a b ↔ Ahead w a b ∨ Ahead w b a := by
  rw [ahead_iff w ne,ahead_iff w ne.symm,swap w a b]
  unfold Alternate
  constructor
  · intro h
    cases e : projection w a b with
    | nil => exact .inl (.singleton b)
    | cons x xs =>
      rw [e] at h
      by_cases t : b = x
      · exact .inr (.cons_cons (ne.trans_eq t) h)
      exact .inl (.cons_cons t h)
  exact fun h => h.elim (fun g => g.tail) (fun g => g.tail)

variable {w : List V} {a b : V} {k : ℕ} {x y : Col}

/-- The first t letters contain the occurrence of rank i exactly when
its position is less than t. Ranks and positions both start at zero. -/
structure Chart (w : List V) (a : V) (k : ℕ) (x : Col) : Prop where
  size : w.count a = k
  rank : ∀ i : Fin k, ∀ t, x i.val < t ↔ i.val < countAt w a t

theorem Chart.le (h : Chart w a k x) (t : ℕ) : countAt w a t ≤ k :=
  h.size ▸ (List.take_sublist t w).count_le a

theorem starts {a b : V} (p : Chart w a k x) (q : Chart w b k y) (d : Apart k x y) :
    Starts k x y ↔ Ahead w a b := by
  constructor
  · intro h t
    constructor
    · by_contra! e
      let i : Fin k := ⟨countAt w a t,lt_of_lt_of_le e (q.le t)⟩
      exact (lt_irrefl _) ((p.rank i t).mp (lt_trans (h i).1 ((q.rank i t).mpr e)))
    · by_contra! e
      let i : Fin k := ⟨countAt w b t,by have := p.le t; omega⟩
      have hi : i.val+1 < k := lt_of_lt_of_le e (p.le t)
      have l := (p.rank ⟨i.val+1,hi⟩ t).mpr e
      exact (lt_irrefl _) ((q.rank i t).mp (lt_trans ((h i).2 hi) l))
  · intro h i
    constructor
    · have e := (q.rank i (y i.val+1)).mp (Nat.lt_succ_self _)
      have l := (p.rank i _).mpr (lt_of_lt_of_le e (h _).1)
      exact lt_of_le_of_ne (Nat.le_of_lt_succ l) (d i i)
    intro hi
    let j : Fin k := ⟨i.val+1,hi⟩
    have e := (p.rank j (x j.val+1)).mp (Nat.lt_succ_self _)
    have g := (h (x j.val+1)).2
    have l := (q.rank i (x j.val+1)).mpr (by dsimp [j] at e g ⊢; omega)
    exact lt_of_le_of_ne (Nat.le_of_lt_succ l) (d j i).symm

theorem charts_alt (p : Chart w a k x) (q : Chart w b k y) (ne : a ≠ b)
    (d : Apart k x y) : Alternates k x y ↔ Alternate w a b :=
  (or_congr (starts p q d) (starts q p (fun i j => (d j i).symm))).trans
    (alternate_iff w ne).symm

end Prefixes

section Reading
variable {V : Type} [DecidableEq V] {k : ℕ} {w : List V} {a b : V} {x y : Col}

theorem count_step (w : List V) (a : V) (t : ℕ) :
    countAt w a (t+1) = countAt w a t + if w[t]? = some a then 1 else 0 := by
  unfold countAt
  rw [List.take_add_one,List.count_append]
  cases e : w[t]? with
  | none => simp
  | some c => simp [List.count_cons]

theorem count_mono (w : List V) (a : V) : Monotone (countAt w a) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [count_step]
  exact Nat.le_add_right _ _

theorem from_counts (ha : w.count a = k) : ∃ x, Chart w a k x := by
  have rank : ∀ i : Fin k, ∃ m : ℕ, ∀ t, m < t ↔ i.val < countAt w a t := by
    intro i
    have s : ∃ t, i.val < countAt w a t := ⟨w.length,by simp [countAt,ha]⟩
    have pos : 0 < Nat.find s := by
      by_contra! hn
      have h := Nat.find_spec s
      rw [Nat.eq_zero_of_le_zero hn] at h
      simp [countAt] at h
    refine ⟨Nat.find s - 1,fun t => ⟨fun h => ?_,fun h => ?_⟩⟩
    · exact lt_of_lt_of_le (Nat.find_spec s) (count_mono w a (by omega))
    have := Nat.find_min' s h
    omega
  choose f hf using rank
  exact ⟨fun i => if h : i < k then f ⟨i,h⟩ else 0,ha,fun i t => by simpa [i.isLt] using hf i t⟩

theorem Chart.at_pos (h : Chart w a k x) (i : Fin k) : w[x i.val]? = some a := by
  have le : ¬ i.val < countAt w a (x i.val) :=
    fun e => lt_irrefl _ ((h.rank i _).mpr e)
  have gt := (h.rank i _).mp (Nat.lt_succ_self _)
  rw [count_step] at gt
  by_contra ne
  rw [if_neg ne] at gt
  omega

theorem Chart.runs (h : Chart w a k x) : Runs k w.length x := by
  intro i
  refine ⟨(h.rank i _).mpr (by simp [countAt,h.size]),fun l => ?_⟩
  have y0 := (h.rank ⟨i.val+1,l⟩ _).mp (Nat.lt_succ_self _)
  change i.val+1 < countAt w a (x (i.val+1)+1) at y0
  rw [count_step] at y0
  apply (h.rank i _).mpr
  split at y0 <;> omega

theorem Chart.apart (p : Chart w a k x) (q : Chart w b k y) (ne : a ≠ b) :
    Apart k x y := by
  intro i j eq
  have h := p.at_pos i
  rw [eq,q.at_pos j] at h
  exact ne (Option.some.inj h.symm)

theorem chart_of_positions
    (mono : StrictMono fun i : Fin k => x i.val)
    (hit : ∀ t, w[t]? = some a ↔ ∃ i : Fin k, x i.val = t) : Chart w a k x := by
  have rank : ∀ t, countAt w a t ≤ k ∧
      ∀ i : Fin k, x i.val < t ↔ i.val < countAt w a t := by
    intro t
    induction t with
    | zero => simp [countAt]
    | succ t ih =>
      rw [count_step]
      by_cases eq : w[t]? = some a
      · rw [if_pos eq]
        obtain ⟨j,hj⟩ := (hit t).mp eq
        have e : countAt w a t = j.val := by
          have hi := ih.2 j
          by_contra ne
          have lt : countAt w a t < j.val := by omega
          let i : Fin k := ⟨countAt w a t,lt_trans lt j.isLt⟩
          have p : x i.val < x j.val := mono (show i < j from lt)
          exact lt_irrefl _ ((ih.2 i).mp (p.trans_eq hj))
        rw [e]
        refine ⟨j.isLt,fun i => ?_⟩
        have g : x i.val ≤ x j.val ↔ i.val ≤ j.val := mono.le_iff_le
        omega
      rw [if_neg eq,Nat.add_zero]
      refine ⟨ih.1,fun i => ?_⟩
      have n : x i.val ≠ t := fun e => eq ((hit t).mpr ⟨i,e⟩)
      have h := ih.2 i
      omega
  have wlen := rank w.length
  have le : k ≤ countAt w a w.length := by
    by_contra! hn
    let i : Fin k := ⟨countAt w a w.length,hn⟩
    have e := (hit (x i.val)).mpr ⟨i,rfl⟩
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
    exact lt_irrefl _ ((wlen.2 i).mp lt)
  exact ⟨by simpa [countAt] using le_antisymm wlen.1 le,fun i t => (rank t).2 i⟩

variable [Fintype V]

def read (p : Places V k) : List V := List.ofFn fun i => (p.symm i).1

def column (p : Places V k) (a : V) : Col :=
  fun t => if h : t < k then (p (a,⟨t,h⟩)).val else 0

omit [DecidableEq V] in
theorem column_val (p : Places V k) (a : V) (i : Fin k) :
    column p a i.val = (p (a,i)).val := by simp [column,i.isLt]

theorem read_chart (p : Places V k) (a : V) (h : StrictMono fun i => p (a,i)) :
    Chart (read p) a k (column p a) := by
  apply chart_of_positions
  · intro i j lt
    simp only [column_val]
    exact h lt
  intro t
  rw [read,List.getElem?_ofFn]
  constructor
  · split
    · rename_i ht
      intro he
      let z : Fin (Fintype.card V * k) := ⟨t,ht⟩
      have e : (p.symm z).1 = a := Option.some.inj he
      refine ⟨(p.symm z).2,?_⟩
      rw [column_val,← e,Prod.mk.eta,p.apply_symm_apply]
    simp
  · rintro ⟨i,hi⟩
    rw [column_val] at hi
    subst t
    simp

end Reading

def graphNumber {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  0 < k ∧ Packed G.Adj k ∧ ∀ j, 0 < j → j < k → ¬ Packed G.Adj j

variable {V : Type} [DecidableEq V]

def IsRepresentedBy (G : SimpleGraph V) (k : ℕ) (w : List V) : Prop :=
  (∀ v : V, w.count v = k) ∧
    ∀ a b : V, a ≠ b → (G.Adj a b ↔ Alternate w a b)

noncomputable def representationNumber (G : SimpleGraph V) : ℕ∞ :=
  sInf {r : ℕ∞ | ∃ k : ℕ, 0 < k ∧ r = k ∧ ∃ w : List V, IsRepresentedBy G k w}

variable [Fintype V]

theorem packed_iff (G : SimpleGraph V) (k : ℕ) :
    Packed G.Adj k ↔ ∃ w : List V, IsRepresentedBy G k w := by
  constructor
  · rintro ⟨p,mono,edge⟩
    have h := fun a => read_chart p a (mono a)
    refine ⟨read p,fun a => (h a).size,fun a b ne => ?_⟩
    have comp : ∀ (a b : V) (i j : Fin k),
        p (a,i) < p (b,j) ↔ column p a i.val < column p b j.val := by
      intro a b i j
      rw [column_val,column_val]
      rfl
    exact (edge _ _ ne).trans ((or_congr (starts_iff comp a b).symm
        (starts_iff comp b a).symm).trans
      (charts_alt (h a) (h b) ne ((h a).apart (h b) ne)))
  · rintro ⟨w,m,e⟩
    choose X hX using (fun a => from_counts (m a))
    apply Together.pack (B := w.length) (Z := X)
    refine ⟨fun a => (hX a).runs,fun a b ne => ?_⟩
    have d := (hX a).apart (hX b) ne
    exact ⟨d,(e a b ne).trans (charts_alt (hX a) (hX b) ne d).symm⟩

theorem le_of_packed {G : SimpleGraph V} {k : ℕ} (p : 0 < k) (h : Packed G.Adj k) :
    representationNumber G ≤ (k : ℕ∞) :=
  sInf_le ⟨k,p,rfl,(packed_iff G k).mp h⟩

theorem exact_number {G : SimpleGraph V} {k : ℕ} (h : graphNumber G k) :
    representationNumber G = (k : ℕ∞) := by
  apply le_antisymm (le_of_packed h.1 h.2.1)
  apply le_sInf
  rintro _ ⟨j,hj,rfl,v⟩
  apply ENat.natCast_le_natCast.mpr
  by_contra! lt
  exact h.2.2 j hj lt ((packed_iff G j).mpr v)

end WordPositions
