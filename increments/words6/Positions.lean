import ListOrder
import Packed

namespace Words6.ListWord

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

#print axioms from_counts
#print axioms read_chart
end Words6.ListWord
