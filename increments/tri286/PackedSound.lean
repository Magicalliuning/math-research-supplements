import Packed
import Gate

namespace Tri286.Packed
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag

def usedY (m : Mem) (y : ℕ) : Bool :=
  (if y%2=0 then m.even else m.odd).testBit (y/2)

structure Sound (r : ℕ → ℕ) (x : ℕ) (m : Mem) : Prop where
  row : ∀ t, m.row.testBit t = true ↔ ∃ i < x, r i=t
  col : ∀ q, m.col.testBit q = true ↔ ∃ i < x, 1101+r i-i=q
  far : ∀ y, usedY m y = true ↔ ∃ i < x, 2*r i-i=y

variable {r : ℕ → ℕ} {x t : ℕ} {m : Mem}

lemma start (r : ℕ → ℕ) : Sound r 0 initial := by
  constructor <;> intro i <;> simp [initial,usedY]

lemma updatedY (x t : ℕ) (m : Mem) (h : x ≤ 2*t) (y : ℕ) :
    usedY (insert x t m) y = true ↔ usedY m y = true ∨ 2*t-x=y := by
  unfold usedY insert
  dsimp only
  have hp : (2*t-x)%2=x%2 := by omega
  have eq : (2*t-x=y) ↔ ((2*t-x)/2=y/2 ∧ x%2=y%2) := by omega
  rw [eq, show x%2=y%2 ↔ (x%2=0 ↔ y%2=0) by omega]
  split_ifs with hy hx hx <;> simp [Nat.testBit_or,Nat.testBit_two_pow,hy,hx]

lemma bump (F : ℕ → ℕ) (x z : ℕ) :
    (∃ i < x+1, F i=z) ↔ F x=z ∨ ∃ i < x, F i=z := by
  constructor
  · rintro ⟨i,hi,e⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · exact Or.inl (h ▸ e)
    exact Or.inr ⟨i,h,e⟩
  rintro (h|⟨i,hi,h⟩)
  · exact ⟨x,by omega,h⟩
  exact ⟨i,by omega,h⟩

lemma step (s : Sound r x m) (h : x ≤ 2*r x) :
    Sound r (x+1) (insert x (r x) m) := by
  constructor
  · intro t
    rw [bump r x t]
    simp [insert,Nat.testBit_or,Nat.testBit_two_pow,s.row,or_comm]
  · intro q
    rw [bump (fun i => 1101+r i-i) x q]
    simp [insert,Nat.testBit_or,Nat.testBit_two_pow,s.col,or_comm]
  intro y
  rw [bump (fun i => 2*r i-i) x y, updatedY _ _ _ h, s.far,or_comm]

lemma at_bit (s : Sound r x m) (hx : x<1101) (ht : x≤2*t)
    (all : ∀ i, i ≤ 2*r i) :
    (blockers x m).testBit (t-(x+1)/2) = true ↔
      ∃ i < x, r i=t ∨ i+t=x+r i ∨ i+2*t=x+2*r i := by
  have y : (if x%2=0 then m.even else m.odd).testBit (t-(x+1)/2) = usedY m (2*t-x) := by
    unfold usedY
    rw [show (2*t-x)%2=x%2 by omega,show (2*t-x)/2=t-(x+1)/2 by omega]
  simp only [blockers,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true,y,s.row,s.col,s.far]
  constructor
  · rintro ((⟨i,hi,h⟩|⟨i,hi,h⟩)|⟨i,hi,h⟩) <;> have := all i <;> exact ⟨i,hi,by omega⟩
  rintro ⟨i,hi,h|h|h⟩
  · exact Or.inl (Or.inl ⟨i,hi,by omega⟩)
  · exact Or.inl (Or.inr ⟨i,hi,by omega⟩)
  exact Or.inr ⟨i,hi,by omega⟩

lemma verified_cell (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    (s : Sound r x m) (v : valid x t m=true) : r x=t := by
  unfold valid at v
  rw [decide_eq_true_eq] at v
  obtain ⟨hx,ht,hb⟩ := v
  have test (u : ℕ) (hu : x ≤ 2*u) (hle : u≤t) :
      (∃ i < x, r i=u ∨ i+u=x+r i ∨ i+2*u=x+2*r i) ↔ u<t := by
    have H := congrArg (fun n : ℕ => n.testBit (u-(x+1)/2)) hb
    rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true (by omega),Bool.true_and] at H
    rw [← at_bit s hx hu (fun i => (hr i).1),H,decide_eq_true_eq]
    omega
  rcases lt_trichotomy (r x) t with l|e|g
  · obtain ⟨i,hi,conf⟩ := (test _ (hr x).1 l.le).mpr l
    exfalso
    apply hi.ne
    rcases conf with h|h|h
    · exact row_inj_Y r hr h
    · exact projection_inj_Y r hr _ _ (Or.inl h)
    exact projection_inj_Y r hr _ _ (Or.inr h)
  · exact e
  obtain ⟨i,hi,conf⟩ := earlier_Y r hr t x ht g (Nat.zero_le _)
  exact False.elim ((lt_irrefl t) ((test t ht le_rfl).mp ⟨i,by omega,conf⟩))


lemma records (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0)
    (L : List ℕ) (s : Sound r x m) (h : verify x m L=true) :
    L = (List.range L.length).map (fun i => r (x+i)) := by
  induction L generalizing x m with
  | nil => rfl
  | cons t ts ih =>
    rw [verify,Bool.and_eq_true] at h
    have h₁ := verified_cell hr s h.1
    have h₂ := h.2
    rw [← h₁] at h₂ ⊢
    have he := ih (step s (hr x).1) h₂
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    congr 1
    apply he.trans
    apply List.map_congr_left
    intro i _
    simp [Nat.add_left_comm,Nat.add_comm]

theorem table_eq (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=0) :
    rows = (List.range 1101).map r := by
  have l : rows.length=1101 := by decide +kernel
  have h := records hr rows (start r) checked
  rw [l] at h
  simpa only [Nat.zero_add] using h
end Tri286.Packed
