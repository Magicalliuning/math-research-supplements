import Batch
/-!
# Opportunity certificates using a single frozen prefix

Liuning Peng (Magicalliuning), with OpenAI Codex.
A proposed new cut is specified only by its absolute digit position.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303

/-- Solve the legality test at absolute position L, using the initial tape
alone, and remove the initially spent values. Both length tests are strict. -/
def available (l : List ℕ) (L x : ℕ) : Bool :=
  let s := tape l
  let w := word x
  decide (0 < x) && decide (x ∉ l) && decide (w.length < L) &&
    decide (L+w.length < 2*s.length) &&
    (List.range w.length).all (fun j => decide ((L+j)%2 = 0 →
      w.getD j 0 = s.getD ((L+j)/2) 0)) &&
    decide ((L+w.length)%2 = 0 → s.getD ((L+w.length)/2) 0 ≠ 0)

theorem available_iff {B k x : ℕ} (bk : B ≤ k) :
    available (terms B) (cut k) x = true ↔
      0 < x ∧ x ∉ stock B ∧ (word x).length < cut k ∧
      cut k+(word x).length < 2*cut B ∧ Fits (stream k) x := by
  have eqk : (stream k).length = cut k := rfl
  have same (j) (h : j < cut B) :
      (tape (terms B)).getD j 0 = (stream k).getD j 0 :=
    (stable h).trans (stable (h.trans_le (mono.monotone bk))).symm
  simp only [available,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,and_assoc,stock,List.mem_toFinset]
  constructor
  · rintro ⟨pos,new,lt,bd,a,b⟩
    change cut k+(word x).length < 2*cut B at bd
    refine ⟨pos,new,lt,bd,(slot_iff (s:=stream k) (good k).1.2.2 lt).mpr ⟨?_,?_⟩⟩
    · intro j hj e
      exact (a _ hj e).trans (same _ (by omega))
    · intro e
      exact ne_of_eq_of_ne (same _ (by omega)).symm (b e)
  · rintro ⟨pos,new,lt,bd,hf⟩
    obtain ⟨a,b⟩ := (slot_iff (s:=stream k) (good k).1.2.2 lt).mp hf
    refine ⟨pos,new,lt,bd,?_,?_⟩
    · intro j hj e
      exact (a _ hj e).trans (same _ (by omega)).symm
    · intro e
      exact ne_of_eq_of_ne (same _ (by omega)) (b e)

/-- A finite pool of allowed misses at a candidate cursor. -/
def Gate (l : List ℕ) (T : ℕ → Prop) (R : Finset ℕ) (L : ℕ) : Prop :=
  ∃ m, T m ∧ available l L m = true ∧
    ∀ x < m, available l L x = true → T x ∨ x ∈ R

def offset (S : Finset ℕ) := ∑ x ∈ S, (word x).length

/-- All possible cursor advances caused by using distinct elements from R.
These are an overestimate. The definition has no later terms or cuts. -/
def Frozen (l : List ℕ) (T : ℕ → Prop) (R : Finset ℕ) : Prop :=
  ∀ S ⊆ R, Gate l T R ((tape l).length + offset S)

theorem gate_use {T : ℕ → Prop} {B k : ℕ} {R : Finset ℕ} (bk : B ≤ k)
    (gate : Gate (terms B) T R (cut k)) (none : ∀ x ∈ stock (k+1), ¬T x) :
    a (k+1) ∈ R := by
  obtain ⟨m,t,h,cover⟩ := gate
  obtain ⟨pos,_,lt,bd,fit⟩ := (available_iff bk).mp h
  have fresh : m ∉ terms k :=
    fun mem => none _ (stock_mono (Nat.le_succ k) (List.mem_toFinset.mpr mem)) t
  have le : a (k+1) ≤ m := (step k).2 (show Fresh _ _ from ⟨pos,fresh,fit⟩)
  have notHit := none _ (spend k)
  have sl : a (k+1) < m := lt_of_le_of_ne le (fun eq => notHit (eq.symm ▸ t))
  have sz : (word (a (k+1))).length ≤ (word m).length :=
    le_of_not_gt (fun h => sl.asymm (shorter h))
  have valid : available (terms B) (cut k) (a (k+1)) = true := by
    apply (available_iff bk).mpr
    exact ⟨(step k).1.1,fun q => fresh_stock k (stock_mono bk q),
      by omega,by omega,(step k).1.2.2⟩
  exact (cover _ sl valid).resolve_left notHit

theorem frozen_hit {T : ℕ → Prop} {B : ℕ} {R : Finset ℕ} (h : Frozen (terms B) T R) :
    ∃ j < B+R.card+1, T (a (j+1)) := by
  by_contra! miss
  have no (k) (hk : k ≤ B+R.card+1) (x) (hx : x ∈ stock k) : ¬T x := by
    obtain ⟨j,lt,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    have jj := lt
    rw [terms_length] at jj
    have g := terms_getD_eq_a (n:=j+1) (N:=k) (by omega) (by omega)
    rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ lt,e] at g
    rw [g];exact miss j (by omega)
  have grow' (d : ℕ) (hd : d ≤ R.card+1) :
      ∃ S : Finset ℕ, S ⊆ R ∧ S ⊆ stock (B+d) ∧ S.card = d ∧
        cut (B+d) = cut B + offset S := by
    induction d with
    | zero => exact ⟨∅,by simp,by simp,by simp,by simp [offset]⟩
    | succ d ih =>
      obtain ⟨S,sr,inS,sz,eq⟩ := ih (by omega)
      have gate : Gate (terms B) T R (cut (B+d)) := by rw [eq];exact h S sr
      have old := gate_use (by omega : B ≤ B+d) gate (no _ (by omega))
      have new : a (B+d+1) ∉ S := fun e => fresh_stock _ (inS e)
      refine ⟨Insert.insert (a (B+d+1)) S, Finset.insert_subset old sr,
        Finset.insert_subset (spend (B+d)) (inS.trans (stock_mono (by omega))),?_,?_⟩
      · rw [Finset.card_insert_of_notMem new,sz]
      · rw [show B+d.succ=B+d+1 by omega,add,eq,offset,offset,Finset.sum_insert new]
        unfold W
        omega
  obtain ⟨S,sub,_,sz,_⟩ := grow' _ le_rfl
  have := Finset.card_le_card sub
  omega

/-- A sufficient condition for the original problem involving only finite
prefixes. Neither infinitely repeated slots nor future alignments are premises. -/
theorem frozen_forest
    (test : ∀ u : ℕ, 0 < u → ∃ H, ∀ b : ℕ, u < b → 10 ∣ b →
      H < (word b).length →
      (∀ ds : List (Fin 10), ds ≠ [] → InImage (node b u ds)) →
      ∃ B R, Frozen (terms B) (SmallerForest b u) R) :
    OMA.S_oeis_a303462.Target := by
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  by_contra h
  unfold OMA.R_oeis_a303462_R1.H2 at h
  push Not at h
  obtain ⟨m,hm,miss⟩ := h
  obtain ⟨u,hu,_,wideTree⟩ := ten_obstruction hm miss
  obtain ⟨H,go⟩ := test u hu
  obtain ⟨b,hb,ten,big,tree⟩ := wideTree H
  obtain ⟨B,R,proof⟩ := go b hb ten big (fun ds ne => (tree ds ne).1)
  obtain ⟨j,_,y,hy,ds,ne,e⟩ := frozen_hit proof
  exact hy.not_ge ((tree ds ne).2 (show InImage (node b y ds) from ⟨j,e⟩))

end Suffix303
#print axioms Suffix303.available_iff
#print axioms Suffix303.frozen_hit
#print axioms Suffix303.frozen_forest

namespace Suffix303
/-- For equal digit widths, at most card(R)+1 cursors need testing. -/
theorem equal_width {l : List ℕ} {T : ℕ → Prop} {R : Finset ℕ} {w : ℕ}
    (len : ∀ x ∈ R, (word x).length = w)
    (gates : ∀ i ≤ R.card, Gate l T R ((tape l).length + i*w)) :
    Frozen l T R := by
  intro S sub
  have e : offset S = S.card*w := by
    calc
      offset S = ∑ _x ∈ S, w := Finset.sum_congr rfl (fun x hx => len x (sub hx))
      _ = S.card*w := by simp
  rw [e]
  exact gates _ (Finset.card_le_card sub)
end Suffix303
#print axioms Suffix303.equal_width
