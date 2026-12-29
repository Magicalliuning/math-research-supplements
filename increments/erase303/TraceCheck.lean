import Prior
/-!
# A prefix certificate for the actual A303462 greedy orbit
Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Trace303

def legal (s : List ℕ) (m : ℕ) : Bool :=
  let a := s ++ word m
  decide (Erasure.next a ≠ 0) &&
  (List.range a.length).all (fun i => decide (2*i < a.length → a.getD (2*i) 0 = a.getD i 0))

theorem legal_iff (s : List ℕ) (m : ℕ) : legal s m = true ↔ Fits s m := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  exact ⟨fun h => ⟨fun i hi => h.2 i (by omega) hi,h.1⟩,
    fun h => ⟨h.2,fun i _ hi => h.1 i hi⟩⟩

def short (s w : List ℕ) : Bool :=
  decide (w.length < s.length) &&
  (List.range w.length).all (fun j => decide ((s.length+j)%2=0 →
    w.getD j 0 = s.getD ((s.length+j)/2) 0)) &&
  decide ((s.length+w.length)%2=0 → s.getD ((s.length+w.length)/2) 0 ≠ 0)

theorem short_iff (s w : List ℕ) : short s w = true ↔ w.length < s.length ∧ Slot s w := by
  simp only [short,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Slot,and_assoc]

def fits (s : List ℕ) (m : ℕ) : Bool :=
  if (word m).length < s.length then short s (word m) else legal s m

theorem fits_iff {s : List ℕ} (hs : SelfSimilar s) (m) : fits s m = true ↔ Fits s m := by
  unfold fits
  split
  · rename_i h
    rw [short_iff,slot_iff hs h]
    simp only [h,true_and]
  · exact legal_iff _ _

def trial (l : List ℕ) (x : ℕ) : Bool :=
  decide (0 < x) && fits (tape l) x && !l.contains x

theorem trial_iff {l : List ℕ} (hl : Good l) (x) : trial l x = true ↔ Fresh l x := by
  simp [trial, fits_iff hl.1.2.2,Fresh,and_assoc,and_left_comm,and_comm]

def wins (l : List ℕ) (x : ℕ) : Bool :=
  trial l x && (List.range x).all fun y => !(trial l y)

theorem wins_at (k x : ℕ) (h : wins (terms k) x = true) : a (k+1) = x := by
  rw [wins,Bool.and_eq_true,List.all_eq_true] at h
  have le : a (k+1) ≤ x := (step k).2 ((trial_iff (good k) _).mp h.1)
  rcases le.eq_or_lt with e|e
  · exact e
  have hb := h.2 _ (List.mem_range.mpr e)
  rw [(trial_iff (good k) _).mpr (step k).1] at hb
  contradiction

def replay (l : List ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => wins l x && replay (l++[x]) xs

theorem authentic {k : ℕ} {xs : List ℕ} (h : replay (terms k) xs = true) :
    terms (k+xs.length) = terms k ++ xs := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    rw [replay,Bool.and_eq_true] at h
    have hx := wins_at _ _ h.1
    have eq : terms (k+1) = terms k ++ [x] := by rw [←hx,unroll k];rfl
    rw [←eq] at h
    rw [List.length_cons, show k + (xs.length+1)= k+1+xs.length by omega,
      ih h.2,eq,List.append_assoc]
    rfl

/-- Candidate data only. Every choice, including the first four, is checked below. -/
def data : List ℕ := [1, 2, 20, 200, 3, 210, 10, 4, 30, 21, 100, 5, 110, 6, 40, 300, 7, 22, 11, 120, 50, 8, 51, 12, 130, 9, 60, 400, 13, 70, 80, 17, 32, 42, 31, 41, 61, 52, 90, 15, 101, 81, 53, 14, 16, 23, 18, 310, 19, 26, 102, 410, 103, 113, 27, 104, 800, 71, 37, 33, 62, 24, 72, 43, 91, 34, 111, 63, 105, 82, 29, 106, 115, 1100, 112, 83, 125, 73]

set_option maxHeartbeats 3000000 in
theorem cert : replay [] data = true := by decide +kernel

theorem actual : terms 78 = data := by
  have e := authentic (k:=0) (xs:=data) (by exact cert)
  exact e

theorem known_prefix {k : ℕ} (hk : k ≤ 78) : terms k = data.take k := by
  rw [←actual]
  apply List.ext_getElem
  · rw [List.length_take,terms_length,terms_length];omega
  intro j hj hj'
  rw [List.getElem_take]
  have g := terms_getD hk (i:=j) (by rw [terms_length] at hj;omega)
  rw [List.getD_eq_getElem _ _ hj,List.getD_eq_getElem _ _ (by rw [terms_length] at hj ⊢;omega)] at g
  exact g.symm

def window (l : List ℕ) (t : ℕ) : List ℕ :=
  let s := tape l
  (s.drop ((s.length+1)/2)).take t

def mex (l : List ℕ) (m : ℕ) : Bool :=
  !l.contains m && (List.range m).all (fun j => j == 0 || l.contains j)

theorem is_mex {l : List ℕ} {m : ℕ} (pos : 0 < m) (h : mex l m = true) :
    IsLeast {y | 0 < y ∧ y ∉ l} m := by
  simp [mex,List.all_eq_true] at h
  refine ⟨⟨pos,h.1⟩,?_⟩
  rintro y ⟨hy,ny⟩
  by_contra! lt
  exact ny ((h.2 y lt).resolve_left hy.ne')

theorem check_at {k x : ℕ} (hk : k < 78) (eq : data.getD k 0 = x) :
    a (k+1) = x := by
  rw [←terms_getD_eq_a (n:=k+1) (N:=78) (by omega) (by omega),actual,Nat.add_sub_cancel]
  exact eq

theorem phase_loss :
    window (terms 35) 3 = [1,1,2] ∧ window (terms 43) 3 = [1,1,2] ∧
    (tape (terms 35)).length%2 = 1 ∧ (tape (terms 43)).length%2 = 0 ∧
    IsLeast {y | 0 < y ∧ y ∉ terms 35} 14 ∧ IsLeast {y | 0 < y ∧ y ∉ terms 43} 14 ∧
    ¬Fits (tape (terms 35)) 14 ∧ Fits (tape (terms 43)) 14 ∧ a 36 = 41 ∧ a 44 = 14 := by
  refine ⟨?_,?_,?_,?_,is_mex (by decide) ?_,is_mex (by decide) ?_,?_,?_,
    check_at (k:=35) (by decide) (by decide +kernel),check_at (k:=43) (by decide) (by decide +kernel)⟩
  all_goals try rw [←fits_iff (good _).1.2.2]
  all_goals first | rw [known_prefix (k:=35) (by decide)] | rw [known_prefix (k:=43) (by decide)]
  all_goals decide +kernel

theorem inventory_loss :
    window (terms 63) 5 = [3,1,4,1,6] ∧ window (terms 77) 5 = [3,1,4,1,6] ∧
    (tape (terms 63)).length%2 = 1 ∧ (tape (terms 77)).length%2 = 1 ∧
    IsLeast {y | 0 < y ∧ y ∉ terms 63} 25 ∧ IsLeast {y | 0 < y ∧ y ∉ terms 77} 25 ∧
    Fits (tape (terms 63)) 73 ∧ Fits (tape (terms 77)) 73 ∧
    73 ∉ terms 63 ∧ 73 ∉ terms 77 ∧ a 64 = 43 ∧ a 78 = 73 := by
  refine ⟨?_,?_,?_,?_,is_mex (by decide) ?_,is_mex (by decide) ?_,?_,?_,?_,?_,
    check_at (k:=63) (by decide) (by decide +kernel),check_at (k:=77) (by decide) (by decide +kernel)⟩
  all_goals try rw [←fits_iff (good _).1.2.2]
  all_goals first | rw [known_prefix (k:=63) (by decide)] | rw [known_prefix (k:=77) (by decide)]
  all_goals decide +kernel

theorem shared_stock :
    a 2 = 2 ∧ (tape (terms 1)).length%2 = 1 ∧
    (tape (terms 5)).length%2 = 0 ∧ Fits (tape (terms 5)) 2 ∧
    2 ∈ terms 5 ∧ a 6 = 210 := by
  refine ⟨check_at (k:=1) (by decide) (by decide +kernel),?_,?_,?_,?_,
    check_at (k:=5) (by decide) (by decide +kernel)⟩
  all_goals try rw [←fits_iff (good _).1.2.2]
  all_goals first | rw [known_prefix (k:=1) (by decide)] | rw [known_prefix (k:=5) (by decide)]
  all_goals decide +kernel
end Trace303
#print axioms Trace303.actual
#print axioms Trace303.phase_loss
#print axioms Trace303.inventory_loss
#print axioms Trace303.shared_stock
