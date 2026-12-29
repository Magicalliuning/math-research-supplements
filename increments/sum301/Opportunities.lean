import Inventory
import PrefixGrowth
import Crossings

/-!
# Guarded decimal windows on a real trajectory
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace Inventory
open Sum301 Sum301.Crossings OMA.S_oeis_a301743

/-- A window begins at a genuine term boundary. A nonzero digit must
follow m. The observed digits may cross term boundaries. -/
def Window (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  ∃ k d w, d ≠ 0 ∧ digitStr a k = digitStr a n ++ D m ++ d::w

def Proper (x y : ℕ) := ∃ d v, d ≠ 0 ∧ D y = D x ++ d::v

noncomputable def blockers (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 m).filter (fun x => Proper x m)

theorem proper_short {x y : ℕ} (h : Proper x y) : (D x).length < (D y).length := by
  obtain ⟨d,v,_,e⟩ := h
  rw [e,List.length_append,List.length_cons]
  omega

theorem proper_lt {x y : ℕ} (h : Proper x y) : x < y :=
  lt_of_not_ge (fun he => (proper_short h).not_ge (len_mono he))

theorem compare {x y d e : ℕ} {s t : List ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (h : D x ++ d::s = D y ++ e::t) :
    x=y ∨ Proper x y ∨ Proper y x := by
  have eq {u v : ℕ} (h : D u = D v) : u=v :=
    Nat.digits_inj_iff.mp (List.reverse_injective h)
  rcases List.append_eq_append_iff.mp h with ⟨l,hl,hh⟩|⟨l,hl,hh⟩
  · cases l with
    | nil => exact Or.inl (eq (by simpa using hl.symm))
    | cons b u => exact Or.inr (Or.inl ⟨b,u,fun h => hd ((List.cons.inj hh).1.trans h),hl⟩)
  · cases l with
    | nil => exact Or.inl (eq (by simpa using hl))
    | cons b u => exact Or.inr (Or.inr ⟨b,u,fun h => he ((List.cons.inj hh).1.trans h),hl⟩)

theorem tape_order (a : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : digitStr a i <+: digitStr a j := by
  induction j,h using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ j _ ih => exact ih.trans ⟨_,(step a j).symm⟩

theorem visible {a : ℕ → ℕ} (pos : ∀ i,0 < a i) {n m : ℕ} (h : Window a n m) :
    a n=m ∨ Proper (a n) m ∨ Proper m (a n) := by
  obtain ⟨k,d,w,hd,hk⟩ := h
  obtain ⟨e,t,ht,he⟩ := starts (pos (n+1))
  have u := tape_order a (Nat.le_max_left (n+2) k)
  have v := tape_order a (Nat.le_max_right (n+2) k)
  rw [step a (n+1),step a n,ht] at u
  rw [hk] at v
  obtain ⟨s,hs⟩ := u
  obtain ⟨r,hr⟩ := v
  have eq := hs.trans hr.symm
  simp only [List.append_assoc,List.cons_append] at eq
  exact compare he hd (List.append_cancel_left eq)

theorem offer {a : ℕ → ℕ} {r : ℕ} (pos : ∀ i, 0 < a i)
    (guard : Guarded a r) {n m : ℕ} (hn : r ≤ n) (hm : 0 < m)
    (h : Window a n m) (fresh : ∀ i < n, a i ≠ m) :
    a n = m ∨ a n ∈ blockers m := by
  classical
  rcases visible pos h with hit|short|⟨d,v,hd,hv⟩
  · exact Or.inl hit
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨pos _,proper_lt short⟩,short⟩)
  · obtain ⟨i,hi,eq⟩ := guard n hn m d v hm hd hv
    exact (fresh i hi eq).elim

theorem windows_bound {a : ℕ → ℕ} {r : ℕ} (pos : ∀ i,0 < a i)
    (inj : Function.Injective a) (guard : Guarded a r) {N m : ℕ} (hN : r ≤ N)
    (hm : 0 < m) (I : Finset ℕ) (late : ∀ n ∈ I, N ≤ n)
    (windows : ∀ n ∈ I, Window a n m)
    (absent : ∀ n ∈ I, ∀ i ≤ n, a i ≠ m) :
    I.card ≤ (left a (blockers m) N).card :=
  bound inj I _ late (fun n h => offer pos guard (hN.trans (late n h)) hm (windows n h)) absent

theorem window_descent {a : ℕ → ℕ} {r : ℕ} (pos : ∀ i,0 < a i)
    (inj : Function.Injective a) (guard : Guarded a r) {n m : ℕ} (hn : r ≤ n)
    (hm : 0 < m) (h : Window a n m) (miss : ∀ i ≤ n, a i ≠ m) :
    (left a (blockers m) (n+1)).card < (left a (blockers m) n).card :=
  spends inj ((offer pos guard hn hm h (fun i hi => miss i hi.le)).resolve_left (miss n le_rfl))

theorem blockers_size (m : ℕ) :
    (blockers m).card ≤ (D m).length - 1 := by
  classical
  let W := Finset.Ico 1 (D m).length
  have mem {x : ℕ} (hx : x ∈ blockers m) : 0 < x ∧ Proper x m := by
    obtain ⟨h,p⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_Ico.mp h).1,p⟩
  have sub : (blockers m).image (fun x => (D x).length) ⊆ W := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨d,t,e,_⟩ := starts (mem hx).1
    refine Finset.mem_Ico.mpr ⟨?_,proper_short (mem hx).2⟩
    rw [e,List.length_cons];omega
  have one : Set.InjOn (fun x => (D x).length) ↑(blockers m) := by
    intro x hx y hy he
    obtain ⟨d,v,_,h⟩ := (mem hx).2
    obtain ⟨b,u,_,g⟩ := (mem hy).2
    have eq := (List.append_inj (h.symm.trans g) he).1
    exact Nat.digits_inj_iff.mp (List.reverse_injective eq)
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn one,show W.card = (D m).length-1 from Nat.card_Ico _ _] at le
  exact le

end Inventory
