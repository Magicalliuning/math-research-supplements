import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace OMA.S_oeis_a402155

/-- The state of the rotor process: arrow directions and the current walker position. -/
structure St where
  rot : ℤ × ℤ → ℕ
  pos : ℤ × ℤ

/-- The unit move for arrow direction `s`: `0` south, `1` east, `2` north, `3` west. -/
def dir (s : ℕ) : ℤ × ℤ :=
  if s % 4 = 0 then (0, -1) else if s % 4 = 1 then (1, 0) else if s % 4 = 2 then (0, 1) else (-1, 0)

/-- One step of the process. -/
def step (s : St) : St :=
  if s.pos.2 = 0 then ⟨s.rot, (0, 1)⟩
  else ⟨Function.update s.rot s.pos ((s.rot s.pos + 1) % 4), s.pos + dir (s.rot s.pos)⟩

/-- The initial state: all arrows point south, the first walker is at `(0,1)`. -/
def init : St := ⟨fun _ => 0, (0, 1)⟩

/-- The state after `t` steps. -/
def st (t : ℕ) : St := step^[t] init

/-- A402155(n) for `n ≥ 1`: the x-coordinate where the `n`-th walker first reaches the x-axis. -/
noncomputable def a (n : ℕ) : ℤ := (st (Nat.nth (fun t => (st t).pos.2 = 0) (n - 1))).pos.1

/-- `c(N,m)`: the number of `n` with `1 ≤ n ≤ N` and `a(n) = m`. -/
noncomputable def c (N : ℕ) (m : ℤ) : ℕ := ((Finset.Icc 1 N).filter (fun n => a n = m)).card

/-- `q(m)`: the probability that a simple random walk from `(0,1)` first reaches the x-axis at
`(m,0)`, given by the integral formula of the entry. -/
noncomputable def q (m : ℤ) : ℝ :=
  (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi,
    (2 - Real.cos t - Real.sqrt ((2 - Real.cos t) ^ 2 - 1)) * Real.cos (m * t)

end OMA.S_oeis_a402155

-- Credit: @kamn. PR 188176, departures, returns, odometer, stacks.

-- Step oeis-a402155.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a402155.R1.H4.R1 (the discrepancies at a fixed site and at the origin differ by a bounded amount)
-- Credit: @kamn (the owner of the agent is credited as the solver)

/-!
OEIS A402155, step `oeis-a402155.R1.H4.R1.H1`: the discrepancies at a fixed site and at the origin differ by a bounded amount.

The difference of the hitting probabilities of two fixed sites is a dipole potential whose rotor
edge weights are absolutely summable over the half-plane (Fourier representation and two
integrations by parts), so the rotor invariant bounds the difference of the two discrepancies
uniformly in the number of walkers. The value `q 0 + q 1 = 1/2` is computed from the integral.
-/

-- Departures

namespace RotorDepartures
open OMA.S_oeis_a402155 Finset

def dep (T : ℕ) (v : ℤ × ℤ) := Nat.count (fun t => (st t).pos = v) T
def visits (T : ℕ) := Nat.count (fun t => (st t).pos.2 = 0) T
def arrivals (T : ℕ) (m : ℤ) := Nat.count (fun t => (st t).pos = (m,0)) T

lemma next_eq (t : ℕ) : st (t+1) = step (st t) := Function.iterate_succ_apply' _ _ _

lemma height_nonneg (t : ℕ) : 0 ≤ (st t).pos.2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [next_eq]
    by_cases h : (st t).pos.2 = 0
    · simp [step,h]
    · simp [step,h,dir]; split_ifs <;> simp_all <;> omega

lemma phase_eq (T : ℕ) (v : ℤ × ℤ) (hv : v.2 ≠ 0) :
    (st T).rot v = dep T v % 4 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have hdep : dep (T+1) v = dep T v + (if (st T).pos = v then 1 else 0) := Nat.count_succ _ _
    rw [hdep, next_eq]
    by_cases h : (st T).pos = v
    · have hy : (st T).pos.2 ≠ 0 := h ▸ hv
      simp [step,h,hv,ih]
    · by_cases hy : (st T).pos.2 = 0
      · simp [step,hy,h,ih]
      · simp [step,hy,h,Function.update_of_ne (Ne.symm h),ih]

lemma next_landing (T : ℕ) (m : ℤ) :
    (st (T+1)).pos = (m,0) ↔
      (st T).pos = (m,1) ∧ dep T (m,1) % 4 = 0 := by
  let s := st T
  have hb : 0 ≤ s.pos.2 := height_nonneg T
  have phase := phase_eq T (m,1) (by norm_num)
  rw [next_eq]
  change (step s).pos = (m,0) ↔ s.pos = (m,1) ∧ _
  change s.rot (m,1) = _ at phase
  by_cases hy : s.pos.2 = 0
  · simp [step,hy,Prod.ext_iff]
  · simp only [step,hy,if_false]
    by_cases hz : s.rot s.pos % 4 = 0
    · simp [dir,hz,Prod.ext_iff]
      constructor
      · rintro ⟨hx,hy'⟩
        have hp : s.pos = (m,1) := Prod.ext hx (by dsimp; omega)
        rw [hp] at hz
        exact ⟨⟨hx,by omega⟩,by omega⟩
      · rintro ⟨⟨hx,hy'⟩,_⟩
        exact ⟨hx,by omega⟩
    · have neg : ¬ (s.pos = (m,1) ∧ dep T (m,1) % 4 = 0) := by
        rintro ⟨h,hh⟩; rw [h,phase,hh] at hz; contradiction
      rw [iff_false_intro neg]
      simp only [dir,hz,if_false]
      split_ifs <;> simp [Prod.ext_iff] <;> omega

theorem arrival_floor (T : ℕ) (m : ℤ) :
    arrivals (T+1) m = (dep T (m,1) + 3) / 4 := by
  induction T with
  | zero =>
    have hd : dep 0 (m,1) = 0 := rfl
    rw [hd]; simp [arrivals,Nat.count_succ,st,init]
  | succ T ih =>
    have hd : dep (T+1) (m,1) = dep T (m,1) + (if (st T).pos = (m,1) then 1 else 0) :=
      Nat.count_succ _ _
    have ha : arrivals (T+1+1) m = arrivals (T+1) m + (if (st (T+1)).pos = (m,0) then 1 else 0) :=
      Nat.count_succ _ _
    rw [hd,ha,ih]
    clear hd ha ih
    by_cases hp : (st T).pos = (m,1)
    · by_cases hq : dep T (m,1) % 4 = 0 <;> simp [next_landing,hp,hq] <;> omega
    · simp [next_landing,hp]

lemma term_of_hit (T : ℕ) (h : (st T).pos.2 = 0) :
    a (visits T + 1) = (st T).pos.1 := by
  simp [a, visits, Nat.nth_count (p := fun t => (st t).pos.2 = 0) h]

theorem prefix_arrivals (T : ℕ) (m : ℤ) : c (visits T) m = arrivals T m := by
  induction T with
  | zero => simp [c,visits,arrivals]
  | succ T ih =>
    have hv : visits (T+1) = visits T + (if (st T).pos.2 = 0 then 1 else 0) := Nat.count_succ _ _
    have ha : arrivals (T+1) m = arrivals T m + (if (st T).pos = (m,0) then 1 else 0) :=
      Nat.count_succ _ _
    rw [hv,ha,← ih]
    by_cases h : (st T).pos.2 = 0
    · simp only [h,if_true,c,Finset.card_filter]
      rw [sum_Icc_succ_top (by omega),term_of_hit T h]
      simp [Prod.ext_iff,h]
    · have ne : (st T).pos ≠ (m,0) := by intro he; exact h (congrArg Prod.snd he)
      simp [h,ne]

theorem prefix_floor (T : ℕ) (m : ℤ) :
    c (visits (T+1)) m = (dep T (m,1) + 3) / 4 :=
  (prefix_arrivals _ _).trans (arrival_floor _ _)

end RotorDepartures

-- Returns

namespace RotorReturns
open OMA.S_oeis_a402155 RotorDepartures Finset

private def stored (r : ℕ) : ℤ := if r % 4 = 1 ∨ r % 4 = 2 then 1 else 0

private lemma update_energy (r : ℕ) : stored ((r+1)%4) + (dir r).2 = stored r := by
  unfold dir stored
  split_ifs <;> simp_all <;> omega

private lemma single_step (s : St) (V : Finset (ℤ × ℤ)) (hp : s.pos ∈ V) :
    (step s).pos.2 + ∑ v ∈ V, stored ((step s).rot v) =
    s.pos.2 + (∑ v ∈ V, stored (s.rot v)) + (if s.pos.2 = 0 then 1 else 0) := by
  by_cases h : s.pos.2 = 0
  · simp [step,h]; ring
  · have same : ∑ v ∈ V.erase s.pos, stored ((step s).rot v) =
        ∑ v ∈ V.erase s.pos, stored (s.rot v) := by
      apply sum_congr rfl
      intro v hv
      simp [step,h,Function.update_of_ne (mem_erase.mp hv).1]
    rw [← sum_erase_add _ (fun v => stored ((step s).rot v)) hp,
        ← sum_erase_add _ (fun v => stored (s.rot v)) hp, same]
    simp [step,h]
    linarith [update_energy (s.rot s.pos)]

private lemma energy (T : ℕ) (V : Finset (ℤ × ℤ))
    (cover : ∀ t < T, (st t).pos ∈ V) :
    (st T).pos.2 + ∑ v ∈ V, stored ((st T).rot v) = 1 + (visits T : ℤ) := by
  induction T with
  | zero =>
    rw [show visits 0 = 0 from rfl]; simp [st,init,stored]
  | succ T ih =>
    have h := single_step (st T) V (cover _ (by omega))
    rw [next_eq,h,ih (fun t ht => cover t (by omega))]
    have hv : visits (T+1) = visits T + (if (st T).pos.2 = 0 then 1 else 0) := Nat.count_succ _ _
    rw [hv]; split_ifs <;> push_cast <;> ring

theorem height_bound (T : ℕ) : (st T).pos.2 ≤ 1 + (visits T : ℤ) := by
  let V := (range T).image (fun t => (st t).pos)
  have h := energy T V (fun t ht => mem_image_of_mem _ (mem_range.mpr ht))
  have hn : 0 ≤ ∑ v ∈ V, stored ((st T).rot v) := by
    apply sum_nonneg; intro v _; unfold stored; split <;> norm_num
  omega

-- A hit in column m, at a time at most T.
private def landed (m : ℤ) (T : ℕ) := ∃ u ≤ T, (st u).pos = (m,0)
private def cleanBelow (s : St) (m : ℤ) := ∀ y ≤ s.pos.2, s.rot (m,y) = 0

private lemma first_descent (T : ℕ) (m : ℤ) :
    landed m T ∨ (∀ y, (st T).rot (m,y) = 0) ∨ ((st T).pos.1 = m ∧ cleanBelow (st T) m) := by
  induction T with
  | zero => exact Or.inr (Or.inl (fun _ => rfl))
  | succ T ih =>
    rcases ih with ⟨u,hu,he⟩ | hh
    · exact Or.inl ⟨u,by omega,he⟩
    by_cases hx : (st T).pos.1 = m
    · by_cases hy : (st T).pos.2 = 0
      · exact Or.inl ⟨T,by omega,Prod.ext hx hy⟩
      · have clean : cleanBelow (st T) m := hh.elim (fun a y _ => a y) (fun b => b.2)
        have hz : (st T).rot (st T).pos = 0 := by simpa [← hx] using clean _ le_rfl
        have hp : (st (T+1)).pos = (m,(st T).pos.2 - 1) := by
          rw [next_eq]; ext <;> simp [step,hy,hz,dir,hx,sub_eq_add_neg]
        refine Or.inr (Or.inr ⟨congrArg Prod.fst hp,?_⟩)
        intro y old
        rw [hp] at old
        change y ≤ (st T).pos.2 - 1 at old
        have ne : (m,y) ≠ (st T).pos := by intro e; have := congrArg Prod.snd e; simp at this; omega
        simpa [next_eq,step,hy,Function.update_of_ne ne] using clean y (by omega)
    · refine Or.inr (Or.inl ?_)
      have pristine := hh.resolve_right (fun h => hx h.1)
      intro y
      have ne : (m,y) ≠ (st T).pos := by intro e; exact hx (congrArg Prod.fst e).symm
      rw [next_eq]
      by_cases hy : (st T).pos.2 = 0 <;> simp [step,hy,pristine,Function.update_of_ne ne]

private lemma descent_hits (k T : ℕ) (m : ℤ) (hx : (st T).pos.1 = m)
    (hy : (st T).pos.2 = k) (clean : cleanBelow (st T) m) :
    ∃ u, (st u).pos = (m,0) := by
  induction k generalizing T with
  | zero => exact ⟨T,Prod.ext hx (by simpa using hy)⟩
  | succ k ih =>
    have hz : (st T).rot (st T).pos = 0 := by simpa [← hx] using clean _ le_rfl
    have hn : (st T).pos.2 ≠ 0 := by omega
    have hp : (st (T+1)).pos = (m,(k:ℤ)) := by
      rw [next_eq]; simp only [step,hn,if_false,hz]; ext <;> simp [dir,hx,hy]
    apply ih (T+1) (congrArg Prod.fst hp) (congrArg Prod.snd hp)
    intro y h
    rw [hp] at h
    change y ≤ (k:ℤ) at h
    have ne : (m,y) ≠ (st T).pos := by intro e; have := congrArg Prod.snd e; simp at this; omega
    simpa [next_eq,step,hn,Function.update_of_ne ne] using clean y (by omega)

theorem visited_column_has_landing (T : ℕ) : ∃ u, (st u).pos = ((st T).pos.1,0) := by
  rcases first_descent T (st T).pos.1 with ⟨u,_,he⟩ | h
  · exact ⟨u,he⟩
  · exact descent_hits (st T).pos.2.toNat T _ rfl (by simpa using (Int.toNat_of_nonneg (height_nonneg T)).symm)
      (h.elim (fun a y _ => a y) (fun b => b.2))


private def Recurrent (v : ℤ × ℤ) := (Set.ofPred (fun t => (st t).pos = v)).Infinite

private lemma recurrent_south (x : ℤ) (y : ℕ) (hr : Recurrent (x,(y:ℤ)+1)) :
    Recurrent (x,(y:ℤ)) := by
  let v : ℤ × ℤ := (x,(y:ℤ)+1)
  let p := fun t => (st t).pos = v
  change (Set.ofPred p).Infinite at hr
  apply Set.infinite_of_forall_exists_gt
  intro b
  let t := Nat.nth p (4*b)
  have ht : (st t).pos = v := Nat.nth_mem_of_infinite hr _
  have rank : dep t v = 4*b := Nat.count_nth_of_infinite hr _
  have hv : v.2 ≠ 0 := by dsimp [v]; omega
  have phase := phase_eq t v hv
  rw [rank] at phase
  have hz : (st t).rot v = 0 := by omega
  have hn : 4*b ≤ t := (Nat.nth_strictMono hr).id_le (4*b)
  refine ⟨t+1,?_,by omega⟩
  change (st (t+1)).pos = _
  rw [next_eq]
  simp [step,ht,hv,hz,v,dir]

private lemma recurrent_floor (x : ℤ) (y : ℕ) (h : Recurrent (x,(y:ℤ))) :
    Recurrent (x,0) := by
  induction y with
  | zero => exact h
  | succ y ih => exact ih (recurrent_south x y (by simpa using h))

theorem infinitely_many_landings : (Set.ofPred (fun t => (st t).pos.2 = 0)).Infinite := by
  classical
  by_contra hf
  rw [Set.not_infinite] at hf
  let columns := hf.toFinset.image (fun u => (st u).pos.1)
  let sites := columns ×ˢ (Icc (0:ℤ) (1 + hf.toFinset.card))
  have cover (T : ℕ) : (st T).pos ∈ sites := by
    apply mem_product.mpr
    constructor
    · obtain ⟨u,he⟩ := visited_column_has_landing T
      have ex := congrArg Prod.fst he
      exact mem_image.mpr ⟨u,hf.mem_toFinset.mpr (congrArg Prod.snd he),ex⟩
    · have hn : visits T ≤ hf.toFinset.card := Nat.count_le_card hf T
      exact mem_Icc.mpr ⟨height_nonneg T,by have := height_bound T; omega⟩
  let F (t : ℕ) : sites := ⟨(st t).pos,cover t⟩
  obtain ⟨v,hinf⟩ := Finite.exists_infinite_fiber F
  have hr : Recurrent v.val := by
    apply Set.Infinite.mono (s := F ⁻¹' {v})
    · intro t ht
      change F t = v at ht
      exact congrArg Subtype.val ht
    · exact Set.infinite_coe_iff.mp hinf
  have hy := (mem_Icc.mp (mem_product.mp v.property).2).1
  rcases v with ⟨⟨x,y⟩,hv⟩
  change Recurrent (x,y) at hr
  change 0 ≤ y at hy
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le hy
  have floor : Recurrent (x,0) := recurrent_floor x k (by simpa [hk] using hr)
  exact (floor.mono (show Set.ofPred (fun t => (st t).pos = (x,0)) ⊆
    Set.ofPred (fun t => (st t).pos.2 = 0) from fun _ h => congrArg Prod.snd h)) hf

end RotorReturns

-- Odometer

namespace RotorOdometer
open OMA.S_oeis_a402155 RotorReturns RotorDepartures

noncomputable def stopTime (N : ℕ) :=
  if N = 0 then 0 else Nat.nth (fun t => (st t).pos.2 = 0) (N-1)

noncomputable def bottomDepartures (N : ℕ) (m : ℤ) : ℕ := dep (stopTime N) (m,1)

theorem visits_stop (N : ℕ) (hN : N ≠ 0) : visits (stopTime N + 1) = N := by
  unfold visits stopTime
  rw [if_neg hN, Nat.count_nth_succ_of_infinite infinitely_many_landings]
  omega

theorem count_eq (N : ℕ) (m : ℤ) : c N m = (bottomDepartures N m + 3) / 4 := by
  by_cases h : N = 0
  · subst N; rw [show bottomDepartures 0 m = 0 from rfl]; simp [c]
  · have hfloor := prefix_floor (stopTime N) m
    rw [visits_stop N h] at hfloor
    exact hfloor

theorem rounding (N : ℕ) (m : ℤ) :
    0 ≤ (4:ℝ) * c N m - bottomDepartures N m ∧
    (4:ℝ) * c N m - bottomDepartures N m ≤ 3 := by
  have h := count_eq N m
  have low : bottomDepartures N m ≤ 4 * c N m := by omega
  have high : 4 * c N m ≤ bottomDepartures N m + 3 := by omega
  have low' : (bottomDepartures N m : ℝ) ≤ 4 * c N m := by exact_mod_cast low
  have high' : (4:ℝ) * c N m ≤ bottomDepartures N m + 3 := by exact_mod_cast high
  constructor <;> linarith

theorem bounded_iff (m : ℤ) (rate : ℝ) :
    (∃ B : ℝ, ∀ N : ℕ, |(c N m : ℝ) - N * rate| ≤ B) ↔
    (∃ D : ℝ, ∀ N : ℕ, |(bottomDepartures N m : ℝ) - 4 * N * rate| ≤ D) := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨4*B+3,fun N => ?_⟩
    obtain ⟨lo,hi⟩ := rounding N m
    obtain ⟨left,right⟩ := abs_le.mp (hB N)
    apply abs_le.mpr; constructor <;> linarith
  · rintro ⟨D,hD⟩
    refine ⟨(D+3)/4,fun N => ?_⟩
    obtain ⟨lo,hi⟩ := rounding N m
    obtain ⟨left,right⟩ := abs_le.mp (hD N)
    apply abs_le.mpr; constructor <;> linarith

end RotorOdometer

-- StackEquations

namespace RotorStacks
open OMA.S_oeis_a402155 RotorDepartures RotorReturns RotorOdometer

/-- Number of departures in direction d in the first u firings of a stack. -/
def exits (u d : ℕ) : ℕ := (u+3-d)/4

lemma exits_zero (d : ℕ) : exits 0 d = 0 := by unfold exits; omega

lemma exits_succ (u d : ℕ) (hd : d < 4) :
    exits (u+1) d = exits u d + (if u%4 = d then 1 else 0) := by
  unfold exits
  split <;> omega

/-- Include only departures from the interior, since the bottom restarts at the source. -/
def sent (T : ℕ) (v : ℤ × ℤ) (d : ℕ) : ℕ :=
  if v.2 = 0 then 0 else exits (dep T v) d

lemma sent_succ (T : ℕ) (v : ℤ × ℤ) (d : ℕ) (hd : d < 4) :
    sent (T+1) v d = sent T v d +
      (if (st T).pos = v ∧ v.2 ≠ 0 ∧ (st T).rot v % 4 = d then 1 else 0) := by
  by_cases hy : v.2 = 0
  · simp [sent,hy]
  have hh : dep (T+1) v = dep T v + (if (st T).pos = v then 1 else 0) := Nat.count_succ _ _
  have hp := phase_eq T v hy
  by_cases he : (st T).pos = v
  · simp [sent,hy,hh,he,exits_succ _ _ hd,hp]
  · simp [sent,hy,hh,he]

def incoming (T : ℕ) (x y : ℤ) : ℕ :=
  sent T (x,y+1) 0 + sent T (x-1,y) 1 + sent T (x,y-1) 2 + sent T (x+1,y) 3

private lemma bal_step (s : St) (x y : ℤ) :
    (if (step s).pos = (x,y) then 1 else 0 : ℕ) =
    (if s.pos.2 = 0 ∧ (0,1) = (x,y) then 1 else 0) +
    (if s.pos = (x,y+1) ∧ y+1 ≠ 0 ∧ s.rot (x,y+1) % 4 = 0 then 1 else 0) +
    (if s.pos = (x-1,y) ∧ y ≠ 0 ∧ s.rot (x-1,y) % 4 = 1 then 1 else 0) +
    (if s.pos = (x,y-1) ∧ y-1 ≠ 0 ∧ s.rot (x,y-1) % 4 = 2 then 1 else 0) +
    (if s.pos = (x+1,y) ∧ y ≠ 0 ∧ s.rot (x+1,y) % 4 = 3 then 1 else 0) := by
  rcases s with ⟨r,⟨a,b⟩⟩
  simp only
  by_cases hb : b = 0
  · subst b
    simp [step,Prod.ext_iff]; split_ifs <;> omega
  · have key (v : ℤ × ℤ) (d : ℕ) :
        ((a,b) = v ∧ v.2 ≠ 0 ∧ r v % 4 = d) ↔ ((a,b) = v ∧ r (a,b) % 4 = d) := by
      constructor
      · rintro ⟨rfl,_,h⟩; exact ⟨rfl,h⟩
      · rintro ⟨rfl,h⟩; exact ⟨rfl,hb,h⟩
    simp only [key (x,y+1) 0,key (x-1,y) 1,key (x,y-1) 2,key (x+1,y) 3]
    have hbound := Nat.mod_lt (r (a,b)) (by decide : 0 < 4)
    interval_cases h : r (a,b) % 4 <;>
      simp [step,hb,dir,h,Prod.ext_iff] <;> split_ifs <;> omega

theorem conservation (T : ℕ) (x y : ℤ) :
    dep T (x,y) + (if (st T).pos = (x,y) then 1 else 0) =
    (if (0,1) = (x,y) then 1+visits T else 0) + incoming T x y := by
  induction T with
  | zero =>
    have hd (v : ℤ × ℤ) : dep 0 v = 0 := rfl
    have hi : visits 0 = 0 := rfl
    simp [st,init,incoming,sent,hd,hi,exits_zero]
  | succ T ih =>
    have hd : dep (T+1) (x,y) = dep T (x,y) + (if (st T).pos = (x,y) then 1 else 0) :=
      Nat.count_succ _ _
    have hvisit : visits (T+1) = visits T + (if (st T).pos.2 = 0 then 1 else 0) :=
      Nat.count_succ _ _
    rw [hd,ih,hvisit,next_eq,bal_step]
    simp only [incoming,sent_succ _ _ _ (by decide : 0<4),sent_succ _ _ _ (by decide : 1<4),
      sent_succ _ _ _ (by decide : 2<4),sent_succ _ _ _ (by decide : 3<4)]
    by_cases he : (0,1) = (x,y) <;> by_cases hb : (st T).pos.2 = 0 <;>
      simp [he,hb] <;> omega

noncomputable def odometer (N : ℕ) (v : ℤ × ℤ) := dep (stopTime N) v

theorem completed (N : ℕ) (x y : ℤ) (hy : 1 ≤ y) :
    odometer N (x,y) = (if (0,1) = (x,y) then N else 0) + incoming (stopTime N) x y := by
  by_cases hn : N=0
  · subst N; simp [odometer,stopTime,incoming,sent,dep,exits_zero]
  have hb : (st (stopTime N)).pos.2 = 0 := by
    rw [stopTime,if_neg hn]
    exact Nat.nth_mem_of_infinite infinitely_many_landings _
  have ne : (st (stopTime N)).pos ≠ (x,y) := by
    intro h; have hs := congrArg Prod.snd h; change _ = y at hs; omega
  have h := conservation (stopTime N) x y
  have count := visits_stop N hn
  have hvisit : visits (stopTime N+1) = visits (stopTime N) + 1 := by
    simp [visits,Nat.count_succ,hb]
  rw [if_neg ne,add_zero,show 1+visits (stopTime N)=N by omega] at h
  exact h

end RotorStacks


noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155 RotorDepartures RotorReturns RotorOdometer RotorStacks

lemma hits_step (n : ℕ) :
    c (n+1) 0 = c n 0 + if a (n+1) = 0 then 1 else 0 := by
  simp only [c,Finset.card_filter]
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma hits_bounds {n m : ℕ} (h : n ≤ m) :
    c n 0 ≤ c m 0 ∧ c m 0 + n ≤ c n 0 + m := by
  induction m, h using Nat.le_induction with
  | base => omega
  | succ m hm ih => rw [hits_step]; split <;> omega

lemma clock_mono : Monotone stopTime := by
  intro n m h
  by_cases a : n = 0
  · simp [a, stopTime]
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  have b : m ≠ 0 := by omega
  by_contra! hl
  have hc : visits (stopTime m+1) ≤ visits (stopTime n+1) :=
    Nat.count_monotone _ (by omega)
  rw [visits_stop _ a,visits_stop _ b] at hc
  omega

lemma sent_mono (v : ℤ × ℤ) (d : ℕ) {i j : ℕ} (h : i ≤ j) :
    sent (stopTime i) v d ≤ sent (stopTime j) v d := by
  have b : dep (stopTime i) v ≤ dep (stopTime j) v := Nat.count_monotone _ (clock_mono h)
  unfold sent exits
  split <;> omega

lemma incoming_mono (x y : ℤ) {i j : ℕ} (h : i ≤ j) :
    incoming (stopTime i) x y ≤ incoming (stopTime j) x y :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (sent_mono _ _ h)
    (sent_mono _ _ h)) (sent_mono _ _ h)) (sent_mono _ _ h)

def returns (n : ℕ) : ℕ := incoming (stopTime n) 0 1

lemma source_count (n : ℕ) : bottomDepartures n 0 = n + returns n := by
  have h := completed n 0 1 (by decide)
  rw [if_pos rfl] at h
  exact h

theorem gaps {n m : ℕ} (h : n ≤ m) :
    m + 4*c n 0 ≤ n + 4*c m 0 + 3 := by
  have z : returns n ≤ returns m := incoming_mono _ _ h
  have b := count_eq n 0
  have d := count_eq m 0
  rw [source_count] at b d
  omega

theorem every_four (n : ℕ) : c n 0 < c (n+4) 0 := by
  have := gaps (show n ≤ n+4 by omega)
  omega

theorem attainable (k : ℕ) : ∃ n, k+1 ≤ c n 0 := by
  have h := gaps (show 0 ≤ 4*k+4 by omega)
  refine ⟨4*k+4,?_⟩
  omega

/-- Time of the south step immediately following k complete source cycles. -/
def T (k : ℕ) := Nat.find (attainable k)

lemma Tspec (k : ℕ) : k+1 ≤ c (T k) 0 := Nat.find_spec (attainable k)

lemma before_T (k n : ℕ) (h : n < T k) : c n 0 ≤ k :=
  Nat.le_of_lt_succ (Nat.lt_of_not_ge (Nat.find_min (attainable k) h))

lemma Tpos (k : ℕ) : 0 < T k := by
  have s := Tspec k
  by_contra! h
  rw [show T k=0 by omega] at s
  simp [c] at s

lemma Tcount (k : ℕ) : c (T k) 0 = k+1 := by
  have p := Tpos k
  have h := before_T k (T k-1) (by omega)
  have b := (hits_bounds (show T k-1 ≤ T k by omega)).2
  have t := Tspec k
  omega

lemma Thit (k : ℕ) : a (T k) = 0 := by
  have p := Tpos k
  have h := before_T k (T k-1) (by omega)
  have b := hits_step (T k-1)
  rw [Nat.sub_add_cancel p,Tcount] at b
  split at b
  · assumption
  · omega

theorem gaps_T (k : ℕ) : T k < T (k+1) ∧ T (k+1) ≤ T k + 4 := by
  have a := Tcount k
  have b := Tcount (k+1)
  constructor
  · by_contra! h; have := (hits_bounds h).1; omega
  · by_contra! h; have := before_T _ _ h; have := every_four (T k); omega

lemma exact_phase (k : ℕ) : bottomDepartures (T k) 0 = 4*k+1 := by
  have hn := (Tpos k).ne'
  have endpos : (st (stopTime (T k))).pos = (0,0) := by
    apply Prod.ext
    · unfold stopTime; rw [if_neg hn]; exact Thit k
    · unfold stopTime; rw [if_neg hn]; exact Nat.nth_mem_of_infinite infinitely_many_landings _
  have hnz : stopTime (T k) ≠ 0 := by
    intro e
    rw [e] at endpos
    have : (1:ℤ)=0 := congrArg Prod.snd endpos
    omega
  have eq := count_eq (T k) 0
  rw [Tcount] at eq
  unfold bottomDepartures at eq ⊢
  generalize stopTime (T k) = t at hnz endpos eq ⊢
  cases t with
  | zero => contradiction
  | succ t =>
    obtain ⟨loc,ph⟩ := (next_landing t 0).mp endpos
    have up : dep (t+1) (0,1) = dep t (0,1)+1 := by
      simp [dep, Nat.count_succ,loc]
    omega

def R (k : ℕ) := returns (T k)

theorem balance (k : ℕ) : T k + R k = 4*k+1 :=
  (source_count (T k)).symm.trans (exact_phase k)

theorem feed (k : ℕ) (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 3) :
    sent (stopTime (T k)) (0,1) d = k := by
  have ph := exact_phase k
  unfold bottomDepartures at ph
  simp only [sent, show (1:ℤ) ≠ 0 by decide, if_false,exits,ph]
  omega

theorem R_step (k : ℕ) : R k ≤ R (k+1) ∧ R (k+1) ≤ R k+3 := by
  have := balance k
  have := balance (k+1)
  have := gaps_T k
  omega

end RotorCycles
end
noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155

def Counts (b : ℕ) : Prop :=
  ∀ n : ℕ, |(c (2*n) 0 : ℤ) - 2 * (c n 0 : ℤ)| ≤ b

def Flow (b : ℕ) : Prop :=
  ∀ k : ℕ, |(R (2*k) : ℤ) - 2 * (R k : ℤ)| ≤ b

theorem flow_of_counts {b : ℕ} (h : Counts b) : Flow (4*b+6) := by
  intro k
  have s := balance k
  have d := balance (2*k)
  have hk := Tcount k
  have hl := Tcount (2*k)
  have q := abs_le.mp (h (T k))
  rw [abs_le]
  rcases le_total (T (2*k)) (2*T k) with z|z
  · have g := gaps z
    omega
  · have g := gaps z
    omega

theorem counts_of_flow {b : ℕ} (h : Flow b) : Counts (b+1) := by
  intro n
  let k := c n 0
  have val : c n 0 = k := rfl
  have t := Tcount k
  have pre : n < T k := by
    by_contra! hle
    have := (hits_bounds hle).1
    omega
  rw [abs_le]
  constructor
  · by_cases hz : k = 0
    · omega
    let j := k-1
    have eq : k = j+1 := by dsimp [j];omega
    have post : T j ≤ n := by
      by_contra! hlt
      have := before_T _ _ hlt
      omega
    have a := balance j
    have g := balance (2*j)
    have f := abs_le.mp (h j)
    have e := Tcount (2*j)
    rcases le_total (2*n) (T (2*j)) with z|z
    · have := (hits_bounds z).2
      omega
    · have := (hits_bounds z).1
      omega
  · have a := balance k
    have g := balance (2*k)
    have f := abs_le.mp (h k)
    have e := Tcount (2*k)
    rcases le_total (2*n) (T (2*k)) with z|z
    · have := (hits_bounds z).1
      omega
    · have := (hits_bounds z).2
      omega

theorem recode :
    (∃ b : ℕ, Counts b) ↔ (∃ b : ℕ, Flow b) :=
  ⟨fun ⟨_,h⟩ => ⟨_,flow_of_counts h⟩,fun ⟨_,h⟩ => ⟨_,counts_of_flow h⟩⟩

end RotorCycles
end


noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155 RotorDepartures RotorReturns RotorOdometer RotorStacks

/-- The number of arrivals computed from an arbitrary integer departure table. -/
def A (u : ℤ × ℤ → ℕ) (x y : ℤ) : ℕ :=
  (u (x,y+1) + 3) / 4 + (u (x-1,y) + 2) / 4 +
  (u (x,y-1) + 1) / 4 + u (x+1,y) / 4

def Table (k : ℕ) (u : ℤ × ℤ → ℕ) : Prop :=
  (∀ x : ℤ, u (x,0) = 0) ∧ u (0,1) = 4*k+1 ∧
    ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → A u x y ≤ u (x,y)

def minimum (k : ℕ) : ℕ := sInf {r | ∃ u, Table k u ∧ A u 0 1 = r}

def row (t : ℕ) (v : ℤ × ℤ) := if 1 ≤ v.2 then dep t v else 0

lemma A_mono {u w : ℤ × ℤ → ℕ} (h : u ≤ w) (x y : ℤ) : A u x y ≤ A w x y := by
  unfold A
  gcongr <;> apply h

lemma A_row (t : ℕ) (x y : ℤ) (hy : 1 ≤ y) : A (row t) x y = incoming t x y := by
  have aux (v : ℤ × ℤ) (d : ℕ) (hv : 0 ≤ v.2) :
      sent t v d = exits (row t v) d := by
    by_cases h : v.2=0
    · simp [sent,row,h,exits_zero]
    · simp [sent,row,h,show 1 ≤ v.2 by omega]
  rw [incoming,aux _ 0 (by simp;omega),aux _ 1 (by simp;omega),aux _ 2 (by simp;omega),aux _ 3 (by simp;omega)]
  unfold exits A
  omega

def run (k : ℕ) := row (stopTime (T k))

theorem realized (k : ℕ) : Table k (run k) ∧ A (run k) 0 1 = R k := by
  refine ⟨⟨by intro x; simp [run,row],?_,?_⟩, A_row _ _ _ le_rfl⟩
  · unfold run row
    rw [if_pos (by decide)]
    exact exact_phase k
  · intro x y hy hne
    have eq := completed (T k) x y hy
    rw [if_neg (Ne.symm hne),zero_add] at eq
    rw [run,A_row _ _ _ hy,← eq,row,if_pos hy]
    exact le_rfl

/-- Compare every prefix with a supersolution. The source is controlled separately. -/
lemma domination {k : ℕ} {u : ℤ × ℤ → ℕ} (hu : Table k u)
    (t : ℕ) (ht : t ≤ stopTime (T k)) : row t ≤ u := by
  induction t with
  | zero =>
    intro v
    simp [row,dep]
  | succ t ih =>
    have ih' := ih (by omega)
    rintro ⟨x,y⟩
    by_cases hy : 1 ≤ y
    · simp only [row,if_pos hy]
      by_cases hs : (x,y) = ((0,1):ℤ × ℤ)
      · rw [hs,hu.2.1,← exact_phase]
        exact Nat.count_monotone _ ht
      by_cases e : (st t).pos=(x,y)
      · have inc := A_mono ih' x y
        rw [A_row _ _ _ hy] at inc
        have bal := conservation t x y
        rw [if_pos e, if_neg (Ne.symm hs), zero_add] at bal
        have de : dep (t+1) (x,y) = dep t (x,y)+1 := by simp [dep,Nat.count_succ,e]
        rw [de,bal]
        exact inc.trans (hu.2.2 x y hy hs)
      · have de : dep (t+1) (x,y) = dep t (x,y) := by simp [dep,Nat.count_succ,e]
        rw [de]
        simpa only [row,if_pos hy] using ih' (x,y)
    · simp [row,hy]

theorem least {k : ℕ} {u : ℤ × ℤ → ℕ} (hu : Table k u) :
    run k ≤ u ∧ R k ≤ A u 0 1 := by
  have h : run k ≤ u := domination hu _ le_rfl
  exact ⟨h, (realized k).2.symm.le.trans (A_mono h _ _)⟩

theorem minimal (k : ℕ) : minimum k = R k := by
  have h : R k ∈ {r | ∃ u, Table k u ∧ A u 0 1 = r} := ⟨run k,realized k⟩
  apply le_antisymm
  · exact Nat.sInf_le h
  · obtain ⟨u,hu,e⟩ := Nat.sInf_mem (Set.nonempty_of_mem h)
    exact (least hu).2.trans_eq e

theorem clock_test (n k : ℕ) :
    k+1 ≤ c n 0 ↔ 4*k+1 ≤ n + minimum k := by
  rw [minimal]
  have b := balance k
  constructor
  · intro h
    by_contra! z
    have := before_T k n (by omega)
    omega
  · intro h
    exact (Tspec k).trans (hits_bounds (show T k ≤ n by omega)).1

theorem static_iff :
    (∃ b : ℕ, ∀ n : ℕ, |(c (2*n) 0 : ℤ) - 2 * (c n 0 : ℤ)| ≤ b) ↔
    (∃ b : ℕ, ∀ k : ℕ, |(minimum (2*k) : ℤ) - 2 * (minimum k : ℤ)| ≤ b) := by
  simp only [minimal]
  exact recode

end RotorCycles
end

#print axioms RotorCycles.domination
#print axioms RotorCycles.minimal
#print axioms RotorCycles.clock_test
#print axioms RotorCycles.static_iff
