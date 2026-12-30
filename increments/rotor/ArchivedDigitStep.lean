import OMAReductions.R_oeis_a402155_R1_H4_R2
import Mathlib

/-!
# Exact finite digit readout range for OEIS A402155

Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex (GPT-6).
Source: Alper Ferudun, https://oeis.org/A402155/a402155.txt sections 2.8 and 3.7.
Source: @kamn, PR 188176 (departures, returns, odometer, stacks),
https://github.com/kamn/open-math-agents/blob/58691f0e066bffccc8d7a36db3dd319459a48da6/proofs/oeis-a402155.R1.H4.R1.H1.lean
Source: Readout.lean and Reverse.lean,
https://github.com/Magicalliuning/math-research-supplements/tree/a7bc860bb991f378534a4d3828b5bc4f28ca5e57/increments/rotor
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



noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155 RotorDepartures RotorOdometer Finset
abbrev ZTable := ℤ × ℤ → ℤ

def small (z : ZTable) : Prop := ∃ S : Finset (ℤ × ℤ), ∀ v, z v ≠ 0 → v ∈ S

def ZA (z : ZTable) (x y : ℤ) : ℤ :=
  (z (x,y+1) + 3) / 4 + (z (x-1,y) + 2) / 4 +
  (z (x,y-1) + 1) / 4 + z (x+1,y) / 4

def weight (m : ℤ) (v : ℤ × ℤ) : ℤ :=
  if m%4=0 then v.2 else if m%4=1 then -v.1 else if m%4=2 then -v.2 else v.1

/-- A minimum forces equality at a single neighbor determined by the residue.
The same linear coordinate then increases at every step. -/
lemma advance (z : ZTable) (m : ℤ) (h : ∀ v, m ≤ z v) (x y : ℤ) (e : z (x,y)=m)
    (b : ZA z x y ≤ z (x,y)) :
    ∃ v, z v=m ∧ weight m (x,y) < weight m v := by
  have a := h (x,y+1)
  have c := h (x-1,y)
  have d := h (x,y-1)
  have f := h (x+1,y)
  rw [ZA,e] at b
  have p : (m+3)/4 + (m+2)/4 + (m+1)/4 + m/4 = m := by omega
  have q : (m+3)/4 ≤ (z (x,y+1)+3)/4 := by omega
  have r : (m+2)/4 ≤ (z (x-1,y)+2)/4 := by omega
  have s : (m+1)/4 ≤ (z (x,y-1)+1)/4 := by omega
  have t : m/4 ≤ z (x+1,y)/4 := by omega
  by_cases h0 : m%4=0
  · exact ⟨(x,y+1),by omega,by simp [weight,h0]⟩
  by_cases h1 : m%4=1
  · exact ⟨(x-1,y),by omega,by simp [weight,h1]⟩
  by_cases h2 : m%4=2
  · exact ⟨(x,y-1),by omega,by simp [weight,h2]⟩
  exact ⟨(x+1,y),by omega,by simp [weight,h0,h1,h2]⟩

theorem signed_nonnegative (z : ZTable) (hs : small z)
    (ha : ∀ v, v.2 ≤ 0 → 0 ≤ z v) (hp : 0 ≤ z (0,1))
    (hb : ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → ZA z x y ≤ z (x,y)) :
    ∀ v, 0 ≤ z v := by
  rintro v
  by_contra! hv
  obtain ⟨S,hS⟩ := hs
  have vi := hS v hv.ne
  obtain ⟨w,hw,hmin⟩ := exists_min_image S z ⟨v,vi⟩
  have hn := (hmin v vi).trans_lt hv
  have lo (u : ℤ × ℤ) : z w ≤ z u := by
    by_cases hu : z u=0
    · omega
    exact hmin _ (hS _ hu)
  let Q := S.filter (fun u => z u = z w)
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := exists_max_image Q (weight (z w))
    ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  have e := (mem_filter.mp hxy).2
  have hy : 1 ≤ y := by
    by_contra! h
    exact (hn.not_ge (e ▸ ha (x,y) (show y ≤ 0 by omega)))
  have diff : (x,y) ≠ ((0,1):ℤ × ℤ) := by
    intro h
    rw [h] at e
    omega
  obtain ⟨u,he,hu⟩ := advance z _ lo x y e (hb _ _ hy diff)
  exact (hmax u (mem_filter.mpr ⟨hS u (by omega),he⟩)).not_gt hu

def asInt (u : ℤ × ℤ → ℕ) : ZTable := fun v => u v

lemma cast_A (u : ℤ × ℤ → ℕ) (x y : ℤ) : ZA (asInt u) x y = (A u x y:ℤ) := by
  simp [ZA,A,asInt,Int.natCast_ediv]

def Zvalid (k : ℕ) (z : ZTable) : Prop :=
  small z ∧ (∀ v, v.2 ≤ 0 → z v=0) ∧ z (0,1)=4*k+1 ∧
  ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → ZA z x y ≤ z (x,y)

theorem signed_least {k : ℕ} {z : ZTable} (hz : Zvalid k z) :
    asInt (run k) ≤ z ∧ (R k:ℤ) ≤ ZA z 0 1 := by
  have h := signed_nonnegative z hz.1 (fun v hv => (hz.2.1 v hv).ge)
    (by rw [hz.2.2.1]; omega) hz.2.2.2
  let u : ℤ × ℤ → ℕ := fun v => (z v).toNat
  have e : asInt u = z := funext (fun v => Int.toNat_of_nonneg (h v))
  have b : Table k u := by
    refine ⟨?_,?_,?_⟩
    · intro x; simp [u,hz.2.1 (x,0) le_rfl]
    · dsimp [u]; rw [hz.2.2.1]; omega
    · intro x y hy he
      have hh := hz.2.2.2 x y hy he
      rw [← e,cast_A] at hh
      exact_mod_cast (show (A u x y:ℤ) ≤ (u (x,y):ℤ) from hh)
  rw [← e,cast_A]
  refine ⟨fun v => ?_,by exact_mod_cast (least b).2⟩
  unfold asInt
  exact Int.ofNat_le.mpr ((least b).1 v)

lemma run_small (k : ℕ) : small (asInt (run k)) := by
  let n := stopTime (T k)
  refine ⟨(range n).image (fun i => (st i).pos), ?_⟩
  intro v hv
  change ((row n v : ℕ):ℤ) ≠ 0 at hv
  have d : dep n v ≠ 0 := by
    intro e
    simp [row,e] at hv
  unfold dep at d
  rw [Nat.count_eq_card_filter_range] at d
  obtain ⟨i,h⟩ := card_pos.mp (Nat.pos_of_ne_zero d)
  exact mem_image.mpr ⟨i, (mem_filter.mp h).1, (mem_filter.mp h).2⟩

theorem run_valid (k : ℕ) : Zvalid k (asInt (run k)) := by
  refine ⟨run_small k,?_,?_,?_⟩
  · intro v hv; simp [asInt,run,row,show ¬ 1 ≤ v.2 by omega]
  · unfold asInt
    exact_mod_cast (realized k).1.2.1
  · intro x y hy hne
    rw [cast_A]
    unfold asInt
    exact_mod_cast (realized k).1.2.2 x y hy hne

end RotorCycles
end

noncomputable section
namespace RotorCycles
open Finset

def pos (a b : ℤ) := max (a-b) 0
def edge (z w : ZTable) (d : ℤ) (v : ℤ × ℤ) :=
  pos ((z v+d)/4) ((w v+d)/4)

lemma split_sum (a : ℤ) : (a+3)/4 + (a+2)/4 + (a+1)/4 + (a+0)/4 = a := by omega

lemma pos_lo {x y : ℤ} (h : x ≤ y) (d : ℤ) :
    pos ((x+d)/4) ((y+d)/4) = 0 := max_eq_right (by omega)

lemma pos_hi {x y : ℤ} (h : y ≤ x) (d : ℤ) :
    pos ((x+d)/4) ((y+d)/4) = (x+d)/4 - (y+d)/4 := max_eq_left (by omega)

lemma edge_total (z w : ZTable) (v : ℤ × ℤ) :
    edge z w 3 v + edge z w 2 v + edge z w 1 v + edge z w 0 v = pos (z v) (w v) := by
  unfold edge
  rcases le_total (z v) (w v) with h|h
  · simp only [pos_lo h]
    unfold pos
    omega
  · simp only [pos_hi h]
    rw [pos,max_eq_left (sub_nonneg.mpr h)]
    linear_combination split_sum (z v) - split_sum (w v)

lemma pos_add (a b c d : ℤ) : pos (a+b) (c+d) ≤ pos a c + pos b d := by
  unfold pos
  omega

lemma translated_le (z w : ZTable) (S : Finset (ℤ × ℤ))
    (hs : ∀ v, z v ≠ w v → v ∈ S) (d : ℤ) (e : ℤ × ℤ) :
    (∑ v ∈ S, edge z w d (v+e)) ≤ ∑ v ∈ S, edge z w d v := by
  let f := edge z w d
  let Y := S.image (fun v => v+e)
  have inj : Set.InjOn (fun v => v+e) (S: Set (ℤ × ℤ)) :=
    fun _ _ _ _ h => add_right_cancel h
  have inc : ∑ v ∈ Y, f v ≤ ∑ v ∈ S ∪ Y, f v :=
    sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => le_max_right _ _)
  have eq : ∑ v ∈ S, f v = ∑ v ∈ S ∪ Y, f v := by
    apply sum_subset subset_union_left
    intro v _ hv
    have h : z v = w v := by by_contra h; exact hv (hs v h)
    simp [f,edge,h,pos]
  rw [← eq] at inc
  unfold Y at inc
  rw [sum_image inj] at inc
  exact inc

lemma cut_sum (z w : ZTable) (S : Finset (ℤ × ℤ))
    (hs : ∀ v, z v ≠ w v → v ∈ S) :
    (∑ v ∈ S, pos (ZA z v.1 v.2) (ZA w v.1 v.2)) ≤ ∑ v ∈ S, pos (z v) (w v) := by
  calc
    _ ≤ ∑ v ∈ S, (edge z w 3 (v+(0,1)) + edge z w 2 (v+(-1,0)) +
          edge z w 1 (v+(0,-1)) + edge z w 0 (v+(1,0))) := by
      apply sum_le_sum
      rintro ⟨x,y⟩ _
      simp only [ZA, edge, Prod.mk_add_mk,add_zero,
        show x + -1 = x-1 by omega,show y + -1 = y-1 by omega]
      apply (pos_add _ _ _ _).trans
      apply add_le_add _ le_rfl
      apply (pos_add _ _ _ _).trans
      exact add_le_add (pos_add _ _ _ _) le_rfl
    _ ≤ ∑ v ∈ S, (edge z w 3 v + edge z w 2 v + edge z w 1 v + edge z w 0 v) := by
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add (translated_le z w S hs _ _)
        (translated_le z w S hs _ _)) (translated_le z w S hs _ _)) (translated_le z w S hs _ _)
    _ = _ := by simp only [edge_total]

/-- On the punctured half-plane compare any two compact signed tables by a cut.
The comparison assumption is needed only where the first table is larger. -/
theorem cut {z w : ZTable} (hz : small z) (hw : small w)
    (base : ∀ v, v.2 ≤ 0 → z v ≤ w v) (source : z (0,1) ≤ w (0,1))
    (h : ∀ v, 1 ≤ v.2 → v ≠ (0,1) → w v < z v →
        z v - w v ≤ ZA z v.1 v.2 - ZA w v.1 v.2) :
    ZA z 0 1 ≤ ZA w 0 1 := by
  obtain ⟨S,hS⟩ := hz
  obtain ⟨Y,hY⟩ := hw
  let D := insert ((0,1):ℤ × ℤ) (S ∪ Y)
  have hd (v : ℤ × ℤ) (e : z v ≠ w v) : v ∈ D := by
    apply mem_insert_of_mem
    by_cases hc : z v = 0
    · exact mem_union.mpr (.inr (hY v (by omega)))
    · exact mem_union.mpr (.inl (hS v hc))
  by_contra! bad
  apply (cut_sum z w D hd).not_gt
  apply sum_lt_sum
  · intro v _
    unfold pos
    apply max_le
    · by_cases g : w v < z v
      · have p : 1 ≤ v.2 := by
          by_contra! e
          exact g.not_ge (base v (by omega))
        have q : v ≠ (0,1) := by intro a; rw [a] at g; exact g.not_ge source
        exact (h v p q g).trans (le_max_left _ _)
      · exact le_trans (by omega : z v - w v ≤ 0) (le_max_right _ _)
    · exact le_max_right _ _
  · refine ⟨(0,1),mem_insert_self _ _,?_⟩
    change pos (z (0,1)) (w (0,1)) < pos (ZA z 0 1) (ZA w 0 1)
    unfold pos
    omega

end RotorCycles
end




noncomputable section
namespace RotorCycles
open OMA.S_oeis_a402155 RotorDepartures RotorOdometer RotorStacks Finset

def injection (n : ℕ) (x y : ℤ) : ℤ :=
  if (x,y) = (0,1) then n else 0

def Balanced (n : ℕ) (z : ZTable) : Prop :=
  small z ∧ (∀ v, v.2 ≤ 0 → z v = 0) ∧
    ∀ x y : ℤ, 1 ≤ y → z (x,y) = injection n x y + ZA z x y

def realTable (n : ℕ) := asInt (row (stopTime n))

lemma actual (n : ℕ) : Balanced n (realTable n) := by
  refine ⟨?_,?_,?_⟩
  · let t := stopTime n
    refine ⟨(range t).image (fun i => (st i).pos), ?_⟩
    intro v hv
    change ((row t v : ℕ):ℤ) ≠ 0 at hv
    have d : dep t v ≠ 0 := by intro e; simp [row,e] at hv
    unfold dep at d
    rw [Nat.count_eq_card_filter_range] at d
    obtain ⟨i,h⟩ := card_pos.mp (Nat.pos_of_ne_zero d)
    exact mem_image.mpr ⟨i, (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  · intro v hv; simp [realTable,asInt,row,show ¬ 1 ≤ v.2 by omega]
  · intro x y hy
    rw [realTable,cast_A,A_row _ _ _ hy,asInt,row,if_pos hy,injection]
    have h := congrArg (fun m : ℕ => (m:ℤ)) (completed n x y hy)
    push_cast at h
    simpa only [odometer,eq_comm] using h

/-- The contraction used for the source applies at every absorbing vertex. -/
lemma boundary_le {n : ℕ} {z w : ZTable} (hz : Balanced n z) (hw : Balanced n w)
    (m : ℤ) : ZA z m 0 ≤ ZA w m 0 := by
  obtain ⟨S,hS⟩ := hz.1
  obtain ⟨Y,hY⟩ := hw.1
  let D := insert ((m,0):ℤ × ℤ) (S ∪ Y)
  have hd (v : ℤ × ℤ) (e : z v ≠ w v) : v ∈ D := by
    apply mem_insert_of_mem
    by_cases hc : z v = 0
    · exact mem_union.mpr (.inr (hY v (by omega)))
    · exact mem_union.mpr (.inl (hS v hc))
  by_contra! bad
  apply (cut_sum z w D hd).not_gt
  apply sum_lt_sum
  · rintro ⟨x,y⟩ _
    by_cases p : 1 ≤ y
    · rw [hz.2.2 x y p,hw.2.2 x y p]
      simp [pos]
    · rw [hz.2.1 _ (show y ≤ 0 by omega),hw.2.1 _ (show y ≤ 0 by omega)]
      simp [pos]
  · refine ⟨(m,0),mem_insert_self _ _,?_⟩
    change pos (z (m,0)) (w (m,0)) < pos (ZA z m 0) (ZA w m 0)
    rw [hz.2.1 _ le_rfl,hw.2.1 _ le_rfl]
    unfold pos
    omega

lemma floor_ZA {z : ZTable} (h : ∀ v, v.2 ≤ 0 → z v=0) (m : ℤ) :
    ZA z m 0 = (z (m,1)+3)/4 := by
  simp [ZA,h (m-1,0) le_rfl,h (m+1,0) le_rfl,h (m,-1) (show (-1:ℤ) ≤ 0 by decide)]

theorem boundary_count {n : ℕ} {z : ZTable} (hz : Balanced n z) (m : ℤ) :
    (z (m,1)+3)/4 = (c n m:ℤ) := by
  have g := le_antisymm (boundary_le hz (actual n) m) (boundary_le (actual n) hz m)
  rw [floor_ZA hz.2.1,floor_ZA (actual n).2.1] at g
  rw [g,count_eq n m]
  simp [realTable,asInt,row,bottomDepartures,Int.natCast_ediv]

end RotorCycles
end


noncomputable section
namespace RotorCycles
open Finset OMA.S_oeis_a402155

/-- The radius H is a bound on a finite digit array, not an absorbing boundary. -/
def Digits (H : ℕ) (d : ZTable) : Prop :=
  (∀ v, 0 ≤ d v ∧ d v < 4) ∧
  ∀ v, d v ≠ 0 → -(H:ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H

def down (d b : ZTable) (x y : ℤ) : ℤ :=
  4*b (x,y) - b (x,y+1) - b (x-1,y) - b (x+1,y) + d (x,y) - ZA d x y

def sweep (d : ZTable) : ℕ → ZTable
  | 0 => fun _ => 0
  | t+1 => fun v => down d (sweep d t) v.1 (v.2+1)

def book (H : ℕ) (d : ZTable) : ZTable := sweep d (H+1)

/-- One complete turn contributes one unit in every direction. -/
lemma split_ZA (d b : ZTable) (x y : ℤ) :
    ZA (fun v => 4*b v + d v) x y =
    b (x,y+1)+b (x-1,y)+b (x,y-1)+b (x+1,y)+ZA d x y := by
  have f (i j k : ℤ) : (4*i+j+k)/4 = i + (j+k)/4 := by omega
  unfold ZA
  simp only [f]
  have g (i j : ℤ) : (4*i+j)/4 = i+j/4 := by omega
  rw [g]
  ring

lemma zero_down (d b : ZTable) (x y : ℤ)
    (hb : ∀ v, x-1 ≤ v.1 → v.1 ≤ x+1 → y ≤ v.2 → b v = 0)
    (hd : ∀ v, x-1 ≤ v.1 → v.1 ≤ x+1 → y-1 ≤ v.2 → d v = 0) :
    down d b x y = 0 := by
  have h0 := hb (x,y) (by simp) (by simp) le_rfl
  have h1 := hb (x,y+1) (by simp) (by simp) (by simp)
  have h2 := hb (x-1,y) le_rfl (by simp;omega) le_rfl
  have h3 := hb (x+1,y) (by simp;omega) le_rfl le_rfl
  have a0 := hd (x,y) (by simp) (by simp) (by simp)
  have a1 := hd (x,y+1) (by simp) (by simp) (by simp;omega)
  have a2 := hd (x-1,y) le_rfl (by simp;omega) (by simp)
  have a3 := hd (x+1,y) (by simp;omega) le_rfl (by simp)
  have a4 := hd (x,y-1) (by simp) (by simp) le_rfl
  norm_num [down,ZA,h0,h1,h2,h3,a0,a1,a2,a3,a4]

lemma support_sweep {H : ℕ} {d : ZTable} (hd : Digits H d) (t : ℕ) (v : ℤ × ℤ)
    (e : sweep d t v ≠ 0) :
    -(H:ℤ)-t ≤ v.1 ∧ v.1 ≤ H+(t:ℤ) ∧ v.2 ≤ H := by
  induction t generalizing v with
  | zero => exact (e rfl).elim
  | succ t ih =>
    by_contra bad
    apply e
    rw [sweep]
    apply zero_down
    · intro w l r y
      by_contra ne
      have := ih w ne
      omega
    · intro w l r y
      by_contra ne
      have := hd.2 w ne
      omega

lemma stable_sweep {H : ℕ} {d : ZTable} (hd : Digits H d) (t : ℕ)
    (v : ℤ × ℤ) (high : (H:ℤ) < v.2 + t) :
    sweep d (t+1) v = sweep d t v := by
  induction t generalizing v with
  | zero =>
    by_contra h
    have b := support_sweep hd 1 v (by simpa only [sweep] using h)
    omega
  | succ t ih =>
    change down d (sweep d (t+1)) v.1 (v.2+1) = down d (sweep d t) v.1 (v.2+1)
    unfold down
    rw [ih _ (by simp only;omega), ih _ (by simp only;omega),
        ih _ (by simp only;omega), ih _ (by simp only;omega)]

theorem recurrence {H : ℕ} {d : ZTable} (hd : Digits H d) (x y : ℤ) (hy : 1 ≤ y) :
    book H d (x,y-1) = down d (book H d) x y := by
  unfold book
  rw [← stable_sweep hd (H+1) (x,y-1) (by simp only;omega)]
  change down d (sweep d (H+1)) x (y-1+1) = _
  rw [sub_add_cancel]

def Decode (n H : ℕ) (d : ZTable) : Prop :=
  Digits H d ∧ ∀ x : ℤ, book H d (x,0) = if x=0 then (n:ℤ) else 0

def above (b : ZTable) : ZTable := fun v => if 1 ≤ v.2 then b v else 0
def guess (H : ℕ) (d : ZTable) : ZTable := fun v => 4*above (book H d) v + d v

lemma decode_balanced {n H : ℕ} {d : ZTable} (h : Decode n H d) :
    Balanced n (guess H d) := by
  have limit (v : ℤ × ℤ) (hv : v.2 ≤ 0) : guess H d v = 0 := by
    have z : d v=0 := by by_contra ne; have := h.1.2 _ ne;omega
    simp [guess,above,z,show ¬ 1 ≤ v.2 by omega]
  refine ⟨?_,limit,?_⟩
  · let X := (2:ℤ)*H+1
    refine ⟨Icc (-X) X ×ˢ Icc 1 (H:ℤ),?_⟩
    intro v hv
    have hy : 1 ≤ v.2 := by by_contra! e;exact hv (limit _ (by omega))
    simp only [mem_product,mem_Icc,X]
    by_cases a : d v=0
    · have b : sweep d (H+1) v ≠ 0 := by
        intro b
        simp [guess,above,hy,book,a,b] at hv
      have := support_sweep h.1 _ _ b
      omega
    · have := h.1.2 _ a
      omega
  · intro x y hy
    let b := book H d
    have low : above b (x,y-1) + injection n x y = b (x,y-1) := by
      rcases hy.eq_or_lt with e|e
      · subst y
        simp [above,injection,b,h.2]
      · simp [above,injection,show 1 ≤ y-1 by omega,show y ≠ 1 by omega]
    have step := recurrence h.1 x y hy
    change 4*above b (x,y) + d (x,y) =
      injection n x y + ZA (fun v => 4*above b v + d v) x y
    rw [split_ZA]
    have cut (i j : ℤ) (p : 1 ≤ j) : above b (i,j)=b (i,j) := if_pos p
    rw [cut _ _ hy,cut x (y+1) (by omega),cut (x-1) _ hy,cut (x+1) _ hy]
    change b (x,y-1) = down d b x y at step
    unfold down at step
    linarith only [low,step]

def exitValue (H : ℕ) (d : ZTable) (m : ℤ) :=
  book H d (m,1) + (d (m,1)+3)/4

theorem readout {n H : ℕ} {d : ZTable} (h : Decode n H d) (m : ℤ) :
    exitValue H d m = (c n m:ℤ) := by
  rw [← boundary_count (decode_balanced h)]
  simp only [guess,above,le_refl,if_true,exitValue]
  omega

end RotorCycles
end

noncomputable section
namespace RotorCycles
open Finset OMA.S_oeis_a402155

def digit (z : ZTable) : ZTable := fun v => z v % 4
def turns (z : ZTable) : ZTable := fun v => z v / 4

lemma reconstruct (z : ZTable) (v : ℤ × ℤ) : z v = 4*turns z v + digit z v := by
  unfold turns digit
  omega

lemma down_real {n : ℕ} {z : ZTable} (h : Balanced n z) (x y : ℤ) (hy : 1 ≤ y) :
    down (digit z) (turns z) x y = turns z (x,y-1) + injection n x y := by
  have bal := h.2.2 x y hy
  have e : ZA z x y = turns z (x,y+1) + turns z (x-1,y) +
      turns z (x,y-1) + turns z (x+1,y) + ZA (digit z) x y := by
    rw [← split_ZA]
    exact congrArg (fun w => ZA w x y) (funext (reconstruct z))
  unfold down
  linarith only [bal,e,reconstruct z (x,y)]

def capAt (z : ZTable) (H : ℕ) : Prop :=
  ∀ v, z v ≠ 0 → -(H:ℤ) ≤ v.1 ∧ v.1 ≤ H ∧ 1 ≤ v.2 ∧ v.2 ≤ H

lemma enclose {n : ℕ} {z : ZTable} (h : Balanced n z) : ∃ H, capAt z H := by
  obtain ⟨S,hS⟩ := h.1
  refine ⟨S.sup (fun v => v.1.natAbs + v.2.natAbs),?_⟩
  intro v hv
  have b := le_sup (f:=fun w : ℤ × ℤ => w.1.natAbs+w.2.natAbs) (hS v hv)
  have a : 1 ≤ v.2 := by by_contra! e;exact hv (h.2.1 v (by omega))
  omega

theorem recover_interior {n H : ℕ} {z : ZTable} (h : Balanced n z) (b : capAt z H)
    (t : ℕ) (x y : ℤ) (hy : 1 ≤ y) (ht : (H:ℤ) < y+t) :
    sweep (digit z) t (x,y) = turns z (x,y) := by
  induction t generalizing x y with
  | zero =>
    have e : z (x,y) = 0 := by
      by_contra ne
      have p : y ≤ H := (b _ ne).2.2.2
      omega
    simp [sweep,turns,e]
  | succ t ih =>
    change down (digit z) (sweep (digit z) t) x (y+1) = _
    have eq : down (digit z) (sweep (digit z) t) x (y+1) =
        down (digit z) (turns z) x (y+1) := by
      unfold down
      rw [ih _ _ (by omega) (by omega), ih _ _ (by omega) (by omega),
          ih _ _ (by omega) (by omega), ih _ _ (by omega) (by omega)]
    rw [eq,down_real h _ _ (by omega)]
    simp [injection,show y ≠ 0 by omega]

theorem decode_of_balance {n H : ℕ} {z : ZTable} (h : Balanced n z) (b : capAt z H) :
    Decode n H (digit z) := by
  have hd : Digits H (digit z) := by
    constructor
    · intro v; unfold digit; omega
    · intro v e; apply b; intro f; simp [digit,f] at e
  refine ⟨hd,fun x => ?_⟩
  have e (a y : ℤ) (hy : 1 ≤ y) : book H (digit z) (a,y) = turns z (a,y) :=
    recover_interior h b _ _ _ hy (by omega)
  have eq : down (digit z) (book H (digit z)) x 1 = down (digit z) (turns z) x 1 := by
    unfold down
    rw [e _ _ le_rfl,e _ _ (by omega),e _ _ le_rfl,e _ _ le_rfl]
  have top := recurrence hd x 1 le_rfl
  rw [eq,down_real h x 1 le_rfl] at top
  simpa [turns,h.2.1 (x,0) le_rfl,injection] using top

theorem exists_array (n : ℕ) : ∃ H d, Decode n H d := by
  obtain ⟨H,b⟩ := enclose (actual n)
  exact ⟨H,digit (realTable n),decode_of_balance (actual n) b⟩

theorem exact_range (n : ℕ) (v : ℤ → ℤ) :
    (∀ m : ℤ, v m = (c n m : ℤ)) ↔
    ∃ H d, Decode n H d ∧ v = exitValue H d := by
  constructor
  · intro h
    obtain ⟨H,d,hd⟩ := exists_array n
    exact ⟨H,d,hd,funext fun m => (h m).trans (readout hd m).symm⟩
  · rintro ⟨H,d,hd,rfl⟩ m
    exact readout hd m

def digitScore (n H : ℕ) (d : ZTable) : ℤ :=
  2*(exitValue H d 0 + exitValue H d 1) - n

theorem score_iff :
    (∃ b : ℤ, ∀ n : ℕ, |2*((c n 0:ℤ)+c n 1)-n| ≤ b) ↔
    ∃ b : ℤ, ∀ (n H : ℕ) (d : ZTable), Decode n H d → |digitScore n H d| ≤ b := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,fun n H d hd => ?_⟩
    rw [digitScore,readout hd,readout hd]
    exact h n
  · rintro ⟨b,h⟩
    refine ⟨b,fun n => ?_⟩
    obtain ⟨H,d,hd⟩ := exists_array n
    simpa only [digitScore,readout hd] using h n H d hd

end RotorCycles
end

namespace RotorCycles

private lemma sweep_eq_iter (d : ZTable) (t : ℕ) :
    sweep d t =
      (fun (b : ZTable) (v : ℤ × ℤ) =>
        let x := v.1
        let y := v.2 + 1
        4 * b (x, y) - b (x, y + 1) - b (x - 1, y) - b (x + 1, y) + d (x, y) -
          ((d (x, y + 1) + 3) / 4 + (d (x - 1, y) + 2) / 4 +
            (d (x, y - 1) + 1) / 4 + d (x + 1, y) / 4))^[t] (fun _ => 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

end RotorCycles

theorem OMA.solution : OMA.R_oeis_a402155_R1_H4_R2.H2 := by
  unfold OMA.R_oeis_a402155_R1_H4_R2.H2
  dsimp only
  intro n v
  refine (RotorCycles.exact_range n v).trans ?_
  have hexit : ∀ (H : ℕ) (d : RotorCycles.ZTable),
      RotorCycles.exitValue H d = fun m =>
        (fun (b : RotorCycles.ZTable) (v : ℤ × ℤ) =>
          4 * b (v.1, v.2 + 1) - b (v.1, v.2 + 1 + 1) - b (v.1 - 1, v.2 + 1) -
            b (v.1 + 1, v.2 + 1) + d (v.1, v.2 + 1) -
            ((d (v.1, v.2 + 1 + 1) + 3) / 4 + (d (v.1 - 1, v.2 + 1) + 2) / 4 +
              (d (v.1, v.2 + 1 - 1) + 1) / 4 + d (v.1 + 1, v.2 + 1) / 4))^[H + 1]
          (fun _ => 0) (m, 1) + (d (m, 1) + 3) / 4 := by
    intro H d
    funext m
    simp only [RotorCycles.exitValue, RotorCycles.book, RotorCycles.sweep_eq_iter]
  simp only [RotorCycles.Decode, RotorCycles.Digits, RotorCycles.book,
    RotorCycles.sweep_eq_iter, hexit]
