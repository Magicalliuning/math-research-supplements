import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.GroupTheory.Perm.Basic

/-!
Three consecutive values in the narrower column.
Liuning Peng, with OpenAI Codex. The two-column step is due to @dataventurex (PR 395298).
We work at the strict cuts of PR 399863. No matching for a contracted input is assumed.
-/
open Finset
namespace ThreeLevels

def freq (s : Finset ℕ) (f : ℕ → ℕ) (v : ℕ) : ℕ := (s.filter (fun i => f i = v)).card

lemma match_freq (s : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ v, freq s f v = freq s g v) :
    ∃ p : Equiv.Perm ℕ, (∀ i, i ∉ s → p i = i) ∧ ∀ i ∈ s, g (p i) = f i := by
  classical
  have hc (F : ℕ → ℕ) (v) :
      Fintype.card {i : ↥s // F i.val = v} = freq s F v := by
    rw [Fintype.card_subtype, freq, card_filter, card_filter]
    exact (sum_subtype s (fun i => Iff.rfl) (fun i => if F i = v then (1:ℕ) else 0)).symm
  let e (v : ℕ) : {i : ↥s // f i.val = v} ≃ {i : ↥s // g i.val = v} :=
    Fintype.equivOfCardEq ((hc f v).trans ((h v).trans (hc g v).symm))
  let q : Equiv.Perm ↥s := Equiv.ofFiberEquiv (f := fun i : ↥s => f i) (g := fun i : ↥s => g i) e
  let E : ↥s ≃ {i : ℕ // i ∈ s} := Equiv.refl _
  refine ⟨q.extendDomain E,fun i hi => Equiv.Perm.extendDomain_apply_not_subtype q E hi,?_⟩
  intro i hi
  have he : (q.extendDomain E) i = (q ⟨i,hi⟩).val :=
    Equiv.Perm.extendDomain_apply_image q E ⟨i,hi⟩
  rw [he]
  exact Equiv.ofFiberEquiv_map (f := fun i : ↥s => f i) (g := fun i : ↥s => g i) e ⟨i,hi⟩

lemma total (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i ∈ s, f i ≤ 2) :
    freq s f 0 + freq s f 1 + freq s f 2 = s.card ∧
    freq s f 1 + 2 * freq s f 2 = ∑ i ∈ s, f i := by
  simp only [freq,card_filter, mul_sum, ← sum_add_distrib]
  constructor
  · calc
      _ = ∑ _ ∈ s, (1:ℕ) := by
        apply sum_congr rfl
        intro i hi
        have := hf i hi
        split_ifs <;> omega
      _ = _ := by simp
  · apply sum_congr rfl
    intro i hi
    have := hf i hi
    split_ifs <;> omega

lemma choose {s : Finset ℕ} {r : ℕ} (hr : r ≤ s.card) :
    ∃ t : Finset ℕ, t ⊆ s ∧ t.card = r := by
  induction r generalizing s with
  | zero => exact ⟨∅,empty_subset _,card_empty⟩
  | succ r ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    have er := card_erase_of_mem hi
    obtain ⟨t,h,e⟩ := ih (s := s.erase i) (by omega)
    refine ⟨insert i t,insert_subset hi (h.trans (erase_subset _ _)),?_⟩
    rw [card_insert_of_notMem (fun a => notMem_erase _ _ (h a)), e]

lemma parity (s : Finset ℕ) (r : ℕ) (hr : 2*r ≤ s.card + 1) :
    ∃ t : Finset ℕ, t ⊆ s ∧ t.card = r ∧ ∀ i ∈ t, i+1 ∉ t := by
  have h := card_filter_add_card_filter_not (s:=s) (fun i => i%2 = 0)
  by_cases he : r ≤ (s.filter fun i => i%2 = 0).card
  · obtain ⟨t,ht,et⟩ := choose he
    refine ⟨t,ht.trans (filter_subset _ _),et,?_⟩
    intro i hi hj
    have := (mem_filter.mp (ht hi)).2
    have := (mem_filter.mp (ht hj)).2
    omega
  · have ho : r ≤ (s.filter fun i => ¬i%2 = 0).card := by omega
    obtain ⟨t,ht,et⟩ := choose ho
    refine ⟨t,ht.trans (filter_subset _ _),et,?_⟩
    intro i hi hj
    have := (mem_filter.mp (ht hi)).2
    have := (mem_filter.mp (ht hj)).2
    omega

lemma pairs {a b r : ℕ} (d u : ℕ → ℕ)
    (hu : ∀ i j, a ≤ i → i ≤ j → j < b → u i ≤ u j)
    (hd : ∀ i j, a ≤ i → i ≤ j → j < b → d i + u i ≤ d j + u j)
    (nu : u (b-1) ≤ u a + 1) (many : 2*r+1 ≤ freq (Ico a b) d 1) :
    ∃ t : Finset ℕ, t.card = r ∧ (∀ i ∈ t, i+1 ∉ t) ∧
      ∀ i ∈ t, a ≤ i ∧ i+1 < b ∧ d i = 1 ∧ d (i+1) = 1 ∧ u i = u (i+1) := by
  let S := (Ico a b).filter fun i => d i = 1
  let P := fun i => i+1 < b ∧ d (i+1) = 1 ∧ u i = u (i+1)
  let E := S.filter fun i => ¬ P i
  have inj : Set.InjOn u ↑E := by
    have uniq (i j : ℕ) (hi : i ∈ E) (hj : j ∈ E) (eq : u i = u j) (lt : i < j) : False := by
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      obtain ⟨ha,di⟩ := mem_filter.mp h1
      obtain ⟨hb,dj⟩ := mem_filter.mp (mem_filter.mp hj).1
      have ai := (mem_Ico.mp ha).1
      have jb := (mem_Ico.mp hb).2
      have v := hu i (i+1) ai (by omega) (by omega)
      have w := hu (i+1) j (by omega) lt jb
      have z := hd i (i+1) ai (by omega) (by omega)
      have z' := hd (i+1) j (by omega) lt jb
      exact h2 ⟨by omega,by omega,by omega⟩
    intro i hi j hj eq
    exact le_antisymm (le_of_not_gt (uniq j i hj hi eq.symm)) (le_of_not_gt (uniq i j hi hj eq))
  have sub : E.image u ⊆ {u a,u (b-1)} := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨ai,ib⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hi).1).1
    have low := hu a i le_rfl ai ib
    have high := hu i (b-1) ai (by omega) (by omega)
    simp only [mem_insert,mem_singleton]
    omega
  have ec : E.card ≤ 2 := by
    rw [← card_image_of_injOn inj]
    exact (card_le_card sub).trans card_le_two
  have h : (S.filter P).card + E.card = S.card := card_filter_add_card_filter_not _
  change 2*r+1 ≤ S.card at many
  obtain ⟨t,ht,et,dis⟩ := parity (S.filter P) r (by omega)
  refine ⟨t,et,dis,?_⟩
  intro i hi
  obtain ⟨hi',hp⟩ := mem_filter.mp (ht hi)
  obtain ⟨hab,di⟩ := mem_filter.mp hi'
  exact ⟨(mem_Ico.mp hab).1,hp.1,di,hp.2⟩

lemma flip {a b : ℕ} (t : Finset ℕ) (d x u : ℕ → ℕ)
    (apart : ∀ i ∈ t, i+1 ∉ t)
    (good : ∀ i ∈ t, a ≤ i ∧ i+1 < b ∧ d i = 1 ∧ d (i+1) = 1 ∧ u i = u (i+1))
    (step : ∀ i ∈ t, x (i+1) = x i + 1)
    (small : ∀ i ∈ Ico a b, d i ≤ 2) :
    ∃ (p : Equiv.Perm ℕ) (f : ℕ → ℕ),
      (∀ i, i ∉ Ico a b → p i = i) ∧ (∀ i ∈ Ico a b, f i ≤ 2) ∧
      (∀ i ∈ Ico a b, x (p i) + f i = x i + d i) ∧
      freq (Ico a b) f 2 = freq (Ico a b) d 2 + t.card := by
  let w := t.image (fun i => i+1)
  have shift (i) (hi : i ∈ t) : i+1 ∈ w := mem_image_of_mem _ hi
  have pred (i) (hi : i ∈ w) : i-1 ∈ t ∧ 0 < i := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    simpa using hj
  have dis (i) (hi : i ∈ w) : i ∉ t := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact apart j hj
  let P := fun i => if i ∈ t then i+1 else if i ∈ w then i-1 else i
  have inv : Function.Involutive P := by
    intro i
    by_cases hi : i ∈ t
    · simp [P,hi,apart i hi,shift i hi]
    by_cases wi : i ∈ w
    · have h := pred i wi
      simp [P,hi,wi,h.1,Nat.sub_add_cancel h.2]
    · simp [P,hi,wi]
  let p : Equiv.Perm ℕ := Equiv.ofBijective P inv.bijective
  let f := fun i => if i ∈ t then 0 else if i ∈ w then 2 else d i
  refine ⟨p,f,?_,?_,?_,?_⟩
  · intro i hi
    simp only [mem_Ico] at hi
    have l : i ∉ t := by intro e; have := good i e; omega
    have r : i ∉ w := by
      intro e
      obtain ⟨j,hj,ej⟩ := mem_image.mp e
      have := good j hj
      omega
    change P i = i
    simp [P,l,r]
  · intro i hi
    dsimp [f]
    split_ifs <;> first | exact small i hi | omega
  · intro i _
    change x (P i) + f i = _
    by_cases h : i ∈ t
    · simp [P,f,h,step i h,(good i h).2.2.1]
    by_cases v : i ∈ w
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp v
      simp [P,f,h,shift j hj,step j hj,(good j hj).2.2.2.1,add_assoc]
    · simp [P,f,h,v]
  · have e : (Ico a b).filter (fun i => f i = 2) =
        (Ico a b).filter (fun i => d i = 2) ∪ w := by
      ext i
      by_cases ti : i ∈ t
      · have nw : i ∉ w := fun h => dis i h ti
        simp [f,ti,nw,(good i ti).2.2.1]
      by_cases wi : i ∈ w
      · have ab : i ∈ Ico a b := by
          obtain ⟨j,hj,rfl⟩ := mem_image.mp wi
          have := good j hj
          simp; omega
        simp [f,ti,wi,ab]
      · simp [f,ti,wi]
    have di : Disjoint ((Ico a b).filter (fun i => d i = 2)) w := by
      rw [disjoint_left]
      intro i hi wi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp wi
      have := (mem_filter.mp hi).2
      have := (good j hj).2.2.2.1
      omega
    have cw : w.card = t.card := card_image_of_injOn (by intro i _ j _ e; exact Nat.succ.inj e)
    rw [freq,e,card_union_of_disjoint di,cw,freq]

lemma balance {s : Finset ℕ} (d y : ℕ → ℕ)
    (hd : ∀ i ∈ s, d i ≤ 2) (hy : ∀ i ∈ s, y i ≤ 2)
    (one : 0 < freq s y 1)
    (sep : ∀ i ∈ s, ∀ j ∈ s, d i = 2 → d j ≠ 0)
    (same : (∑ i ∈ s, d i) = ∑ i ∈ s, y i) :
    ∃ r, freq s d 2 + r = freq s y 2 ∧ 2*r + 1 ≤ freq s d 1 := by
  obtain ⟨dm,dw⟩ := total s d hd
  obtain ⟨ym,yw⟩ := total s y hy
  have h : freq s d 2 ≤ freq s y 2 := by
    by_cases pos : 0 < freq s d 2
    · obtain ⟨i,hi⟩ := card_pos.mp pos
      obtain ⟨is',di⟩ := mem_filter.mp hi
      have e : freq s d 0 = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro h
        obtain ⟨j,hj⟩ := card_pos.mp h
        exact sep i is' j (mem_filter.mp hj).1 di (mem_filter.mp hj).2
      omega
    · omega
  exact ⟨freq s y 2 - freq s d 2,by omega,by omega⟩

lemma recover {s : Finset ℕ} (f y : ℕ → ℕ)
    (hf : ∀ i ∈ s, f i ≤ 2) (hy : ∀ i ∈ s, y i ≤ 2)
    (same : (∑ i ∈ s, f i) = ∑ i ∈ s, y i) (two : freq s f 2 = freq s y 2) :
    ∃ q : Equiv.Perm ℕ, (∀ i, i ∉ s → q i = i) ∧ ∀ i ∈ s, y (q i) = f i := by
  obtain ⟨fm,fw⟩ := total s f hf
  obtain ⟨ym,yw⟩ := total s y hy
  apply match_freq
  intro v
  by_cases h : v ≤ 2
  · rcases show v = 0 ∨ v = 1 ∨ v = 2 by omega with rfl|rfl|rfl <;> omega
  · have zero (g : ℕ → ℕ) (hg : ∀ i ∈ s, g i ≤ 2) : freq s g v = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hh
      obtain ⟨i,hi⟩ := card_pos.mp hh
      obtain ⟨is',gi⟩ := mem_filter.mp hi
      have := hg i is'
      omega
    rw [zero f hf,zero y hy]
end ThreeLevels
