import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr

open Finset
namespace Chess


namespace Rank

abbrev Cell := ℕ × ℕ

def diag (r : Bool) (p : Cell) : ℤ :=
  if r then (p.1:ℤ)+p.2 else (p.2:ℤ)-p.1

def earlier (r : Bool) (p q : Cell) : Prop :=
  diag r p + 2 ≤ diag r q ∧ diag (!r) p ≤ diag (!r) q

def Good (r : Bool) (S : Finset Cell) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ¬ earlier r p q

noncomputable def behind (F : Finset (Finset Cell)) (r : Bool) (p : Cell) :
    Finset (Finset Cell) := by
  classical
  exact F.filter (fun S => ∃ q ∈ S, earlier r q p)

theorem behind_spec {F : Finset (Finset Cell)} {r : Bool} {S : Finset Cell} {p : Cell} :
    S ∈ behind F r p ↔ S ∈ F ∧ ∃ q ∈ S, earlier r q p := by
  classical
  exact mem_filter

theorem behind_mono (F : Finset (Finset Cell)) (r : Bool) {p q : Cell}
    (hu : diag true p ≤ diag true q) (hv : diag false p ≤ diag false q) :
    behind F r p ⊆ behind F r q := by
  intro S hs
  obtain ⟨hi,a,ha,h⟩ := behind_spec.mp hs
  apply behind_spec.mpr
  refine ⟨hi,a,ha,?_⟩
  unfold earlier at *
  cases r <;> simp only [Bool.not_true,Bool.not_false] at h ⊢ <;> omega

theorem behind_strict (F : Finset (Finset Cell)) (r : Bool)
    (hg : ∀ S ∈ F, Good r S)
    {p q : Cell} (hd : earlier r p q)
    (h : ∃ S ∈ F, p ∈ S) : (behind F r p).card < (behind F r q).card := by
  obtain ⟨S,hs,hp⟩ := h
  have hu : diag true p ≤ diag true q := by
    cases r <;> simp [earlier] at hd <;> omega
  have hv : diag false p ≤ diag false q := by
    cases r <;> simp [earlier] at hd <;> omega
  apply card_lt_card
  refine ⟨behind_mono F r hu hv,?_⟩
  intro sub
  obtain ⟨_,a,ha,h'⟩ := behind_spec.mp (sub (behind_spec.mpr ⟨hs,p,hp,hd⟩))
  exact hg S hs a ha p hp h'

theorem behind_size (F : Finset (Finset Cell)) (r : Bool) (p : Cell) :
    (behind F r p).card ≤ F.card :=
  card_le_card (fun _ h => (behind_spec.mp h).1)

def liftCell (_a b : ℕ) (p : Cell) (i j : ℕ) : Cell :=
  (p.1+i+(b-j), p.2+i+j)

theorem lift_du (a b : ℕ) (p : Cell) (i j : ℕ) (hj : j ≤ b) :
    diag true (liftCell a b p i j) = diag true p + b + 2*i ∧
    diag false (liftCell a b p i j) = diag false p - b + 2*j := by
  simp [liftCell,diag]
  omega

def clear (F : Finset (Finset Cell)) (p : Cell) : Prop := ∀ S ∈ F, p ∉ S

noncomputable def base (F G : Finset (Finset Cell)) (q : Cell) : Cell :=
  (q.1 + (behind G false q).card - (G.card+(behind F true q).card),
   q.2 - (behind F true q).card - (behind G false q).card)

theorem hole_lift (F G : Finset (Finset Cell)) (hF : ∀ S ∈ F, Good true S)
    (hG : ∀ S ∈ G, Good false S) (p : Cell) :
    ∃ i ≤ F.card, ∃ j ≤ G.card, let q := liftCell F.card G.card p i j
      clear F q ∧ clear G q ∧ base F G q = p := by
  classical
  let A := F.card
  let B := G.card
  let z (c : Cell) := liftCell A B p c.1 c.2
  let fa (c : Cell) := (behind F true (z c)).card
  let fb (c : Cell) := (behind G false (z c)).card
  let steps := range (A+1) ×ˢ range (B+1)
  let OK := steps.filter (fun c => c.1 ≤ fa c ∧ c.2 ≤ fb c)
  have good (i j : ℕ) (hi : i ≤ fa (i,j)) (hj : j ≤ fb (i,j)) : (i,j) ∈ OK := by
    have ha : fa (i,j) ≤ A := behind_size _ _ _
    have hb : fb (i,j) ≤ B := behind_size _ _ _
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,hi,hj⟩
  have hn : OK.Nonempty := ⟨(0,0),good 0 0 (Nat.zero_le _) (Nat.zero_le _)⟩
  obtain ⟨⟨i,j⟩,hm,hmax⟩ := exists_max_image OK (fun c => c.1+c.2) hn
  obtain ⟨_,hi,hj⟩ := mem_filter.mp hm
  change i ≤ fa (i,j) at hi
  change j ≤ fb (i,j) at hj
  have ha : fa (i,j) ≤ A := behind_size _ _ _
  have hb : fb (i,j) ≤ B := behind_size _ _ _
  have huv := lift_du A B p i j (by omega)
  have mx : ¬ (i+1 ≤ fa (i+1,j) ∧ j ≤ fb (i+1,j)) := by
    intro h
    have hn' := hmax _ (good (i+1) j h.1 h.2)
    dsimp only at hn'
    omega
  have my : ¬ (i ≤ fa (i,j+1) ∧ j+1 ≤ fb (i,j+1)) := by
    intro h
    have hn' := hmax _ (good i (j+1) h.1 h.2)
    dsimp only at hn'
    omega
  have xx : earlier true (z (i,j)) (z (i+1,j)) := by
    have := lift_du A B p (i+1) j (by omega)
    simp only [earlier,z,Bool.not_true]
    omega
  have hxb : j ≤ fb (i+1,j) :=
    hj.trans (card_le_card (behind_mono G false (by have := xx.1; omega) xx.2))
  have hx : fa (i+1,j) ≤ i := by omega
  have hi' : fa (i,j) = i := by
    have hh : fa (i,j) ≤ fa (i+1,j) :=
      card_le_card (behind_mono F true (by have := xx.1; omega) xx.2)
    omega
  have freeX : clear F (z (i,j)) := by
    intro S hs hp
    have hh : fa (i,j) < fa (i+1,j) :=
      behind_strict F true hF xx ⟨S,hs,hp⟩
    omega
  have room (strong : j < B) : fb (i,j+1) ≤ j := by
    have := lift_du A B p i (j+1) strong
    have h1 : diag true (z (i,j)) ≤ diag true (z (i,j+1)) := by dsimp only [z]; omega
    have h2 : diag false (z (i,j)) ≤ diag false (z (i,j+1)) := by dsimp only [z]; omega
    have hh : i ≤ fa (i,j+1) := hi.trans (card_le_card (behind_mono F true h1 h2))
    omega
  have hj' : fb (i,j) = j := by
    by_cases he : j < B
    · have := lift_du A B p i (j+1) he
      have h1 : diag true (z (i,j)) ≤ diag true (z (i,j+1)) := by dsimp only [z]; omega
      have h2 : diag false (z (i,j)) ≤ diag false (z (i,j+1)) := by dsimp only [z]; omega
      have hh : fb (i,j) ≤ fb (i,j+1) := card_le_card (behind_mono G false h1 h2)
      have := room he
      omega
    · omega
  have freeY : clear G (z (i,j)) := by
    intro S hs hp
    have hnmem : S ∉ behind G false (z (i,j)) := by
      intro h
      obtain ⟨_,q,hq,hq'⟩ := behind_spec.mp h
      exact hG _ hs _ hq _ hp hq'
    have hss : behind G false (z (i,j)) ⊂ G :=
      ⟨fun _ h => (behind_spec.mp h).1,fun sub => hnmem (sub hs)⟩
    have hjb : fb (i,j) < B := card_lt_card hss
    have huv' := lift_du A B p i (j+1) (by omega)
    have yy : earlier false (z (i,j)) (z (i,j+1)) := by
      simp only [earlier,z,Bool.not_false]
      omega
    have hh : fb (i,j) < fb (i,j+1) := behind_strict G false hG yy ⟨S,hs,hp⟩
    have := room (by omega)
    omega
  refine ⟨i,hi.trans ha,j,hj.trans hb,freeX,freeY,?_⟩
  change base F G (z (i,j)) = p
  unfold base
  unfold fa at hi'
  unfold fb at hj'
  rw [hi',hj']
  apply Prod.ext <;> simp only [z,liftCell] <;> unfold B at * <;> omega


abbrev BoardFamily := Finset (Finset Cell)

def region (n : ℕ) := Icc 1 n ×ˢ Icc 1 n

noncomputable def holes (n : ℕ) (F G : BoardFamily) : Finset Cell := by
  classical
  exact (region n).filter fun q => clear F q ∧ clear G q

theorem covers_base (n : ℕ) (F G : BoardFamily)
    (hF : ∀ S ∈ F, Good true S) (hG : ∀ S ∈ G, Good false S) :
    region (n-(F.card+G.card)) ⊆ (holes n F G).image (base F G) := by
  classical
  intro p hp
  obtain ⟨i,hi,j,hj,hF',hG',he⟩ := hole_lift F G hF hG p
  let q := liftCell F.card G.card p i j
  have hr : q ∈ region n := by
    simp only [q,liftCell,region,mem_product,mem_Icc] at hp ⊢
    omega
  exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hr,hF',hG'⟩,he⟩

theorem rank_square (n : ℕ) (F G : BoardFamily)
    (hF : ∀ S ∈ F, Good true S) (hG : ∀ S ∈ G, Good false S) :
    (n-(F.card+G.card))^2 ≤ (holes n F G).card := by
  have h := (card_le_card (covers_base n F G hF hG)).trans card_image_le
  simpa [region, card_product, Nat.card_Icc, sq] using h

def Horizontal (S : Finset Cell) : Prop :=
  ∃ a b : ℤ, |a| ≤ b ∧ 0 < b ∧ ∀ p ∈ S, ∀ q ∈ S,
    a * ((q.1:ℤ)-p.1) + b * ((q.2:ℤ)-p.2) < |a| + b

theorem horizontal_good {S : Finset Cell} (h : Horizontal S) :
    Good true S ∨ Good false S := by
  obtain ⟨a,b,ha,_,hw⟩ := h
  rcases le_total 0 a with hz|hz
  · left
    intro p hp q hq he
    simp [earlier,diag] at he
    have h₁ := hw p hp q hq
    rw [abs_of_nonneg hz] at ha h₁
    have h₂ := mul_le_mul_of_nonneg_left he.1 (show 0 ≤ a+b by omega)
    have h₃ := mul_le_mul_of_nonneg_left he.2 (show 0 ≤ b-a by omega)
    linarith
  · right
    intro p hp q hq he
    simp [earlier,diag] at he
    have h₁ := hw p hp q hq
    rw [abs_of_nonpos hz] at ha h₁
    have h₂ := mul_le_mul_of_nonneg_left he.1 (show 0 ≤ b-a by omega)
    have h₃ := mul_le_mul_of_nonneg_left he.2 (show 0 ≤ b+a by omega)
    linarith

theorem horizontal_lift (n : ℕ) (F : BoardFamily)
    (h : ∀ S ∈ F, Horizontal S) :
    ∃ f : Cell → Cell, region (n-F.card) ⊆ (holes n F ∅).image f := by
  classical
  let R := F.filter (Good true)
  let L := F.filter (fun S => ¬ Good true S)
  have hr (S) (hi : S ∈ R) := (mem_filter.mp hi).2
  have hl (S) (hi : S ∈ L) : Good false S := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact (horizontal_good (h _ h₁)).resolve_left h₂
  have he : R.card+L.card=F.card := card_filter_add_card_filter_not _
  have hm : holes n F ∅ = holes n R L := by
    ext p
    simp [holes,clear,R,L]
    intro _
    constructor
    · intro hp
      exact ⟨fun S hi _ => hp S hi,fun S hi _ => hp S hi⟩
    · rintro ⟨h₁,h₂⟩ S hi
      exact (Classical.em (Good true S)).elim (h₁ S hi) (h₂ S hi)
  refine ⟨base R L,?_⟩
  rw [hm,← he]
  exact covers_base n R L hr hl

theorem horizontal_holes (n : ℕ) (F : BoardFamily)
    (h : ∀ S ∈ F, Horizontal S) :
    (n-F.card)^2 ≤ (holes n F ∅).card := by
  obtain ⟨f,hf⟩ := horizontal_lift n F h
  have := (card_le_card hf).trans card_image_le
  simpa [region,card_product,Nat.card_Icc,sq] using this

theorem residual_image (n : ℕ) (F E : BoardFamily) (h : ∀ S ∈ F, Horizontal S)
    (hc : ∀ p ∈ region n, ∃ S ∈ F ∪ E, p ∈ S) :
    ∃ f : Cell → Cell, ∀ p ∈ region (n-F.card),
      ∃ S ∈ E, ∃ q ∈ S, q ∈ holes n F ∅ ∧ f q = p := by
  classical
  obtain ⟨f,hf⟩ := horizontal_lift n F h
  refine ⟨f,?_⟩
  intro p hp
  obtain ⟨q,hq,hp'⟩ := mem_image.mp (hf hp)
  have hu : q ∈ region n ∧ clear F q ∧ clear ∅ q := mem_filter.mp hq
  obtain ⟨S,hs,hq'⟩ := hc q hu.1
  exact ⟨S,(mem_union.mp hs).resolve_left (fun z => hu.2.1 _ z hq'),q,hq',hq,hp'⟩

end Rank
end Chess
