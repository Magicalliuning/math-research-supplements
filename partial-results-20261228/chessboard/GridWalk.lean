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

section Steps

variable {ι : Type} (F : Finset ι) (right : ι → Prop) (R : ι → ℕ → ℕ → Prop)

def Passed (k : ι) (i j : ℕ) : Prop :=
  ∃ x y, x ≤ i ∧ y ≤ j ∧ R k x y ∧ ((right k ∧ x < i) ∨ (¬ right k ∧ y < j))

def Nonrecurring : Prop :=
  ∀ k ∈ F, ∀ i j, R k i j → ¬ Passed right R k i j

theorem step_free [DecidablePred right] (h : Nonrecurring F right R) :
    ∃ i ≤ (F.filter right).card, ∃ j ≤ (F.filter fun k => ¬ right k).card,
      ∀ k ∈ F, ¬ R k i j := by
  classical
  let A := F.filter right
  let B := F.filter fun k => ¬ right k
  by_contra hbad
  push Not at hbad
  have move : ∀ n : ℕ, ∃ i j, i+j = n ∧
      i ≤ (A.filter fun k => Passed right R k i j).card ∧
      j ≤ (B.filter fun k => Passed right R k i j).card := by
    intro n
    induction n with
    | zero => exact ⟨0,0,rfl,Nat.zero_le _,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨i,j,he,hi,hj⟩ := ih
      have hi' : i ≤ A.card := hi.trans (card_filter_le _ _)
      have hj' : j ≤ B.card := hj.trans (card_filter_le _ _)
      obtain ⟨k,hk,hr⟩ := hbad _ hi' _ hj'
      have hpass := h k hk i j hr
      have mono {a b : ℕ} (hx : i ≤ a) (hy : j ≤ b) (U : Finset ι) :
          (U.filter fun z => Passed right R z i j) ⊆
            U.filter fun z => Passed right R z a b := by
        intro z hz
        obtain ⟨hm,u,v,hu,hv,h₁,h₂⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨hm,u,v,hu.trans hx,hv.trans hy,h₁,?_⟩
        rcases h₂ with ⟨p,hp⟩|⟨p,hp⟩
        · exact Or.inl ⟨p,by omega⟩
        · exact Or.inr ⟨p,by omega⟩
      by_cases p : right k
      · have ht : k ∈ A.filter fun z => Passed right R z (i+1) j := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨hk,p⟩,i,j,by omega,le_rfl,hr,?_⟩
          simp [p]
        have lt : (A.filter fun z => Passed right R z i j).card <
            (A.filter fun z => Passed right R z (i+1) j).card := by
          apply card_lt_card
          exact ⟨mono (by omega) le_rfl A,fun back => hpass (mem_filter.mp (back ht)).2⟩
        exact ⟨i+1,j,by omega,by omega,hj.trans (card_le_card (mono (by omega) le_rfl B))⟩
      · have ht : k ∈ B.filter fun z => Passed right R z i (j+1) := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨hk,p⟩,i,j,le_rfl,by omega,hr,?_⟩
          simp [p]
        have lt : (B.filter fun z => Passed right R z i j).card <
            (B.filter fun z => Passed right R z i (j+1)).card := by
          apply card_lt_card
          exact ⟨mono le_rfl (by omega) B,fun back => hpass (mem_filter.mp (back ht)).2⟩
        exact ⟨i,j+1,by omega,hi.trans (card_le_card (mono le_rfl (by omega) A)),by omega⟩
  obtain ⟨i,j,hij,hi,hj⟩ := move (A.card+B.card+1)
  have hi' : i ≤ A.card := hi.trans (card_filter_le _ _)
  have hj' : j ≤ B.card := hj.trans (card_filter_le _ _)
  omega

end Steps

def WCell (rev : Bool) (b i j : ℕ) : ℕ × ℕ :=
  if rev then (i+j+1,i+(b-j)+1) else (i+(b-j)+1,i+j+1)

def Orient (S : Finset (ℕ × ℕ)) (rev : Bool) (A B : ℤ) : Prop :=
  0 < |A|+|B| ∧ |A| ≤ |B| ∧ ∀ p ∈ S, ∀ q ∈ S,
    (if rev then A*((p.2:ℤ)-q.2)+B*((p.1:ℤ)-q.1)
     else A*((p.1:ℤ)-q.1)+B*((p.2:ℤ)-q.2)) < |A|+|B|

theorem no_second {S : Finset (ℕ × ℕ)} {A B : ℤ} {rev : Bool}
    (h : Orient S rev A B) {i j i' j' b : ℕ} (hi : i ≤ i') (hj : j ≤ j') (hjb : j' ≤ b)
    (ht : (|A+B| = |A|+|B| ∧ i < i') ∨ (|A+B| ≠ |A|+|B| ∧ j < j'))
    (p : WCell rev b i j ∈ S) (q : WCell rev b i' j' ∈ S) : False := by
  have h₁ := h.2.2 _ q _ p
  have h₂ := h.2.2 _ p _ q
  let dx := (i':ℤ) - i
  let dy := (j':ℤ) - j
  have w : |(A+B)*dx + (B-A)*dy| < |A|+|B| := by
    have hjb₁ : j ≤ b := by omega
    unfold dx dy
    cases rev <;>
      simp only [WCell,Bool.false_eq_true,↓reduceIte,Nat.cast_add,Nat.cast_one,
        Nat.cast_sub hjb,Nat.cast_sub hjb₁] at h₁ h₂ <;>
      rw [abs_lt] <;> constructor <;> linarith
  have he : |(A+B)*dx + (B-A)*dy| = |A+B| * dx + |B-A| * dy := by
    have hd : 0 ≤ dx := by unfold dx; omega
    have hd' : 0 ≤ dy := by unfold dy; omega
    have ha := h.2.1
    rw [abs_le] at ha
    rcases le_total 0 B with hB|hB
    · rw [abs_of_nonneg hB] at ha
      have hu : 0 ≤ A+B := by omega
      have hv : 0 ≤ B-A := by omega
      rw [abs_of_nonneg (add_nonneg (mul_nonneg hu hd) (mul_nonneg hv hd')),
        abs_of_nonneg hu, abs_of_nonneg hv]
    · rw [abs_of_nonpos hB] at ha
      have hu : A+B ≤ 0 := by omega
      have hv : B-A ≤ 0 := by omega
      rw [abs_of_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hu hd)
            (mul_nonpos_of_nonpos_of_nonneg hv hd')),abs_of_nonpos hu, abs_of_nonpos hv]
      ring
  rw [he] at w
  have hd : 0 ≤ dx := by unfold dx; omega
  have hd' : 0 ≤ dy := by unfold dy; omega
  rcases ht with ⟨ha,hi'⟩|⟨ha,hj'⟩
  · have hdx : 1 ≤ dx := by unfold dx; omega
    have he₁ := mul_le_mul_of_nonneg_left hdx (abs_nonneg (A+B))
    have he₂ := mul_nonneg (abs_nonneg (B-A)) hd'
    linarith
  · have hy : |B-A| = |A|+|B| := by
      simp only [abs_eq_max_neg] at ha ⊢
      omega
    have hdy : 1 ≤ dy := by unfold dy; omega
    have he₁ := mul_le_mul_of_nonneg_left hdy (abs_nonneg (B-A))
    have he₂ := mul_nonneg (abs_nonneg (A+B)) hd
    linarith

theorem axis_bound {n : ℕ} (F : Finset (Finset (ℕ × ℕ))) (rev : Bool)
    (hc : ∀ p ∈ Icc 1 n ×ˢ Icc 1 n, ∃ S ∈ F, p ∈ S)
    (h : ∀ S ∈ F, ∃ A B : ℤ, Orient S rev A B) : n ≤ F.card := by
  classical
  by_contra! hbad
  have hh (S) : ∃ w : ℤ × ℤ, S ∈ F → Orient S rev w.1 w.2 := by
    by_cases hs : S ∈ F
    · obtain ⟨a,b,hw⟩ := h S hs
      exact ⟨(a,b),fun _ => hw⟩
    · exact ⟨(0,0),fun he => (hs he).elim⟩
  choose w hw using hh
  let rt (S) := |(w S).1+(w S).2| = |(w S).1|+|(w S).2|
  let a := (F.filter rt).card
  let b := (F.filter (fun S => ¬ rt S)).card
  have hs : a+b=F.card := card_filter_add_card_filter_not rt
  let R (S : Finset (ℕ × ℕ)) (i j : ℕ) := j ≤ b ∧ WCell rev b i j ∈ S
  have hnr : Nonrecurring F rt R := by
    intro S hi i' j' hq hp
    obtain ⟨i,j,hi',hj',⟨_,p⟩,hst⟩ := hp
    exact no_second (hw S hi) hi' hj' hq.1 hst p hq.2
  obtain ⟨i,hi,j,hj,free⟩ := step_free F rt R hnr
  change i ≤ a at hi
  change j ≤ b at hj
  have hxy : WCell rev b i j ∈ Icc 1 n ×ˢ Icc 1 n := by
    rw [mem_product,mem_Icc,mem_Icc]
    unfold WCell
    split <;> simp only <;> omega
  obtain ⟨S,hS,hp⟩ := hc _ hxy
  exact free S hS ⟨hj,hp⟩

end Chess
