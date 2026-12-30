import Fill
import Mathlib.Tactic.NormNum

/-!
Triples summing to nine for unrestricted multiplicity m.
Liuning Peng with OpenAI Codex. The multiset assembly helpers are
adapted from the sum-seven and sum-eight work with Antigravity.
-/
namespace Nine
open Finset OMA.S_finance_monotone_count_vector_blocks

private def tri (a b d : ℕ) : Multiset ℕ := a ::ₘ b ::ₘ d ::ₘ 0

private lemma isBlock_tri {L a b d : ℕ} (ha : a ≤ L) (hb : b ≤ L) (hd : d ≤ L)
    (hsum : a + b + d = L) : IsBlock 3 L L (tri a b d) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [tri]
  · intro x hx
    simp only [tri, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simp only [tri,Multiset.sum_cons,Multiset.sum_zero];omega

private lemma count_tri (a b d v : ℕ) :
    Multiset.count v (tri a b d) =
      (if v = a then 1 else 0) + (if v = b then 1 else 0) + (if v = d then 1 else 0) := by
  simp only [tri, Multiset.count_cons, Multiset.count_zero]
  omega

private lemma count_countMultiset (L : ℕ) (y : ℕ → ℕ) (v : ℕ) :
    Multiset.count v (countMultiset L y) = if v ≤ L then y v else 0 := by
  unfold countMultiset
  rw [Multiset.count_sum']
  by_cases hv : v ≤ L
  · rw [if_pos hv]
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hne
      simp [Multiset.count_replicate, hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hv)) hnot
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro w hw
    have hwle : w ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    have hne : w ≠ v := fun h => hv (h ▸ hwle)
    simp [Multiset.count_replicate, hne]

private lemma fin_sum_list {m : ℕ} (ls : List (Multiset ℕ)) (hlen : ls.length = m) :
    (∑ i : Fin m, ls[i.1]'(by omega)) = ls.sum := by
  have h1 : (∑ i : Fin ls.length, ls[i.1]) = ls.sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem
  subst hlen
  exact h1

private lemma exists_blocks_of_list {n L c m : ℕ} {y : ℕ → ℕ}
    (ls : List (Multiset ℕ))
    (hlen : ls.length = m)
    (hok : ∀ b ∈ ls, IsBlock n L c b)
    (hsum : ls.sum = countMultiset L y) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock n L c (B i)) ∧
      ∑ i, B i = countMultiset L y := by
  refine ⟨fun i => ls[i.1]'(by omega), fun i => hok _ (List.getElem_mem _), ?_⟩
  rw [fin_sum_list ls hlen, hsum]

private lemma list_sum_replicate (k : ℕ) (b : Multiset ℕ) :
    (List.replicate k b).sum = k • b := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, succ_nsmul']

private lemma pick5 (u v w m n : ℤ) : ∃ k : ℤ,
    k≤u ∧ k≤v ∧ k≤w ∧ k≤m ∧ k≤n ∧ (k=u ∨ k=v ∨ k=w ∨ k=m ∨ k=n) :=
  ⟨min u (min v (min w (min m n))),by omega⟩

private lemma pick3 (u v w : ℤ) : ∃ k : ℤ, k≤u ∧ k≤v ∧ k≤w ∧ (k=u ∨ k=v ∨ k=w) :=
  ⟨min u (min v w),by omega⟩

/- Integer elimination for the twelve triple types. After setting aside
900 and 810, set a = #720, b = #630, w = a+b and x = #531−a.
All remaining counts are affine in x,w,a. Upper bounds for x and w,
followed by lower bounds for a, give the required integers. -/
set_option maxHeartbeats 540000 in
lemma nine_counts (m : ℕ) (y : ℕ → ℕ)
    (hy : ∀ v < 9, y (v+1) ≤ y v)
    (mass : ∑ v ∈ range 10, y v = 3*m)
    (wt : ∑ v ∈ range 10, v*y v = 9*m) :
    ∃ a b d e f g h i : ℕ,
      a ≤ y 7 ∧ b ≤ y 6 ∧
      2*y 9 + y 8 + a+b+d=y 0 ∧
      y 8 + 2*(y 7-a) + (y 6-b)+ e+g=y 1 ∧
      a+(y 6-b)+2*f+h=y 2 ∧
      b+e+h+3*i=y 3 ∧
      d+2*g+h=y 4 ∧ d+e+f=y 5 ∧
      y 9+y 8+y 7+y 6+y 5+g+h+i=m := by
  have h0 : y 1 ≤ y 0 := hy 0 (by omega)
  have h1 : y 2 ≤ y 1 := hy 1 (by omega)
  have h2 : y 3 ≤ y 2 := hy 2 (by omega)
  have h3 : y 4 ≤ y 3 := hy 3 (by omega)
  have h4 : y 5 ≤ y 4 := hy 4 (by omega)
  have h5 : y 6 ≤ y 5 := hy 5 (by omega)
  have h6 : y 7 ≤ y 6 := hy 6 (by omega)
  have h7 : y 8 ≤ y 7 := hy 7 (by omega)
  have h8 : y 9 ≤ y 8 := hy 8 (by omega)
  simp only [Finset.sum_range_succ,sum_range_zero,zero_add,zero_mul,one_mul] at mass wt
  let Z : ℤ := (y 0:ℤ) - 2*y 9 - y 8
  let I : ℤ := y 7
  let H : ℤ := y 6
  let G : ℤ := y 5
  let R : ℤ := (y 1:ℤ) - y 8 - 2*I - H
  let S : ℤ := (y 4:ℤ) - Z - 2*R
  let U : ℤ := (m:ℤ) - y 9 - y 8 - I - H - G - R - S
  have stock : 0 ≤ I ∧ 0 ≤ H ∧ 0 ≤ G ∧ 0 ≤ Z ∧ Z ≤ I+H+G ∧
      (y 3:ℤ) = S+3*U ∧ (y 2:ℤ)=H+2*G-2*Z+S := by
    dsimp [U,S,R,Z,I,H,G];omega
  have alc (v : ℤ) (pick : v=U ∨ v=G ∨ v=G-Z+H ∨ v=R+Z ∨ v=R+I+H) :
      -I ≤ v ∧ -Z ≤ v ∧ 0 ≤ S+2*v ∧ Z-G ≤ S+2*v ∧
      Z-G ≤ S+v ∧ 0 ≤ S+3*v ∧ 0 ≤ S+R+v := by
    dsimp [U,S,R,Z,I,H,G] at pick ⊢
    rcases pick with rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨x,x1,x2,x3,x4,x5,ex⟩ := pick5 U G (G-Z+H) (R+Z) (R+I+H)
  have lo := alc x ex
  clear ex alc
  have raw : Z = (y 0:ℤ)-2*y 9-y 8 ∧ I = y 7 ∧ H = y 6 ∧ G = y 5 ∧
      R = (y 1:ℤ)-y 8-2*I-H ∧ S = (y 4:ℤ)-Z-2*R ∧
      U = (m:ℤ)-y 9-y 8-I-H-G-R-S := by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  clear_value U S R G H I Z
  clear hy h0 h1 h2 h3 h4 h5 h6 h7 h8 mass wt
  obtain ⟨w,w1,w2,w3,ew⟩ := pick3 (I+H) Z (S+2*x)
  have ww : 0 ≤ w ∧ Z-G ≤ w ∧ x+Z-G ≤ w ∧ -x ≤ w ∧ x-R ≤ w := by
    rcases ew with rfl|rfl|rfl <;> omega
  clear ew
  let a := max 0 (max (w-H) (-x))
  have aa : 0 ≤ a ∧ w-H ≤ a ∧ -x ≤ a ∧ a ≤ I ∧ a ≤ w ∧ a ≤ G-Z+w-x := by
    unfold a;omega
  clear_value a
  have nat_of (v : ℤ) (z : 0≤v) : ∃ t : ℕ, (t:ℤ)=v := ⟨v.toNat,Int.toNat_of_nonneg z⟩
  obtain ⟨a0,e0⟩ := nat_of a (by omega)
  obtain ⟨b0,e1⟩ := nat_of (w-a) (by omega)
  obtain ⟨d0,e2⟩ := nat_of (Z-w) (by omega)
  obtain ⟨e0',e3⟩ := nat_of (x+a) (by omega)
  obtain ⟨f0,e4⟩ := nat_of (G-Z+w-a-x) (by omega)
  obtain ⟨g0,e5⟩ := nat_of (R+w-x) (by omega)
  obtain ⟨h0',e6⟩ := nat_of (S-w+2*x) (by omega)
  obtain ⟨i0,e7⟩ := nat_of (U-x) (by omega)
  exact ⟨a0,b0,d0,e0',f0,g0,h0',i0,by omega⟩

set_option maxHeartbeats 480000 in
theorem solve_L9_n3 (m : ℕ) (y : ℕ → ℕ)
    (hy : ∀ v < 9, y (v+1) ≤ y v)
    (mass : ∑ v ∈ range 10, y v = 3*m)
    (wt : ∑ v ∈ range 10, v*y v = 9*m) :
    ∃ B : Fin m → Multiset ℕ, (∀ j, IsBlock 3 9 9 (B j)) ∧ ∑ j, B j=countMultiset 9 y := by
  obtain ⟨a,b,d,e,f,g,h,i,ok⟩ := nine_counts m y hy mass wt
  let ls : List (Multiset ℕ) :=
    List.replicate (y 9) (tri 9 0 0) ++
    List.replicate (y 8) (tri 8 1 0) ++
    List.replicate a (tri 7 2 0) ++
    List.replicate (y 7-a) (tri 7 1 1) ++
    List.replicate b (tri 6 3 0) ++
    List.replicate (y 6-b) (tri 6 2 1) ++
    List.replicate d (tri 5 4 0) ++
    List.replicate e (tri 5 3 1) ++
    List.replicate f (tri 5 2 2) ++
    List.replicate g (tri 4 4 1) ++
    List.replicate h (tri 4 3 2) ++
    List.replicate i (tri 3 3 3)
  refine exists_blocks_of_list ls ?_ ?_ ?_
  · simp only [ls,List.length_append,List.length_replicate];omega
  · intro b hb
    simp only [ls,List.mem_append,List.mem_replicate] at hb
    rcases hb with (((((((((((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;>
      exact isBlock_tri (by omega) (by omega) (by omega) (by omega)
  · apply Multiset.ext.mpr;intro v
    rw [count_countMultiset]
    simp only [ls,List.sum_append,list_sum_replicate,Multiset.count_add,Multiset.count_nsmul,count_tri]
    rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | v
    · norm_num <;> omega
    · norm_num <;> omega
    · norm_num <;> omega
    · norm_num <;> omega
    · norm_num <;> omega
    · norm_num <;> omega
    · norm_num <;> omega
    · norm_num <;> omega
    · norm_num <;> omega
    · norm_num <;> omega
    · have hgt : ¬(v+10≤9) := by omega
      simp [hgt]

end Nine
