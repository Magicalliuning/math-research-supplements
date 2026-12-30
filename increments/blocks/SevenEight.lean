import Fill
import Mathlib.Tactic.NormNum

/-!
Triples summing to seven or eight with arbitrary admissible inventories.
Liuning Peng with Antigravity and OpenAI Codex. These are the integer
formulas from the draft reductions for R2.H1 and R3.H1.R1.H3.R1.H1.
-/
namespace SevenEight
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

/- All integrality is explicit. For sum seven the free count is the number
of 520 blocks. For sum eight first maximize the total of 620 and 530,
then the number of 620 blocks. -/
set_option maxHeartbeats 350000 in
lemma counts7 (m : ℕ) (y : ℕ → ℕ)
    (hy : ∀ v < 7, y (v+1) ≤ y v)
    (mass : ∑ v ∈ range 8, y v = 3*m)
    (wt : ∑ v ∈ range 8, v*y v = 7*m) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 : ℕ,
      2*x0+x1+x2+x4=y 0 ∧
      x1+2*x3+x5+x6=y 1 ∧
      x2+x5+2*x7=y 2 ∧
      x4+2*x6+x7=y 3 ∧
      x4+x5=y 4 ∧
      x2+x3=y 5 ∧
      x1=y 6 ∧
      x0=y 7 ∧
      x0+x1+x2+x3+x4+x5+x6+x7=m := by
  have h0 : y 1 ≤ y 0 := hy 0 (by omega)
  have h1 : y 2 ≤ y 1 := hy 1 (by omega)
  have h2 : y 3 ≤ y 2 := hy 2 (by omega)
  have h3 : y 4 ≤ y 3 := hy 3 (by omega)
  have h4 : y 5 ≤ y 4 := hy 4 (by omega)
  have h5 : y 6 ≤ y 5 := hy 5 (by omega)
  have h6 : y 7 ≤ y 6 := hy 6 (by omega)
  simp only [Finset.sum_range_succ,sum_range_zero,zero_add,zero_mul,one_mul] at mass wt
  let Z : ℤ := (y 0:ℤ)-2*y 7-y 6
  let R : ℤ := (y 1:ℤ)-y 6-2*y 5-y 4+Z
  let S : ℤ := (m:ℤ)-y 7-y 6-y 5-y 4-R
  have h : (y 3:ℤ)=Z+2*R+S ∧ (y 2:ℤ)=y 4-Z+2*S ∧
      0 ≤ Z ∧ 0 ≤ S ∧ Z-y 4 ≤ y 5 ∧ Z-y 4 ≤ S ∧
      -R ≤ Z ∧ -R ≤ S ∧ -R ≤ y 5 := by
    dsimp [S,R,Z];omega
  have e : Z=(y 0:ℤ)-2*y 7-y 6 ∧ R=(y 1:ℤ)-y 6-2*y 5-y 4+Z ∧
      S=(m:ℤ)-y 7-y 6-y 5-y 4-R := ⟨rfl,rfl,rfl⟩
  clear_value S R Z
  clear mass wt h0 h1 h2 h3 h4 h5 h6 hy
  let a := max 0 (max (Z-y 4) (-R))
  have ok : 0 ≤ a ∧ Z-y 4 ≤ a ∧ -R ≤ a ∧ a ≤ Z ∧ a ≤ S ∧ a ≤ y 5 := by
    unfold a;omega
  clear_value a
  have cv (z : ℤ) (p : 0 ≤ z) : ∃ k : ℕ, (k:ℤ)=z := ⟨z.toNat,Int.toNat_of_nonneg p⟩
  obtain ⟨v0,e0⟩ := cv (y 7) (by omega)
  obtain ⟨v1,e1⟩ := cv (y 6) (by omega)
  obtain ⟨v2,e2⟩ := cv (a) (by omega)
  obtain ⟨v3,e3⟩ := cv ((y 5:ℤ)-a) (by omega)
  obtain ⟨v4,e4⟩ := cv (Z-a) (by omega)
  obtain ⟨v5,e5⟩ := cv ((y 4:ℤ)-Z+a) (by omega)
  obtain ⟨v6,e6⟩ := cv (R+a) (by omega)
  obtain ⟨v7,e7⟩ := cv (S-a) (by omega)
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7,by omega⟩

set_option maxHeartbeats 400000 in
theorem solve_L7_n3 (m : ℕ) (y : ℕ → ℕ)
    (hy : ∀ v < 7, y (v+1) ≤ y v)
    (mass : ∑ v ∈ range 8, y v = 3*m)
    (wt : ∑ v ∈ range 8, v*y v = 7*m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock 3 7 7 (B i)) ∧
      ∑ i, B i = countMultiset 7 y := by
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,ok⟩ := counts7 m y hy mass wt
  let ls : List (Multiset ℕ) :=
    List.replicate x0 (tri 7 0 0) ++
    List.replicate x1 (tri 6 1 0) ++
    List.replicate x2 (tri 5 2 0) ++
    List.replicate x3 (tri 5 1 1) ++
    List.replicate x4 (tri 4 3 0) ++
    List.replicate x5 (tri 4 2 1) ++
    List.replicate x6 (tri 3 3 1) ++
    List.replicate x7 (tri 3 2 2)
  refine exists_blocks_of_list ls ?_ ?_ ?_
  · simp only [ls,List.length_append,List.length_replicate];omega
  · intro b hb
    simp only [ls,List.mem_append,List.mem_replicate] at hb
    rcases hb with (((((((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;>
      exact isBlock_tri (by omega) (by omega) (by omega) (by omega)
  · apply Multiset.ext.mpr; intro v
    rw [count_countMultiset]
    simp only [ls,List.sum_append,list_sum_replicate,Multiset.count_add,Multiset.count_nsmul,count_tri]
    rcases v with _ | _ | _ | _ | _ | _ | _ | _ | v
    · norm_num;omega
    · norm_num;omega
    · norm_num;omega
    · norm_num;omega
    · norm_num;omega
    · norm_num;omega
    · norm_num;omega
    · norm_num;omega
    · have hgt : ¬ (v+8 ≤ 7) := by omega
      simp [hgt]

set_option maxHeartbeats 420000 in
lemma counts8 (m : ℕ) (y : ℕ → ℕ)
    (hy : ∀ v < 8, y (v+1) ≤ y v)
    (mass : ∑ v ∈ range 9, y v = 3*m)
    (wt : ∑ v ∈ range 9, v*y v = 8*m) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ,
      2*x0+x1+x2+x4+x6=y 0 ∧
      x1+2*x3+x5+x7=y 1 ∧
      x2+x5+2*x8+x9=y 2 ∧
      x4+x7+2*x9=y 3 ∧
      2*x6+x7+x8=y 4 ∧
      x4+x5=y 5 ∧
      x2+x3=y 6 ∧
      x1=y 7 ∧
      x0=y 8 ∧
      x0+x1+x2+x3+x4+x5+x6+x7+x8+x9=m := by
  have h0 : y 1 ≤ y 0 := hy 0 (by omega)
  have h1 : y 2 ≤ y 1 := hy 1 (by omega)
  have h2 : y 3 ≤ y 2 := hy 2 (by omega)
  have h3 : y 4 ≤ y 3 := hy 3 (by omega)
  have h4 : y 5 ≤ y 4 := hy 4 (by omega)
  have h5 : y 6 ≤ y 5 := hy 5 (by omega)
  have h6 : y 7 ≤ y 6 := hy 6 (by omega)
  have h7 : y 8 ≤ y 7 := hy 7 (by omega)
  simp only [Finset.sum_range_succ,sum_range_zero,zero_add,zero_mul,one_mul] at mass wt
  let Z : ℤ := (y 0:ℤ)-2*y 8-y 7
  let R : ℤ := (y 1:ℤ)-y 7-2*y 6-y 5
  let S : ℤ := (y 4:ℤ)-2*Z-R
  let T : ℤ := (m:ℤ)-y 8-y 7-y 6-y 5-Z-R-S
  have h : (y 2:ℤ)=y 5+2*S+T ∧ (y 3:ℤ)=R+2*T ∧
      0 ≤ Z ∧ 0 ≤ T ∧ -S ≤ y 5 ∧ -S ≤ Z ∧ -S ≤ T ∧
      -R ≤ 2*(y 6:ℤ)+y 5 ∧ -R ≤ Z+(y 6:ℤ) ∧ -R ≤ T+(y 6:ℤ) ∧
      -R ≤ 2*Z ∧ -R ≤ 2*T ∧ -R ≤ 2*Z+S ∧ -R ≤ 2*T+S := by
    dsimp [T,S,R,Z];omega
  have e : Z=(y 0:ℤ)-2*y 8-y 7 ∧ R=(y 1:ℤ)-y 7-2*y 6-y 5 ∧
      S=(y 4:ℤ)-2*Z-R ∧ T=(m:ℤ)-y 8-y 7-y 6-y 5-Z-R-S :=
    ⟨rfl,rfl,rfl,rfl⟩
  clear_value T S R Z
  clear mass wt h0 h1 h2 h3 h4 h5 h6 h7 hy
  let w := min ((y 6:ℤ)+y 5) (min Z T)
  have hw : 0 ≤ w ∧ -S ≤ w ∧ w ≤ Z ∧ w ≤ T ∧ w ≤ (y 6:ℤ)+y 5 ∧
      -R ≤ w+(y 6:ℤ) ∧ -R ≤ 2*w ∧ -R ≤ 2*w+S := by
    unfold w;omega
  clear_value w
  let a := min (y 6:ℤ) (min w (w+S))
  have ha : 0 ≤ a ∧ a ≤ y 6 ∧ a ≤ w ∧ w-a ≤ y 5 ∧
      -R ≤ w+a ∧ 0 ≤ S+w-a := by unfold a;omega
  clear_value a
  have cv (z : ℤ) (p : 0 ≤ z) : ∃ k : ℕ, (k:ℤ)=z := ⟨z.toNat,Int.toNat_of_nonneg p⟩
  obtain ⟨v0,e0⟩ := cv (y 8) (by omega)
  obtain ⟨v1,e1⟩ := cv (y 7) (by omega)
  obtain ⟨v2,e2⟩ := cv (a) (by omega)
  obtain ⟨v3,e3⟩ := cv ((y 6:ℤ)-a) (by omega)
  obtain ⟨v4,e4⟩ := cv (w-a) (by omega)
  obtain ⟨v5,e5⟩ := cv ((y 5:ℤ)-w+a) (by omega)
  obtain ⟨v6,e6⟩ := cv (Z-w) (by omega)
  obtain ⟨v7,e7⟩ := cv (R+w+a) (by omega)
  obtain ⟨v8,e8⟩ := cv (S+w-a) (by omega)
  obtain ⟨v9,e9⟩ := cv (T-w) (by omega)
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,by omega⟩

set_option maxHeartbeats 400000 in
theorem solve_L8_n3 (m : ℕ) (y : ℕ → ℕ)
    (hy : ∀ v < 8, y (v+1) ≤ y v)
    (mass : ∑ v ∈ range 9, y v = 3*m)
    (wt : ∑ v ∈ range 9, v*y v = 8*m) :
    ∃ B : Fin m → Multiset ℕ, (∀ i, IsBlock 3 8 8 (B i)) ∧
      ∑ i, B i = countMultiset 8 y := by
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,ok⟩ := counts8 m y hy mass wt
  let ls : List (Multiset ℕ) :=
    List.replicate x0 (tri 8 0 0) ++
    List.replicate x1 (tri 7 1 0) ++
    List.replicate x2 (tri 6 2 0) ++
    List.replicate x3 (tri 6 1 1) ++
    List.replicate x4 (tri 5 3 0) ++
    List.replicate x5 (tri 5 2 1) ++
    List.replicate x6 (tri 4 4 0) ++
    List.replicate x7 (tri 4 3 1) ++
    List.replicate x8 (tri 4 2 2) ++
    List.replicate x9 (tri 3 3 2)
  refine exists_blocks_of_list ls ?_ ?_ ?_
  · simp only [ls,List.length_append,List.length_replicate];omega
  · intro b hb
    simp only [ls,List.mem_append,List.mem_replicate] at hb
    rcases hb with (((((((((⟨_,rfl⟩ | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) | ⟨_,rfl⟩) <;>
      exact isBlock_tri (by omega) (by omega) (by omega) (by omega)
  · apply Multiset.ext.mpr; intro v
    rw [count_countMultiset]
    simp only [ls,List.sum_append,list_sum_replicate,Multiset.count_add,Multiset.count_nsmul,count_tri]
    rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | v
    · norm_num;omega
    · norm_num;omega
    · norm_num;omega
    · norm_num;omega
    · norm_num;omega
    · norm_num;omega
    · norm_num;omega
    · norm_num;omega
    · norm_num;omega
    · have hgt : ¬ (v+9 ≤ 8) := by omega
      simp [hgt]

end SevenEight
