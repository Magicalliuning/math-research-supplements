import RowPrecision

/-! Increase the final tuned degree by one. The extra edge is the same
for every permutation and does not change the signed determinant. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tune
open SimpleGraph Join Matching Finset FairStates
open scoped Classical

def finish (d : ℕ → ℕ) (r z : ℕ) := fun j => if j < r then d j else z

lemma finish_prod (d : ℕ → ℕ) (r z : ℕ) :
    cum (finish d r z) (r+1) = cum d r * keep z := by
  unfold finish
  simpa only [pow_one] using append_const d r 1 z

variable {k r m : ℕ} {d : ℕ → ℕ}

lemma add_last (lo : Admissible k (r+1) (finish d r m))
    (hi : Admissible k (r+1) (finish d r (m+1))) (hr : r < k) (hm : 2 ≤ m)
    (hz : r+m < k+1) :
    let j : Fin k := ⟨r,hr⟩
    let i : Labels k := ⟨r+m,hz⟩
    (∀ u, ∀ v : Fin k, (u ∈ pattern hi v ↔ u ∈ pattern lo v ∨ (u=i ∧ v=j))) ∧
      i ∉ pattern lo j := by
  dsimp only
  constructor
  · intro u v
    by_cases e : v.val=r
    · have e' : v = ⟨r,hr⟩ := Fin.ext e
      subst v
      simp only [pattern,dif_pos (show (⟨r,hr⟩:Fin k).val < r+1 by simp),mem_Icc,
        Fin.le_def,Fin.val_succ,finish,lt_self_iff_false,if_false,Fin.ext_iff,and_true]
      clear e
      rw [show r+(m+1)-1 = r+m by omega]
      omega
    have h : v ≠ (⟨r,hr⟩:Fin k) := fun he => e (congrArg Fin.val he)
    simp only [h,and_false,or_false]
    unfold pattern
    split
    next hlt =>
      have hv : v.val < r := by omega
      simp only [finish,if_pos hv]
    next => rfl
  · simp only [pattern,dif_pos (show (⟨r,hr⟩:Fin k).val < r+1 by simp),mem_Icc,
      Fin.le_def,Fin.val_succ,finish,lt_self_iff_false,if_false]
    omega

lemma same_det {S S' : Columns k} (h : regular S) (h' : regular S')
    (he : ∀ j, (0 ∈ S j ↔ 0 ∈ S' j) ∧ (j.succ ∈ S j ↔ j.succ ∈ S' j)) :
    (matrix (design S) (a k) (b k) (t k)).det =
      (matrix (design S') (a k) (b k) (t k)).det := by
  let M := fun D : Columns k => matrix (design D) (a k) (b k) (t k)
  let T := (univ : Finset (Labels k)).erase 0
  have h0 (D : Columns k) (i) : M D i 0 = 1 := by simp [M,matrix]
  have h1 (D : Columns k) (j : Fin k) (i : Labels k) :
      M D i j.succ = if i ∈ D j then 1 else 0 := by
    simp [M,matrix,fan_a,fan_b]
  have hs : (0:Labels k) ∉ T := by simp [T]
  have hm (j : Fin k) : j.succ ∈ T := by simp [T]
  have aux (D : Columns k) (hr : regular D) :
      (M D).det = ∏ i, sweep (M D) T i i := by
    rw [← sweep_det (M D) (h0 D) T hs]
    apply Matrix.det_of_isLowerTriangular
    intro i j
    change i<j → _
    cases j using Fin.cases with
    | zero => exact fun h => (not_lt_of_ge (Fin.zero_le _) h).elim
    | succ j =>
      intro lt
      simp only [sweep,Matrix.of_apply,if_pos (hm j),h1]
      rcases hr j with ⟨_,h⟩|h
      · rw [if_neg (fun hh => (not_le_of_gt lt) (h i hh)),
          if_neg (fun hh => (not_le_of_gt (Fin.succ_pos j)) (h 0 hh)),sub_self]
      · simp [h,lt.ne,Ne.symm j.succ_ne_zero]
  change (M S).det = (M S').det
  rw [aux S h,aux S' h']
  apply prod_congr rfl
  intro i _
  cases i using Fin.cases with
  | zero => simp [sweep,hs,h0]
  | succ j => simp only [sweep,Matrix.of_apply,hm,if_true,h1,(he j).1,(he j).2]

lemma extra_link {S S' : Columns k} {i : Labels k} {j : Fin k}
    (he : ∀ u, ∀ v : Fin k, (u ∈ S' v ↔ u ∈ S v ∨ (u=i ∧ v=j))) (π : Order k) :
    wire S' π = wire S π ⊔ link (a k i) (t k j) := by
  have sides_iff (x y) : sides S' x y ↔ sides S x y ∨ (x=a k i ∧ y=t k j) := by
    constructor
    · rintro ⟨v,hy,hx|⟨u,hu,hu'⟩⟩
      · exact .inl ⟨v,hy,.inl hx⟩
      rcases (he _ _).mp hu with h|⟨rfl,rfl⟩
      · exact .inl ⟨v,hy,.inr ⟨u,h,hu'⟩⟩
      exact .inr ⟨hu',hy⟩
    · rintro (⟨v,hy,hx|⟨u,hu,hu'⟩⟩|⟨hx,hy⟩)
      · exact ⟨v,hy,.inl hx⟩
      · exact ⟨v,hy,.inr ⟨u,(he _ _).mpr (.inl hu),hu'⟩⟩
      exact ⟨j,hy,.inr ⟨i,(he _ _).mpr (.inr ⟨rfl,rfl⟩),hx⟩⟩
  have eq : fromRel (sides S') = fromRel (sides S) ⊔ link (a k i) (t k j) := by
    ext x y
    simp only [link,sup_adj,fromRel_adj,sides_iff]
    tauto
  unfold wire close design
  rw [eq,← sup_assoc, sup_right_comm]

#print axioms add_last
#print axioms extra_link
#print axioms same_det
end OMA.S_half_connected_spanning_subgraphs.Tune
