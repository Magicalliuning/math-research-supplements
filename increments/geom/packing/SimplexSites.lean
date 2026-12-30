import TableCaps

/-! The number of extra lattice sites around a simplex is controlled
by one thin strip, after translating the entire neighbourhood. -/
noncomputable section
open Finset
namespace Wang.Grid

def points (d R : ℕ) : Finset (Site d) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (0:ℤ) (R:ℤ)).filter fun x => ∑ i, x i ≤ (R:ℤ)

variable {d R U : ℕ} {x : Site d}

lemma mem_points : x ∈ points d R ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ (R:ℤ) := by
  rw [points,Finset.mem_filter,Fintype.mem_piFinset]
  refine ⟨fun h => ⟨fun i => (Finset.mem_Icc.mp (h.1 i)).1,h.2⟩, fun h => ⟨fun i => ?_,h.2⟩⟩
  exact Finset.mem_Icc.mpr ⟨h.1 i,
    (Finset.single_le_sum (f := x) (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2⟩

lemma points_nonempty (d R : ℕ) : (points d R).Nonempty :=
  ⟨0,mem_points.mpr ⟨fun _ => le_rfl,by simp⟩⟩

lemma points_rounded (d R : ℕ) : Rounded (points d R) := by
  intro x hx y hy
  obtain ⟨hx,hX⟩ := mem_points.mp hx
  obtain ⟨hy,hY⟩ := mem_points.mp hy
  let z : Site d := fun j => (x j + y j)/2
  have hh : 2 * ∑ i, z i ≤ ∑ i, x i + ∑ i, y i := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by unfold z; omega
  refine ⟨z,mem_points.mpr ⟨fun i => ?_,by omega⟩,fun i => ?_⟩
  · unfold z
    have := hx i
    have := hy i
    omega
  · rw [abs_le]
    unfold z
    omega

def radius (d : ℕ) := Nat.clog 2 (d+1)+1

lemma points_bounds (h : x ∈ nearLog (points d R)) :
    (∀ i, -(radius d:ℤ) ≤ x i) ∧ ∑ i, x i ≤ (R:ℤ) + d*(radius d:ℤ) := by
  obtain ⟨a,ha,he⟩ := nearLog_iff.mp h
  obtain ⟨ha,hu⟩ := mem_points.mp ha
  have hh (i) := abs_le.mp (he i)
  constructor
  · intro i
    have := hh i
    have := ha i
    unfold radius
    omega
  have hd : ∑ i, x i ≤ ∑ i, (a i + (radius d:ℤ)) := by
    apply Finset.sum_le_sum
    intro i _
    have := hh i
    unfold radius
    omega
  rw [Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at hd
  exact hd.trans (add_le_add hu le_rfl)

lemma points_translate (d R : ℕ) :
    (nearLog (points d R)).card ≤ (points d (R+2*d*radius d)).card := by
  let f (x : Site d) : Site d := fun i => x i + radius d
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hl,hu⟩ := points_bounds hx
    apply mem_points.mpr
    constructor
    · exact fun i => by unfold f; linarith [hl i]
    unfold f
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linarith
  intro x _ y _ he
  exact funext fun i => add_right_cancel (congrFun he i)

lemma strip_bound (d R U : ℕ) (h : R ≤ U) :
    (points (d+1) U).card ≤ (points (d+1) R).card + (U-R)*(U+1)^d := by
  let p := points (d+1) R
  let q := points (d+1) U
  have hpq : p ⊆ q := by
    intro x hx
    obtain ⟨hn,he⟩ := mem_points.mp hx
    exact mem_points.mpr ⟨hn,he.trans (by exact_mod_cast h)⟩
  let S := Finset.Ioc (R:ℤ) U
  let T : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (0:ℤ) U
  let f (x : Site (d+1)) := (∑ i, x i, fun i : Fin d => x i.succ)
  have he : (q \ p).card ≤ (S ×ˢ T).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hq,hp⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hn,hu⟩ := mem_points.mp hq
      have hl : (R:ℤ) < ∑ i, x i := lt_of_not_ge fun ht => hp (mem_points.mpr ⟨hn,ht⟩)
      refine Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hl,hu⟩,Fintype.mem_piFinset.mpr ?_⟩
      intro i
      exact Finset.mem_Icc.mpr ⟨hn i.succ,(Finset.single_le_sum (f := x)
        (fun j _ => hn j) (Finset.mem_univ i.succ)).trans hu⟩
    intro x _ y _ he
    have h₁ : ∑ i, x i = ∑ i, y i := congrArg Prod.fst he
    have h₂ (i : Fin d) : x i.succ = y i.succ := congrFun (congrArg Prod.snd he) i
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at h₁
    simp only [h₂] at h₁
    funext i
    exact Fin.cases (add_right_cancel h₁) h₂ i
  have hs : S.card = U-R := by unfold S; rw [Int.card_Ioc]; omega
  have ht : T.card = (U+1)^d := by
    unfold T
    rw [Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
  rw [Finset.card_product,hs,ht] at he
  have := Finset.card_sdiff_add_card_eq_card hpq
  change q.card ≤ p.card + _
  omega

theorem points_excess (hd : 0 < d) (R : ℕ) :
    (nearLog (points d R)).card ≤
      (points d R).card + (2*d*radius d)*(R+2*d*radius d+1)^(d-1) := by
  cases d with
  | zero => omega
  | succ j =>
    refine (points_translate _ _).trans ?_
    simpa only [Nat.add_sub_cancel_left,Nat.add_sub_cancel,Nat.succ_sub_one] using
      strip_bound j R (R+2*(j+1)*radius (j+1)) (by omega)

end Wang.Grid
