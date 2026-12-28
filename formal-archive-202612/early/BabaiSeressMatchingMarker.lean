import BabaiSeressMatchingAverage
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# 为非恒等幂保留一个循环

从对合 `t` 的支撑中选 `q` 对不交的点。把各对的左端点循环轮换，右端点
逐个固定。由此共轭后的对合与 `t` 相乘，在右端点上恰好施行同一个轮换。
只需规定 `2q` 个像，剩余各点可继续用于交替路的平均。
-/

namespace BabaiSeressMatchingMarker

open Equiv Equiv.Perm Finset Function BabaiSeressMatchingPaths BabaiSeressMatchingAverage
  BabaiSeressDiameterTransfer

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem disjoint_pairs (t : Perm X) (tt : t*t=1) {q : ℕ} (enough : 2*q ≤ t.support.card) :
    ∃ v : Tuple q X, ∀ i, t (v (.inl i)) = v (.inr i) := by
  classical
  let e := Fintype.equivFin X
  let A := univ.filter (fun x => e x < e (t x))
  have flip (x : X) : t (t x)=x := congrArg (fun f : Perm X => f x) tt
  have lt (x : A) : e x.val < e (t x.val) := (mem_filter.mp x.2).2
  have sub : t.support ⊆ A ∪ A.map t.toEmbedding := by
    intro x hx
    rcases lt_trichotomy (e x) (e (t x)) with less|eq|greater
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,less⟩)
    · exact (mem_support.mp hx (e.injective eq.symm)).elim
    · exact mem_union_right _ (mem_map.mpr ⟨t x, mem_filter.mpr ⟨mem_univ _, by simpa [flip]⟩, flip x⟩)
  have count := (card_le_card sub).trans (Finset.card_union_le ..)
  rw [card_map] at count
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin q) ≤ Fintype.card A by simp; omega)
  let v : Fin q ⊕ Fin q → X := Sum.elim (fun i => (l i).val) (fun i => t (l i).val)
  have dis (i j : Fin q) : (l i).val ≠ t (l j).val := by
    intro eq
    have first := lt (l i)
    rw [eq, flip] at first
    exact (lt (l j)).not_ge first.le
  have inj : Injective v := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (l.injective (Subtype.ext eq))
    · exact (dis i j eq).elim
    · exact (dis j i eq.symm).elim
    · exact congrArg Sum.inr (l.injective (Subtype.ext (t.injective eq)))
  exact ⟨⟨v,inj⟩,fun _ => rfl⟩

noncomputable def rotation (q : ℕ) : Perm (Fin q ⊕ Fin q) :=
  (finRotate q).sumCongr (1 : Perm (Fin q))

theorem short_marker {S : Set (alternatingGroup X)} (gen : Subgroup.closure S = ⊤)
    {q : ℕ} (room : 2*q+2 ≤ Fintype.card X) (v : Tuple q X) :
    ∃ h : alternatingGroup X, Short S (Fintype.card X^(2*q)) h ∧
      ∀ j, (h : Perm X) (v j) = v (rotation q j) := by
  obtain ⟨u,eu⟩ := tuple_transporter (by simpa [two_mul] using room) v ((rotation q).toEmbedding.trans v)
  obtain ⟨h,cost,hit⟩ := short_transporter gen v u
  have size : Fintype.card (Tuple q X) ≤ Fintype.card X^(2*q) := by
    simp only [Tuple, Fintype.card_embedding_eq, Fintype.card_sum, Fintype.card_fin, two_mul]
    exact Nat.descFactorial_le_pow .. 
  exact ⟨h, short_mono size cost, fun j => DFunLike.congr_fun (hit.trans eu) j⟩

omit [Fintype X] [DecidableEq X] in
theorem marker_survives_of_not_dvd {t h : Perm X} (tt : t*t=1) {E q : ℕ}
    (pos : 0<q) (survives : ¬q ∣ E) (v : Tuple q X) (pairs : ∀ i, t (v (.inl i))=v (.inr i))
    (mark : ∀ j, h (v j)=v (rotation q j)) : (t*(h*t*h⁻¹))^E ≠ 1 := by
  let : NeZero q := ⟨pos.ne'⟩
  let g := t*(h*t*h⁻¹)
  let R (i : Fin q) := v (.inr i)
  have right (i : Fin q) : g (R i) = R (finRotate _ i) := by
    have fixed : h (R i)=R i := mark (.inr i)
    have inv : h⁻¹ (R i)=R i := by
      apply h.injective
      exact (h.apply_symm_apply _).trans fixed.symm
    have swap : t (R i)=v (.inl i) := by
      change t (v (.inr i)) = _
      rw [← pairs, ← mul_apply, tt, one_apply]
    change t (h (t (h⁻¹ (R i)))) = _
    rw [inv,swap,mark]
    exact pairs _
  have walk (j : ℕ) : (g^j) (R 0)=R (Fin.ofNat q j) := by
    induction j with
    | zero => simp only [pow_zero, one_apply]; rfl
    | succ j ih =>
      rw [pow_succ', mul_apply, ih, right, finRotate_apply]
      apply congrArg R
      apply Fin.ext
      exact (Nat.add_mod j 1 q).symm
  intro eq
  change g^E=1 at eq
  have back := walk E
  rw [eq,one_apply] at back
  have final := Sum.inr.inj (v.injective back)
  exact survives (Nat.dvd_of_mod_eq_zero (congrArg Fin.val final.symm))

omit [Fintype X] [DecidableEq X] in
theorem marker_survives {t h : Perm X} (tt : t*t=1) {E : ℕ} (positive : 0<E)
    (v : Tuple (E+1) X) (pairs : ∀ i, t (v (.inl i))=v (.inr i))
    (mark : ∀ j, h (v j)=v (rotation (E+1) j)) : (t*(h*t*h⁻¹))^E ≠ 1 :=
  marker_survives_of_not_dvd tt (by omega)
    (fun h => (Nat.not_succ_le_self E) (Nat.le_of_dvd positive h)) v pairs mark

end BabaiSeressMatchingMarker

#print axioms BabaiSeressMatchingMarker.marker_survives
