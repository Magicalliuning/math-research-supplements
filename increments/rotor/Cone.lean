import WorkCheck

/-!
Upper support of all compact signed balance solutions, without a forest
or a chronology. This extends the southeast property of @kamn for the
actual walk (A402155Work.southeast in the proof of R1.H3).
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorCone
open Finset RotorCycles OMA.S_oeis_a402155
open RotorDual (Pt)
variable {n : ℕ} {z : ZTable}

lemma super (hz : Balanced n z) (x y : ℤ) (h : 1 ≤ y) : ZA z x y ≤ z (x,y) := by
  have b := hz.2.2 x y h
  unfold injection at b
  split at b <;> omega

theorem nonnegative (hz : Balanced n z) (v : Pt) : 0 ≤ z v := by
  by_contra! hv
  obtain ⟨S,hS⟩ := hz.1
  obtain ⟨w,hw,hmin⟩ := exists_min_image S z ⟨v,hS v hv.ne⟩
  have hn := (hmin _ (hS v hv.ne)).trans_lt hv
  have lo (u : Pt) : z w ≤ z u := by
    by_cases hu : z u = 0
    · omega
    exact hmin _ (hS _ hu)
  let Q := S.filter (fun u => z u = z w)
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := exists_max_image Q (weight (z w))
    ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  have e := (mem_filter.mp hxy).2
  have hy : 1 ≤ y := by
    by_contra! a
    have := hz.2.1 (x,y) (show y ≤ 0 by omega)
    omega
  obtain ⟨u,q,h⟩ := advance z _ lo x y e (super hz x y hy)
  exact (hmax u (mem_filter.mpr ⟨hS u (by omega),q⟩)).not_gt h

lemma lower (hz : Balanced n z) (x y : ℤ) (h : 1 ≤ y) :
    (z (x,y+1)+3)/4 + (z (x-1,y)+2)/4 ≤ z (x,y) := by
  have a := super hz x y h
  unfold ZA at a
  have b := nonnegative hz (x,y-1)
  have c := nonnegative hz (x+1,y)
  omega

lemma down (hz : Balanced n z) {x a b : ℤ} (ha : 1 ≤ a) (le : a ≤ b)
    (h : 0 < z (x,b)) : 0 < z (x,a) := by
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr le)
  obtain rfl : b = a + (k:ℤ) := by omega
  clear hk le
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    rw [Nat.cast_succ,← add_assoc] at h
    have l := lower hz x (a+k) (by omega)
    have := nonnegative hz (x-1,a+k)
    omega

lemma east_forced (hz : Balanced n z) {x y : ℤ} (hy : 1 ≤ y) (h : 2 ≤ z (x,y)) :
    0 < z (x+1,y) := by
  have t := lower hz (x+1) y hy
  rw [add_sub_cancel_right] at t
  have := nonnegative hz (x+1,y+1)
  omega

lemma floor_iff (hz : Balanced n z) (x : ℤ) : 0 < z (x,1) ↔ 0 < c n x := by
  have := boundary_count hz x
  omega

/-- At a positive maximum, one specified predecessor has equal value.
The down hypothesis may be replaced by at most two on the row below. -/
lemma max_step (m a b c d : ℤ) (hm : 0 < m) (ha : a ≤ m) (hb : b ≤ m)
    (hc : c ≤ m ∨ c ≤ 2) (hd : d ≤ m)
    (e : m = (a+3)/4 + (b+2)/4 + (c+1)/4 + d/4) :
    (m%4=1 ∧ a=m) ∨ (m%4=2 ∧ b=m) ∨ (m%4=3 ∧ c=m) ∨ (m%4=0 ∧ d=m) := by
  have j : (m+3)/4 + (m+2)/4 + (m+1)/4 + m/4 = m := by omega
  have ka : (a+3)/4 ≤ (m+3)/4 := by omega
  have kb : (b+2)/4 ≤ (m+2)/4 := by omega
  have kc : (c+1)/4 ≤ (m+1)/4 := by omega
  have kd : d/4 ≤ m/4 := by omega
  by_cases a1 : m%4=1
  · exact Or.inl ⟨a1,by omega⟩
  by_cases a2 : m%4=2
  · exact Or.inr (Or.inl ⟨a2,by omega⟩)
  by_cases a3 : m%4=3
  · exact Or.inr (Or.inr (Or.inl ⟨a3,by omega⟩))
  exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))

def lead (m : ℤ) (p : Pt) : ℤ :=
  if m%4=1 then p.2 else if m%4=2 then -p.1 else if m%4=3 then -p.2 else p.1

/-- The occupied connected row segment ending at x is fed from below.
The proof uses only the signed balance equations and finite support. -/
theorem supply (hz : Balanced n z) {x y : ℤ} (hy : 2 ≤ y)
    (atx : 0 < z (x,y)) (off : z (x+1,y) = 0) :
    ∃ i : ℤ, i ≤ x ∧ 3 ≤ z (i,y-1) ∧ ∀ j : ℤ, i ≤ j → j ≤ x → 0 < z (j,y) := by
  classical
  by_contra bad
  let P (p : Pt) := y ≤ p.2 ∧ p.1 ≤ x ∧ ∀ j : ℤ, p.1 ≤ j → j ≤ x → 0 < z (j,y)
  obtain ⟨S,hS⟩ := hz.1
  let T := S.filter P
  have yes : (x,y) ∈ T := by
    refine mem_filter.mpr ⟨hS _ atx.ne',le_rfl,le_rfl,fun j a b => ?_⟩
    rw [le_antisymm b a];exact atx
  obtain ⟨w,hw,greatest⟩ := exists_max_image T z ⟨(x,y),yes⟩
  let m := z w
  have hm : 0 < m := atx.trans_le (greatest _ yes)
  let U := T.filter (fun p => z p=m)
  have um : w ∈ U := by
    exact mem_filter.mpr ⟨hw,rfl⟩
  obtain ⟨⟨i,k⟩,v,far⟩ := exists_max_image U (lead m) ⟨w,um⟩
  obtain ⟨q,eq⟩ := mem_filter.mp v
  obtain ⟨yk,ix,seg⟩ := (mem_filter.mp q).2
  change y ≤ k at yk
  change i ≤ x at ix
  change ∀ j : ℤ, i ≤ j → j ≤ x → 0 < z (j,y) at seg
  have high {p : Pt} (h : P p) : z p ≤ m := by
    by_cases zero : z p=0
    · omega
    exact greatest _ (mem_filter.mpr ⟨hS _ zero,h⟩)
  have vert : P (i,k+1) := ⟨by dsimp;omega,ix,seg⟩
  have left : 0 < z (i-1,k) → P (i-1,k) := by
    intro pos
    refine ⟨yk,by dsimp;omega,fun j a c => ?_⟩
    by_cases h : j=i-1
    · rw [h]
      exact down hz (by omega) yk pos
    · exact seg j (by change i-1 ≤ j at a;omega) c
  have right : 0 < z (i+1,k) → P (i+1,k) := by
    intro pos
    have lt : i < x := by
      by_contra! e
      have g := down hz (show 1 ≤ y by omega) yk pos
      rw [le_antisymm ix e,off] at g
      omega
    exact ⟨yk,by dsimp;omega,fun j a c => seg j (by change i+1 ≤ j at a;omega) c⟩
  have south : 3 ≤ z (i,k-1) → P (i,k-1) := by
    intro ge
    have le : y < k := by
      by_contra! t
      rw [le_antisymm t yk] at ge
      exact bad ⟨i,ix,ge,seg⟩
    exact ⟨by dsimp;omega,ix,seg⟩
  have b : z (i-1,k) ≤ m := by
    by_cases e : 0 < z (i-1,k)
    · exact high (left e)
    · omega
  have c : z (i,k-1) ≤ m ∨ z (i,k-1) ≤ 2 := by
    by_cases e : 3 ≤ z (i,k-1)
    · exact Or.inl (high (south e))
    · omega
  have d : z (i+1,k) ≤ m := by
    by_cases e : 0 < z (i+1,k)
    · exact high (right e)
    · omega
  have bal : m = ZA z i k := by
    have e := hz.2.2 i k (by omega)
    rw [injection,if_neg (by simp;omega),zero_add,eq] at e
    exact e
  have no (p : Pt) (h : P p) (e : z p=m) (g : lead m (i,k) < lead m p) : False :=
    (far p (mem_filter.mpr ⟨mem_filter.mpr ⟨hS _ (by omega),h⟩,e⟩)).not_gt g
  rcases max_step _ _ _ _ _ hm (high vert) b c d bal with ⟨r,e⟩|⟨r,e⟩|⟨r,e⟩|⟨r,e⟩
  · exact no _ vert e (by simp [lead,r])
  · exact no _ (left (by omega)) e (by simp [lead,r])
  · exact no _ (south (by omega)) e (by simp [lead,r])
  · exact no _ (right (by omega)) e (by simp [lead,r])

theorem southeast (hz : Balanced n z) {x y : ℤ} (hy : 2 ≤ y)
    (a : 0 < z (x,y)) : 0 < z (x+1,y-1) := by
  by_cases e : z (x+1,y)=0
  · obtain ⟨i,le,ge,seg⟩ := supply hz hy a e
    have push (j : ℤ) (hj : i ≤ j) (jx : j ≤ x) : 2 ≤ z (j,y-1) := by
      obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hj)
      obtain rfl : j=i+(k:ℤ) := by omega
      clear hk hj
      induction k with
      | zero => simpa using (show 2 ≤ z (i,y-1) by omega)
      | succ k ih =>
        rw [Nat.cast_succ,← add_assoc] at jx ⊢
        have b := ih (by omega)
        have c := seg (i+k+1) (by omega) jx
        have d := lower hz (i+k+1) (y-1) (by omega)
        rw [sub_add_cancel,add_sub_cancel_right] at d
        omega
    exact east_forced hz (by omega) (push x le le_rfl)
  · have b := nonnegative hz (x+1,y)
    exact down hz (by omega) (by omega) (show 0 < z (x+1,y) by omega)

theorem footprint (hz : Balanced n z) {x y : ℤ} (hy : 1 ≤ y) (a : 0 < z (x,y)) :
    0 < c n x ∧ 0 < c n (x+y-1) := by
  refine ⟨(floor_iff hz x).mp (down hz le_rfl hy a),(floor_iff hz _).mp ?_⟩
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hy)
  obtain rfl : y=(k:ℤ)+1 := by omega
  clear hy hk
  induction k generalizing x with
  | zero => simpa using a
  | succ k ih =>
    have t := southeast hz (by omega) a
    rw [add_sub_cancel_right] at t
    rw [Nat.cast_succ] at t ⊢
    have u := ih t
    rw [show x + ((k:ℤ) + 1 + 1) - 1 = x+1+((k:ℤ)+1)-1 by omega]
    exact u

end RotorCone
end
#print axioms RotorCone.nonnegative
#print axioms RotorCone.supply
#print axioms RotorCone.southeast
#print axioms RotorCone.footprint
