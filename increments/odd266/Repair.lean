import ResidueCount

/-!
# Repairing the possible one-unit discrepancies after cutting both blocks
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).

When the two blocks are shortened, the quotient of their sum is
one of the sum of their quotients or a neighbor. A two-bit tag
suffices to recover the original pair from the repaired words.
-/

namespace Odd266.Reflect
open OMA.S_oeis_a266191 OMA.R_oeis_a266191_R2

def undo (t x y : ℕ) : ℕ × ℕ :=
  if t = 0 then (x,y) else if t = 1 then (x+1,y)
  else if t = 2 then (x,y+1) else (x/2,y/2)

lemma restore_overflow {L k s : ℕ} (hL : L = 2^(k+3)) (hs : 2*s < 3*L)
    (h : IsFibbinary (s%L)) : IsFibbinary s := by
  by_cases he : s < L
  · rwa [Nat.mod_eq_of_lt he] at h
  have h1 : L = 2^(k+2)*2 := hL.trans (pow_succ _ _)
  have hb : s-L < 2^(k+2) := by omega
  rw [Nat.mod_eq_sub_mod (by omega : L ≤ s),Nat.mod_eq_of_lt (by omega)] at h
  have ht := (blocks (n := k+2) 1 (b := s-L) (by omega)).mpr ⟨h,one_fib,.inl hb⟩
  change IsFibbinary (s-L + 2^(k+3)*1) at ht
  rwa [← hL,mul_one,Nat.sub_add_cancel (by omega)] at ht

lemma repair {L k X Y q : ℕ} (hL : L = 2^(k+3)) (fx : IsFibbinary X) (fy : IsFibbinary Y)
    (hr : IsFibbinary (q%L)) (ha : X+Y ≤ q+1) (hb : q ≤ X+Y+1)
    (he : q = X+Y+1 → X%2 = 0 ∧ Y%2 = 0) :
    ∃ x y t : ℕ, IsFibbinary x ∧ IsFibbinary y ∧ IsFibbinary (y+x) ∧
      y+x < 4*L ∧ t < 4 ∧ undo t x y = (X%L,Y%L) := by
  let x := X%L
  let y := Y%L
  have hl : 8 ≤ L := by rw [hL]; exact Nat.pow_le_pow_right (n := 2) (i := 3) (by decide) (by omega)
  have hp : 0 < L := by omega
  have h4 : 4 ∣ L := by
    rw [hL,show k+3 = 2+(k+1) by omega,pow_add]
    exact dvd_mul_right _ _
  have hx : IsFibbinary x := by unfold x;rw [hL];exact truncate _ _ fx
  have hy : IsFibbinary y := by unfold y;rw [hL];exact truncate _ _ fy
  have hxl : 3*x < 2*L := by
    have h' : x < L := Nat.mod_lt _ hp
    rw [hL] at h' ⊢; exact leading _ _ h' hx
  have hyl : 3*y < 2*L := by
    have h' : y < L := Nat.mod_lt _ hp
    rw [hL] at h' ⊢; exact leading _ _ h' hy
  have eq : (x+y)%L = (X+Y)%L := (Nat.add_mod X Y L).symm
  change ∃ a b t : ℕ, IsFibbinary a ∧ IsFibbinary b ∧ IsFibbinary (b+a) ∧
      b+a < 4*L ∧ t < 4 ∧ undo t a b = (x,y)
  rcases lt_trichotomy q (X+Y) with h|h|h
  · have hq : X+Y = q+1 := by omega
    have hmod : (x+y)%4 = (q+1)%4 := by
      rw [← Nat.mod_mod_of_dvd _ h4,eq,hq,Nat.mod_mod_of_dvd _ h4]
    have hn := no_three hr
    rw [Nat.mod_mod_of_dvd _ h4] at hn
    have pos : 1 ≤ x+y := by omega
    have hs : IsFibbinary (x+y-1) := by
      apply restore_overflow hL (by omega)
      have hcancel : x+y-1 ≡ q [MOD L] :=
        Nat.ModEq.add_right_cancel' 1 (by rw [Nat.sub_add_cancel pos];exact (eq.trans (by rw [hq])))
      rwa [show (x+y-1)%L = q%L from hcancel]
    by_cases hx0 : x%4 = 0
    · have hy0 : y%4 ≠ 0 := by omega
      have hy' : IsFibbinary (y-1) :=
        predecessor (by rwa [Nat.sub_add_cancel (by omega)]) (by omega)
      refine ⟨x,y-1,2,hx,hy',?_,by omega,by decide,?_⟩
      · rwa [show y-1+x = x+y-1 by omega]
      · simp [undo,Nat.sub_add_cancel (by omega : 1 ≤ y)]
    · have hx' : IsFibbinary (x-1) :=
        predecessor (by rwa [Nat.sub_add_cancel (by omega)]) (by omega)
      refine ⟨x-1,y,1,hx',hy,?_,by omega,by decide,?_⟩
      · rwa [show y+(x-1) = x+y-1 by omega]
      · simp [undo,Nat.sub_add_cancel (by omega : 1 ≤ x)]
  · refine ⟨x,y,0,hx,hy,?_,by omega,by decide,rfl⟩
    rw [add_comm]
    exact restore_overflow hL (by omega) (by rwa [eq,← h])
  · have hq : q = X+Y+1 := by omega
    have h2 : 2 ∣ L := dvd_trans (by decide : 2 ∣ 4) h4
    have hx0 : x%2 = 0 := by unfold x;rw [Nat.mod_mod_of_dvd _ h2];exact (he hq).1
    have hy0 : y%2 = 0 := by unfold y;rw [Nat.mod_mod_of_dvd _ h2];exact (he hq).2
    have hs : IsFibbinary (x+y+1) := by
      apply restore_overflow hL (by omega)
      have h1 : x+y+1 ≡ q [MOD L] := by
        rw [hq]
        exact Nat.ModEq.add_right 1 (show x+y ≡ X+Y [MOD L] from eq)
      rwa [show (x+y+1)%L = q%L from h1]
    refine ⟨2*x+1,2*y+1,3,append_unit hx hx0,append_unit hy hy0,?_,by omega,by decide,?_⟩
    · rw [show 2*y+1+(2*x+1) = 2*(x+y+1) by ring]
      exact fibbinary_double hs
    · change ((2*x+1)/2,(2*y+1)/2) = (x,y)
      exact Prod.ext (show (2*x+1)/2 = x by omega) (show (2*y+1)/2 = y by omega)

end Odd266.Reflect
