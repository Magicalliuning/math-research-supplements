import TernaryWindow

namespace HalfRuns
/-!
A three-block congruence incompatibility. The input is purely arithmetic in
A,B,C. The short-tail case reads only 5,4,5 low trits of the three blocks.
-/

namespace Coupled

def Three (m A B C : ℕ) : Prop :=
  2*B^2+25*A ≡ 4*A*B+48*A^2 [MOD m] ∧
  8*C+1 ≡ 12*B+96*A [MOD m]

theorem suffix {s r A : ℕ} (hm : MirrorDigits (s+r) A) :
    MirrorDigits r (A/3^s) := by
  intro t ht
  exact block_small (s:=s) (r:=t) hm (by omega)

theorem two {A : ℕ} (hm : MirrorDigits 2 A) :
    A%9=0 ∨ A%9=1 ∨ A%9=3 ∨ A%9=4 := by
  have h := hm 2 le_rfl
  have h1 := hm 1 (by decide)
  norm_num at h h1
  omega

theorem three {A : ℕ} (hm : MirrorDigits 3 A) :
    A%27=0 ∨ A%27=1 ∨ A%27=3 ∨ A%27=4 ∨ A%27=9 ∨ A%27=10 ∨ A%27=12 ∨ A%27=13 := by
  have h := hm 3 le_rfl
  have h1 := hm 2 (by decide)
  have h2 := hm 1 (by decide)
  norm_num at h h1 h2
  omega

theorem cancel_blocks {u b q K : ℕ} (hq : 0 < q)
    (h : 2*(q*b)^2+25*(q^2*u) ≡ 4*(q^2*u)*(q*b)+48*(q^2*u)^2 [MOD q^2*K]) :
    2*b^2+25*u ≡ 4*q*u*b+48*q^2*u^2 [MOD K] := by
  rw [show 2*(q*b)^2+25*(q^2*u)=q^2*(2*b^2+25*u) by ring,
      show 4*(q^2*u)*(q*b)+48*(q^2*u)^2=q^2*(4*q*u*b+48*q^2*u^2) by ring] at h
  rw [Nat.modEq_iff_dvd] at h ⊢
  rw [Nat.cast_mul,Nat.cast_mul (q^2),Nat.cast_mul (q^2),← mul_sub] at h
  exact (mul_dvd_mul_iff_left (show ((q^2:ℕ):ℤ) ≠ 0 by positivity)).mp h

theorem short_choices {u b : ℕ} (hu : MirrorDigits 3 u) (hb : MirrorDigits 3 b)
    (hc : ¬3 ∣ u)
    (hr : 2*b^2+25*u ≡ 4*3*u*b+48*3^2*u^2 [MOD 27]) :
    (u%27=4 ∧ b%27=1) ∨ (u%27=10 ∧ b%27=13) := by
  have h1 : u%27 ≡ u [MOD 27] := Nat.mod_mod _ _
  have h2 : b%27 ≡ b [MOD 27] := Nat.mod_mod _ _
  have h3 := (((h2.pow 2).mul_left 2).add (h1.mul_left 25)).trans hr
  have h4 := (((h1.mul_left (4*3)).mul h2).add ((h1.pow 2).mul_left (48*3^2)))
  have h5 := h3.trans h4.symm
  have h6 : u%27=1 ∨ u%27=4 ∨ u%27=10 ∨ u%27=13 := by have := three hu; omega
  have h7 := three hb
  clear h1 h2 h3 h4 hr hu hb hc
  rcases h6 with hu|hu|hu|hu <;> rcases h7 with hb|hb|hb|hb|hb|hb|hb|hb <;>
    rw [hu,hb] at h5 ⊢ <;> revert h5 <;> decide

theorem short_tail {u b C : ℕ} (hu : ¬3 ∣ u) (ha : MirrorDigits 5 (9*u))
    (hb : MirrorDigits 4 (3*b)) (hc : 2*(C%243)<243+24)
    (h : Three 243 (9*u) (3*b) C) : False := by
  have hma := suffix (s:=2) (r:=3) ha
  have hmb := suffix (s:=1) (r:=3) hb
  rw [show 3^2=9 by decide,Nat.mul_div_cancel_left _ (by decide : 0<9)] at hma
  rw [pow_one,Nat.mul_div_cancel_left _ (by decide : 0<3)] at hmb
  have hr := cancel_blocks (q:=3) (K:=27) (u:=u) (b:=b) (by decide) h.1
  have hv : (8*C+1)%243=(12*(3*b)+96*(9*u))%243 := h.2
  rcases short_choices hma hmb hu hr with ⟨_,_⟩|⟨_,_⟩ <;> omega

theorem long_choices {u b q : ℕ} (hq : 9 ∣ q)
    (hu : MirrorDigits 2 u) (hb : MirrorDigits 2 b) (hc : ¬3 ∣ u)
    (hr : 2*b^2+25*u ≡ 4*q*u*b+48*q^2*u^2 [MOD 9]) :
    u%9=1 ∧ b%9=1 := by
  have hh : 9 ∣ 4*q*u*b+48*q^2*u^2 := by
    have hd := dvd_mul_of_dvd_right hq 4
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq.trans (dvd_pow_self q (by decide : 2≠0))) _) _)
  have h1 : u%9 ≡ u [MOD 9] := Nat.mod_mod _ _
  have h2 : b%9 ≡ b [MOD 9] := Nat.mod_mod _ _
  have h3 := (((h2.pow 2).mul_left 2).add (h1.mul_left 25)).trans
    (hr.trans (Nat.modEq_zero_iff_dvd.mpr hh))
  have h4 : u%9=1 ∨ u%9=4 := by have := two hu; omega
  have h5 := two hb
  clear h1 h2 hr hu hb hc
  rcases h4 with hu|hu <;> rcases h5 with hb|hb|hb|hb <;>
    rw [hu,hb] at h3 ⊢ <;> revert h3 <;> decide

theorem ternary_parity (v : ℕ) : 3^v%8=1 ∨ 3^v%8=3 := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

theorem long_cut {q C : ℕ} (h0 : 9 ≤ q) (hq : q%8=1 ∨ q%8=3)
    (hc : 2*(C%(27*q)) < 27*q+24)
    (he : 8*C+1 ≡ 12*q [MOD 27*q]) : False := by
  let v := C%(27*q)
  have h1 : v ≡ C [MOD 27*q] := Nat.mod_mod _ _
  have h2 := ((h1.mul_left 8).add_right 1).trans he
  have h3 : (8*v+1)%(27*q) = 12*q := Eq.trans h2 (Nat.mod_eq_of_lt (by omega))
  let k := (8*v+1)/(27*q)
  have h4 : 12*q+27*q*k=8*v+1 := by
    have h5 := Nat.mod_add_div (8*v+1) (27*q)
    rw [h3] at h5
    exact h5
  have h5 : k<4 := by
    by_contra! hk
    have hd := Nat.mul_le_mul_left (27*q) (show 4 ≤ k from hk)
    change 2*v < 27*q+24 at hc
    omega
  interval_cases k <;> omega

end Coupled
namespace Coupled

theorem Three.reduce {m d A B C : ℕ} (h : Three m A B C) (hd : d∣m) :
    Three d A B C := ⟨h.1.of_dvd hd,h.2.of_dvd hd⟩

theorem Three.second_dvd {v m A B C : ℕ} (h : Three m A B C)
    (hm : (3^v)^2 ∣ m) (ha : (3^v)^2 ∣ A) : 3^v ∣ B := by
  let z := (3^v)^2
  have h1 : z ∣ 4*A*B+48*A^2 :=
    dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _)
      (dvd_mul_of_dvd_right (ha.trans (dvd_pow_self _ (by decide : 2≠0))) _)
  have h2 : z ∣ 2*B^2+25*A := Nat.modEq_zero_iff_dvd.mp
    ((h.1.of_dvd hm).trans (Nat.modEq_zero_iff_dvd.mpr h1))
  have h3 : z ∣ 2*B^2 := (Nat.dvd_add_left (dvd_mul_of_dvd_right ha 25)).mp h2
  have h4 : z.Coprime 2 := ((show Nat.Coprime 3 2 by decide).pow_left v).pow_left 2
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (h4.dvd_of_dvd_mul_left h3)

theorem long_tail {v u b C : ℕ} (hv : 2 ≤ v) (hu : ¬3 ∣ u)
    (ha : MirrorDigits 2 u) (hb : MirrorDigits 2 b)
    (hc : 2*(C%3^(v+3))<3^(v+3)+24)
    (hr : Three (3^(2*v+2)) ((3^v)^2*u) (3^v*b) C) : False := by
  let q := 3^v
  have hq : 9 ∣ q := pow_dvd_pow 3 hv
  have hmod : 3^(2*v+2) = q^2*9 := by
    dsimp [q]
    rw [pow_add,mul_comm 2 v,pow_mul]
    rfl
  rw [hmod] at hr
  have hk := cancel_blocks (q:=q) (K:=9) (by dsimp [q]; positivity) hr.1
  have hbb := (long_choices hq ha hb hu hk).2
  have hs : 27*q ∣ q^2*9 := by
    rw [show q^2*9=9*q*q by ring]
    exact mul_dvd_mul (by omega : 27 ∣ 9*q) (dvd_refl _)
  have h1 : 12*(q*b)+96*(q^2*u) ≡ 12*q [MOD 27*q] := by
    have h9 : 9 ∣ b-1 := by omega
    obtain ⟨a,ha9⟩ := h9
    obtain ⟨d,hd⟩ := hq
    have ha' : (b:ℤ)-1=9*(a:ℤ) := by omega
    have hd' : (q:ℤ)=9*(d:ℤ) := by omega
    rw [Nat.modEq_iff_dvd]
    push_cast
    refine ⟨-4*(a:ℤ)-32*d*u,?_⟩
    linear_combination -12*(q:ℤ)*ha' - 96*(q:ℤ)*u*hd'
  rw [pow_add,mul_comm (3^v)] at hc
  exact long_cut (q:=q) (Nat.pow_le_pow_right (by decide : 0<3) hv) (ternary_parity v) hc
    ((hr.2.of_dvd hs).trans h1)

/-- No full-order assumption, fixed locations, or equal spacing is needed. -/
theorem forbidden {n v u B C : ℕ} (hv : 1 ≤ v) (hn : 5 ≤ n) (hvn : 2*v+2 ≤ n)
    (hu : ¬3 ∣ u)
    (ha : MirrorDigits n ((3^v)^2*u)) (hb : MirrorDigits n B) (hc : ∀ t ≤ n, 2*(C%3^t)<3^t+24)
    (hr : Three (3^n) ((3^v)^2*u) B C) : False := by
  have hm : (3^v)^2 ∣ 3^n := by rw [← pow_mul]; exact pow_dvd_pow 3 (by omega)
  obtain ⟨b,rfl⟩ := hr.second_dvd hm (dvd_mul_right _ _)
  by_cases he : v=1
  · subst v
    exact short_tail hu (fun t ht => ha t (by omega)) (fun t ht => hb t (by omega))
      (hc 5 hn) (hr.reduce (pow_dvd_pow 3 hn))
  · have hv2 : 2 ≤ v := by omega
    have ha' : MirrorDigits 2 u := by
      have h := suffix (s:=2*v) (r:=2) (A:=(3^v)^2*u) (fun t ht => ha t (by omega))
      rw [mul_comm 2 v,pow_mul,Nat.mul_div_cancel_left _ (by positivity)] at h
      exact h
    have hb' : MirrorDigits 2 b := by
      have h := suffix (s:=v) (r:=2) (A:=3^v*b) (fun t ht => hb t (by omega))
      rw [Nat.mul_div_cancel_left _ (by positivity)] at h
      exact h
    exact long_tail hv2 hu ha' hb' (hc (v+3) (by omega)) (hr.reduce (pow_dvd_pow 3 hvn))

theorem mirror_block {n X L s : ℕ} (h : MirrorDigits L X) (hs : s+n ≤ L) :
    MirrorDigits n (block X s n) := by
  intro t ht
  unfold block
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 ht)]
  exact block_small (s:=s) (r:=t) h (by omega)

theorem three_blocks_first {n v u s t r L x y : ℕ}
    (hw : SFAWindow L x y) (hv : 1 ≤ v) (hn : 5 ≤ n) (hvn : 2*v+2 ≤ n)
    (hu : ¬3 ∣ u) (hs : s+n≤L) (ht : t+n≤L) (hr : r+n≤L)
    (ha : block (x^2) s n = (3^v)^2*u)
    (he : Three (3^n) (block (x^2) s n) (block (x^2) t n) (block (x^2) r n)) :
    SFAFirst L (x^2) := by
  apply window_first hw
  intro hm
  have h1 := mirror_block hm hs
  rw [ha] at h1 he
  exact forbidden hv hn hvn hu h1 (mirror_block hm ht) (fun i hi => by have := mirror_block hm hr i hi; omega) he

theorem shifted {n v u B C d : ℕ} (hv : 1 ≤ v) (hn : 5 ≤ n) (hvn : 2*v+2 ≤ n)
    (hu : ¬3 ∣ u) (hd : d ≤ 12)
    (ha : MirrorDigits n ((3^v)^2*u)) (hb : MirrorDigits n B) (hc : MirrorDigits n C)
    (hr : Three (3^n) ((3^v)^2*u) B (C+d)) : False := by
  refine forbidden hv hn hvn hu ha hb ?_ hr
  intro t ht
  have h1 := hc t ht
  rw [Nat.add_mod]
  have h2 := Nat.mod_le (C%3^t+d%3^t) (3^t)
  have h3 := Nat.mod_le d (3^t)
  omega

end Coupled
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Coupled.suffix
#print axioms HalfRuns.Coupled.two
#print axioms HalfRuns.Coupled.three
#print axioms HalfRuns.Coupled.cancel_blocks
#print axioms HalfRuns.Coupled.short_choices
#print axioms HalfRuns.Coupled.short_tail
#print axioms HalfRuns.Coupled.long_choices
#print axioms HalfRuns.Coupled.ternary_parity
#print axioms HalfRuns.Coupled.long_cut
#print axioms HalfRuns.Coupled.Three.reduce
#print axioms HalfRuns.Coupled.Three.second_dvd
#print axioms HalfRuns.Coupled.long_tail
#print axioms HalfRuns.Coupled.forbidden
#print axioms HalfRuns.Coupled.mirror_block
#print axioms HalfRuns.Coupled.three_blocks_first
#print axioms HalfRuns.Coupled.shifted
