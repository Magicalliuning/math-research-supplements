import BandPath

/-!
Increasing the width of a displacement matching by one arithmetic segment.
Written with OpenAI Codex.
-/
namespace DenewadePair

theorem widen {L b R a t : ℕ} {W : Bag} (h : Path L b W)
    (hR : 0 < R) (hb : b ≤ L) (hl : L ≤ R)
    (ha : 1 ≤ a) (hw : L ≤ a+t) (ht : b*L=R*t) :
    Path (R+a+t) R (W + alt (a+1) R) := by
  obtain ⟨z,hz⟩ := h
  have h1 := shift_run hz (R-b)
  rw [Nat.add_zero,Nat.sub_add_cancel (hb.trans hl)] at h1
  have h2 := leftMatch (r := a-1) hR hl (hb.trans hl) ht
  rw [show a-1+2=a+1 by omega,show R+(a-1)+1+t=R+a+t by omega,before] at h2
  let w := a+t-L
  have h3 := (h1.add h2).add (fill (R+L) w)
  have hx : stretch (R-b) L + (stretch 0 (R-b) + stretch (R-b+L) b) =
      stretch 0 (R+L) := by
    rw [← add_assoc,add_comm (stretch (R-b) L),
      join 0 (R-b) (R-b) L (R-b+L) (by omega) rfl,
      join 0 (R-b+L) (R-b+L) b (R+L) (by omega) (by omega)]
  rw [hx,join 0 (R+L) (R+L) w (R+a+t) (by omega) (by unfold w;omega),
    add_right_comm (stretch R L),join R (R+L) L w (a+t) rfl (by unfold w;omega),
    join R (R+a+t) (a+t) R (R+a+t) (by omega) (by omega)] at h3
  refine ⟨z+w,?_⟩
  rw [← pad_add]
  convert h3 using 1
  ac_rfl

theorem blank (R : ℕ) : Path R R (alt 1 R) :=
  symmetricAlt (a := 0) (by omega)

theorem compose {L b R r t U d v : ℕ} {A B : Bag}
    (p : Path L b A) (q : Path U d B) (hR : 0 < R)
    (hb : b ≤ L) (hl : L ≤ R) (hw : L ≤ r+1+t) (ht : b*L=R*t)
    (hd : d ≤ U) (hu : U ≤ R) (hw' : U ≤ r+v) (hv : d*U=R*v)
    (hr : 0 < r) (hcover : A+B = stretch 1 r) :
    Path (2*R+2*r+1+(t+v)) R (stretch 1 (2*R+r)) := by
  have h1 := widen p hR hb hl (by omega : 1 ≤ r+1) hw ht
  have h2 := widen q hR hd hu hr hw' hv
  have hh := h1.chain h2
  have he : A + alt (r+1+1) R + (B + alt (r+1) R) = stretch 1 (2*R+r) := by
    rw [add_add_add_comm,hcover,add_comm (alt (r+1+1) R),interleave,
        join 1 (r+1) r (2*R) (2*R+r) (by omega) (by omega)]
  rw [he,show R+(r+1)+t+(R+r+v)=2*R+2*r+1+(t+v) by omega] at hh
  exact hh

theorem trivialPath : Path 0 0 0 := by
  refine ⟨0,?_⟩
  simpa only [nil,pad_zero,add_zero] using fill 0 0

theorem composeFirst {L b R r t : ℕ} (p : Path L b (stretch 1 r)) (hR : 0 < R)
    (hb : b ≤ L) (hl : L ≤ R) (hw : L ≤ r+1+t) (ht : b*L=R*t) :
    Path (2*R+2*r+1+t) R (stretch 1 (2*R+r)) := by
  by_cases hr : 0 < r
  · exact compose (v := 0) p trivialPath hR hb hl hw ht (by omega) (by omega) (by omega)
      (by simp) hr (by simp)
  have h0 : r=0 := by omega
  subst r
  have h1 := widen p hR hb hl (by omega : 1 ≤ 1) hw ht
  have h2 := h1.chain (blank R)
  rw [nil,zero_add,add_comm (alt 2 R),interleave 1,
    show R+1+t+R=2*R+2*0+1+t by omega] at h2
  exact h2

theorem smallValue (r : ℕ) : 2 * (((r+1)/2)*(2*(r/2)+1)) = r*(r+1) := by
  rcases Nat.even_or_odd r with ⟨h,rfl⟩|⟨h,rfl⟩
  · rw [show (h+h+1)/2=h by omega,show (h+h)/2=h by omega];ring
  · rw [show (2*h+1+1)/2=h+1 by omega,show (2*h+1)/2=h by omega];ring

theorem smallCase {R r t : ℕ} (hr : r < R) (ht : r*(r+1) = 2*(R*t)) :
    Path (2*R+2*r+1+t) R (stretch 1 (2*R+r)) :=
  composeFirst (smallRun r) (by omega) (by omega) (by omega) (by omega)
    (by have := smallValue r; omega)

end DenewadePair
