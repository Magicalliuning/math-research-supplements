import Energy
namespace Block
open Shadow Lens Mesh
noncomputable section

def lin (z : ℤ) (a b : ℝ) := a+(z:ℝ)/1000*b
def units : ℝ := 3*(W:ℝ)*(Q:ℝ)*1000

variable {x : Input} {a b u v w : Pack} {A H U V Y X : ℝ} {k i : ℕ}
  {z : ℤ} {m : Bool} {s f : List ℤ} {r : Gram}

theorem project (z : ℤ) (ha : Valid x 1 a A) (hb : Valid x 1 b H) :
    Valid x 1 (proj z a b) (1000*lin z A H) := by
  rw [show 1000*lin z A H = (↑(1000:ℤ):ℝ)*A+(z:ℝ)*H by unfold lin;push_cast;ring]
  exact (scale 1000 ha).plus (scale z hb)

theorem estimate (ha : Valid x 1 a A) (hb : Valid x 1 b H)
    (hu : Valid x 1 u U) (hv : Valid x 1 v V) (hw : Valid x 1 w (X-1))
    (hit : m=true → X = lin z U V) (h : Side k i A H U V X)
    (test : check (raw k i z m s f r a b u v w) = true) :
    units*((A*V-H*U)*(lin z A H + lin z U V + X)) ≤
      3*(value s A H (1000*X)-value f U V (1000*X)) + reserved := by
  let t := if m then proj z u v else C 1000+C 1000*w
  have ht : Valid x 1 t (1000*X) := by
    unfold t; split
    · rw [hit ‹_›];exact project z hu hv
    have j := ((con (x:=x) 1000).weak 1).plus (scale 1000 hw)
    rw [show 1000*X=(↑(1000:ℤ):ℝ)+(↑(1000:ℤ):ℝ)*(X-1) by push_cast;ring]
    exact j
  obtain ⟨e,g,he⟩ := nonnegEnergy r ha hb hu hv hw _ (prices ha hb hu hv ht h)
  have charge := ((ha.times hv).minus (hb.times hu)).times
    (((project z ha hb).plus (project z hu hv)).plus ht)
  have bnd := ((scale 3 ((potential s ha hb ht).minus (potential f hu hv ht))).minus
    ((scale (3*W*Q) charge).up (by decide : 2+1≤4))).minus (scale W g)
  rw [check,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at test
  have out := (unpack bnd test.1).trans (Nat.cast_le.mpr test.2)
  have low := (abs_le.mp out).1
  have ep : 0 ≤ (W:ℝ)*e := mul_nonneg (by norm_num [W]) he
  unfold units
  push_cast at low
  linarith only [ep,low]

theorem component {a b : ℝ} (h : a*a+b*b ≤ 1) : |a|≤1 ∧ |b|≤1 := by
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]

theorem localStep (a b : P) (start : i=0 → a=rootV) (last : i=13 → b=rootV)
    (hit : m=true → X = linear z b) (h : Side k i a.x a.y b.x b.y X)
    (test : check (residual k i z m s f r) = true) :
    units*(Shadow.turn O a b*(linear z a + linear z b + X)) ≤
      3*(value s a.x a.y (1000*X)-value f b.x b.y (1000*X)) + reserved := by
  let x : Input := ⟨a.x,a.y,b.x,b.y,X-1,(component h.unitA).1,(component h.unitA).2,
    (component h.unitB).1,(component h.unitB).2,by rw [abs_le];constructor <;>
      linarith only [h.lower,h.upper]⟩
  obtain ⟨aa,ab,ba,bb,ex⟩ := inp x
  have a0 : Valid x 1 (if i=0 then C (-1) else var 1) a.x := by
    split
    · rw [start ‹_›];simpa [rootV] using (con (-1)).weak 1
    exact aa
  have a1 : Valid x 1 (if i=0 then C 0 else var 17) a.y := by
    split
    · rw [start ‹_›];simpa [rootV] using (con 0).weak 1
    exact ab
  have b0 : Valid x 1 (if i=13 then C (-1) else var 70) b.x := by
    split
    · rw [last ‹_›];simpa [rootV] using (con (-1)).weak 1
    exact ba
  have b1 : Valid x 1 (if i=13 then C 0 else var 95) b.y := by
    split
    · rw [last ‹_›];simpa [rootV] using (con 0).weak 1
    exact bb
  have hh : m=true → X = lin z b.x b.y := hit
  have e := estimate a0 a1 b0 b1 ex hh h test
  simpa only [Shadow.turn,O,sub_zero,Lens.linear,tiltR,lin] using e

end
end Block
