import WidePlane

/-! A separate affine stress price for each moving projected position.
Keep the linear terms together before taking absolute values. -/
open V13.Screen
namespace V13.Wide

structure Price where
  center : IP
  colX : IP
  colY : IP

def coeff (b : ℤ) (p q : IP) := p.1+q.1-4*b

def dotI (x y : IP) := x.1*y.1+x.2*y.2

def gradient (b : ℤ) (p q : IP) (u v : Price) : IP :=
  let z := 2*coeff b p q*detI p q
  ((u.center.1-v.center.1)+dotI u.colX (p-q)-(detI p q)^2-z*q.2,
   (u.center.2-v.center.2)+dotI u.colY (p-q)+z*q.1)

def variation (u : Price) (r : IP) : IP :=
  (extent (u.colX.1,u.colY.1) r,extent (u.colX.2,u.colY.2) r)

def pressure (b : ℤ) (p q r s : IP) : ℤ :=
  let d := |detI p q|
  let h := detRad p q r s
  |coeff b p q| * (2*d*prodRad r (s.2,s.1)+h*h)+(r.1+s.1)*h*(2*d+h)

def cost (b : ℤ) (p q r s : IP) (u v : Price) :=
  extent (gradient b p q u v) r + extent (gradient b q p v u) s +
  prodRad (variation u r+variation v s) (r+s) + pressure b p q r s

noncomputable section
def motion (u : Price) (x : Plan) : Plan :=
  x.1 • embed u.colX + x.2 • embed u.colY

def moved (u : Price) (x : Plan) := embed u.center + motion u x

def rem (b : ℤ) (p q : IP) (x y : Plan) :=
  let d := (detI p q:ℝ)
  let h := cross (embed p+x) (embed q+y)-d
  (coeff b p q:ℝ)*(2*d*cross x y+h*h)+(x.1+y.1)*h*(2*d+h)

variable {x y : Plan} {r s : IP}

theorem motionFits (u : Price) (h : fits x r) : fits (motion u x) (variation u r) := by
  have e := extCost (u.colX.1,u.colY.1) h
  have f := extCost (u.colX.2,u.colY.2) h
  simp only [fits,motion,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,embed,variation]
  rw [mul_comm x.1,mul_comm x.2,mul_comm x.1,mul_comm x.2]
  exact ⟨e,f⟩

theorem remainder (b : ℤ) (p q : IP) (a : fits x r) (f : fits y s) :
    |rem b p q x y| ≤ (pressure b p q r s:ℝ) := by
  have e := detCost p q a f
  have base : |2*(detI p q:ℝ)| ≤ 2*|(detI p q:ℝ)| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  simp only [rem,pressure,Int.cast_mul,Int.cast_add,Int.cast_abs,Int.cast_ofNat]
  exact addCost
    (mulCost le_rfl (addCost (mulCost base (crossCost a f)) (mulCost e e)))
    (mulCost (mulCost (addCost a.1 f.1) e) (addCost base e))

theorem squarePressure (D F J K Z : ℝ) :
    (F+Z)*(D+(J+K))^2 = F*D^2 + Z*D^2 + 2*F*D*J +
      (F*(2*D*K+(J+K)*(J+K))+Z*(J+K)*(2*D+(J+K))) := by ring

set_option maxHeartbeats 3200000 in
theorem variationIdentity (b : ℤ) (p q : IP) (u v : Price) (x y : Plan) :
    gap b (embed p+x) (embed q+y) (moved u x) (moved v y) - gapI b p q u.center v.center =
    dot (embed (gradient b p q u v)) x + dot (embed (gradient b q p v u)) y +
    dot (motion u x-motion v y) (x-y) - rem b p q x y := by
  have eq : cross (embed p+x) (embed q+y) =
      (detI p q:ℝ)+(cross x (embed q)+cross (embed p) y + cross x y) := by
    linarith only [detAlter p q x y]
  have eqf : (embed p+x).1+(embed q+y).1-4*(b:ℝ)=(coeff b p q:ℝ)+(x.1+y.1) := by
    simp only [coeff,embed,Prod.fst_add,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat];ring
  rw [gap,eq,eqf,squarePressure]
  simp only [rem,eq,add_sub_cancel_left]
  simp only [moved,motion,gradient,embed,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,coeff,detI,gapI,dotI,dot,cross,Int.cast_add,
    Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow]
  ring

theorem gapCost (b : ℤ) (p q : IP) (u v : Price) (a : fits x r) (f : fits y s) :
    |gap b (embed p+x) (embed q+y) (moved u x) (moved v y)-gapI b p q u.center v.center| ≤
    (cost b p q r s u v:ℝ) := by
  rw [variationIdentity,cost,Int.cast_add,Int.cast_add,Int.cast_add]
  exact subCost (addCost (addCost (extCost _ a) (extCost _ f))
    (dotCost ((motionFits u a).sub (motionFits v f)) (a.sub f))) (remainder b p q a f)

end
end V13.Wide
#print axioms V13.Wide.remainder
#print axioms V13.Wide.variationIdentity
#print axioms V13.Wide.gapCost
