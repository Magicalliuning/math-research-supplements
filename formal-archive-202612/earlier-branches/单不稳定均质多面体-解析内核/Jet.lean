import Smooth
namespace Lens
open Real Remainder
structure J where
  v : B
  x : B
  y : B
  xx : B
  yy : B

def flat (a : B) : J := ⟨a,num 0,num 0,num 0,num 0⟩
def J.flip (a : J) : J := ⟨a.v,a.y,a.x,a.yy,a.xx⟩
def J.d (a b u v : B) := plus (mul u b) (mul a v)
def J.dd (a b u v p q : B) :=
  plus (plus (mul p b) (mul (mul (num 2) u) v)) (mul a q)
def J.prod (a b : J) : J :=
  ⟨mul a.v b.v, d a.v b.v a.x b.x,d a.v b.v a.y b.y,
    dd a.v b.v a.x b.x a.xx b.xx,dd a.v b.v a.y b.y a.yy b.yy⟩

noncomputable section
structure Valid (F : Plane) (a : J) (x y L m n : ℝ) : Prop where
  reg : S 4 F L m n
  v : Has a.v (F x y)
  X : Has a.x (dx F x y)
  Y : Has a.y (dy F x y)
  XX : Has a.xx (dx (dx F) x y)
  YY : Has a.yy (dy (dy F) x y)

variable {F G : Plane} {a b : J} {x y L m n K r s : ℝ}

theorem Valid.prod (h : Valid F a x y L m n) (k : Valid G b x y K r s) :
    Valid (fun x y => F x y*G x y) (a.prod b) x y (L*K) (m+r) (n+s) := by
  have u : Xd (fun x y => F x y*G x y) (fun x y => dx F x y*G x y+F x y*dx G x y) :=
    fun i j => (h.reg.x i j).mul (k.reg.x i j)
  have v : Yd (fun x y => F x y*G x y) (fun x y => dy F x y*G x y+F x y*dy G x y) :=
    fun i j => (h.reg.y i j).mul (k.reg.y i j)
  refine ⟨h.reg.mul k.reg,h.v.mul k.v,?_,?_,?_,?_⟩
  · rw [xe u]
    exact (h.X.mul k.v).add (h.v.mul k.X)
  · rw [ye v]
    exact (h.Y.mul k.v).add (h.v.mul k.Y)
  · rw [xe u]
    have w := (((h.reg.left.x x y).mul (k.reg.x x y)).add
      ((h.reg.x x y).mul (k.reg.left.x x y))).deriv
    unfold dx
    erw [w]
    convert ((h.XX.mul k.v).add ((two.mul h.X).mul k.X)).add (h.v.mul k.XX) using 1
    <;> first | rfl | ring
  · rw [ye v]
    have w := (((h.reg.right.y x y).mul (k.reg.y x y)).add
      ((h.reg.y x y).mul (k.reg.right.y x y))).deriv
    unfold dy
    erw [w]
    convert ((h.YY.mul k.v).add ((two.mul h.Y).mul k.Y)).add (h.v.mul k.YY) using 1
    <;> first | rfl | ring

theorem S.flip {d : ℕ} (h : S d F L m n) : S d (fun i j => F j i) L n m := by
  induction d generalizing F L with
  | zero => exact fun i j => h.val j i
  | succ d ih =>
    exact build (fun i j => h.val j i) (fun i j => h.y j i) (fun i j => h.x j i)
      (ih h.right) (ih h.left)

theorem Valid.flip (h : Valid F a x y L m n) :
    Valid (fun i j => F j i) a.flip y x L n m :=
  ⟨h.reg.flip,h.v,h.Y,h.X,h.YY,h.XX⟩

theorem validFlat {u : B} {z : ℝ} (h : Has u z) (p : |z| ≤ L) :
    Valid (fun _ _ => z) (flat u) x y L 0 0 := by
  refine ⟨constS z p,h,?_,?_,?_,?_⟩ <;> simp [flat,dx,dy,zero]
  change Has (num 0) (deriv (fun y => deriv (fun _ : ℝ => z) y) y)
  simp [zero]

theorem waveDX (P T h r s : ℝ) :
    dx (wave P T h r s) = wave (T*r) (-P*r) h r s := by
  apply xe
  intro i j
  have z := (((hasDerivAt_id' i).const_mul r).const_add h).add_const (s*j)
  unfold wave
  convert (z.cos.const_mul P).add (z.sin.const_mul T) using 1 <;> first | rfl | ring

theorem waveDY (P T h r s : ℝ) :
    dy (wave P T h r s) = wave (T*s) (-P*s) h r s := by
  apply ye
  intro i j
  have z := ((hasDerivAt_id' j).const_mul s).const_add (h+r*i)
  unfold wave
  convert (z.cos.const_mul P).add (z.sin.const_mul T) using 1 <;> first | rfl | ring

def bias (z : ℝ) := 1+z^2/2
def direction (z : ℝ) : Plane := fun x _ => -cos x+z*sin x
def vertical : Plane := fun x _ => sin x
def sine (closing : Bool) : Plane :=
  if closing then fun x y => -sin (x+y) else fun x y => sin (y-x)
def cosine : Plane := fun x y => cos (y-x)

end
def dirJ (z s c : B) : J :=
  let v := plus (neg c) (mul z s)
  ⟨v,plus s (mul z c),num 0,neg v,num 0⟩
def verJ (s c : B) : J := ⟨s,c,num 0,neg s,num 0⟩
def sinJ (closing : Bool) (s c : B) : J :=
  if closing then ⟨neg s,neg c,neg c,s,s⟩ else ⟨s,neg c,c,neg s,neg s⟩
def cosJ (s c : B) : J := ⟨c,s,neg s,neg c,neg c⟩

variable {x y z : ℝ} {u v w : B}

theorem directionV (p : Has w z) (h : Has u (sin x)) (k : Has v (cos x)) :
    Valid (direction z) (dirJ w u v) x y (bias z) 1 0 := by
  have eq : direction z = wave (-1) z 0 1 0 := by ext; simp [wave,direction]
  rw [eq]
  have t := k.neg.add (p.mul h)
  have d := h.add (p.mul k)
  refine ⟨waveS (by unfold bias; positivity) (by unfold bias; nlinarith only [sq_nonneg (z^2)])
    (by simp) (by simp),?_,?_,?_,?_,?_⟩ <;>
    (try simp only [waveDX,waveDY]) <;> simp [wave,dirJ] <;>
    first | exact t | exact zero | (simpa [add_comm] using d) | simpa [add_comm] using t.neg

theorem verticalV (h : Has u (sin x)) (k : Has v (cos x)) :
    Valid vertical (verJ u v) x y 1 1 0 := by
  have eq : vertical = wave 0 1 0 1 0 := by ext; simp [wave,vertical]
  rw [eq]
  refine ⟨waveS (by norm_num) (by norm_num) (by simp) (by simp),?_,?_,?_,?_,?_⟩ <;>
    (try simp only [waveDX,waveDY]) <;> simp [wave,verJ] <;>
    first | exact h | exact k | exact zero | exact h.neg

theorem sineV (b : Bool) (h : Has u (sin (if b then x+y else y-x)))
    (k : Has v (cos (if b then x+y else y-x))) :
    Valid (sine b) (sinJ b u v) x y 1 1 1 := by
  cases b
  · have eq : sine false = wave 0 1 0 (-1) 1 := by ext; simp [wave,sine,sub_eq_neg_add]
    rw [eq]
    simp only [Bool.false_eq_true,if_false] at h k
    refine ⟨waveS (by norm_num) (by norm_num) (by norm_num) (by norm_num),?_,?_,?_,?_,?_⟩ <;>
      (try simp only [waveDX,waveDY]) <;> simp [wave,sinJ,← sub_eq_neg_add] <;>
      first | exact h | exact k | exact k.neg | exact h.neg
  · have eq : sine true = wave 0 (-1) 0 1 1 := by ext; simp [wave,sine]
    rw [eq]
    simp only [if_true] at h k
    refine ⟨waveS (by norm_num) (by norm_num) (by norm_num) (by norm_num),?_,?_,?_,?_,?_⟩ <;>
      (try simp only [waveDX,waveDY]) <;> simp [wave,sinJ] <;>
      first | exact h | exact k.neg | exact h.neg

theorem cosineV (h : Has u (sin (y-x))) (k : Has v (cos (y-x))) :
    Valid cosine (cosJ u v) x y 1 1 1 := by
  have eq : cosine = wave 1 0 0 (-1) 1 := by ext; simp [wave,cosine,sub_eq_neg_add]
  rw [eq]
  refine ⟨waveS (by norm_num) (by norm_num) (by norm_num) (by norm_num),?_,?_,?_,?_,?_⟩ <;>
    (try simp only [waveDX,waveDY]) <;> simp [wave,cosJ,← sub_eq_neg_add] <;>
    first | exact h | exact k | exact k.neg | exact h.neg

end Lens
