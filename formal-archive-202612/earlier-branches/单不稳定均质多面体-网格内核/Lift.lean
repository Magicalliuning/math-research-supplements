import Integer
/-! Lifting the integer edge tests to the continuous radial and angular cells.
All charges, slacks, potentials and rewards below use the same nodal units. -/
namespace Mesh
open Remainder
noncomputable section

def avg (t : ℝ) (f : Bool → ℝ) := mix t (f false) (f true)
theorem mono {t : ℝ} (ht : t ∈ U) {f g : Bool → ℝ} (h : ∀ i, f i ≤ g i) :
    avg t f ≤ avg t g := mix_le ht (h false) (h true)

theorem common {t : ℝ} (ht : t ∈ U) {f : Bool → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) :
    avg t f ≤ a := mix_mono ht (h false) (h true)

@[simp] theorem fixed (t x : ℝ) : avg t (fun _ => x) = x := by unfold avg mix; ring
theorem linear (t a b : ℝ) (f g : Bool → ℝ) :
    avg t (fun i => a*f i + b*g i) = a*avg t f + b*avg t g := by unfold avg mix; ring

def rad (R i : ℕ) := (node R i : ℝ)/(sqR R : ℝ)
def err (R i : ℕ) := (delta R i : ℝ)/(sqR R : ℝ)^2

theorem spos {R : ℕ} (r : 0 < R) : (0:ℝ) < sqR R := by
  unfold sqR
  push_cast
  positivity

theorem radius {R i : ℕ} (r : 0 < R) (h : i ≤ R) : rad R i ∈ U := by
  have z := spos r
  unfold rad node
  push_cast
  have h' : (i:ℝ) ≤ R := by exact_mod_cast h
  constructor
  · apply div_nonneg _ z.le
    unfold sqR
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (sub_nonneg.mpr h'),sq_nonneg (i:ℝ)]
  · rw [div_le_iff₀ z]
    linarith only [sq_nonneg ((R:ℝ)-i)]

theorem gaps {R i : ℕ} (h : i < R) :
    (rad R (i+1)-rad R i)^2 ≤ err R i ∧ (rad R (i+1)-rad R i)^2 ≤ err R (i+1) := by
  unfold rad err node delta
  push_cast
  rw [← sub_div,div_pow]
  have p : (i:ℝ) < R := by exact_mod_cast h
  constructor <;> apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  · linarith only [p]
  · exact le_of_eq (by ring)

structure Cell (R : ℕ) where
  i : ℕ
  lt : i < R
  w : ℝ
  inside : w ∈ U

def Cell.ix {R : ℕ} (c : Cell R) (b : Bool) := c.i+b.toNat
def Cell.val {R : ℕ} (c : Cell R) := avg c.w fun b => rad R (c.ix b)

theorem Cell.ok {R : ℕ} (c : Cell R) (b : Bool) : c.ix b ≤ R := by
  have := c.lt
  cases b <;> simp [Cell.ix] <;> omega

theorem Cell.nn {R : ℕ} (c : Cell R) : 0 ≤ c.val := by
  have h := mono c.inside (f:=fun _ => 0) (g:=fun b => rad R (c.ix b))
    fun b => (radius (Nat.zero_lt_of_lt c.lt) (c.ok b)).1
  rw [fixed] at h
  exact h

theorem Cell.cover {R : ℕ} (r : 0 < R) (x : ℝ) (hx : x ∈ U) :
    ∃ c : Cell R, c.val = x := by
  have hl : rad R 0 = 0 := by
    unfold rad node sqR
    push_cast
    rw [sub_zero,sq,sub_self,zero_div]
  have hr : rad R R = 1 := by
    unfold rad node
    push_cast
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero,div_self (spos r).ne']
  have f : ∀ n : ℕ, 0 < n → n ≤ R → x ≤ rad R n →
      ∃ i, i < R ∧ rad R i ≤ x ∧ x ≤ rad R (i+1) := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ n ih =>
      intro _ hn hh
      rcases le_total (rad R n) x with k | k
      · exact ⟨n,hn,k,hh⟩
      · by_cases z : n=0
        · subst n
          exact ⟨0,r,hl.le.trans hx.1,hh⟩
        · exact ih (by omega) (by omega) k
  obtain ⟨i,hi,ha,hb⟩ := f R r le_rfl (hx.2.trans hr.ge)
  have d : 0 < rad R (i+1)-rad R i := by
    unfold rad node
    push_cast
    rw [← sub_div]
    apply div_pos _ (spos r)
    have k : (i:ℝ)+1 ≤ R := by exact_mod_cast hi
    linarith only [k]
  let t := (x-rad R i)/(rad R (i+1)-rad R i)
  have m : t ∈ U := ⟨div_nonneg (sub_nonneg.mpr ha) d.le,
    (div_le_iff₀ d).mpr (by linarith only [hb])⟩
  refine ⟨⟨i,hi,t,m⟩,?_⟩
  change (1-t)*rad R i+t*rad R (i+1)=x
  linarith only [show t*(rad R (i+1)-rad R i) = x-rad R i from div_mul_cancel₀ _ d.ne']

theorem Cell.quad {R : ℕ} (c : Cell R) (a b e : ℝ) :
    a*c.val^2+b*c.val+e ≤ avg c.w (fun f =>
       a*(rad R (c.ix f))^2+b*rad R (c.ix f)+e+max 0 (-a)*err R (c.ix f)/4) := by
  have z := Paths.radial (c:=a) c.inside.1 c.inside.2 (gaps c.lt).1 (gaps c.lt).2
  simp only [Cell.val,Cell.ix,avg,mix,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
  linarith only [z]

theorem atNode {R : ℕ} (r : 0 < R) (i : ℕ) (a : ℤ) :
    (a:ℝ)*rad R i ≤ ceilQ (a*node R i) (sqR R) := by
  unfold rad
  rw [← mul_div_assoc,div_le_iff₀ (spos r)]
  exact_mod_cast ceilQ_bound (a*node R i) (show 0 < sqR R by unfold sqR; positivity)

theorem corrected {R : ℕ} (r : 0 < R) (i : ℕ) (a b : ℤ) :
    (a:ℝ)*rad R i^2+(b:ℝ)*rad R i+max 0 (-(a:ℝ))*err R i/4 ≤
    (ceilQ (4*(a*node R i*node R i+b*node R i*sqR R)+max 0 (-a)*delta R i)
      (4*sqR R*sqR R) : ℝ) := by
  have p := spos r
  have z := ceilQ_bound (4*(a*node R i*node R i+b*node R i*sqR R)+max 0 (-a)*delta R i)
    (show 0 < 4*sqR R*sqR R by unfold sqR; positivity)
  have w := (Int.cast_le (R:=ℝ)).mpr z
  push_cast at w
  unfold rad err
  field_simp
  linarith only [w]

def Edge.u (e : Edge) (f : Bool) := if f then e.i else (0:ℤ)
def Edge.v (e : Edge) (f : Bool) := if f then e.j else e.g
def Edge.w (e : Edge) (f : Bool) := if f then e.k else e.h

def bill (P Q B U V W l x y : ℝ) :=
  P*x^2*y+Q*x*y^2+B*x*y+l*(U*x*y+V*x+W*y)

def Edge.cost (e : Edge) (f : Bool) (l x y : ℝ) :=
  bill e.p e.q e.r (e.u f) (e.v f) (e.w f) l x y

def slice (R i : ℕ) (e : Edge) (f : Bool) :=
  line (sqR R) (node R i) (delta R i) e f

def Line.cost (p : Line) (l x : ℝ) :=
  (p.a:ℝ)*x^2+p.b*x+l*((p.u:ℝ)*x+p.v)

theorem child {R : ℕ} (t : Cell R) (e : Edge) (f : Bool) {l x : ℝ} (hl : 0 ≤ l) (hx : 0 ≤ x) :
    e.cost f l x t.val ≤ avg t.w (fun c => (slice R (t.ix c) e f).cost l x) := by
  have r := Nat.zero_lt_of_lt t.lt
  have z := t.quad e.q e.r 0
  have h : e.cost f l x t.val ≤ avg t.w (fun c =>
      (e.p:ℝ)*rad R (t.ix c)*x^2+
      ((e.q:ℝ)*rad R (t.ix c)^2+(e.r:ℝ)*rad R (t.ix c)+
        max 0 (-(e.q:ℝ))*err R (t.ix c)/4)*x+
      l*((((e.v f):ℝ)+(e.u f:ℝ)*rad R (t.ix c))*x+(e.w f:ℝ)*rad R (t.ix c))) := by
    unfold Edge.cost bill Cell.val avg mix at *
    linarith only [mul_le_mul_of_nonneg_right z hx]
  apply h.trans
  apply mono t.inside
  intro c
  let i := t.ix c
  have hu : (e.v f:ℝ)+(e.u f:ℝ)*rad R i ≤ ((slice R i e f).u:ℝ) := by
    cases f
    · simp [slice,line,Edge.u,Edge.v]
    · simpa [slice,line,Edge.u,Edge.v] using add_le_add_right (atNode r i e.i) (e.j:ℝ)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (atNode r i e.p) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (corrected r i e.q e.r) hx))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hu hx)
      (atNode r i (e.w f))) hl)

def tag (R i : ℕ) (p : Line) (l : ℝ) :=
  (charge (sqR R) (node R i) (delta R i) p:ℝ) + l * ((slip (sqR R) (node R i) p:ℝ)/(sqR R:ℝ))

theorem parent {R : ℕ} (t : Cell R) (p : Line) (l : ℝ) :
    p.cost l t.val ≤ avg t.w (fun c => tag R (t.ix c) p l) := by
  have r := Nat.zero_lt_of_lt t.lt
  have z := t.quad p.a p.b 0
  have h : p.cost l t.val ≤ avg t.w (fun c =>
      ((p.a:ℝ)*rad R (t.ix c)^2+(p.b:ℝ)*rad R (t.ix c)+
        max 0 (-(p.a:ℝ))*err R (t.ix c)/4)+l*((p.u:ℝ)*rad R (t.ix c)+p.v)) := by
    unfold Line.cost Cell.val avg mix at *
    linarith only [z]
  apply h.trans
  apply mono t.inside
  intro c
  unfold tag
  apply add_le_add
  · unfold charge
    rw [show ∀ s x : ℤ, 4*(p.a*x+p.b*s)*x=4*(p.a*x*x+p.b*x*s) by intros; ring]
    exact corrected r _ p.a p.b
  · have z' := spos r
    apply le_of_eq
    unfold slip rad
    push_cast
    field_simp

def weight (d : Dual) := (d.m:ℝ)/(scale:ℝ)
theorem wpos (d : Dual) : 0 ≤ weight d := by unfold weight scale; push_cast; positivity

theorem check_real {R i : ℕ} (r : 0 < R) (p : Line) (d : Dual) {V T : ℤ}
    (h : check (sqR R) (node R i) (delta R i) V T p d.m = true) :
    (V:ℝ)+tag R i p (weight d) ≤ T := by
  unfold check at h
  have u := (Int.cast_le (R:=ℝ)).mpr (of_decide_eq_true h)
  have z := spos r
  unfold tag weight scale
  unfold scale at u
  push_cast at *
  field_simp
  linarith only [u]

def both (u v : ℝ) (f : Bool → Bool → ℝ) :=
  avg u (fun a => avg v (f a))

def bit (a : Bool) : ℝ := if a then 1 else 0

/-- A coefficient on one closed angular cell. Only corrected endpoint
inequalities, a derivative witness, and the value at the given point
are inputs. No inequality at an interior point is an input. -/
structure Ticket (u v x : ℝ) (g : Bool → Bool → ℤ) where
  F : Plane
  X : Plane
  Y : Plane
  J : ℝ
  L : ℝ
  K : ℝ
  N : ℝ
  M : ℝ
  dep : Bi F X Y J L K N M
  val : x = F u v
  ends : ∀ a b, adjust F X Y J L K N M (bit a) (bit b) ≤ (g a b : ℝ)

theorem Ticket.eval {u v x : ℝ} {g : Bool → Bool → ℤ}
    (t : Ticket u v x g) (hu : u ∈ U) (hv : v ∈ U) :
    x ≤ both u v (fun a b => (g a b:ℝ)) := by
  rw [t.val]
  exact (two t.dep hu hv).trans (mix_le hu
    (mix_le hv (t.ends false false) (t.ends false true))
    (mix_le hv (t.ends true false) (t.ends true true)))

structure Pay where
  p : ℝ
  q : ℝ
  z : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

def Pay.charge (p : Pay) (x y : ℝ) := p.p*x^2*y+p.q*x*y^2+p.z*x*y
def Pay.slack (p : Pay) (x y : ℝ) := p.u*x*y+p.v*x+p.w*y

structure Envelope (u v : ℝ) (p : Pay) (E : Bool → Bool → Edge) (f : Bool) where
  c21 : Ticket u v p.p (fun a b => (E a b).p)
  c12 : Ticket u v p.q (fun a b => (E a b).q)
  c11 : Ticket u v p.z (fun a b => (E a b).r)
  uv : Ticket u v p.u (fun a b => (E a b).u f)
  s : Ticket u v p.v (fun a b => (E a b).v f)
  t : Ticket u v p.w (fun a b => (E a b).w f)

theorem angular {u v l x y : ℝ} (hu : u ∈ U) (hv : v ∈ U)
    (hl : 0 ≤ l) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {p : Pay} {E : Bool → Bool → Edge} {f : Bool} (q : Envelope u v p E f) :
    p.charge x y + l*p.slack x y ≤ both u v (fun a b => (E a b).cost f l x y) := by
  have h₁ := mul_le_mul_of_nonneg_right (q.c21.eval hu hv) (show 0 ≤ x^2*y by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (q.c12.eval hu hv) (show 0 ≤ x*y^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (q.c11.eval hu hv) (show 0 ≤ x*y by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (q.uv.eval hu hv) (show 0 ≤ l*x*y by positivity)
  have h₅ := mul_le_mul_of_nonneg_right (q.s.eval hu hv) (show 0 ≤ l*x by positivity)
  have h₆ := mul_le_mul_of_nonneg_right (q.t.eval hu hv) (show 0 ≤ l*y by positivity)
  unfold both avg mix at *
  unfold Pay.charge Pay.slack Edge.cost bill
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem avgLeft {t x y : ℝ} (ht : t ∈ U) (f : Bool → ℝ) (h : ∀ i, x+f i ≤ y) :
    x+avg t f ≤ y := by
  have e := common ht (f:=fun i => x+f i) h
  unfold avg mix at *
  linarith only [e]

theorem avgBoth {t : ℝ} (ht : t ∈ U) (f g q : Bool → ℝ) (h : ∀ i, f i+g i ≤ q i) :
    avg t f + avg t g ≤ avg t q := by
  have e := mono ht (f:=fun i => f i+g i) (g:=q) h
  unfold avg mix at *
  linarith only [e]

theorem avgRight {t y : ℝ} (ht : t ∈ U) (f g : Bool → ℝ) (h : ∀ i, f i+g i ≤ y) :
    avg t f + avg t g ≤ y := by simpa only [fixed] using avgBoth ht f g (fun _ => y) h

theorem avgTarget {t x : ℝ} (ht : t ∈ U) (f g : Bool → ℝ) (h : ∀ i, x+f i ≤ g i) :
    x+avg t f ≤ avg t g := by simpa only [fixed] using avgBoth ht (fun _ => x) f g h

def budget {R : ℕ} (u : ℝ) (c : Cell R) (V : Bool → ℕ) :=
  both u c.w (fun a i => (digit (V a) (c.ix i) : ℝ))

/-- A single checked box controls any predecessor radius, both closed
angular cells, and the entire closed child-radius interval. -/
theorem transfer {R : ℕ} {u v : ℝ} (hu : u ∈ U) (hv : v ∈ U)
    (x y : Cell R) {d : Dual} {V : Bool → ℕ} {T : Bool → Bool → ℤ}
    {E : Bool → Bool → Edge} {p : Pay} (env : Envelope u v p E d.fan)
    (pass : box R y.i d V T E = true) (sl : 0 ≤ p.slack x.val y.val) :
    budget u x V + p.charge x.val y.val ≤ both v y.w (fun b c => (T b c:ℝ)) := by
  have h := angular hu hv (wpos d) x.nn y.nn env
  have h' := (le_add_of_nonneg_right (mul_nonneg (wpos d) sl)).trans h
  apply (add_le_add_right h' _).trans
  unfold budget both
  apply avgRight hu
  intro a
  apply avgTarget hv
  intro b
  apply (add_le_add_right (child y (E a b) d.fan (wpos d) x.nn) _).trans
  apply avgTarget y.inside
  intro c
  apply (add_le_add_right (parent x (slice R (y.ix c) (E a b) d.fan) (weight d)) _).trans
  apply avgRight x.inside
  intro i
  exact check_real (Nat.zero_lt_of_lt x.lt) _ d (box_all pass a b c (x.ok i))

/-- A nonnegative mark at the child is recorded in the target difference.
The value of the reward can have either sign. -/
theorem marked {R : ℕ} {u v : ℝ} (hu : u ∈ U) (hv : v ∈ U)
    (x y : Cell R) {d : Dual} {V W : Bool → ℕ} {A : Bool → Bool → ℤ}
    {E : Bool → Bool → Edge} {p : Pay} (env : Envelope u v p E d.fan)
    (pass : box R y.i d V (fun b c => digit (W b) (y.ix c)-A b c) E = true)
    (sl : 0 ≤ p.slack x.val y.val) {reward : ℝ}
    (mark : reward ≤ both v y.w (fun b c => (A b c:ℝ))) :
    budget u x V + (p.charge x.val y.val + reward) ≤ budget v y W := by
  have h := transfer hu hv x y env pass sl
  simp only [Int.cast_sub] at h
  unfold budget both avg mix at *
  linarith only [h,mark]

end
end Mesh
