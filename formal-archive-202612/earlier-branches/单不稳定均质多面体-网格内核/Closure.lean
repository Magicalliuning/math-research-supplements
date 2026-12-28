import Walk
/-! Closing edge, exact pruning, and conflict with the mass moment. -/
namespace Mesh
open Remainder
noncomputable section
def G : ℤ := 131072

structure Span where
  lo : ℤ
  hi : ℤ
  y : ℤ

structure Gap where
  sn : ℤ
  co : ℤ

/-- Values in pruning units. r,s are G times the radii, sn and co
are G times the sine and cosine. -/
structure Foot where
  r : ℝ
  s : ℝ
  yr : ℝ
  ys : ℝ
  sn : ℝ
  co : ℝ
  diskA : 105*(G:ℝ) ≤ 1000*r
  diskB : 105*(G:ℝ) ≤ 1000*s
  left : co*s ≤ r*G
  right : co*r ≤ s*G
  area : (yr+ys)*G*G ≤ 3*sn*r*s

def Span.fits (a : Span) (r y : ℝ) : Prop :=
  (a.lo:ℝ) ≤ r ∧ r ≤ (a.hi:ℝ) ∧ (a.y:ℝ) ≤ y
def Gap.fits (z : Gap) (p : Foot) : Prop := (z.co:ℝ) ≤ p.co ∧ p.sn ≤ (z.sn:ℝ)

def keep (a b : Span) (z : Gap) : Bool :=
  decide (105*G ≤ 1000*a.hi ∧ 105*G ≤ 1000*b.hi ∧
    (z.co ≤ 0 ∨ (z.co*b.lo ≤ a.hi*G ∧ z.co*a.lo ≤ b.hi*G)) ∧
    (a.y+b.y)*G*G ≤ 3*max z.sn 0*a.hi*b.hi)

theorem survive {a b : Span} {z : Gap} {p : Foot}
    (x : a.fits p.r p.yr) (y : b.fits p.s p.ys) (g : z.fits p) : keep a b z = true := by
  have gp : (0:ℝ) < G := by norm_num [G]
  have rp : 0 ≤ p.r := by linarith only [gp,p.diskA]
  have sp : 0 ≤ p.s := by linarith only [gp,p.diskB]
  have np : (0:ℝ) ≤ max (z.sn:ℝ) 0 := le_max_right _ _
  have u : 105*(G:ℝ) ≤ 1000*a.hi := by linarith only [p.diskA,x.2.1]
  have v : 105*(G:ℝ) ≤ 1000*b.hi := by linarith only [p.diskB,y.2.1]
  have e : ((a.y:ℝ)+b.y)*G*G ≤ 3*max (z.sn:ℝ) 0*a.hi*b.hi := by
    calc
      _ ≤ (p.yr+p.ys)*G*G := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add x.2.2 y.2.2) gp.le) gp.le
      _ ≤ _ := p.area
      _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
        (g.2.trans (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 3))
        x.2.1 rp (by positivity)) y.2.1 sp
          (mul_nonneg (by positivity) (rp.trans x.2.1))
  apply decide_eq_true
  refine ⟨by exact_mod_cast u,by exact_mod_cast v,?_,by exact_mod_cast e⟩
  rcases le_or_gt z.co 0 with neg|pos
  · exact Or.inl neg
  have cp : (0:ℝ) ≤ z.co := by exact_mod_cast pos.le
  have l : (z.co:ℝ)*b.lo ≤ (a.hi:ℝ)*G :=
    (mul_le_mul_of_nonneg_left y.1 cp).trans
      ((mul_le_mul_of_nonneg_right g.1 sp).trans
        (p.left.trans (mul_le_mul_of_nonneg_right x.2.1 gp.le)))
  have r : (z.co:ℝ)*a.lo ≤ (b.hi:ℝ)*G :=
    (mul_le_mul_of_nonneg_left x.1 cp).trans
      ((mul_le_mul_of_nonneg_right g.1 rp).trans
        (p.right.trans (mul_le_mul_of_nonneg_right y.2.1 gp.le)))
  exact Or.inr ⟨by exact_mod_cast l,by exact_mod_cast r⟩

structure EndData where
  A : Arm
  B : Arm
  left : ℕ → ℕ → Span
  right : ℕ → ℕ → Span
  gap : ℕ → ℕ → Gap
  E : ℕ → ℕ → Edge

def EndData.total (d : EndData) (k l R a b i j : ℕ) (f : Bool) :=
  digit (d.A.V k f a) i + digit (d.B.V l (!f) b) j +
    charge (sqR R) (node R i) (delta R i) (slice R j (d.E a b) false)

def EndData.audit (d : EndData) (h R k l : ℕ) : Bool :=
  (List.range (top h k + 1)).all fun a =>
    (List.range (top h l + 1)).all fun b =>
      if 2*h ≤ a+b+1 ∧ a+b ≤ 4*h+1 then
        (List.range (R+1)).all fun i =>
          (List.range (R+1)).all fun j =>
            if (k ≠ 0 ∨ i=R) ∧ keep (d.left a i) (d.right b j) (d.gap a b) = true then
              decide (d.total k l R a b i j false ≤ -1 ∧
                (k=0 ∨ d.total k l R a b i j true ≤ -1))
            else true
      else true

variable {h R k l : ℕ}

theorem Place.nodeBound (s : Place h R k) (a : Bool) : s.ang a ≤ top h k := by
  have z := s.lt
  by_cases hh : k=0
  · simp [Place.ang,atA,hh]
  · simp [width,hh] at z
    cases a <;> simp [Place.ang,atA,hh] <;> omega

structure Seal (d : EndData) (s : Place h R k) (t : Place h R l) where
  p : Foot
  low : 2*(h:ℝ) < s.a+t.a
  high : s.a+t.a < 4*h
  ls : ∀ a i, (d.left (s.ang a) (s.c.ix i)).fits p.r p.yr
  rs : ∀ b j, (d.right (t.ang b) (t.c.ix j)).fits p.s p.ys
  gs : ∀ a b, (d.gap (s.ang a) (t.ang b)).fits p

theorem EndData.lookup {d : EndData} {s : Place h R k} {t : Place h R l}
    (pass : d.audit h R k l = true) (boxSeal : Seal d s t)
    (a b i j f : Bool) (active : k ≠ 0 ∨ s.c.ix i=R) (flag : k=0 → f=false) :
    d.total k l R (s.ang a) (t.ang b) (s.c.ix i) (t.c.ix j) f ≤ -1 := by
  simp only [audit,List.all_eq_true] at pass
  have z := pass _ (List.mem_range.mpr (Nat.lt_succ_of_le (s.nodeBound a))) _
    (List.mem_range.mpr (Nat.lt_succ_of_le (t.nodeBound b)))
  rw [if_pos (s.closure t boxSeal.low boxSeal.high a b)] at z
  simp only [List.all_eq_true] at z
  have u := z _ (List.mem_range.mpr (Nat.lt_succ_of_le (s.c.ok i)))
    _ (List.mem_range.mpr (Nat.lt_succ_of_le (t.c.ok j)))
  rw [if_pos (And.intro active (survive (boxSeal.ls a i) (boxSeal.rs b j) (boxSeal.gs a b))),
    decide_eq_true_eq] at u
  cases f
  · exact u.1
  · exact u.2.resolve_left (by intro e; have := flag e; contradiction)

theorem joinA {u x z : ℝ} (hu : u ∈ U) (f g : Bool → ℝ)
    (b : ∀ i, f i+x+g i ≤ z) : avg u f+x+avg u g ≤ z := by
  have h := common hu (f:=fun i => f i+x+g i) b
  unfold avg mix at *
  linarith only [h]

theorem joinB {u x z : ℝ} (hu : u ∈ U) (f g : Bool → ℝ)
    (b : ∀ i, x+f i+g i ≤ z) : x+avg u f+avg u g ≤ z := by
  have h := common hu (f:=fun i => x+f i+g i) b
  unfold avg mix at *
  linarith only [h]

theorem rootA {s : Place h R k} {x z : ℝ} (f g : Bool → ℝ)
    (root : k=0 → s.c.w=1 ∧ s.c.ix true=R)
    (b : ∀ i, (k ≠ 0 ∨ s.c.ix i = R) → f i+x+g i ≤ z) :
    avg s.c.w f+x+avg s.c.w g ≤ z := by
  by_cases hk : k=0
  · simpa [avg,mix,(root hk).1] using b true (Or.inr (root hk).2)
  · exact joinA s.c.inside f g fun i => b i (Or.inl hk)

theorem closing {d : EndData} {s : Place h R k} {t : Place h R l}
    (pass : d.audit h R k l = true) (u : Seal d s t)
    (f : Bool) (root : k=0 → s.c.w=1 ∧ s.c.ix true=R) (flag : k=0 → f=false)
    (v : Pay) (e : Envelope s.t t.t v (fun a b => d.E (s.ang a) (t.ang b)) false) :
    d.A.credit s f + d.B.credit t (!f) + v.charge s.c.val t.c.val ≤ -1 := by
  have cost := angular s.unit t.unit (l:=0) le_rfl s.c.nn t.c.nn e
  rw [zero_mul,add_zero] at cost
  apply (add_le_add_right cost _).trans
  unfold Arm.credit budget both
  apply joinA s.unit
  intro a
  apply joinB t.unit
  intro b
  apply (add_le_add_right (child t.c _ false (l:=0) le_rfl s.c.nn) _).trans
  apply joinB t.c.inside
  intro j
  apply (add_le_add_right
    (parent s.c (slice R (t.c.ix j) (d.E (s.ang a) (t.ang b)) false) 0) _).trans
  apply rootA (s:=s) _ _ root
  intro i active
  have r := EndData.lookup pass u a b i j f active flag
  unfold EndData.total at r
  simp only [tag,zero_mul,add_zero]
  unfold Place.ang at *
  unfold Arm.X
  exact_mod_cast r

theorem start {d : Arm} {p : Params} {X a : ℝ} {s : Place h R 0} {f : Bool}
    (w : Trail h R d p X s f a) : s.c.w=1 ∧ s.c.ix true=R := by
  cases w with
  | root _ e m => exact ⟨e,m⟩

def accepts (d : EndData) (p : Params) (h R k l : ℕ) :=
  d.A.audit h R k && d.B.audit h R l && d.A.support h R k p &&
  d.B.support h R l p && d.audit h R k l

def Params.fee (p : Params) (X T Z : ℝ) :=
  Z + (p.beta:ℝ)/1000*T+p.gain X

structure Outline (d : EndData) (p : Params) (h R k l : ℕ) (X T Z : ℝ) where
  s : Place h R k
  t : Place h R l
  f : Bool
  a : ℝ
  b : ℝ
  v : Pay
  left : Trail h R d.A p X s f a
  right : Trail h R d.B p X t (!f) b
  foot : Seal d s t
  close : Envelope s.t t.t v (fun i j => d.E (s.ang i) (t.ang j)) false
  identity : p.fee X T Z = a+b+v.charge s.c.val t.c.val

theorem endpoint {d : EndData} {p : Params} {X T Z : ℝ}
    (pass : accepts d p h R k l = true) (w : Outline d p h R k l X T Z) :
    p.fee X T Z ≤ -1 ∧ X ≤ (p.cap:ℝ)/1000 := by
  simp only [accepts,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨⟨pa,pb⟩,sa⟩,sb⟩,pc⟩ := pass
  obtain ⟨ax,hx⟩ := account w.left pa sa le_rfl
  obtain ⟨by',hy⟩ := account w.right pb sb le_rfl
  have first : k=0 → w.s.c.w=1 ∧ w.s.c.ix true=R := by
    rintro rfl
    exact start w.left
  have flag : k=0 → w.f=false := by
    rintro rfl
    exact empty w.left
  have t := closing pc w.foot w.f first flag w.v w.close
  constructor
  · rw [w.identity]
    exact (add_le_add_left (add_le_add ax by') _).trans t
  · cases e : w.f with
    | true => exact hx e
    | false => exact hy (by simp [e])

end
end Mesh
