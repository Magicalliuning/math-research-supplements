import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace CayleyTransport

structure Pt (K : Type*) where
  x : K
  y : K
  z : K

variable {K : Type*} [Field K]

def prod (p q : Pt K) : Pt K :=
  ⟨p.x+q.x, p.y+q.y, p.z+q.z+3*(p.x*q.y-p.y*q.x)⟩
local infixl:72 " ⋆ " => prod

def invPt (p : Pt K) : Pt K := ⟨-p.x,-p.y,-p.z⟩
def marker (a : K) : Pt K := ⟨a,a^2,a^3⟩
def step (a b : K) : Pt K := ⟨b-a,b^2-a^2,(b-a)^3⟩
def tile (h : Pt K) (a : K) : Pt K := h ⋆ marker a

theorem assoc (p q r : Pt K) : (p ⋆ q) ⋆ r = p ⋆ (q ⋆ r) := by
  cases p; cases q; cases r
  simp only [prod, Pt.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem left_inv (p q : Pt K) : invPt p ⋆ (p ⋆ q) = q := by
  cases p; cases q; simp only [prod,invPt,Pt.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem right_inv (p q : Pt K) : (p ⋆ invPt q) ⋆ q = p := by
  cases p; cases q; simp only [prod,invPt,Pt.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem cancel_left {p q r : Pt K} (e : p ⋆ q=p ⋆ r) : q=r := by
  simpa only [left_inv] using congrArg (fun a => invPt p ⋆ a) e

theorem cancel_right {p q r : Pt K} (e : q ⋆ p=r ⋆ p) : q=r := by
  have h : invPt (invPt p) = p := by cases p; simp [invPt]
  have e' : q ⋆ invPt (invPt p) = r ⋆ invPt (invPt p) := by rw [h,e]
  simpa only [right_inv] using congrArg (fun a => a ⋆ invPt p) e'

theorem advance (h : Pt K) (a b : K) : tile h a ⋆ step a b = tile h b := by
  unfold tile
  rw [assoc]
  congr 1
  simp only [marker,step,prod,Pt.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem tile_injective (h : Pt K) : Function.Injective (tile h) := by
  intro a b e
  have e' : marker a = marker b := cancel_left e
  exact congrArg Pt.x e'

theorem step_unique (two : (2:K)≠0) {a b c d : K} (ab : a≠b)
    (h : step a b=step c d) : a=c ∧ b=d := by
  have hx : b-a=d-c := congrArg Pt.x h
  have hy : b^2-a^2=d^2-c^2 := congrArg Pt.y h
  have eq : b+a=d+c := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ab))
    linear_combination hy - (d+c)*hx
  have h1 : a=c := by
    apply mul_left_cancel₀ two
    linear_combination eq - hx
  exact ⟨h1, by linear_combination hx + h1⟩

/-- Defect in the central coordinate of the cubic surface. -/
theorem central (a b c d : K) :
    (step a b ⋆ step c d).z - (step a b ⋆ step c d).x ^ 3 =
    6*(b-a)*(d-c)*(c-b) := by
  simp only [step,prod]
  ring

theorem composable (six : (6:K)≠0) {a b c d i j : K} (ab : a≠b) (cd : c≠d)
    (h : step a b ⋆ step c d = step i j) : c=b := by
  have eq := central a b c d
  rw [h] at eq
  have he : 6*(b-a)*(d-c)*(c-b)=0 := by
    rw [←eq]
    exact sub_self _
  have hn := mul_ne_zero (mul_ne_zero six (sub_ne_zero.mpr (Ne.symm ab)))
    (sub_ne_zero.mpr (Ne.symm cd))
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)

def Lift (E : K → K → Prop) (p q : Pt K) : Prop :=
  ∃ a b, E a b ∧ p ⋆ step a b = q

theorem lift_edge {E : K → K → Prop} (h : Pt K) {a b : K} (e : E a b) :
    Lift E (tile h a) (tile h b) := ⟨a,b,e,advance h a b⟩

theorem edge_exists {E : K → K → Prop} {p q : Pt K} (hp : Lift E p q) :
    ∃ h a b, E a b ∧ tile h a=p ∧ tile h b=q := by
  obtain ⟨a,b,e,rfl⟩ := hp
  let h := p ⋆ invPt (marker a)
  have ea : tile h a = p := right_inv p (marker a)
  exact ⟨h,a,b,e,ea,by rw [←advance h a b,ea]⟩

theorem edge_unique (two : (2:K)≠0) {h k : Pt K} {a b c d : K} (ab : a≠b)
    (hx : tile h a=tile k c) (hy : tile h b=tile k d) :
    h=k ∧ a=c ∧ b=d := by
  have e : tile h a ⋆ step a b = tile h a ⋆ step c d := by
    rw [advance,hx,advance,hy]
  obtain ⟨rfl,rfl⟩ := step_unique two ab (cancel_left e)
  exact ⟨cancel_right hx,rfl,rfl⟩

theorem lift_reflect (two : (2:K)≠0) {E : K → K → Prop}
    (irr : ∀ a, ¬ E a a) {h : Pt K} {a b : K}
    (edge : Lift E (tile h a) (tile h b)) : E a b := by
  obtain ⟨k,c,d,ecd,hx,hy⟩ := edge_exists edge
  have cd : c≠d := by rintro rfl; exact irr _ ecd
  obtain ⟨rfl,rfl,rfl⟩ := edge_unique two cd hx hy
  exact ecd

def Tri {α : Type*} (E : α → α → Prop) (a b c : α) := E a b ∧ E b c ∧ E a c

theorem triangle_exists (two : (2:K)≠0) (six : (6:K)≠0)
    {E : K → K → Prop} (irr : ∀ a, ¬ E a a) {p q r : Pt K}
    (e : Tri (Lift E) p q r) :
    ∃ h a b d, Tri E a b d ∧ tile h a=p ∧ tile h b=q ∧ tile h d=r := by
  have pr := e.2.2
  obtain ⟨pq,⟨c,d,cd,qd⟩,⟨i,j,_,pj⟩⟩ := e
  obtain ⟨h,a,b,ab,ha,hb⟩ := edge_exists pq
  have step1 : p ⋆ step a b=q := by rw [←ha,advance,hb]
  have same : step a b ⋆ step c d=step i j := by
    apply cancel_left (p:=p)
    rw [←assoc,step1,qd,pj]
  have ne : a≠b := by rintro rfl; exact irr _ ab
  have ne' : c≠d := by rintro rfl; exact irr _ cd
  have cb := composable six ne ne' same
  subst c
  have hd : tile h d=r := by rw [←advance h b d,hb,qd]
  have ad := lift_reflect two irr (h:=h) (a:=a) (b:=d)
    (by rw [ha,hd]; exact pr)
  exact ⟨h,a,b,d,⟨ab,cd,ad⟩,ha,hb,hd⟩

def Covers {α : Type*} (E C : α → α → Prop) :=
  ∀ a b c, Tri E a b c → C a b ∨ C b c ∨ C a c

theorem covers_iff (two : (2:K)≠0) (six : (6:K)≠0)
    {E : K → K → Prop} (irr : ∀ a, ¬ E a a) (C : Pt K → Pt K → Prop) :
    Covers (Lift E) C ↔ ∀ h, Covers E (fun a b => C (tile h a) (tile h b)) := by
  constructor
  · intro hc h a b c ht
    exact hc _ _ _ ⟨lift_edge h ht.1,lift_edge h ht.2.1,lift_edge h ht.2.2⟩
  · intro hc p q r ht
    obtain ⟨h,a,b,d,he,rfl,rfl,rfl⟩ := triangle_exists two six irr ht
    exact hc h a b d he

/-- For symmetric triangle predicates this is edge-disjointness. -/
def UniquePage {α : Type*} (P : α → α → α → Prop) :=
  ∀ a b c d, P a b c → P a b d → c=d

theorem packing_iff (two : (2:K)≠0) (six : (6:K)≠0)
    {E : K → K → Prop} (irr : ∀ a, ¬ E a a) (P : Pt K → Pt K → Pt K → Prop)
    (valid : ∀ p q r, P p q r → Tri (Lift E) p q r) :
    UniquePage P ↔ ∀ h, UniquePage (fun a b c => P (tile h a) (tile h b) (tile h c)) := by
  constructor
  · intro hp h a b c d hc hd
    exact tile_injective h (hp _ _ _ _ hc hd)
  · intro hp p q r s hr hs
    obtain ⟨h,a,b,c,t,ha,hb,hc⟩ := triangle_exists two six irr (valid _ _ _ hr)
    obtain ⟨k,u,v,w,_,ku,kv,kw⟩ := triangle_exists two six irr (valid _ _ _ hs)
    have ne : a≠b := by rintro rfl; exact irr _ t.1
    obtain ⟨rfl,rfl,rfl⟩ := edge_unique two ne (ha.trans ku.symm) (hb.trans kv.symm)
    rw [←hc,←kw]
    rw [←ha,←hb,←hc] at hr
    rw [←ha,←hb,←kw] at hs
    exact congrArg (tile _) (hp _ _ _ _ _ hr hs)


/-- Counting directed edges and ordered triangles for arbitrary feasible
predicates. No finite choice of seed or of labels is fixed. -/
abbrev Edges {A : Type*} (C : A → A → Prop) := {s : A × A // C s.1 s.2}
abbrev Pages {A : Type*} (P : A → A → A → Prop) :=
  {s : A × A × A // P s.1 s.2.1 s.2.2}

def onPair (C : Pt K → Pt K → Prop) (h : Pt K) (a b : K) :=
  C (tile h a) (tile h b)
def onTriple (P : Pt K → Pt K → Pt K → Prop) (h : Pt K) (a b c : K) :=
  P (tile h a) (tile h b) (tile h c)

def sendPair (C : Pt K → Pt K → Prop) :
    (Σ h, Edges (onPair C h)) → Edges C
  | ⟨h,⟨(a,b),e⟩⟩ => ⟨(tile h a,tile h b),e⟩

def sendTriple (P : Pt K → Pt K → Pt K → Prop) :
    (Σ h, Pages (onTriple P h)) → Pages P
  | ⟨h,⟨(a,b,c),e⟩⟩ => ⟨(tile h a,tile h b,tile h c),e⟩

theorem pair_bijection (two : (2:K)≠0)
    {E : K → K → Prop} (irr : ∀ a, ¬ E a a)
    (C : Pt K → Pt K → Prop) (valid : ∀ p q, C p q → Lift E p q) :
    Function.Bijective (sendPair C) := by
  constructor
  · rintro ⟨h,⟨⟨a,b⟩,e⟩⟩ ⟨k,⟨⟨c,d⟩,_⟩⟩ he
    have hv := lift_reflect two irr (h:=h) (a:=a) (b:=b) (valid _ _ e)
    have ab : a≠b := by rintro rfl; exact irr _ hv
    have ep : (tile h a,tile h b) = (tile k c,tile k d) := congrArg Subtype.val he
    obtain ⟨x,y⟩ := Prod.mk.inj ep
    obtain ⟨rfl,rfl,rfl⟩ := edge_unique two ab x y
    rfl
  · rintro ⟨⟨p,q⟩,e⟩
    obtain ⟨h,a,b,_,ha,hb⟩ := edge_exists (valid p q e)
    subst p; subst q
    exact ⟨⟨h,⟨(a,b),e⟩⟩,rfl⟩

theorem triple_bijection (two : (2:K)≠0) (six : (6:K)≠0)
    {E : K → K → Prop} (irr : ∀ a, ¬ E a a)
    (P : Pt K → Pt K → Pt K → Prop)
    (valid : ∀ p q r, P p q r → Tri (Lift E) p q r) :
    Function.Bijective (sendTriple P) := by
  constructor
  · rintro ⟨h,⟨⟨a,b,c⟩,e⟩⟩ ⟨k,⟨⟨u,v,w⟩,_⟩⟩ he
    have hv := lift_reflect two irr (h:=h) (a:=a) (b:=b) (valid _ _ _ e).1
    have ab : a≠b := by rintro rfl; exact irr _ hv
    have ep : (tile h a,tile h b,tile h c) = (tile k u,tile k v,tile k w) :=
      congrArg Subtype.val he
    obtain ⟨x,yz⟩ := Prod.mk.inj ep
    obtain ⟨y,z⟩ := Prod.mk.inj yz
    obtain ⟨rfl,rfl,rfl⟩ := edge_unique two ab x y
    have cw := tile_injective _ z
    subst w
    rfl
  · rintro ⟨⟨p,q,r⟩,e⟩
    obtain ⟨h,a,b,c,_,ha,hb,hc⟩ := triangle_exists two six irr (valid p q r e)
    subst p; subst q; subst r
    exact ⟨⟨h,⟨(a,b,c),e⟩⟩,rfl⟩

theorem count_pairs [Fintype (Pt K)] (two : (2:K)≠0)
    {E : K → K → Prop} (irr : ∀ a, ¬ E a a)
    (C : Pt K → Pt K → Prop) (valid : ∀ p q, C p q → Lift E p q)
    [Fintype (Edges C)] [∀ h, Fintype (Edges (onPair C h))] :
    Fintype.card (Edges C) = ∑ h : Pt K, Fintype.card (Edges (onPair C h)) := by
  rw [← Fintype.card_sigma]
  exact (Fintype.card_congr (Equiv.ofBijective _ (pair_bijection two irr C valid))).symm

theorem count_triples [Fintype (Pt K)] (two : (2:K)≠0) (six : (6:K)≠0)
    {E : K → K → Prop} (irr : ∀ a, ¬ E a a)
    (P : Pt K → Pt K → Pt K → Prop)
    (valid : ∀ p q r, P p q r → Tri (Lift E) p q r)
    [Fintype (Pages P)] [∀ h, Fintype (Pages (onTriple P h))] :
    Fintype.card (Pages P) = ∑ h : Pt K, Fintype.card (Pages (onTriple P h)) := by
  rw [← Fintype.card_sigma]
  exact (Fintype.card_congr (Equiv.ofBijective _ (triple_bijection two six irr P valid))).symm


/-- Conversely, independently prescribed local selections can be glued. -/
def assemblePair (C : Pt K → K → K → Prop) (p q : Pt K) :=
  ∃ h a b, C h a b ∧ tile h a=p ∧ tile h b=q
def assembleTriple (P : Pt K → K → K → K → Prop) (p q r : Pt K) :=
  ∃ h a b c, P h a b c ∧ tile h a=p ∧ tile h b=q ∧ tile h c=r

theorem pair_inverse (two : (2:K)≠0) {E : K → K → Prop} (irr : ∀ a, ¬ E a a)
    (C : Pt K → K → K → Prop) (valid : ∀ h a b, C h a b → E a b) :
    onPair (assemblePair C) = C := by
  funext h a b
  apply propext
  constructor
  · rintro ⟨k,u,v,e,x,y⟩
    have uv : u≠v := by rintro rfl; exact irr _ (valid _ _ _ e)
    obtain ⟨rfl,rfl,rfl⟩ := edge_unique two uv x y
    exact e
  · exact fun e => ⟨h,a,b,e,rfl,rfl⟩

theorem triple_inverse (two : (2:K)≠0) {E : K → K → Prop} (irr : ∀ a, ¬ E a a)
    (P : Pt K → K → K → K → Prop) (valid : ∀ h a b c, P h a b c → Tri E a b c) :
    onTriple (assembleTriple P) = P := by
  funext h a b c
  apply propext
  constructor
  · rintro ⟨k,u,v,w,e,x,y,z⟩
    have uv : u≠v := by rintro rfl; exact irr _ (valid _ _ _ _ e).1
    obtain ⟨rfl,rfl,rfl⟩ := edge_unique two uv x y
    have eq := tile_injective _ z
    subst c
    exact e
  · exact fun e => ⟨h,a,b,c,e,rfl,rfl,rfl⟩

theorem assemble_covers (two : (2:K)≠0) (six : (6:K)≠0)
    {E : K → K → Prop} (irr : ∀ a, ¬ E a a)
    (C : Pt K → K → K → Prop) (valid : ∀ h a b, C h a b → E a b)
    (hc : ∀ h, Covers E (C h)) :
    (∀ p q, assemblePair C p q → Lift E p q) ∧ Covers (Lift E) (assemblePair C) := by
  constructor
  · rintro p q ⟨h,a,b,e,rfl,rfl⟩
    exact lift_edge h (valid _ _ _ e)
  · apply (covers_iff two six irr _).mpr
    change ∀ h, Covers E (onPair (assemblePair C) h)
    rw [pair_inverse two irr C valid]
    exact hc

theorem assemble_packings (two : (2:K)≠0) (six : (6:K)≠0)
    {E : K → K → Prop} (irr : ∀ a, ¬ E a a)
    (P : Pt K → K → K → K → Prop) (valid : ∀ h a b c, P h a b c → Tri E a b c)
    (hp : ∀ h, UniquePage (P h)) :
    (∀ p q r, assembleTriple P p q r → Tri (Lift E) p q r) ∧
    UniquePage (assembleTriple P) := by
  have v : ∀ p q r, assembleTriple P p q r → Tri (Lift E) p q r := by
    rintro p q r ⟨h,a,b,c,e,rfl,rfl,rfl⟩
    obtain ⟨ab,bc,ac⟩ := valid _ _ _ _ e
    exact ⟨lift_edge h ab,lift_edge h bc,lift_edge h ac⟩
  refine ⟨v,(packing_iff two six irr _ v).mpr ?_⟩
  change ∀ h, UniquePage (onTriple (assembleTriple P) h)
  rw [triple_inverse two irr P valid]
  exact hp


/-- A target off the vertical plane, written with y=x*Y, z=x^3-3*x*D.
If t*L=D=(x-t)*R then the first tail and last head vary injectively
with t when D is nonzero. -/
theorem two_step (x Y D t L R a b : K)
    (hl : t*L=D) (hr : (x-t)*R=D)
    (ha : 2*a=Y-x+L) (hb : 2*b=Y+x-R) :
    step a (a+t) ⋆ step (b-(x-t)) b = (⟨x,x*Y,x^3-3*x*D⟩ : Pt K) := by
  simp only [step,prod,Pt.mk.injEq]
  constructor
  · ring
  have h1 : (a+t)^2-a^2 = D+t*(Y-x)+t^2 := by
    linear_combination t*ha + hl
  have h2 : b^2-(b-(x-t))^2 = (x-t)*(Y+x)-(x-t)^2-D := by
    linear_combination (x-t)*hb - hr
  rw [h1,h2]
  constructor <;> ring

theorem no_two_central (a b c d : K)
    (hv : (step a b ⋆ step c d).x=0) (hw : (step a b ⋆ step c d).y=0) :
    (step a b ⋆ step c d).z=0 := by
  have hm : d-c= -(b-a) := by
    exact eq_neg_of_add_eq_zero_left (by simpa only [step,prod,add_comm] using hv)
  have hn : d^2-c^2= -(b^2-a^2) := by
    exact eq_neg_of_add_eq_zero_left (by simpa only [step,prod,add_comm] using hw)
  simp only [step,prod]
  rw [hm,hn]
  ring

#print axioms two_step
#print axioms no_two_central

#print axioms pair_inverse
#print axioms triple_inverse
#print axioms assemble_covers
#print axioms assemble_packings

#print axioms pair_bijection
#print axioms triple_bijection
#print axioms count_pairs
#print axioms count_triples

#print axioms assoc
#print axioms left_inv
#print axioms right_inv
#print axioms cancel_left
#print axioms cancel_right
#print axioms advance
#print axioms tile_injective
#print axioms step_unique
#print axioms central
#print axioms composable
#print axioms lift_edge
#print axioms edge_exists
#print axioms edge_unique
#print axioms lift_reflect
#print axioms triangle_exists
#print axioms covers_iff
#print axioms packing_iff
end CayleyTransport
