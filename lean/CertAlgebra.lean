import CoreInt
import Gate
import Mathlib.RingTheory.RootsOfUnity.Complex

/- Module PosStep -/
namespace Wave.SOS
variable {n : ℕ}

def evalQ (A : ZMat n) (x : Fin n → ℝ) : ℝ := ∑ i, ∑ j,(A i j:ℝ)*x i*x j
def Nonneg (A : ZMat n) : Prop := ∀ x, 0 ≤ evalQ A x
def Symm (A : ZMat n) : Prop := ∀ i j, A i j = A j i

theorem step_symm {A : ZMat (n+1)} (h : Symm A) : Symm (step A) := by
  intro i j
  unfold step shiftedZ rest
  rw [h i.succ j.succ,neg_mul,mul_comm (edge A i),neg_mul]
  by_cases e : i=j
  · simp [e]
  · simp [e,Ne.symm e]

theorem diag_correct (p a b c : ℤ) (i j : Fin n) :
    (p:ℝ)*c-(a:ℝ)*b =
      (p:ℝ)*(shiftedZ n i j p a b c:ℝ) +
      ((-a*b%p:ℤ):ℝ) + (if i=j then (n:ℝ)*p else 0) := by
  have e := Int.emod_add_mul_ediv (-a*b) p
  have ee : ((-a*b%p:ℤ):ℝ)+(p:ℝ)*((-a*b/p:ℤ):ℝ)=-(a:ℝ)*b := by exact_mod_cast e
  unfold shiftedZ
  split <;> push_cast <;> linarith only [ee]

theorem entry_lower (p a b c : ℤ) (hp : 0 < p) (i j : Fin n) (x : Fin n → ℝ) :
    (p:ℝ)*(shiftedZ n i j p a b c:ℝ)*x i*x j +
      (if i=j then (n:ℝ)*p*x i^2 else 0) - (p:ℝ)/2*(x i^2+x j^2) ≤
      ((p:ℝ)*c-(a:ℝ)*b)*x i*x j := by
  let r : ℝ := ((-a*b%p:ℤ):ℝ)
  have hr : 0 ≤ r := by unfold r; exact_mod_cast Int.emod_nonneg (-a*b) hp.ne'
  have hpr : r ≤ p := by unfold r; exact_mod_cast (Int.emod_lt_of_pos (-a*b) hp).le
  have hz := mul_nonneg hr (sq_nonneg (x i+x j))
  have hs := mul_nonneg (sub_nonneg.mpr hpr) (add_nonneg (sq_nonneg (x i)) (sq_nonneg (x j)))
  rw [diag_correct p a b c i j]
  dsimp only [r] at hz hs
  by_cases e : i=j
  · subst j; simp only [if_true]; linarith only [hz,hs]
  · simp only [if_neg e]; linarith only [hz,hs]

theorem bound_step {A : ZMat (n+1)} (hp : 0 < A 0 0) (x : Fin n → ℝ) :
    (A 0 0:ℝ)*evalQ (step A) x ≤
      (A 0 0:ℝ)*evalQ (rest A) x - (∑ i, (edge A i:ℝ)*x i)^2 := by
  let p := A 0 0
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      entry_lower p (edge A i) (edge A j) (rest A i j) hp i j x
  have he (i j : Fin n) :
      ((p:ℝ)*rest A i j - (edge A i:ℝ)*edge A j)*x i*x j =
      (p:ℝ)*((rest A i j:ℝ)*x i*x j) - (edge A i:ℝ)*x i*((edge A j:ℝ)*x j) := by ring
  have ef (i j : Fin n) :
      (p:ℝ)*(shiftedZ n i j p (edge A i) (edge A j) (rest A i j):ℝ)*x i*x j =
      (p:ℝ)*((step A i j:ℝ)*x i*x j) := by
    change (p:ℝ)*(step A i j:ℝ)*x i*x j = _
    ring
  simp only [he,ef,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,← Finset.mul_sum,← Finset.sum_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  unfold evalQ
  dsimp only [p] at hh
  linarith only [hh]

end Wave.SOS

#print axioms Wave.SOS.bound_step

/- Module Round -/
namespace Wave.SOS
variable {n : ℕ}

theorem head_formula {A : ZMat (n+1)} (h : Symm A) (x : Fin (n+1) → ℝ) :
    let y : Fin n → ℝ := fun i => x i.succ
    evalQ A x = (A 0 0:ℝ)*x 0^2+2*x 0*(∑ i,(edge A i:ℝ)*y i)+evalQ (rest A) y := by
  dsimp only
  have h1 (i : Fin n) : (A 0 i.succ:ℝ)*x 0*x i.succ = x 0*((edge A i:ℝ)*x i.succ) := by
    unfold edge
    ring
  have h2 (i : Fin n) : (A i.succ 0:ℝ)*x i.succ*x 0 = x 0*((edge A i:ℝ)*x i.succ) := by
    rw [h i.succ 0]
    unfold edge
    ring
  simp only [evalQ,Fin.sum_univ_succ,Finset.sum_add_distrib,h1,h2,← Finset.mul_sum,rest]
  ring

theorem step_preserves {A : ZMat (n+1)} (hs : Symm A) (hp : 0 < A 0 0)
    (h : Nonneg (step A)) : Nonneg A := by
  intro x
  let y : Fin n → ℝ := fun i => x i.succ
  have h0 : (0:ℝ) < A 0 0 := by exact_mod_cast hp
  have hb := (mul_nonneg h0.le (h y)).trans (bound_step hp y)
  apply nonneg_of_mul_nonneg_left _ h0
  rw [head_formula hs]
  have e := sq_nonneg ((A 0 0:ℝ)*x 0+(∑ i,(edge A i:ℝ)*y i))
  dsimp only [y] at hb e
  linarith only [hb,e]

def memo {α : Type} (f : Fin n → α) : Fin n → α :=
  let a := Array.ofFn f
  fun i => a[i.val]'(by simp only [a,Array.size_ofFn]; exact i.isLt)

theorem memo_eq {α : Type} (f : Fin n → α) : memo f = f := by
  funext i
  simp [memo]
def table (A : ZMat n) : ZMat n :=
  let T := memo (fun i => memo (fun j => if i ≤ j then A i j else 0))
  fun i j => if i ≤ j then T i j else T j i
theorem table_eq {A : ZMat n} (h : Symm A) : table A=A := by
  funext i j
  simp only [table,memo_eq]
  by_cases e : i ≤ j
  · simp [e]
  · simp [e,le_of_not_ge e,h j i]

def checkQ : (n : ℕ) → ZMat n → Bool
  | 0, _ => true
  | d+1, A => decide (0 < A 0 0) && checkQ d (table (step A))

theorem verified (A : ZMat n) (hs : Symm A) (h : checkQ n A) : Nonneg A := by
  induction n with
  | zero => intro x; simp [evalQ]
  | succ n ih =>
    rw [checkQ,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hp,he⟩ := h
    rw [table_eq (step_symm hs)] at he
    exact step_preserves hs hp (ih _ (step_symm hs) he)

end Wave.SOS

#print axioms Wave.SOS.verified

/- Module Tokens -/
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

open Atom
def readZ (X Q : Op) : Atom → ℂ
  | unity => 1
  | entry q i j => if q then Q i j else X i j

theorem charge_dual (a : Atom) : charge (dual a) = -charge a := by
  cases a <;> simp [dual,charge]
theorem read_dual {X Q : Op} (hx : X.IsHermitian) (hq : Q.IsHermitian) (a : Atom) :
    readZ X Q (dual a) = star (readZ X Q a) := by
  cases a with
  | unity => simp [readZ,dual]
  | entry q i j => cases q
                   · exact (hx.apply j i).symm
                   · exact (hq.apply j i).symm

def unrot (X Q : Op) (a b : Atom) : ℝ :=
  if charge a + charge b = 0 then (readZ X Q a * readZ X Q b).re else 0
def valF (X Q : Op) (f : Form) : ℝ := (f.map fun t => (t.c:ℝ)*unrot X Q t.a t.b).sum
variable {X Q : Op}

@[simp] theorem val_nil : valF X Q [] = 0 := by simp [valF]
@[simp] theorem val_cons (t : Term) (f : Form) :
    valF X Q (t::f) = (t.c:ℝ)*unrot X Q t.a t.b+valF X Q f := by simp [valF]
@[simp] theorem val_append (f g : Form) :
    valF X Q (f++g) = valF X Q f+valF X Q g := by simp [valF]
@[simp] theorem val_mono (c : ℤ) (a b : Atom) :
    valF X Q (mono c a b) = (c:ℝ)*unrot X Q a b := by
  unfold mono
  split
  next h => rcases h with rfl|h <;> simp_all [unrot]
  next => simp
@[simp] theorem val_times (c : ℤ) (f : Form) :
    valF X Q (timesF c f) = (c:ℝ)*valF X Q f := by
  by_cases e : c=0
  · simp [e,timesF]
  simp only [timesF,if_neg e]
  induction f with
  | nil => simp
  | cons a l ih => simp [ih,mul_add,mul_assoc]
@[simp] theorem val_tsum {α : Type} (l : List α) (f : α → Form) :
    valF X Q (tsumF l f) = (l.map fun a => valF X Q (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => unfold tsumF at ih ⊢; simp [ih]
@[simp] theorem val_loop (f : I3 → Form) :
    valF X Q (loop f) = ∑ i, valF X Q (f i) := by simp [loop,Fin.sum_univ_three,add_assoc]
@[simp] theorem val_loop9 (f : Idx → Form) :
    valF X Q (loop9 f) = ∑ i, valF X Q (f i) := by
  simp only [loop9,val_loop,Fintype.sum_prod_type]

theorem unrot_free (a b : Atom) (h : charge a+charge b=0) :
    unrot X Q a b = (readZ X Q a * readZ X Q b).re := if_pos h
theorem dual_re {X Q : Op} (hx : X.IsHermitian) (hq : Q.IsHermitian) (a b : Atom) :
    (readZ X Q (dual a)*readZ X Q (dual b)).re = (readZ X Q a*readZ X Q b).re := by
  rw [read_dual hx hq,read_dual hx hq,mul_comm,← star_mul,Complex.star_def,Complex.conj_re]

end
end Wave.SOS

#print axioms Wave.SOS.val_mono
#print axioms Wave.SOS.dual_re

/- Module TraceElim -/
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

open Atom

theorem sum3 {R : Type} [AddCommMonoid R] (f : I3 → R) :
    (loc3.map f).sum = ∑ i, f i := by simp [loc3,Fin.sum_univ_three,add_assoc]
theorem sum9 {R : Type} [AddCommMonoid R] (f : Idx → R) :
    (loc9.map f).sum = ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  simp [loc9,loc3,Fin.sum_univ_three,add_assoc]

variable {X Q : Op} {k : ℕ}
theorem tr_common (h : Common k X Q) (q : Bool) :
    ∑ i, readZ X Q (entry q i i) = (extended k q:ℂ) := by
  cases q
  · simpa [readZ,extended,Matrix.trace] using h.trace
  · simpa [readZ,extended,Matrix.trace] using h.proj.2.2

theorem repl_val (h : Common k X Q) (t : Atom) :
    ((repl k t).map fun p => (p.1:ℂ)*readZ X Q p.2).sum = readZ X Q t := by
  cases t with
  | unity => simp [repl]
  | entry q i j =>
    by_cases e : i=pivot q ∧ j=pivot q
    · obtain ⟨rfl,rfl⟩ := e
      have hh (l : Idx) :
          (fun p : ℤ × Atom => (p.1:ℂ)*readZ X Q p.2)
            (if l=pivot q then (0,unity) else (-1,entry q l l)) =
          (if l=pivot q then readZ X Q (entry q (pivot q) (pivot q)) else 0) -
              readZ X Q (entry q l l) := by
        by_cases hl : l=pivot q <;> simp [hl]
      simp only [repl, and_self,if_true,List.map_cons,List.sum_cons,List.map_map]
      rw [sum9]
      simp only [Function.comp_apply,hh,Finset.sum_sub_distrib,Finset.sum_ite_eq',
        Finset.mem_univ,if_true,tr_common h]
      simp [readZ]
    · simp [repl,e]

theorem repl_ok {p : ℤ × Atom} {t : Atom} (h : p ∈ repl k t) :
    removed p.2=false ∧ charge p.2 = charge t := by
  cases t with
  | unity => simp [repl] at h; simp [h,removed]
  | entry q i j =>
    by_cases e : i=pivot q ∧ j=pivot q
    · obtain ⟨rfl,rfl⟩ := e
      simp only [repl,and_self,if_true,List.mem_cons,List.mem_map] at h
      rcases h with rfl|⟨l,_,rfl⟩
      · simp [removed,charge]
      by_cases hl : l=pivot q <;> simp [hl,removed,charge]
    · simp only [repl,if_neg e,List.mem_singleton] at h
      simp [h,removed,e]

end
end Wave.SOS

#print axioms Wave.SOS.repl_val
#print axioms Wave.SOS.repl_ok

/- Module Layout -/

/- The lookup table is in CoreInt. Sector checks each of its entries. -/

/- Module Sector -/
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def located (t : Atom) : Bool :=
  let b := (charge t).toNat
  decide (b < 11 ∧ position t < width b ∧ atBin b (position t) = t)
theorem all_located (t : Atom) (ht : removed t = false) (hc : 0 ≤ charge t) :
    located t := by
  cases t with
  | unity => decide +kernel
  | entry q i j =>
    have h : ∀ (r : Bool) (a b : Idx), removed (.entry r a b) = false →
          0 ≤ charge (.entry r a b) → located (.entry r a b) = true := by decide +kernel
    exact h q i j ht hc

theorem nonneg_located (t : Atom) (ht : removed t = false) (hc : 0 ≤ charge t) :
    (charge t).toNat < 11 ∧ position t < width (charge t).toNat ∧
      atBin (charge t).toNat (position t) = t := by
  simpa [located] using all_located t ht hc

theorem dual_keep {t : Atom} (ht : removed t = false) : removed (dual t) = false := by
  cases t with
  | unity => rfl
  | entry q i j => simpa [removed,dual,and_comm] using ht

end
end Wave.SOS

#print axioms Wave.SOS.all_located

/- Module Cells -/
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section


theorem addr_inj : Function.Injective address := by
  rintro ⟨b,i,j⟩ ⟨c,u,v⟩ h
  have e := congrArg Fin.val h
  simp only [address] at e
  have hb := bound_width b
  have hc := bound_width c
  have ha : b=c := Fin.ext (by omega)
  subst c
  obtain ⟨rfl,rfl⟩ : i=u ∧ j=v := ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  rfl

theorem bump_item (v : Picture) (x y : Cell) (a : ℤ) :
    item (bump v x a) y = item v y + if x=y then a else 0 := by
  by_cases e : x=y
  · subst y; simp [item,bump]
  have e1 : (address x).val ≠ (address y).val := fun h => e (addr_inj (Fin.ext h))
  simp [item,bump,e,e1]

def weight (X Q : Op) (x : Cell) : ℝ :=
  (readZ X Q (atBin x.1.val x.2.1.val)*star (readZ X Q (atBin x.1.val x.2.2.val))).re
def see (X Q : Op) (v : Canvas) : ℝ := ∑ x, (v x:ℝ)*weight X Q x
def seeP (X Q : Op) (v : Picture) := see X Q (item v)
variable {X Q : Op}
@[simp] theorem see_black : seeP X Q black = 0 := by
  simp [seeP,see,item,black]
@[simp] theorem see_bump (v : Picture) (x : Cell) (c : ℤ) :
    seeP X Q (bump v x c) = seeP X Q v + (c:ℝ)*weight X Q x := by
  simp only [seeP,see,bump_item,Int.cast_add,apply_ite (Int.cast (R:=ℝ)),Int.cast_zero,add_mul,
    ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]

end
end Wave.SOS

#print axioms Wave.SOS.see_bump

/- Module Sparse -/
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section


def measure (X Q : Op) (l : Ink) := (l.map fun x => (x.1:ℝ)*weight X Q x.2).sum
variable {X Q : Op}

@[simp] theorem measure_append (l m : Ink) :
    measure X Q (l++m) = measure X Q l+measure X Q m := by simp [measure]
@[simp] theorem measure_flat {α : Type} (l : List α) (f : α → Ink) :
    measure X Q (l.flatMap f) = (l.map fun a => measure X Q (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem place_eq (d : ℤ) {a b : Atom} (ha : removed a = false) (hb : removed b = false)
    (hc : charge a=charge b) (h0 : 0 ≤ charge a) :
    measure X Q (place d a b) = (d:ℝ)*(readZ X Q a*star (readZ X Q b)).re := by
  obtain ⟨h1,h2,h3⟩ := nonneg_located a ha h0
  have e := nonneg_located b hb (hc ▸ h0)
  rw [← hc] at e
  simp [place,h1,h2,e.2.1,measure,weight,h3,e.2.2]

theorem front_eq (hx : X.IsHermitian) (hq : Q.IsHermitian) (d : ℤ) {a b : Atom}
    (ha : removed a = false) (hb : removed b = false) (hc : charge a+charge b=0) :
    measure X Q (front d a b) = (d:ℝ)*(readZ X Q a*readZ X Q b).re := by
  unfold front
  split
  · rw [place_eq d (dual_keep ha) hb (by rw [charge_dual];omega) (by rw [charge_dual];omega),
      read_dual hx hq,mul_comm (star _),← star_mul,Complex.star_def,Complex.conj_re]
  · rw [place_eq d ha (dual_keep hb) (by rw [charge_dual];omega) (by omega),
      read_dual hx hq,star_star]

theorem both_eq (hx : X.IsHermitian) (hq : Q.IsHermitian) (d : ℤ) {a b : Atom}
    (ha : removed a = false) (hb : removed b = false) (hc : charge a+charge b=0) :
    measure X Q (both d a b) = 2*(d:ℝ)*(readZ X Q a*readZ X Q b).re := by
  unfold both
  split
  · rw [measure_append,front_eq hx hq d ha hb hc,front_eq hx hq d hb ha (by omega),
        mul_comm (readZ X Q b)]
    ring
  · rw [front_eq hx hq _ ha hb hc]
    push_cast
    rfl

theorem paint_ok (r : ℤ) (v : Picture) (l : Ink) :
    seeP X Q (paint v r l) = seeP X Q v + (r:ℝ)*measure X Q l := by
  induction l generalizing v with
  | nil => simp [paint,measure]
  | cons p l ih =>
    change seeP X Q (paint (bump v p.2 (r*p.1)) r l) = _
    rw [ih,see_bump]
    simp [measure,mul_add,mul_assoc,add_assoc]

end
end Wave.SOS

#print axioms Wave.SOS.both_eq
#print axioms Wave.SOS.paint_ok

/- Module ViewCheck -/
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

theorem asBlock_symm (v : Canvas) (b : Block) : Symm (asBlock v b) :=
  fun _ _ => add_comm _ _
def checkBlock (v : Canvas) (b : Block) : Bool :=
  checkQ (width b.val) (table (asBlock v b))
def scan (v : Canvas) : Bool :=
  (List.finRange 11).all fun b => checkBlock v b
theorem scan_block {v : Canvas} (h : scan v) (b : Block) : Nonneg (asBlock v b) := by
  have e := List.all_eq_true.mp h b (List.mem_finRange _)
  rw [checkBlock,table_eq (asBlock_symm v b)] at e
  exact verified _ (asBlock_symm v b) e

theorem diag_value (v : Canvas) (b : Block) (f : Px b → ℝ) :
    evalQ (asBlock v b) f =
      2 * ∑ i, ∑ j, (v ⟨b,i,j⟩:ℝ)*f i*f j := by
  simp only [evalQ,asBlock,Int.cast_add,add_mul,Finset.sum_add_distrib]
  rw [two_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem scan_ok (X Q : Op) {v : Canvas} (h : scan v) : 0 ≤ see X Q v := by
  rw [see,Fintype.sum_sigma]
  refine Finset.sum_nonneg fun b _ => ?_
  let z := fun i : Px b => readZ X Q (atBin b.val i.val)
  let x := fun i => (z i).re
  let y := fun i => (z i).im
  have hx := scan_block h b x
  have hy := scan_block h b y
  rw [diag_value] at hx hy
  rw [Fintype.sum_prod_type]
  have he (i j : Px b) : (v ⟨b,i,j⟩:ℝ)*weight X Q ⟨b,i,j⟩ =
      (v ⟨b,i,j⟩:ℝ)*x i*x j+(v ⟨b,i,j⟩:ℝ)*y i*y j := by
    change (v ⟨b,i,j⟩:ℝ)*(z i * star (z j)).re = _
    simp only [x,y,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  simp only [he,Finset.sum_add_distrib]
  linarith only [hx,hy]

theorem see_combine (X Q : Op) (u : List (ℤ × Picture)) :
    see X Q (combine u) = (u.map fun p => (p.1:ℝ)*seeP X Q p.2).sum := by
  induction u with
  | nil => simp [see,combine]
  | cons p l ih =>
    have he (i : Cell) : combine (p::l) i = p.1*item p.2 i+combine l i := rfl
    rw [List.map_cons,List.sum_cons,← ih]
    simp only [seeP,see,he,Int.cast_add,Int.cast_mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum,
      mul_assoc]

end
end Wave.SOS

#print axioms Wave.SOS.scan_ok
#print axioms Wave.SOS.see_combine

/- Module Project -/
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section


variable {k : ℕ} {X Q : Op}

theorem weighted_re {α : Type} (l : List α) (f : α → ℂ) (z : ℂ) (r : ℝ) :
    (l.map fun i => r*(z * f i).re).sum = r*(z * (l.map f).sum).re := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add,Complex.add_re]

theorem dotInk_ok (h : Common k X Q) (t : Term) :
    measure X Q (dotInk k t) = 2*(t.c:ℝ)*unrot X Q t.a t.b := by
  unfold dotInk unrot
  split
  next hc =>
    simp only [measure_flat]
    let v := fun p : ℤ × Atom => (p.1:ℂ)*readZ X Q p.2
    have e (p : ℤ × Atom) (hp : p ∈ repl k t.a) :
        ((repl k t.b).map fun q => measure X Q (both (t.c*p.1*q.1) p.2 q.2)).sum =
            (2*(t.c:ℝ)) * (readZ X Q t.b * v p).re := by
      rw [mul_comm (readZ X Q t.b),← repl_val h t.b,← weighted_re]
      congr 1
      refine List.map_congr_left fun q hq => ?_
      obtain ⟨ha,h1⟩ := repl_ok hp
      obtain ⟨hb,h2⟩ := repl_ok hq
      rw [both_eq h.herm h.proj.1 _ ha hb (by rwa [h1,h2])]
      simp only [v,Complex.mul_re,Complex.mul_im,Int.cast_mul,Complex.intCast_re,
        Complex.intCast_im]
      ring
    rw [List.map_congr_left e,weighted_re]
    change 2*(t.c:ℝ)* (readZ X Q t.b * ((repl k t.a).map v).sum).re = _
    rw [show ((repl k t.a).map v).sum = readZ X Q t.a from repl_val h _,mul_comm (readZ X Q t.b)]
  next => simp [measure]

theorem project_ok (h : Common k X Q) (f : Form) :
    measure X Q (project k f) = 2*valF X Q f := by
  induction f with
  | nil => simp [project,measure]
  | cons a l ih =>
    change measure X Q (dotInk k a ++ project k l) = _
    rw [measure_append,dotInk_ok h,ih,val_cons]
    ring
theorem brew_ok (h : Common k X Q) (f : Form) :
    seeP X Q (brew k f) = 2*valF X Q f := by
  simp [brew,paint_ok,project_ok h]
theorem brew_nonneg (h : Common k X Q) (f : Form) (hc : scan (item (brew k f))) :
    0 ≤ valF X Q f := by
  have he : 0 ≤ seeP X Q (brew k f) := scan_ok _ _ hc
  rw [brew_ok h] at he
  linarith only [he]

end
end Wave.SOS

#print axioms Wave.SOS.brew_nonneg

/- Module Stable -/
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section


variable {n : ℕ}
theorem solid_eq (A : ZMat n) : fromSolid (solid A)=table A := by
  funext i j
  simp only [solid,fromSolid,Vector.getElem_ofFn,Fin.eta,table,memo_eq]
theorem stable_eq (A : ZMat n) : stable n (solid A) = checkQ n (table A) := by
  induction n with
  | zero => rfl
  | succ d ih => rw [stable,checkQ,solid_eq,ih]
theorem test_ok (X Q : Op) {v : Canvas} (h : test v) : 0 ≤ see X Q v := by
  apply scan_ok
  simpa only [test,stable_eq,scan,checkBlock] using h

end
end Wave.SOS

#print axioms Wave.SOS.test_ok

/- Module Basics -/
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

open Atom
variable {X Q : Op} {k : ℕ}

def target (k : ℕ) :=
  baseF (cash k*10^19) ++ timesF (-(10^24)) (traceF true)

@[simp] theorem val_base (c : ℤ) : valF X Q (baseF c) = (c:ℝ) := by
  simp [baseF,unrot,charge,readZ]
theorem val_trace (q : Bool) :
    valF X Q (traceF q) = (X*(if q then Q else X)).trace.re := by
  simp only [traceF,val_loop9,val_mono,Int.cast_one,one_mul,Matrix.trace,diag_apply,
    Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [unrot_free _ _ (by simp [charge])]
  cases q <;> rfl
theorem val_target (h : Common k X Q) : valF X Q (target k) < 0 := by
  have e := h.score
  unfold price at e
  rw [target,val_append,val_base,val_times,val_trace,if_pos rfl]
  push_cast
  linarith only [e]

theorem proj_val (h : Common k X Q) {i j : Idx} (e : degree i=degree j) :
    valF X Q (projEq i j)=0 := by
  have he := congrArg (fun M : Op => (M i j).re) h.proj.2.1
  simp only [Matrix.mul_apply,Complex.re_sum] at he
  simp only [projEq,val_append,val_loop9,val_mono,unrot,Qc,charge,e,
    sub_add_sub_cancel,sub_self,add_zero,if_true,readZ,mul_one,Int.cast_one,Int.cast_neg,
    neg_mul,one_mul]
  exact sub_eq_zero.mpr he
theorem comm_val (h : X*Q=Q*X) {i j : Idx} (e : degree i=degree j) :
    valF X Q (commEq i j)=0 := by
  have he := congrArg (fun M : Op => (M i j).re) h
  simp only [Matrix.mul_apply,Complex.re_sum] at he
  simp only [commEq,val_append,val_loop9,val_mono,unrot,Xc,Qc,charge,e,
    sub_add_sub_cancel,sub_self,if_true,readZ,Bool.false_eq_true,if_false,Int.cast_one,Int.cast_neg,
    neg_mul,one_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  exact sub_eq_zero.mpr he
theorem proj_list_zero (h : Common k X Q) : ∀ f ∈ projList, valF X Q f = 0 := by
  intro f hf
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
  exact proj_val h (of_decide_eq_true (List.mem_filter.mp hp).2)
theorem comm_list_zero (h : X*Q=Q*X) : ∀ f ∈ commList, valF X Q f = 0 := by
  intro f hf
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
  exact comm_val h (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hp).1).2)

theorem combo_zero (u : List ℤ) {fs : List Form} (h : ∀ f ∈ fs, valF X Q f = 0) :
    valF X Q (combo u fs) = 0 := by
  induction u generalizing fs with
  | nil => simp [combo]
  | cons r rs ih =>
    cases fs with
    | nil => simp [combo]
    | cons f fs =>
      simp only [List.forall_mem_cons] at h
      simp [combo,h.1,ih h.2]
theorem combo_pos (u : List ℤ) {fs : List Form} (h : ∀ f ∈ fs, 0 ≤ valF X Q f) :
    0 ≤ valF X Q (combo (u.map (fun r => (r.natAbs:ℤ))) fs) := by
  induction u generalizing fs with
  | nil => simp [combo]
  | cons r rs ih =>
    cases fs with
    | nil => simp [combo]
    | cons f fs =>
      simp only [List.forall_mem_cons] at h
      rw [List.map_cons,combo,val_append,val_times]
      exact add_nonneg (mul_nonneg (by positivity) h.1) (ih h.2)

end
end Wave.SOS

#print axioms Wave.SOS.val_target
#print axioms Wave.SOS.combo_pos

/- Module Defects -/
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

open Atom
def flipOp (f : Bool) (X : Op) : Op := if f then Wave.Cube.turn X else X
theorem flip_ent (f : Bool) (X : Op) (i a j b : I3) :
    (flipOp f X) (i,a) (j,b) = X (ax f i a) (ax f j b) := by cases f <;> rfl
theorem flip_h {X : Op} (hx : X.IsHermitian) (f : Bool) : (flipOp f X).IsHermitian := by
  cases f
  · exact hx
  · exact Matrix.IsHermitian.ext fun _ _ => hx.apply _ _
theorem flip_bp {X : Op} (hx : BP X) (f : Bool) : BP (flipOp f X) := by
  cases f
  · exact hx
  · exact bp_turn hx
variable {X Q : Op}
theorem re_diag (h : X.IsHermitian) (i : Idx) : (X i i).im=0 := by
  have h0 := congrArg Complex.im (h.apply i i)
  simp only [Complex.star_def,Complex.conj_im] at h0
  linarith only [h0]
theorem diag_pair (h : X.IsHermitian) (x y : Idx) :
    valF X Q (mono 1 (Xc x x) (Xc y y) ++ mono (-1) (Xc x y) (Xc y x)) =
    (X x x).re*(X y y).re-‖X x y‖^2 := by
  rw [val_append,val_mono,val_mono,unrot_free _ _ (by simp [charge]),
    unrot_free _ _ (by simp [charge])]
  change ((1:ℤ):ℝ)*(X x x*X y y).re+((-1:ℤ):ℝ)*(X x y*X y x).re=_
  rw [← h.apply y x,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,Complex.mul_re,re_diag h x]
  simp [sub_eq_add_neg]

theorem deficit_pos (h : BP X) (f : Bool) (i j : I3) :
    0 ≤ valF X Q (deficit f i j) := by
  simp only [deficit,val_loop,diag_pair h.1,← flip_ent,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← Finset.sum_mul]
  have e := bp_basis (flip_bp h f) i j
  rw [norm_unroll] at e
  simpa only [sub_nonneg,marg,Matrix.trace,diag_apply,of_apply,Complex.re_sum,sliceA] using e
theorem loss_pos (h : BP X) : ∀ t ∈ lossList, 0 ≤ valF X Q t := by
  intro t ht
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
  rw [val_append]
  exact add_nonneg (deficit_pos h _ _ _) (deficit_pos h _ _ _)

end
end Wave.SOS

#print axioms Wave.SOS.loss_pos

/- Module GForm -/
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

open Atom
variable {X Q : Op}
theorem fdiag (Y : Op) (a : Shape) :
    rv Y (diagv a) = ∑ i, ∑ j, a i*a j*(Y (i,i) (j,j)).re := by
  simp [rv,dotProduct,diagv,Matrix.mulVec,Fintype.sum_prod_type,apply_ite star,ite_mul,mul_ite,
    Finset.mul_sum,Complex.re_sum,mul_assoc,mul_comm,mul_left_comm]

theorem lineG_ok (b : Z3) :
    valF X Q (lineG b) = rv (rowPT X) (diagv (lift3 b)) := by
  rw [fdiag]
  simp only [lineG,val_loop,val_mono,lift3,Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [unrot_free _ _ (by simp [ptTag,Xc,charge,degree,add_comm])]
  simp only [readZ,ptTag,Xc,Bool.false_eq_true,if_false,mul_one]
  rfl

theorem quadG_ok (b : Z3) :
    valF X Q (quadG b) = rv (rowPT X*rowPT X) (diagv (lift3 b)) := by
  rw [fdiag]
  simp only [quadG,val_loop,val_loop9,val_mono,lift3,Int.cast_mul,Matrix.mul_apply,Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun r _ => ?_
  rw [unrot_free _ _ (by simp only [ptTag,Xc,charge,degree,Nat.cast_add]; ring)]
  rfl
theorem spec_ok (d l h : ℤ) (b : Z3) :
    valF X Q (specG d l h b) = pointG (rowPT X) d l h (diagv (lift3 b)) := by
  simp only [specG,val_append,val_times,lineG_ok,quadG_ok,val_base,pointG,norm_diag,
    Int.cast_mul,Int.cast_add,Int.cast_neg,Int.cast_pow,show dotZ b b = dot3 b b from rfl,cast_dot]
  ring

def capG (k : ℕ) (B : Band) (r : CapRow) : Form :=
  timesF radius (specG (den k) B.lo B.hi r.b) ++
    baseF ((B.lo+den k/2)*(B.hi+den k/2)*r.r*dot3 r.b r.b)
theorem capG_ok (k : ℕ) (B : Band) (r : CapRow) :
    valF X Q (capG k B r) = (radius:ℝ)*corrected k B (rowPT X) r := by
  have e : ((den k/2:ℤ):ℝ) = den k / (2:ℝ) := by unfold den; split <;> norm_num
  simp only [capG,val_append,val_times,spec_ok,val_base,Int.cast_mul,Int.cast_add,
    e,cast_dot,corrected,ratio]
  have hp := radius_pos
  field_simp

end
end Wave.SOS

#print axioms Wave.SOS.spec_ok
#print axioms Wave.SOS.capG_ok

/- Module Rotate -/
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section


theorem root_sum {w : ℂ} (hw : IsPrimitiveRoot w 21) {r s : ℕ} (hr : r < 21) (hs : s < 21) :
    (∑ k ∈ Finset.range 21, ((w^k)^r * star ((w^k)^s))) =
    if r=s then (21:ℂ) else 0 := by
  have z : w ≠ 0 := hw.ne_zero (by decide)
  have p : star (w^s) = (w^s)⁻¹ := by
    rw [Complex.star_def,← Complex.inv_eq_conj (by rw [norm_pow,hw.norm'_eq_one (by decide),one_pow])]
  have h (k : ℕ) :
      (w^k)^r * star ((w^k)^s) = (w^r * (w^s)⁻¹)^k := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm k r,Nat.mul_comm k s,pow_mul,pow_mul,star_pow,p,mul_pow]
  simp only [h]
  by_cases he : r=s
  · subst s
    simp [mul_inv_cancel₀ (pow_ne_zero r z)]
  rw [if_neg he]
  have hn : w^r * (w^s)⁻¹ ≠ 1 :=
    fun e => he (hw.pow_inj hr hs ((mul_inv_eq_one₀ (pow_ne_zero _ z)).mp e))
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  rw [geom_sum_mul,zero_mul,mul_pow,inv_pow,← pow_mul,← pow_mul,
    Nat.mul_comm r,Nat.mul_comm s,pow_mul,pow_mul,hw.pow_eq_one,one_pow,one_pow,
    inv_one,one_mul,sub_self]


def spin (w : ℂ) (x : Col) : Col := fun i => w^(freq i)*x i
def rotate (w : ℂ) (X : Op) : Op :=
  Matrix.of fun i j => star (w^(degree i))*X i j*(w^(degree j))
def onPlane (X : Op) (a : Shape) : Prop :=
  ∀ x y : Col, star y ⬝ᵥ (fun i => (a i:ℂ)*x i) = 0 →
    0 ≤ (star (tensorCol x y) ⬝ᵥ X *ᵥ tensorCol x y).re

theorem rot_h {X : Op} (hx : X.IsHermitian) (w : ℂ) : (rotate w X).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [rotate,of_apply,star_mul,hx.apply,star_star]
  ring

theorem spin_pair (x y : Col) (w : ℂ) (i : Idx) :
    tensorCol (spin w x) (spin w y) i = w^(degree i) * tensorCol x y i := by
  simp only [tensorCol,spin,degree,pow_add]
  ring
theorem rot_amount (w : ℂ) (X : Op) (x y : Col) :
    star (tensorCol x y) ⬝ᵥ rotate w X *ᵥ tensorCol x y =
    star (tensorCol (spin w x) (spin w y)) ⬝ᵥ X *ᵥ tensorCol (spin w x) (spin w y) := by
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,rotate,of_apply,spin_pair,star_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem spin_dot {w : ℂ} (hw : ‖w‖=1) (a : Shape) (x y : Col) :
    star (spin w y) ⬝ᵥ (fun i => (a i:ℂ)*spin w x i) =
    star y ⬝ᵥ (fun i => (a i:ℂ)*x i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : star (w^freq i)*w^freq i=1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hw,one_pow,
      one_pow,Complex.ofReal_one]
  simp only [Pi.star_apply,spin,star_mul]
  linear_combination star (y i) * (a i:ℂ) * x i * h
theorem rot_plane {X : Op} {a : Shape} (h : onPlane X a) {w : ℂ} (hw : ‖w‖=1) :
    onPlane (rotate w X) a := by
  intro x y hx
  rw [rot_amount]
  exact h _ _ ((spin_dot hw a x y).trans hx)

theorem flip_same (f : Bool) (X : Op) (x y : Col) :
    star (tensorCol x y) ⬝ᵥ flipOp f X *ᵥ tensorCol x y =
    if f then star (tensorCol y x) ⬝ᵥ X *ᵥ tensorCol y x
         else star (tensorCol x y) ⬝ᵥ X *ᵥ tensorCol x y := by
  cases f
  · rfl
  simp only [if_true,flipOp,Wave.Cube.turn,Matrix.mulVec,dotProduct,Pi.star_apply,of_apply,
    tensorCol,Fintype.sum_prod_type,Prod.swap_prod_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_comm]
theorem flip_plane {X : Op} {a : Shape} (h : onPlane X a) (f : Bool) :
    onPlane (flipOp f X) a := by
  intro x y he
  rw [flip_same]
  split
  · apply h
    rw [← star_zero (R:=ℂ),← he]
    simp only [dotProduct,Pi.star_apply,star_sum,star_mul,Complex.star_def,Complex.conj_conj,Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · exact h x y he

end
end Wave.SOS

#print axioms Wave.SOS.flip_plane
#print axioms Wave.SOS.rot_plane
