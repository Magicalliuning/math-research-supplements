import Balance
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def radical (D : Z3) : Shape := fun i => √(D i:ℝ)
def dirD (D : Z3) : Col := fun i => (radical D i:ℂ)
def mult8 (D : Z3) (p : Oct) : ℝ :=
  (sign8 p:ℝ)*D (lead p)*D p.2.1.2*D p.2.2.2
def mon8 (a : Shape) (D : Z3) (p : Oct) : ℝ := mult8 D p*a (lead p)*a (trail p)
def sqrt8 (a : Shape) (D : Z3) (p : Oct) : ℝ :=
    (sign8 p:ℝ)*a (lead p)*a (trail p) *
    (radical D (lead p)*radical D p.2.1.2*radical D p.2.2.2) *
    (radical D (trail p)*radical D p.2.1.1*radical D p.2.2.1)

theorem rad_sq {D : Z3} (h : Dgood D) (i : I3) : radical D i ^2 = (D i:ℝ) :=
  Real.sq_sqrt (by exact_mod_cast h i)
theorem sqrt8_eq (a : Shape) {D : Z3} (hD : Dgood D) {q : Bool} (p : Oct)
    (he : charge (edgeA q p)+charge (edgeB q p)=0) :
    sqrt8 a D p = mon8 a D p := by
  by_cases h : sign8 p = 0
  · simp [sqrt8,mon8,mult8,h]
  obtain ⟨⟨⟨b,c⟩,⟨v,w⟩⟩,⟨⟨g,i⟩,⟨l,j⟩⟩⟩ := p
  have hm := three_match (radical D) (matched (q:=q) (b:=b) (c:=c) (v:=v) (w:=w)
    (g:=g) (i:=i) (h:=l) (j:=j) h he)
  simp only [sqrt8,mon8,mult8,lead,trail]
  rw [← hm,← rad_sq hD,← rad_sq hD i,← rad_sq hD j]
  ring

theorem entry8_cast (b D : Z3) (p : Oct) : (entry8 b D p:ℝ)=mon8 (lift3 b) D p := by
  simp only [entry8,mon8,mult8,lift3,Int.cast_mul]
  ring
def chargeTerm (X Q : Op) (a : Shape) (D : Z3) (q : Bool) (p : Oct) :=
   mon8 a D p*unrot X Q (edgeA q p) (edgeB q p)
def areaReal (X Q : Op) (a : Shape) (D : Z3) (q : Bool) :=
  ∑ b, ∑ c, ∑ v, ∑ w, ∑ g, ∑ i, ∑ h, ∑ j,
    chargeTerm X Q a D q (((b,c),(v,w)),((g,i),(h,j)))
theorem area_unfiltered (b D : Z3) (q : Bool) :
    areaF b D q = tsumF seq8 (single8 b D q) := by
  unfold areaF yes8 tsumF
  generalize seq8=l
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : need8 p
    · simp [h,ih]
    have h0 : single8 b D q p = [] := by
      simp only [need8,decide_eq_true_eq,not_and] at h
      by_cases he : sign8 p=0
      · simp [single8,mono,entry8,he]
      · have hm : charge (edgeA q p)+charge (edgeB q p) ≠ 0 := by rw [neutral]; exact h he
        simp [single8,mono,hm]
    simp [h,h0,ih]
theorem areaF_cast (X Q : Op) (b D : Z3) (q : Bool) :
    valF X Q (areaF b D q) = areaReal X Q (lift3 b) D q := by
  rw [area_unfiltered,val_tsum]
  simp only [seq8,seq4,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
    Function.comp_def,sum9,Fintype.sum_prod_type,areaReal,single8,val_mono,chargeTerm,entry8_cast]

end
end Wave.SOS

#print axioms Wave.SOS.sqrt8_eq
#print axioms Wave.SOS.areaF_cast
