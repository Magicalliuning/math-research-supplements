import Geometry
import EqualShape
import Signed
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.Equality
open Wave.Edge Wave.Witness
noncomputable section

def diagR (B : Op) (i : I3) := (B (i,i) (i,i)).re
def sumR (B : Op) (i j : I3) := (B (i,j) (i,j)).re + (B (j,i) (j,i)).re
def matched (B : Op) (p : ℕ) := diagR B 0+diagR B 1+charge B 0 1+
    (if p=6 then 0 else charge B 0 2)+(if p=4 then charge B 1 2 else 0)

theorem cross_tools {B : Op} {k : ℕ} (h : Proj k B) {i j : I3} (hne : i≠j) :
    charge B i j ≤ 1 ∧ charge B i j ≤ sumR B i j := by
  have ha := project_pos h.1 h.2.1
  have hb := project_pos (isHermitian_one.sub h.1) (compl_idem h.2.1)
  have u := cross_le ha hb (i:=(i,j)) (j:=(j,i))
    (fun E => hne (congrArg Prod.fst E))
  exact ⟨(le_max_right _ _).trans u.1.2,(le_max_right _ _).trans u.2⟩

theorem readings {B : Op} {k : ℕ} (h : Proj k B) {m : ℝ} (hm : (k:ℝ)=m) :
    ∃ w : Signed m, w.a=diagR B 0 ∧ w.b=diagR B 1 ∧ w.c=diagR B 2 ∧
      w.d=charge B 0 1 ∧ w.e=charge B 0 2 ∧ w.f=charge B 1 2 := by
  have ha := project_pos h.1 h.2.1
  have hb := project_pos (isHermitian_one.sub h.1) (compl_idem h.2.1)
  have u := cross_tools h (i:=0) (j:=1) (by decide)
  have v := cross_tools h (i:=0) (j:=2) (by decide)
  have w := cross_tools h (i:=1) (j:=2) (by decide)
  have ht : B.trace.re=m := by rw [h.2.2,Complex.natCast_re,hm]
  have he : diagR B 0 + diagR B 1+diagR B 2+sumR B 0 1 +sumR B 0 2 +sumR B 1 2=m := by
    rw [← ht]
    simp only [diagR,sumR,Matrix.trace,diag_apply,Fintype.sum_prod_type,Fin.sum_univ_three,Complex.add_re]
    ring
  refine ⟨⟨diagR B 0,diagR B 1,diagR B 2,charge B 0 1,charge B 0 2,charge B 1 2,
       (diag_bounds ha hb (0,0)).2,(diag_bounds ha hb (1,1)).2,(diag_bounds ha hb (2,2)).1,
       u.1,v.1,w.1,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  linarith only [he,u.2,v.2,w.2]

theorem sformula (B : Op) (s : Shape) :
    score B s = diagR B 0*(s 0)^2+diagR B 1*(s 1)^2+diagR B 2*(s 2)^2+
      charge B 0 1*(s 0*s 1)+charge B 0 2*(s 0*s 2)+charge B 1 2*(s 1*s 2) := by
  simp only [score,Fin.sum_univ_three,charge,diagR]
  ring

def Hit (_p : ℕ) (r : ℝ) (B : Op) (s : Shape) :=
  r*score B s = (1+r)*((s 0)^2+(s 1)^2+(s 2)^2)

theorem match_all {p : ℕ} {r : ℝ} (h : pairAt p r) {B : Op} (hb : Proj (9-p) B)
    {s : Shape} (hs : ShapeOK s) (hh : Hit p r B s) : ((9-p:ℕ):ℝ) ≤ matched B p := by
  have hr := at_positive h
  obtain ⟨u,v⟩ := optimum h hb hs
  have hx := shape_first hs
  have eq : score B s = best p (s 0) (s 1) (s 2) :=
    le_antisymm u (le_of_mul_le_mul_left (v.trans_eq (Eq.symm hh)) hr)
  have e := hh
  unfold Hit at e
  rw [eq] at e
  rw [sformula] at eq
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨a,b,c⟩ := shape4 hx e
    obtain ⟨w,wa,wb,wc,wd,we,wf⟩ := readings hb (m:=5) (by norm_num)
    have q := w.four a b c (by rw [Signed.val,wa,wb,wc,wd,we,wf]; exact eq)
    rw [wa,wb,wd,we,wf] at q
    norm_num [matched]
    exact q
  · obtain ⟨a,b,c⟩ := shape5 hx e
    obtain ⟨w,wa,wb,wc,wd,we,wf⟩ := readings hb (m:=4) (by norm_num)
    have q := w.five a b c (by rw [Signed.val,wa,wb,wc,wd,we,wf]; exact eq)
    rw [wa,wb,wd,we] at q
    norm_num [matched]
    exact q
  · norm_num [best] at e
    obtain ⟨a,b⟩ := shape6 hx e
    obtain ⟨w,wa,wb,wc,wd,we,wf⟩ := readings hb (m:=3) (by norm_num)
    have q := w.six hx a b (by rw [Signed.val,wa,wb,wc,wd,we,wf]; exact eq)
    rw [wa,wb,wd] at q
    norm_num [matched]
    exact q

end
end Wave.Equality
#print axioms Wave.Equality.match_all
