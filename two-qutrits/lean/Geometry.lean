import Rayleigh
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

abbrev Z3 := I3 → ℤ
def lift3 (a : Z3) : Shape := fun i => (a i:ℝ)
def dot3 (a b : Z3) := a 0*b 0+a 1*b 1+a 2*b 2
theorem cast_dot (a b : Z3) : (dot3 a b:ℝ)=ipR (lift3 a) (lift3 b) := by
  simp [ipR,lift3,dot3,Fin.sum_univ_three]
def InTri (a b c x : Shape) : Prop :=
    ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ x = r • a + s • b + t • c

def Cone (P : Shape → Prop) : Prop :=
  (∀ x y, P x → P y → P (x+y)) ∧ (∀ (r : ℝ) x, 0 ≤ r → P x → P (r • x))
theorem tri_cone {P : Shape → Prop} (hp : Cone P)
    {a b c x : Shape} (h : InTri a b c x) (ha : P a) (hb : P b) (hc : P c) : P x := by
  obtain ⟨r,s,t,hr,hs,ht,rfl⟩ := h
  exact hp.1 _ _ (hp.1 _ _ (hp.2 r a hr ha) (hp.2 s b hs hb)) (hp.2 t c ht hc)

def coneCap (b : Shape) (K : ℝ) (x : Shape) : Prop :=
    0 ≤ ipR b x ∧ K*ipR x x ≤ ipR b x ^ 2
theorem ip_add (x y z : Shape) : ipR x (y+z) = ipR x y+ipR x z := by
  simp only [ipR,Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem ip_self_add (x y : Shape) :
    ipR (x+y) (x+y) = ipR x x + 2*ipR x y + ipR y y := by
  simp only [ipR,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem ip_smul (r : ℝ) (x y : Shape) : ipR x (r • y) = r*ipR x y := by
  simp only [ipR,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem ip_self_smul (r : ℝ) (x : Shape) : ipR (r • x) (r • x) = r^2*ipR x x := by
  simp only [ipR,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem ip_nn (x : Shape) : 0 ≤ ipR x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _
theorem cone_radial (b : Shape) (K : ℝ) (hK : 0 ≤ K) : Cone (coneCap b K) := by
  constructor
  · intro x y hx hy
    have h : ipR x y ^ 2 ≤ ipR x x * ipR y y := by
      simpa only [ipR,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    have hxy : K*ipR x y ≤ ipR b x * ipR b y := by
      apply le_of_sq_le_sq _ (mul_nonneg hx.1 hy.1)
      have he := mul_le_mul hx.2 hy.2 (mul_nonneg hK (ip_nn y)) (sq_nonneg _)
      rw [mul_pow,mul_pow]
      linarith only [he,mul_le_mul_of_nonneg_left h (sq_nonneg K)]
    rw [coneCap,ip_add,ip_self_add]
    exact ⟨add_nonneg hx.1 hy.1,by linarith only [hx.2,hy.2,hxy]⟩
  · intro r x hr hx
    rw [coneCap,ip_smul,ip_self_smul]
    exact ⟨mul_nonneg hr hx.1,by linarith only [mul_le_mul_of_nonneg_left hx.2 (sq_nonneg r)]⟩

theorem shape_first {a : Shape} (h : ShapeOK a) : 0 < a 0 := by
  by_contra! h0
  have hz (i : I3) : a i=0 := le_antisymm ((h.order (Fin.zero_le i)).trans h0) (h.pos i)
  have e := h.norm
  simp [hz] at e
def rootA : Z3 := ![1024,0,0]
def rootB : Z3 := ![1024,1024,0]
def rootC : Z3 := ![1024,1024,1024]
theorem in_root {a : Shape} (h : ShapeOK a) :
    InTri (lift3 rootA) (lift3 rootB) (lift3 rootC) a := by
  refine ⟨(a 0-a 1)/1024,(a 1-a 2)/1024,a 2/1024,
    div_nonneg (sub_nonneg.mpr (h.order (by decide))) (by norm_num),
    div_nonneg (sub_nonneg.mpr (h.order (by decide))) (by norm_num),
    div_nonneg (h.pos _) (by norm_num),?_⟩
  funext i
  fin_cases i <;> norm_num [lift3,rootA,rootB,rootC]
  rfl

end
end Wave.Edge

#print axioms Wave.Edge.in_root
#print axioms Wave.Edge.cone_radial
