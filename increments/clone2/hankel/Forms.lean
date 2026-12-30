import hankel.Sign
import physical.Unify
import Mathlib.LinearAlgebra.Vandermonde

/-! All signed tests use the same matrix of powers with one distinguished entry. -/
noncomputable section
namespace Clone2.Hankel
open Matrix Set Clone2.Physical Clone2.Duality
open Clone2.Duality.Phase (inverse)
variable {s : ℝ} {m n : ℕ}

abbrev Coef (m : ℕ) := Fin (m+1) → ℝ
abbrev Sq (m : ℕ) := Matrix (Fin (m+1)) (Fin (m+1)) ℝ

def powVec (m : ℕ) (t : ℝ) : Coef m := fun i => t^i.val

def rankOne (v : Coef m) : Sq m := of fun i j => v i * v j

def build (s : ℝ) (m : ℕ) (d : ℝ) (w : Pt → ℝ) (μ : Law Pt) : Sq m :=
  d • rankOne (Pi.single 0 1) +
    ∑ x ∈ μ.support, (μ x * w x) • rankOne (powVec m (s-x.val))

theorem rankOne_form (v x y : Coef m) :
    x ⬝ᵥ (rankOne v *ᵥ y) = (v ⬝ᵥ x)*(v ⬝ᵥ y) := by
  have hm : rankOne v *ᵥ y = (v ⬝ᵥ y) • v := by
    ext i
    simp only [rankOne,mulVec,dotProduct,of_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hm,dotProduct_smul,smul_eq_mul,dotProduct_comm x v,mul_comm]

theorem bilinear (s : ℝ) (d : ℝ) (w : Pt → ℝ) (μ : Law Pt) (u v : Coef m) :
    u ⬝ᵥ (build s m d w μ *ᵥ v) = d*(u 0*v 0) +
      ∑ x ∈ μ.support, μ x * w x *
        ((powVec m (s-x.val) ⬝ᵥ u) * (powVec m (s-x.val) ⬝ᵥ v)) := by
  simp only [build,add_mulVec,smul_mulVec,sum_mulVec,dotProduct_add,dotProduct_smul,
    dotProduct_sum,smul_eq_mul,rankOne_form,single_dotProduct,one_mul]

theorem symmetric (s : ℝ) (d : ℝ) (w : Pt → ℝ) (μ : Law Pt) (u v : Coef m) :
    u ⬝ᵥ (build s m d w μ *ᵥ v) = v ⬝ᵥ (build s m d w μ *ᵥ u) := by
  rw [bilinear,bilinear,mul_comm (u 0)]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => by rw [mul_comm (powVec m (s-x.val) ⬝ᵥ u)])

theorem quadratic (s : ℝ) (d : ℝ) (w : Pt → ℝ) (μ : Law Pt) (v : Coef m) :
    v ⬝ᵥ (build s m d w μ *ᵥ v) = d*(v 0)^2 +
      ∑ x ∈ μ.support, μ x * w x * (powVec m (s-x.val) ⬝ᵥ v)^2 := by
  simp only [bilinear,sq]

theorem subspace {μ : Law Pt} (hμ : positive μ) {w : Pt → ℝ} (hw : ∀ x, 0 ≤ w x)
    (s d : ℝ) (v : Coef m) (hv : v 0 = 0) :
    0 ≤ v ⬝ᵥ (build s m d w μ *ᵥ v) := by
  rw [quadratic,hv,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (mul_nonneg (hμ x) (hw x)) (sq_nonneg _))

theorem strict_section {μ : Law Pt} (hμ : positive μ) {w : Pt → ℝ} (hw : ∀ x, 0 ≤ w x)
    (s d : ℝ) (nodes : Fin (m+1) → Pt) (hi : Function.Injective nodes)
    (hu : ∀ i, 0 < μ (nodes i)) (hv : ∀ i, 0 < w (nodes i))
    (v : Coef m) (hz : v 0 = 0) (hne : v ≠ 0) :
    0 < v ⬝ᵥ (build s m d w μ *ᵥ v) := by
  have hn : ∃ i, powVec m (s-(nodes i).val) ⬝ᵥ v ≠ 0 := by
    by_contra! h
    let t := fun i => s-(nodes i).val
    have hti : Function.Injective t := by
      intro i j he
      apply hi; apply Subtype.ext; dsimp [t] at he; linarith
    apply (Matrix.det_vandermonde_ne_zero_iff.mpr hti)
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    exact ⟨v,hne,funext h⟩
  obtain ⟨i,hi'⟩ := hn
  rw [quadratic,hz,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  exact Finset.sum_pos' (fun x _ => mul_nonneg (mul_nonneg (hμ x) (hw x)) (sq_nonneg _))
    ⟨nodes i,Finsupp.mem_support_iff.mpr (hu i).ne',
      mul_pos (mul_pos (hu i) (hv i)) (sq_pos_of_ne_zero hi')⟩

def weight (s : ℝ) (n : ℕ) (x : Pt) :=
  let t := s-x.val
  (t/(s-2)-1)*(1-t/(s+1))^2 * Normal.oddFac (s+2) n t / t

def test (s : ℝ) (n : ℕ) (z : Datum Pt) : Sq (n/2) :=
  build s (n/2) (lin (inverse s) z.1 - z.2) (weight s n) z.1

theorem weight_nonneg (hs : 2 < s) (n : ℕ) (x : Pt) : 0 ≤ weight s n x := by
  have ht : s-x.val ∈ Icc (s-2) (s+2) := ⟨by linarith [x.property.2],by linarith [x.property.1]⟩
  exact div_nonneg (mul_nonneg (mul_nonneg
    (sub_nonneg.mpr ((one_le_div (sub_pos.mpr hs)).mpr ht.1)) (sq_nonneg _))
    (Normal.oddFac_nonneg (sub_pos.mpr hs) n ht)) ((sub_pos.mpr hs).le.trans ht.1)

def nodes (m : ℕ) (i : Fin (m+1)) : Pt :=
  ⟨(i.val:ℝ)/(m+1:ℝ),by
    have hi : (i.val:ℝ) < m+1 := by exact_mod_cast i.isLt
    exact ⟨(by norm_num : (-2:ℝ) ≤ 0).trans (by positivity),
      ((div_lt_one (by positivity : (0:ℝ)<m+1)).mpr hi).le.trans (by norm_num)⟩⟩

theorem nodes_injective (m : ℕ) : Function.Injective (nodes m) := by
  intro i j h
  have he := congrArg Subtype.val h
  simp only [nodes,div_left_inj' (by positivity : (m+1:ℝ) ≠ 0)] at he
  exact Fin.ext (by exact_mod_cast he)

theorem weight_nodes (hs : 2 < s) (n m : ℕ) (i : Fin (m+1)) :
    0 < weight s n (nodes m i) := by
  have ha : 0 ≤ (nodes m i).val := by simp only [nodes]; positivity
  have hb : (nodes m i).val < 1 :=
    (div_lt_one (by positivity : (0:ℝ) < m+1)).mpr (by exact_mod_cast i.isLt)
  let t := s-(nodes m i).val
  have ht : 0 < t := by unfold t;linarith
  have h1 : 0 < t/(s-2)-1 := sub_pos.mpr ((one_lt_div (by linarith : 0 < s-2)).mpr
    (by unfold t;linarith))
  have h2 : 0 < 1-t/(s+1) := sub_pos.mpr ((div_lt_one (by linarith : 0 < s+1)).mpr
    (by unfold t;linarith))
  have h3 : 0 < Normal.oddFac (s+2) n t := by
    unfold Normal.oddFac
    split
    · exact sub_pos.mpr ((div_lt_one (by linarith : 0 < s+2)).mpr (by unfold t;linarith))
    · exact zero_lt_one
  exact div_pos (mul_pos (mul_pos h1 (sq_pos_of_pos h2)) h3) ht

def headOne (a : Fin m → ℝ) : Coef m := Fin.cons 1 a

theorem headOne_zero (a : Fin m → ℝ) : headOne a 0 = 1 := rfl

theorem headOne_eval (a : Fin m → ℝ) (t : ℝ) :
    powVec m t ⬝ᵥ headOne a = Normal.vietaEval a t := by
  rw [dotProduct,Fin.sum_univ_succ]
  simp [powVec,headOne,Normal.vietaEval,mul_comm]

theorem cost (s : ℝ) (n : ℕ) (z : Datum Pt) (a : Fin (n/2) → ℝ) :
    headOne a ⬝ᵥ (test s n z *ᵥ headOne a) =
      lin (fun x : Pt => Normal.polyEval s n a x.val) z.1 - z.2 := by
  rw [test,quadratic,headOne_zero,one_pow,mul_one,sub_add_eq_add_sub]
  simp only [lin,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,←Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [headOne_eval]
  unfold weight Normal.polyEval Normal.full inverse
  dsimp only
  ring

end Clone2.Hankel
