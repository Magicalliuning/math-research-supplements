import CorePrep
import FieldTests
import Rebuild
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def cost (u : List ℤ) (vs : List ℝ) := LS (u.zip vs) fun p => (p.1:ℝ)*p.2
def atRF (L : List RF) (x : Shape) := L.map (fun f => f x)
theorem scale_cost (u : List ℤ) (v : List ℝ) (c : ℝ) :
    cost u (v.map fun r => c*r) = c*cost u v := by
  induction u generalizing v with
  | nil => simp [cost]
  | cons a u ih =>
    cases v with
    | nil => simp [cost]
    | cons r v =>
      simp only [cost,List.map_cons,List.zip_cons_cons,LS_cons] at *
      rw [ih]
      ring

theorem cost_hom (u : List ℤ) {L : List RF} {n : ℕ} (h : ∀ f ∈ L, Hom n f) :
    Hom n (fun a => cost u (atRF L a)) := by
  induction u generalizing L with
  | nil => simp only [cost,List.zip_nil_left,LS_nil]; exact Hom.zero _
  | cons r u ih =>
    cases L with
    | nil => simp only [atRF,List.map_nil,cost,List.zip_nil_right,LS_nil]; exact Hom.zero _
    | cons f l =>
      rw [List.forall_mem_cons] at h
      have he (a : Shape) :
          cost (r::u) (atRF (f::l) a) = (r:ℝ)*f a + cost u (atRF l a) := by
        simp [cost,atRF]
      simp only [he]
      exact (Hom.scale _ h.1).add (ih h.2)
theorem cost_negative (u : List ℤ) (a : Shape) {L : List RF} (h : ∀ f ∈ L, 0 ≤ f a) :
    cost (negative u) (atRF L a) ≤ 0 := by
  induction u generalizing L with
  | nil => simp [cost,negative]
  | cons r u ih =>
    cases L with
    | nil => simp [cost,atRF]
    | cons f l =>
      rw [List.forall_mem_cons] at h
      have hh := ih h.2
      simp only [cost,atRF,negative,List.map_cons,List.zip_cons_cons,LS_cons,Int.cast_neg] at hh ⊢
      exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (by unfold absZ; positivity)) h.1) hh

def valueAt (k : ℕ) (X Q : Op) (u : WeightsZ) (a : Shape) :=
  normR k a * valF X Q (target k) + cost (negative u.2) (atRF (realGroup k X Q) a)
theorem value_hom (k : ℕ) (X Q : Op) (u : WeightsZ) :
    Hom (fieldN k) (valueAt k X Q u) :=
  ((normR_hom k).right _).add (cost_hom _ (group_hom k X Q))
theorem value_neg {k : ℕ} {X Q : Op} {a : Shape} (h : EdgeTest k X Q a)
    (hs : ShapeOK a) (u : WeightsZ) : valueAt k X Q u a < 0 := by
  rw [valueAt,normR_one k hs,one_mul]
  exact add_neg_of_neg_of_nonpos (val_target h.toCommon) (cost_negative _ a (group_pos h))

end
end Wave.SOS

#print axioms Wave.SOS.value_neg
#print axioms Wave.SOS.value_hom
