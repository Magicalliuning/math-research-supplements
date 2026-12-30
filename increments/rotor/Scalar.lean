import Primitive

/-!
Exact compact integer Dirichlet principle for the south-first walk.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
Ho2ru's parent board notes 2743439 and 2743559 introduce the two
variational problems. We give an exact equality and simultaneous
complementary slackness with the actual net current.
-/
noncomputable section
namespace RotorDual
open Finset Compass OMA.S_oeis_a402155

variable {R : ℤ} {u : Pt → ℤ} {n : ℕ}

def Compact (u : Pt → ℤ) := ∃ R : ℤ, InBox R u
def dirichlet (u : Pt → ℤ) : ℤ := ∑ᶠ e : Edge, grad u e ^ 2
def objective (n : ℕ) (u : Pt → ℤ) : ℤ := 2*n*u (0,1) - dirichlet u
def best (n : ℕ) (u : Pt → ℤ) : Prop :=
  Compact u ∧ ∀ v : Pt → ℤ, Compact v → objective n v ≤ objective n u

lemma in_larger {S : ℤ} (a : InBox R u) (h : R ≤ S) : InBox S u := by
  intro p hp
  apply a
  simp only [verts,mem_product,mem_Icc] at hp ⊢
  omega

private def vertexTerm (K : Edge → ℤ) (u : Pt → ℤ) (d : Compass) (e : Edge) :=
  if e.1 = along d then K e * u (org e d) else 0

private lemma from_vertex (hu : InBox R u) (K : Edge → ℤ) (d : Compass) :
    ∑ e ∈ edges R, vertexTerm K u d e =
    ∑ v ∈ verts R, K (incident v d)*u v := by
  rw [reindex R d]
  · apply sum_congr rfl
    rintro ⟨x,y⟩ _
    cases d <;> simp [vertexTerm,incident,along,org,sw,se,nw]
  · intro e _ h
    simp [vertexTerm,h]
  · intro e _ _ h
    simp [vertexTerm,hu _ h]

theorem by_parts (hu : InBox R u) (K : Edge → ℤ) :
    ∑ e ∈ edges R, K e * grad u e =
    ∑ v ∈ verts R, (K (incident v east) - K (incident v west) +
      K (incident v south) - K (incident v north))*u v := by
  have eq (e : Edge) : K e * grad u e =
      vertexTerm K u east e - vertexTerm K u west e +
      vertexTerm K u south e - vertexTerm K u north e := by
    rcases e with ⟨b,x,y⟩
    cases b <;> simp [grad,vertexTerm,org,along,mul_sub]
  simp only [eq,sum_sub_distrib,sum_add_distrib,from_vertex hu,sub_mul,add_mul]

theorem grad_zero (hu : InBox R u) : ∑ e ∈ edges R, grad u e = 0 := by
  simpa using by_parts hu (fun _ => 1)

theorem flux_pair (hR : 1 ≤ R) (hu : InBox R u) (n : ℕ) :
    ∑ e ∈ edges R, flow n e * grad u e = (n:ℤ)*u (0,1) := by
  rw [by_parts hu]
  have m : ((0,1):Pt) ∈ verts R := by simp [verts]; omega
  have eq (v : Pt) (hv : v ∈ verts R) :
      (flow n (incident v east) - flow n (incident v west) +
        flow n (incident v south) - flow n (incident v north))*u v =
      if v=(0,1) then (n:ℤ)*u (0,1) else 0 := by
    rcases v with ⟨x,y⟩
    have hy : 1 ≤ y := (mem_Icc.mp (mem_product.mp hv).2).1
    simp only [incident,se,sw,nw,divergence n x y hy,RotorCycles.injection]
    split <;> simp_all only [zero_mul,Prod.mk.injEq]
  rw [sum_congr rfl eq]
  simp [m]

lemma grad_outside (hu : InBox R u) {e : Edge} (he : e ∉ edges R) :
    grad u e = 0 := by
  have zero (d : Compass) (h : e.1 = along d) : u (org e d) = 0 := by
    apply hu
    intro m
    apply he
    have id : incident (org e d) d = e := by
      rcases e with ⟨b,x,y⟩
      cases d <;> simp [along,incident,org,sw,se,nw] at h ⊢ <;> simp [h]
    exact id ▸ incident_mem m d
  rcases e with ⟨b,x,y⟩
  cases b
  · exact sub_eq_zero.mpr ((zero east rfl).trans (zero west rfl).symm)
  · exact sub_eq_zero.mpr ((zero south rfl).trans (zero north rfl).symm)

theorem dirichlet_eq (hu : InBox R u) :
    dirichlet u = ∑ e ∈ edges R, grad u e^2 := by
  apply finsum_eq_sum_of_support_subset
  intro e he
  by_contra no
  exact he (by simp [grad_outside hu no])

def truncatedHeight (R : ℤ) (p : Pt) : ℤ := if p ∈ verts R then p.2 else 0

theorem vertical (b : Fits R n) :
    ∑ e ∈ edges R, flow n e * (1 - bias e) = n := by
  have hR := b.1
  have h : InBox R (truncatedHeight R) := fun p hp => if_neg hp
  have q : truncatedHeight R (0,1) = 1 := by
    rw [truncatedHeight,if_pos (by simp [verts]; omega)]
  calc
    _ = ∑ e ∈ edges R, flow n e * grad (truncatedHeight R) e := by
      apply sum_congr rfl
      rintro ⟨a,x,y⟩ he
      cases a
      · by_cases s : x = -R ∨ x = R
        · simp [side_flow b x y s]
        simp [edges,hedges,vedges] at he
        have le : (x,y+1) ∈ verts R := by simp [verts]; omega
        have ri : (x+1,y+1) ∈ verts R := by simp [verts]; omega
        simp [bias,grad,truncatedHeight,le,ri]
      · by_cases s : y = R
        · subst y; simp [top_flow b]
        simp [edges,hedges,vedges] at he
        have top : (x+1,y+1) ∈ verts R := by simp [verts]; omega
        have bot : truncatedHeight R (x+1,y) = y := by
          by_cases z : y=0
          · simp [z,truncatedHeight]
          exact if_pos (by simp [verts]; omega)
        simp only [bias,grad,if_true,bot]
        rw [truncatedHeight,if_pos top]
        simp
    _ = _ := by rw [flux_pair (by omega) h,q,mul_one]

def loss (n : ℕ) (u : Pt → ℤ) (e : Edge) : ℤ :=
  (flow n e - grad u e)^2 - (flow n e - grad u e)

lemma loss_nonneg (n : ℕ) (u : Pt → ℤ) (e : Edge) : 0 ≤ loss n u e := by
  have h := slack_nonneg (flow n e - grad u e)
  unfold loss slack at *
  linarith only [h,le_abs_self (flow n e - grad u e)]

theorem cost_split (b : Fits R n) (hu : InBox R u) :
    E n = (n:ℤ) + objective n u + ∑ e ∈ edges R, loss n u e := by
  have a := flux_pair (le_trans (by decide) b.1) hu n
  have t := vertical b
  have g := grad_zero hu
  have eq : E n = (∑ e ∈ edges R, flow n e * (1 - bias e)) +
      (2*(∑ e ∈ edges R, flow n e * grad u e) - dirichlet u)
      - (∑ e ∈ edges R, grad u e) + ∑ e ∈ edges R, loss n u e := by
    rw [total b,dirichlet_eq hu]
    simp only [energy,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    unfold loss
    ring
  rw [eq,t,a,g,sub_zero,objective]
  ring

end RotorDual
end
#print axioms RotorDual.by_parts
#print axioms RotorDual.vertical
#print axioms RotorDual.cost_split
