import Projection

/-!
An intrinsic static problem, with no prescribed radius. The admissible
variables are compact integer currents on the upper half-lattice.
Liuning Peng (@Magicalliuning) with OpenAI Codex. Apache-2.0.
-/
noncomputable section
namespace RotorDual
open Finset OMA.S_oeis_a402155

def SmallEdge (K : Edge → ℤ) :=
  ∃ S : Finset Edge, ∀ e, K e ≠ 0 → e ∈ S ∧ 0 ≤ e.2.2

def Feasible (n : ℕ) (K : Edge → ℤ) : Prop :=
  SmallEdge K ∧ ∀ x y : ℤ, 0 ≤ y →
    K (false,x+1,y) - K (false,x,y) + K (true,x,y) - K (true,x,y+1) =
    if x = -1 ∧ y = 0 then (n:ℤ) else 0

def totalCost (K : Edge → ℤ) : ℤ := ∑ᶠ e : Edge, (K e ^ 2 - bias e * K e)
def costs (n : ℕ) (w : Edge → ℤ) := {p : ℤ | ∃ K, Feasible n K ∧ totalCost (K+w) = p}
def minimumCost (n : ℕ) (w : Edge → ℤ) : ℤ := sInf (costs n w)

variable {n : ℕ} {R : ℤ} {K w : Edge → ℤ}

lemma feasible (n : ℕ) : Feasible n (flow n) := by
  obtain ⟨B,hB⟩ := large n
  constructor
  · refine ⟨edges B, fun e he => ?_⟩
    have a : e ∈ edges B := by
      by_contra hm
      exact he (outside (fits_support (hB B le_rfl)) hm)
    exact ⟨a,(mem_Icc.mp (mem_product.mp (ends a).1).2).1⟩
  · intro x y hy
    rw [divergence_shift _ _ _ hy]
    simp [baseCurrent,direct]

lemma box_edge (hk : SmallEdge K) : ∃ B : ℤ, ∀ R ≥ B, ∀ e, e ∉ edges R → K e = 0 := by
  obtain ⟨S,hS⟩ := hk
  let size (e : Edge) := |e.2.1| + e.2.2 + 2
  obtain ⟨f,_,maximal⟩ := exists_max_image (insert direct S) size ⟨_,mem_insert_self _ _⟩
  refine ⟨size f,fun R hR e he => ?_⟩
  by_contra h
  obtain ⟨m,ny⟩ := hS e h
  have le := (maximal e (mem_insert_of_mem m)).trans hR
  apply he
  rcases e with ⟨b,x,y⟩
  have a := le_abs_self x
  have c := neg_le_abs x
  cases b <;> simp [size,edges,hedges,vedges] at le ny ⊢ <;> omega

lemma total_cost_eq (h : ∀ e, e ∉ edges R → K e = 0) : totalCost K = energy R K := by
  apply finsum_eq_sum_of_support_subset
  intro e he
  by_contra no
  exact he (by simp [h e no])

lemma closed_feasible (hk : Feasible n K) (hR : 1 ≤ R)
    (off : ∀ e, e ∉ edges (R-1) → K e = 0) :
    Closed R (fun e => K e - baseCurrent n e) := by
  constructor
  · intro x y hy
    have a := hk.2 x y hy
    simp [baseCurrent,direct,show y+1 ≠ 0 by omega] at *
    omega
  · constructor
    · intro x
      have no : (true,x,R) ∉ edges (R-1) := by simp [edges,hedges,vedges]
      simp [off _ no,baseCurrent,direct,show R ≠ 0 by omega]
    · intro x y he
      have no : (false,x,y) ∉ edges (R-1) := by simp [edges,hedges,vedges]; omega
      simp [off _ no,baseCurrent,direct]

lemma competitor (hk : Feasible n K) (hw : SmallEdge w) :
    ∃ B : ℤ, ∀ R ≥ B, price R n w ≤ totalCost (K+w) := by
  obtain ⟨A,ha⟩ := box_edge hk.1
  obtain ⟨C,hc⟩ := box_edge hw
  refine ⟨max 1 (max (A+1) C),fun R hR => ?_⟩
  obtain ⟨r,ac⟩ := max_le_iff.mp hR
  obtain ⟨a,c⟩ := max_le_iff.mp ac
  have cl := closed_feasible hk r (ha (R-1) (by omega))
  have off : ∀ e, e ∉ edges R → (K+w) e = 0 := by
    intro e he
    simp only [Pi.add_apply,ha R (by omega) e he,hc R c e he,zero_add]
  rw [total_cost_eq off]
  apply (price_le n w (vanish_sheet cl)).trans_eq
  apply sum_congr rfl
  intro e he
  have eq : candidate n w (sheet R (fun e => K e - baseCurrent n e)) e = (K+w) e := by
    rw [candidate,integrating cl e he,Pi.add_apply]
    ring
  rw [eq]

end RotorDual
end
#print axioms RotorDual.competitor

noncomputable section
namespace RotorDual
open Finset OMA.S_oeis_a402155

def chargeAll (n : ℕ) (w : Edge → ℤ) :=
  ∑ᶠ e : Edge, (2 * flow n e - bias e)*w e
def normAll (w : Edge → ℤ) := ∑ᶠ e : Edge, (w e ^ 2)

variable {n : ℕ} {R : ℤ} {K w : Edge → ℤ}

lemma charge_eq (n : ℕ) (h : ∀ e, e ∉ edges R → w e = 0) :
    chargeAll n w = linearCost R n w := by
  apply finsum_eq_sum_of_support_subset
  intro e hm
  by_contra no
  exact hm (by simp [h e no])

lemma norm_eq (h : ∀ e, e ∉ edges R → w e = 0) : normAll w = quad R w := by
  apply finsum_eq_sum_of_support_subset
  intro e hm
  by_contra no
  exact hm (by simp [h e no])

lemma competitor_lower (hk : Feasible n K) (hw : SmallEdge w) :
    E n + chargeAll n w - normAll w ≤ totalCost (K+w) := by
  obtain ⟨b,hb⟩ := large n
  obtain ⟨d,hd⟩ := competitor hk hw
  obtain ⟨f,hf⟩ := box_edge hw
  let R := max (max b d) f
  have h : max b d ≤ R := le_max_left _ _
  have a := hb R ((le_max_left _ _).trans h)
  have c := hd R ((le_max_right _ _).trans h)
  have v := hf R (le_max_right _ _)
  rw [total a,charge_eq n v,norm_eq v]
  have t := (abs_le.mp (response a w)).1
  rw [optimal a] at t
  omega

lemma competitor_upper (n : ℕ) (hw : SmallEdge w) :
    totalCost (flow n+w) = E n + chargeAll n w + normAll w := by
  obtain ⟨b,hb⟩ := large n
  obtain ⟨f,hf⟩ := box_edge hw
  let R := max b f
  have a := hb R (le_max_left _ _)
  have c := hf R (le_max_right _ _)
  have off : ∀ e, e ∉ edges R → (flow n+w) e = 0 := by
    intro e he
    have z : flow n e = 0 := outside (fits_support a) he
    simp [z,c e he]
  rw [total_cost_eq off,total a,charge_eq n c,norm_eq c]
  simp only [energy,linearCost,quad,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [Pi.add_apply]
  ring

lemma attainable (n : ℕ) (hw : SmallEdge w) : minimumCost n w ∈ costs n w := by
  have lo : BddBelow (costs n w) := by
    refine ⟨E n + chargeAll n w - normAll w,?_⟩
    rintro _ ⟨K,hk,rfl⟩
    exact competitor_lower hk hw
  exact Int.csInf_mem ⟨_,flow n,feasible n,rfl⟩ lo

theorem response_all (n : ℕ) (hw : SmallEdge w) :
    |minimumCost n w - E n - chargeAll n w| ≤ normAll w := by
  have lo : E n + chargeAll n w - normAll w ∈ lowerBounds (costs n w) := by
    rintro _ ⟨K,hk,rfl⟩
    exact competitor_lower hk hw
  have up : minimumCost n w ≤ totalCost (flow n+w) :=
    csInf_le (s := costs n w) ⟨_,lo⟩ ⟨flow n,feasible n,rfl⟩
  rw [competitor_upper n hw] at up
  have le := lo (attainable n hw)
  rw [abs_le]
  omega

theorem minimum_eq (n : ℕ) : minimumCost n 0 = E n := by
  have h := response_all n (w := 0) ⟨∅,by simp⟩
  simpa [chargeAll,normAll,sub_eq_zero] using h

def marginal (n : ℕ) (m : ℤ) := minimumCost n (probe m) - minimumCost n 0

lemma small_probe (m : ℤ) : SmallEdge (probe m) := by
  refine ⟨{(true,m-1,0)},fun e he => ?_⟩
  have eq : e = (true,m-1,0) := by by_contra no; simp [probe,no] at he
  subst e
  simp

theorem all_sites (n : ℕ) (m : ℤ) :
    |marginal n m - 2*(c n m:ℤ)| ≤ 1 := by
  have h := response_all n (small_probe m)
  obtain ⟨B,hB⟩ := box_edge (small_probe m)
  let R := max B (|m|+1)
  have v := hB R (le_max_left _ _)
  have hR : |m|+1 ≤ R := le_max_right _ _
  have mE : (true,m-1,(0:ℤ)) ∈ edges R := by
    have x := le_abs_self m
    have y := neg_le_abs m
    simp [edges,hedges,vedges]
    omega
  have l : linearCost R n (probe m) = 2 * (c n m:ℤ) := by
    simp [linearCost,probe,mul_ite,mE,floor_flow,bias]
  have q : quad R (probe m) = 1 := by
    simp [quad,probe,ite_pow,mE]
  rw [charge_eq n v,norm_eq v,l,q] at h
  rw [marginal,minimum_eq]
  exact h

end RotorDual
end
#print axioms RotorDual.attainable
#print axioms RotorDual.response_all
#print axioms RotorDual.minimum_eq
#print axioms RotorDual.all_sites
