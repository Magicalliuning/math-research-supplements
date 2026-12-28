import Examples
noncomputable section
namespace Paired.Six
open Module Finset
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def point (a b : ℝ) : Plane := !₂[a / 2, b * Real.sqrt 3 / 2]
theorem calcDist (a b c d : ℝ) :
    ‖point a b - point c d‖^2 = ((a-c)^2 + 3*(b-d)^2)/4 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  change (a / 2 - c / 2)^2 + (b * Real.sqrt 3 / 2 - d * Real.sqrt 3 / 2)^2 = _
  linear_combination (b-d)^2/4 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

def hex : Fin 6 → Plane :=
  ![point 2 0,point 1 1,point (-1) 1,point (-2) 0,point (-1) (-1),point 1 (-1)]
def layers : Fin 6 → Plane :=
  ![point 2 0,point (-1) 1,point (-1) (-1),point 4 0,point (-2) 2,point (-2) (-2)]

def swapG : Equiv.Perm (Fin 6) :=
  ⟨![1,0,5,4,3,2],![1,0,5,4,3,2],by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩
def swapT : Equiv.Perm (Fin 6) :=
  ⟨![3,4,5,0,1,2],![3,4,5,0,1,2],by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩
def C : Fin 6 → ℝ := ![1/2,-1/2,1/2,-1/2,1/2,-1/2]
def D : Fin 6 → ℝ := ![9/2,9/2,9/2,-9/2,-9/2,-9/2]
def G := gcdTable 6 (fun n => n)
def H := dist2 hex
def T := dist2 layers

theorem swapG_apply (i) : swapG i = ![1,0,5,4,3,2] i := rfl
theorem swapT_apply (i) : swapT i = ![⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩] i := rfl

set_option maxHeartbeats 2400000
theorem cg (i j : Fin 6) (ij : i ≠ j) : G (swapG i) (swapG j) - G i j = C i + C j := by
  rw [G,gcdTable,gcdTable,if_neg (swapG.injective.ne ij),if_neg ij]
  fin_cases i <;> fin_cases j <;> first | exact (ij rfl).elim |
    norm_num [swapG_apply,gcdL,num,C,Nat.gcd]

theorem ct (i j : Fin 6) (ij : i ≠ j) : T (swapT i) (swapT j) - T i j = D i + D j := by
  fin_cases i <;> fin_cases j <;> first | exact (ij rfl).elim |
    norm_num [T,swapT_apply,dist2,layers,calcDist,D]

theorem hr (i : Fin 6) : row H i = 12 := by
  fin_cases i <;> norm_num [row,H,Fin.sum_univ_succ,dist2,hex,calcDist,Fin.succ]

theorem tr (i : Fin 6) : row T i = ![21,21,21,39,39,39] i := by
  fin_cases i <;> norm_num [row,T,Fin.sum_univ_succ,dist2,layers,calcDist,Fin.succ]

theorem hex_inj : Function.Injective hex := by
  intro i j e
  have h : ‖hex i - hex j‖^2 = 0 := by rw [e];simp
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [hex,calcDist] at h
theorem layers_inj : Function.Injective layers := by
  intro i j e
  have h : ‖layers i - layers j‖^2 = 0 := by rw [e];simp
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [layers,calcDist] at h

theorem gcdSix :
    Function.Injective hex ∧ ¬AddTable H ∧ (∀ i, row H i = 12) ∧
    Preserves G H swapG (Equiv.refl _) ∧ ¬FixGcd swapG := by
  refine ⟨hex_inj,nonadditive hex_inj (by simp [Plane]),hr,
    invisible (by decide) (gcdGood _ _) (distGood hex) C cg _ hr,?_⟩
  intro g
  have q := g 0 2 (by decide)
  exact (by decide : gcdL (swapG 0) (swapG 2) ≠ gcdL 0 2) q

theorem planarSix :
    Function.Injective layers ∧ ¬AddTable T ∧ Uneven T ∧ varied layers ∧ Compensation T swapT := by
  have n : 4 ≤ Fintype.card (Fin 6) := by decide
  have u : Uneven T := ⟨0,3,by rw [tr,tr]; change (21:ℝ) ≠ 39; norm_num⟩
  have a : ¬AddTable T := nonadditive layers_inj (by simp [Plane])
  have bad : ¬Fix T swapT := by
    intro p
    have q := ct 0 1 (by decide)
    rw [p,sub_self] at q
    norm_num [D] at q
  refine ⟨layers_inj,a,u,(uneven_dist n _).mp u,genuine n (distGood layers) a u bad
    (together n (distGood layers) D ct 60 ?_)⟩
  intro i
  rw [tr,tr,swapT_apply]
  fin_cases i <;> norm_num
end Paired.Six
#check Paired.Six.gcdSix
#check Paired.Six.planarSix
#print axioms Paired.Six.gcdSix
#print axioms Paired.Six.planarSix
