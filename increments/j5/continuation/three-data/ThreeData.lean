import FiveData

/-! A one-pencil analogue of the simultaneous coverage test. Every
subfamily missing one of 1,2,5 uses just a single triple. All eight
fees remain present in the statement of the deletion equivalence. -/
noncomputable section
namespace Qutrit.CommonList.ThreeTest
open Five

def target : Fin 8 → ℤ := ![3000,4800,6250,5350,3901,2050,-450,-3450]
def b : Fees := fun i => (target i : ℝ) / 7000
def omitted : Fin 3 → Fin 8 := ![0,1,4]
def bank3 : Fin 3 → ZVec := ![![120,96,59],![240,203,118],![240,202,121]]
def tri : Finset (Fin 8) := Finset.univ.image omitted

theorem tri_card : tri.card = 3 := by decide
theorem no_six : (5 : Fin 8) ∉ tri := by decide

theorem triple_ok : ∀ k, 0 < imass (bank3 k) ∧ ∀ i, i ≠ omitted k →
    target i * imass (bank3 k) < 7000 * icharge 5 6 (bank3 k) i := by decide

theorem misses {S : Mask} {k : Fin 3} (h : omitted k ∉ S) : ValidOn S b := by
  let p := realVec (bank3 k)
  have he : (imass (bank3 k) : ℝ) = mass p := by simp [imass,mass,p,realVec]
  have hp : 0 < mass p := by rw [← he]; exact_mod_cast (triple_ok k).1
  have hb (i : Fin 8) (hi : i ∈ S) : b i * mass p ≤ charge 5 6 p i := by
    have h₀ := ((triple_ok k).2 i (fun e => h (e ▸ hi))).le
    have h₁ : (target i : ℝ) * (imass (bank3 k) : ℝ) ≤ 7000 * (icharge 5 6 (bank3 k) i : ℝ) := by
      exact_mod_cast h₀
    rw [he,cast_charge] at h₁
    unfold b
    change (target i : ℝ) * mass p ≤ 7000 * charge 5 6 p i at h₁
    linarith only [h₁]
  intro x hx hs
  apply le_of_mul_le_mul_right _ hp
  have hh := (halfForm_psd ..).mp hx.2.2.1 p
  rw [halfForm_price] at hh
  apply le_trans _ (sub_nonneg.mp hh)
  rw [bill,bill,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  by_cases hi : i ∈ S
  · exact mul_le_mul_of_nonneg_left (hb i hi) (sub_nonneg.mpr (hx.1 (Fin.castSucc_le_succ i)))
  have hz : x i.castSucc - x i.succ = 0 := hs i hi
  rw [hz,zero_mul,zero_mul]

def y : Spec := fun i =>
  if i.val = 0 then 24 else if i.val = 1 then 20 else if i.val < 5 then 11 else 9

theorem target_at (i : Fin 8) : target i = if i.val = 0 then 3000 else
    if i.val = 1 then 4800 else if i.val = 2 then 6250 else if i.val = 3 then 5350 else
    if i.val = 4 then 3901 else if i.val = 5 then 2050 else if i.val = 6 then -450 else -3450 := by
  fin_cases i <;> rfl

theorem passes : Feasible y ∧ usesGaps (↑tri) y := by
  have hf (p : Triple) : halfForm 5 6 p y = 9*(p 1-5/6*p 0)^2 + 11*(p 2-1/2*p 0)^2 := by
    norm_num [halfForm,y] <;> ring
  have h₁ : (H y 5 6).PosSemidef := by
    apply (halfForm_psd ..).mpr
    intro p; rw [hf]; positivity
  have h₂ : H y 6 5 = H y 5 6 := by simp [H,show y 5 = y 6 from rfl]
  refine ⟨⟨?_,?_,h₁,h₂.symm ▸ h₁⟩,?_⟩
  · apply Fin.antitone_iff_succ_le.mpr
    intro i;fin_cases i <;> norm_num [y]
  · intro i;fin_cases i <;> norm_num [y]
  · intro i hi
    have h : ∀ j : Fin 8, j ∉ tri → j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by decide
    rcases h i hi with rfl|rfl|rfl|rfl|rfl <;> exact sub_self _

theorem failure : ¬ ValidOn (↑tri) b := by
  intro h
  have ht := h y passes.1 passes.2
  rw [bill_formula] at ht
  norm_num [y,b,target_at] at ht

theorem exact_support (T : Finset (Fin 8)) : ValidOn (↑T) b ↔ ¬ tri ⊆ T := by
  constructor
  · intro h ht
    exact failure (fun z hz hu => h z hz fun i hi => hu i (fun h' => hi (ht h')))
  · intro hn
    have he : ∃ k : Fin 3, omitted k ∉ T := by
      by_contra! hh
      apply hn
      intro i hi
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
      exact hh k
    obtain ⟨k,hk⟩ := he
    exact misses (k := k) hk

theorem two_pass (T : Finset (Fin 8)) (ht : T.card ≤ 2) : ValidOn (↑T) b := by
  apply (exact_support T).mpr
  intro h
  have hh := Finset.card_le_card h
  rw [tri_card] at hh
  omega

#print axioms triple_ok
#print axioms misses
#print axioms passes
#print axioms failure
#print axioms exact_support
#print axioms two_pass
end Qutrit.CommonList.ThreeTest
