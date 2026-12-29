import SOSBound
import SOSCoverage
import SOSOrbit

/-!
# Retaining an arbitrary origin modulus in the integer Gram test
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintSOS
open Finset OMA.S_two_ququint_maximal_stabilizer_entropy QuquintAlignment

def degree (z : Term) := z.1.1.count 0 + z.1.2.count 0
def bucket (k : ℕ) (l : List Term) : ℤ :=
  (l.map fun z => if degree z = k then charge z else 0).sum

noncomputable section
def variableCharge (s : ℝ) (z : Term) : ℝ := (charge z:ℝ) * s^(degree z)

lemma prod_at {p : ℕ → ℂ} {s : ℝ} (hp : ∀ i, ‖p i‖ = if i=0 then s else 1)
    (l : List ℕ) : ‖prod p l‖ = s ^ l.count 0 := by
  induction l with
  | nil => simp [prod]
  | cons a l ih =>
    change ‖p a * prod p l‖ = _
    rw [norm_mul,hp,ih,List.count_cons]
    by_cases ha : a=0
    · simp [ha,pow_succ,mul_comm]
    · simp [ha]

lemma variable_safe {p : ℕ → ℂ} {s : ℝ} (hp : ∀ i, ‖p i‖ = if i=0 then s else 1)
    (z : Term) : variableCharge s z ≤ value p z := by
  have he : ‖eval p z.1‖ = s ^ degree z := by
    rw [eval,norm_mul,norm_star,prod_at hp,prod_at hp,degree,pow_add]
  unfold variableCharge value
  rw [← he]
  unfold charge
  split
  next h =>
    unfold eval
    rw [h,Complex.star_def, Complex.mul_conj',← Complex.ofReal_pow,
      Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  next =>
    have hx := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (eval p z.1)) (abs_nonneg (z.2:ℝ))
    rw [← abs_mul] at hx
    push_cast
    rw [neg_mul]
    exact (abs_le.mp hx).1

lemma poly_of_list (s : ℝ) (l : List Term) (h : ∀ z ∈ l, degree z ≤ 2) :
    (l.map (variableCharge s)).sum =
      (bucket 0 l:ℝ) + (bucket 1 l:ℝ)*s + (bucket 2 l:ℝ)*s^2 := by
  induction l with
  | nil => simp [bucket]
  | cons z l ih =>
    have hd := h z (by simp)
    have he := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [List.map_cons,List.sum_cons,he]
    have hh : degree z = 0 ∨ degree z = 1 ∨ degree z = 2 := by omega
    rcases hh with g | g | g <;> simp [variableCharge,bucket,g] <;> ring

lemma variable_certificate (ξ : F2 → ℂ) (s : ℝ)
    (hξ : ∀ x : F2, ‖ξ x‖ = if x=0 then s else 1)
    (hd : ∀ z ∈ collect (allTerms rows), degree z ≤ 2) :
    let l := collect (allTerms rows)
    (bucket 0 l:ℝ) + (bucket 1 l:ℝ)*s + (bucket 2 l:ℝ)*s^2 ≤
      1000000 * (291^4 * off (phased ξ)) := by
  intro l
  let p := fun i => if i=0 then ξ 0 else if loc i = 0 then (1:ℂ) else ξ (loc i)
  have hp (i) : ‖p i‖ = if i=0 then s else 1 := by
    by_cases hi : i = 0
    · simp [p,hi,hξ]
    by_cases k : loc i = 0 <;> simp [p,hi,k,hξ]
  have pe (x : F2) : p (num x) = ξ x := by
    by_cases h : x = 0
    · subst x
      have e : num 0 = 0 := by decide
      simp [p,e]
    have nz : num x ≠ 0 := by
      intro e
      have hk := loc_num x
      rw [e,show loc 0 = 0 by decide] at hk
      exact h hk.symm
    simp [p,nz,loc_num,h]
  have sum_eq : (rows.map (collectedPower p)).sum =
      (rows.map (collectedPower (ξ ∘ loc))).sum := by
    congr 1
    refine List.map_congr_left fun r hr => ?_
    have lin_eq : lin p r.items Atom.a = lin (ξ ∘ loc) r.items Atom.a := by
      unfold lin
      congr 1
      refine List.map_congr_left fun a ha => ?_
      have he := ((rows_ok r hr).2.1 a ha).2
      rw [he]
      simp only [eval,prod,List.map_cons,List.map_nil,Function.comp_apply,loc_num,pe]
    rw [collectedPower,collectedPower,lin_eq]
  have hsmall : (l.map (variableCharge s)).sum ≤ cost p l :=
    List.sum_le_sum fun z _ => variable_safe hp z
  rw [← poly_of_list s l hd]
  apply hsmall.trans
  unfold l
  rw [collect_eval]
  have h0 : cost p (allTerms rows) ≤ 1000000 * (rows.map (collectedPower p)).sum := by
    generalize rows = rs
    unfold allTerms
    induction rs with
    | nil => simp [cost]
    | cons r rs ih =>
      unfold cost at *
      rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,mul_add]
      apply add_le_add _ ih
      rw [collectedPower,← mul_assoc]
      exact blockBound _ r
  rw [sum_eq,account ξ rows rows_ok] at h0
  exact h0.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (cut _ _ nodup inside) (by norm_num)) (by norm_num))
end
end QuquintSOS
