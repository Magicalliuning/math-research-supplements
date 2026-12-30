import RootedPhases

/-! Integrate an arbitrary row of independent extra vertices, keeping
the old root fixed. Each nonzero vector sum contributes the same factor
modulo three. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset Colors
open scoped Classical
variable {n k : ℕ}

lemma attach_size (G : SimpleGraph (Fin n)) (U : Stars.Fans n k) :
    (Stars.attach G U).edgeSet.ncard=G.edgeSet.ncard+∑ i,(U i).card := by
  apply (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).injective
  dsimp only
  rw [Stars.total,pow_add,prod_pow_eq_pow_sum]

lemma star_sign (c : Fin n → Fin 3) (x : Fin 3) (S : Finset (Fin n)) :
    sign (bit x) (color c S) =
      (-1:ℤ)^S.card * (-1:ℤ)^(S.filter (fun i => c i=x)).card := by
  rw [sign_swap,← character]
  have hh (i : Fin n) :
      sign (bit (c i)) (bit x)=(-1)*(if c i=x then -1 else 1) := by
    rw [sign_label];split <;> decide
  simp_rw [hh]
  rw [prod_mul_distrib,← prod_filter,prod_const,prod_const]

theorem fan_weight (G : SimpleGraph (Fin n)) (U : Stars.Fans n k)
    (z : Fin (n+k) → Fin 3) :
    let c := z ∘ Stars.old n k
    let d := z ∘ Stars.tip n k
    weight (Stars.attach G U) z =
      weight G c * ∏ i, sign (bit (d i)) (color c (U i)) := by
  dsimp only
  rw [weight_eq,weight_eq,attach_size]
  unfold internal
  rw [Stars.mono,attach_size,pow_add,pow_add]
  simp_rw [star_sign]
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum]
  unfold Stars.restrictFans
  ring

theorem fan_score (G : SimpleGraph (Fin n)) (U : Stars.Fans n k) (a : Fin n) :
    score (Stars.attach G U)=
      ∑ c, fixLabel a c (weight G c)*(∏ i, one (color c (U i))) := by
  let f := fun z : (Fin n → Fin 3) × (Fin k → Fin 3) =>
    fixLabel a z.1 (weight G z.1) * ∏ i, sign (bit (z.2 i)) (color z.1 (U i))
  rw [rooted_score _ (Stars.old n k a)]
  calc
    _ = ∑ z, f (Stars.splitColors n k 3 z) := by
      apply sum_congr rfl
      intro z _
      have he := fan_weight G U z
      dsimp only at he
      rw [he]
      change fixLabel (Stars.old n k a) z (_*_) =
        fixLabel a (z ∘ Stars.old n k) _ * _
      rw [fixLabel,fixLabel,ite_mul,zero_mul]
      rfl
    _ = ∑ z, f z := Equiv.sum_comp _ _
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro c _
      unfold one
      rw [Fintype.prod_sum,mul_sum]

def valid (c : Fin n → Fin 3) (U : Stars.Fans n k) := ∀ i, color c (U i) ≠ 0

noncomputable def signed (G : SimpleGraph (Fin n)) (U : Stars.Fans n k) (a : Fin n) :=
  ∑ c : Fin n → Fin 3, if valid c U then fixLabel a c (weight G c) else 0

lemma valid_term (c : Fin n → Fin 3) (U : Stars.Fans n k) :
    (∏ i, one (color c (U i))) ≡ (if valid c U then (-1:ℤ)^k else 0) [ZMOD 3] := by
  have ht := Stars.int_prod (m:=3) univ (fun i => one_mod (color c (U i)))
  refine ht.trans ?_
  by_cases h : valid c U
  · rw [if_pos h]
    have he (i : Fin k) : (if color c (U i)=0 then (0:ℤ) else -1) = -1 := if_neg (h i)
    simp only [he,prod_const,card_univ,Fintype.card_fin]
    exact Int.ModEq.refl _
  rw [if_neg h]
  unfold valid at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hz : (∏ j, if color c (U j)=0 then (0:ℤ) else -1)=0 :=
    Finset.prod_eq_zero (mem_univ i) (if_pos hi)
  rw [hz]

theorem fan_mod (G : SimpleGraph (Fin n)) (U : Stars.Fans n k) (a : Fin n) :
    normCount (Stars.attach G U) ≡ (-1:ℤ)^k*signed G U a [ZMOD 3] := by
  refine (score_mod (Stars.old n k a) _).symm.trans ?_
  rw [fan_score G U a,signed,mul_sum]
  apply Stars.int_sum
  intro c
  refine ((valid_term c U).mul_left _).trans ?_
  split <;> simp [mul_comm]

theorem valid_witness (G : SimpleGraph (Fin n)) (U : Stars.Fans n k) (a : Fin n)
    (h : IsHalfConnected (Stars.attach G U)) : ∃ c : Fin n → Fin 3, c a=0 ∧ valid c U := by
  by_contra hn
  have he : signed G U a=0 := by
    apply sum_eq_zero
    intro c _
    by_cases hh : valid c U
    · rw [if_pos hh,fixLabel,if_neg (fun ha => hn ⟨c,ha,hh⟩)]
    rw [if_neg hh]
  have hm := (half_mod _ h).symm.trans (fan_mod G U a)
  rw [he,mul_zero] at hm
  exact (by decide : ¬(-1:ℤ) ≡ 0 [ZMOD 3]) hm

#print axioms fan_weight
#print axioms fan_score
#print axioms fan_mod
#print axioms valid_witness
end OMA.S_half_connected_spanning_subgraphs.Phase
