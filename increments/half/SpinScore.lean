import ThreePhases

/-! The signed three-label sum is three times an integer congruent to
the normalized connected count modulo three on every nonempty graph. -/
namespace OMA.S_half_connected_spanning_subgraphs.Phase
open SimpleGraph Finset Stars Colors
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}

def bond (c : Fin n → Fin 3) (e : Sym2 (Fin n)) : ℤ :=
  if (e.map c).IsDiag then 1 else -1

lemma bond_pair (c : Fin n → Fin 3) (i j : Fin n) :
    bond c s(i,j) = sign (bit (c i)) (bit (c j)) := by
  simp only [bond,Sym2.map_mk,Sym2.mk_isDiag_iff,sign_label]

noncomputable def weight (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) : ℤ :=
  ∏ e : Sym2 (Fin n), if e∈G.edgeSet then bond c e else 1

noncomputable def total (G : SimpleGraph (Fin n)) := ∑ c : Fin n → Fin 3, weight G c

noncomputable def normCount (G : SimpleGraph (Fin n)) : ℤ :=
  (-1:ℤ)^G.edgeSet.ncard * connectingCount G

noncomputable def score (G : SimpleGraph (Fin n)) : ℤ :=
  (-1:ℤ)^G.edgeSet.ncard *
    ∑ p : Partition n, ((2:ℕ).descFactorial (blocks p - 1):ℤ)*(-1:ℤ)^internal G p

lemma supported (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) :
    weight G c=∏ e ∈ G.edgeSet.toFinset, bond c e := by
  unfold weight
  rw [← prod_filter]
  have he : univ.filter (fun e => e∈G.edgeSet) = G.edgeSet.toFinset := by ext;simp
  rw [he]

lemma weight_eq (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) :
    weight G c = (-1:ℤ)^G.edgeSet.ncard * (-1:ℤ)^internal G (Setoid.ker c) := by
  have hf : G.edgeSet.toFinset.filter (fun e => (e.map c).IsDiag) =
      (samePart G (Setoid.ker c)).edgeSet.toFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_filter,Set.mem_toFinset,mem_edgeSet,Sym2.map_mk,Sym2.mk_isDiag_iff]
      rfl
  have he (e : Sym2 (Fin n)) :
      bond c e=(-1)*(if (e.map c).IsDiag then (-1:ℤ) else 1) := by
    unfold bond;split <;> decide
  rw [supported]
  simp_rw [he]
  rw [prod_mul_distrib,← prod_filter,hf,prod_const,prod_const,
    ← Set.ncard_eq_toFinset_card',← Set.ncard_eq_toFinset_card']
  rfl

theorem three_score (a : Fin n) (G : SimpleGraph (Fin n)) : total G = 3*score G := by
  unfold total score
  simp_rw [weight_eq]
  rw [← mul_sum,← Finset.sum_fiberwise univ (fun c : Fin n → Fin 3 => Setoid.ker c),
    mul_left_comm (3:ℤ)]
  apply congrArg (fun z : ℤ => (-1:ℤ)^G.edgeSet.ncard*z)
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  have h (c : Fin n → Fin 3) (hc : c ∈ univ.filter (fun c => Setoid.ker c=p)) :
      (-1:ℤ)^internal G (Setoid.ker c)=(-1:ℤ)^internal G p := by rw [(mem_filter.mp hc).2]
  have hp : (3:ℕ).descFactorial (blocks p)=3*(2:ℕ).descFactorial (blocks p-1) := by
    have hh := Nat.succ_descFactorial_succ 2 (blocks p-1)
    rwa [Nat.sub_add_cancel (pos_blocks p a)] at hh
  have hn := partition_count p 3
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_ofPred] at hn
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,hn,hp]
  push_cast
  ring

theorem score_mod (a : Fin n) (G : SimpleGraph (Fin n)) :
    score G ≡ normCount G [ZMOD 3] := by
  have hh := Int.natCast_modEq_iff.mpr (residue a G 2)
  push_cast at hh
  unfold score normCount
  apply Int.ModEq.mul_left
  refine Int.ModEq.trans ?_ hh.symm
  apply Stars.int_sum
  intro p
  exact ((show (-1:ℤ) ≡ 2 [ZMOD 3] by decide).pow _).mul_left _

#print axioms weight_eq
#print axioms three_score
#print axioms score_mod
end OMA.S_half_connected_spanning_subgraphs.Phase
