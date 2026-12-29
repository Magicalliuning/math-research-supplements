import EdgeBundle
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Direct finite counting for independent edge sets, with the upstream
connected count as a special case. -/
namespace OMA.S_half_connected_spanning_subgraphs.FairStates
open SimpleGraph Join Finset
open scoped Classical
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {P Q : SimpleGraph (Fin n) → Prop}
variable {S T : Set (Sym2 (Fin n))}

noncomputable def pr (G : SimpleGraph (Fin n)) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  (ways G P : ℝ) / 2^G.edgeSet.ncard

noncomputable def rel (G : SimpleGraph (Fin n)) := pr G SimpleGraph.Connected

lemma half (G : SimpleGraph (Fin n)) : IsHalfConnected G ↔ rel G = 1/2 := by
  change 2 * connectingCount G = 2^G.edgeSet.ncard ↔
    (connectingCount G:ℝ) / 2^G.edgeSet.ncard = 1/2
  rw [div_eq_div_iff (by positivity) (by norm_num),one_mul,mul_comm _ (2:ℝ)]
  norm_cast

lemma pr_mono (h : ∀ F, F ≤ G → P F → Q F) : pr G P ≤ pr G Q := by
  have he : ways G P ≤ ways G Q :=
    Set.ncard_le_ncard (fun F hf => ⟨hf.1,h F hf.1 hf.2⟩)
  exact div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity : (0:ℝ) ≤ 2^G.edgeSet.ncard)

lemma pr_congr (h : ∀ F, F ≤ G → (P F ↔ Q F)) : pr G P = pr G Q :=
  le_antisymm (pr_mono (fun F hf => (h F hf).mp)) (pr_mono (fun F hf => (h F hf).mpr))

@[simp] lemma always (G : SimpleGraph (Fin n)) : pr G (fun _ => True) = 1 := by
  unfold pr ways
  simp only [and_true,all_count,Nat.cast_pow,Nat.cast_ofNat]
  exact div_self (by positivity)

@[simp] lemma never (G : SimpleGraph (Fin n)) : pr G (fun _ => False) = 0 := by
  simp [pr,ways]

lemma nonneg (G : SimpleGraph (Fin n)) (P : SimpleGraph (Fin n) → Prop) : 0 ≤ pr G P := by
  unfold pr
  positivity

lemma upper (G : SimpleGraph (Fin n)) (P : SimpleGraph (Fin n) → Prop) : pr G P ≤ 1 :=
  (pr_mono (G:=G) (P:=P) (Q:=fun _ => True) (fun _ _ _ => trivial)).trans_eq (always G)

lemma compl (G : SimpleGraph (Fin n)) (P : SimpleGraph (Fin n) → Prop) :
    pr G (fun F => ¬ P F) = 1 - pr G P := by
  have h : ways G (fun F => ¬P F) + ways G P = 2^G.edgeSet.ncard := by
    have he : {F | F ≤ G ∧ ¬ P F} = {F | F ≤ G} \
        {F | F ≤ G ∧ P F} := by
      ext F;simp only [Set.mem_ofPred_eq,Set.mem_sdiff];tauto
    unfold ways
    rw [he,← all_count]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h => h.1)
  rw [eq_sub_iff_add_eq]
  unfold pr
  rw [← add_div,← Nat.cast_add,h,Nat.cast_pow,Nat.cast_ofNat]
  exact div_self (by positivity)

lemma union (G : SimpleGraph (Fin n)) (P Q : SimpleGraph (Fin n) → Prop) :
    pr G (fun F => P F ∨ Q F) ≤ pr G P + pr G Q := by
  have h : ways G (fun F => P F ∨ Q F) ≤ ways G P + ways G Q := by
    have he : {F | F ≤ G ∧ (P F ∨ Q F)} = {F | F ≤ G ∧ P F} ∪ {F | F ≤ G ∧ Q F} := by
      ext F;simp only [Set.mem_ofPred_eq,Set.mem_union];tauto
    unfold ways
    rw [he]
    exact Set.ncard_union_le _ _
  unfold pr
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma union_bound {ι : Type} (G : SimpleGraph (Fin n)) (s : Finset ι)
    (f : ι → SimpleGraph (Fin n) → Prop) :
    pr G (fun F => ∃ i ∈ s, f i F) ≤ ∑ i ∈ s, pr G (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.exists_mem_insert,Finset.sum_insert hi]
    exact (union G (f i) _).trans (add_le_add le_rfl ih)

def Depends (S : Set (Sym2 (Fin n))) (P : SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ F K, (∀ i j, s(i,j) ∈ S → (F.Adj i j ↔ K.Adj i j)) → (P F ↔ P K)

def mix (S : Set (Sym2 (Fin n))) (F K : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := if s(i,j) ∈ S then F.Adj i j else K.Adj i j
  symm := by
    constructor
    intro i j h
    rw [Sym2.eq_swap]
    split <;> rename_i he
    · rw [if_pos he] at h; exact h.symm
    · rw [if_neg he] at h; exact h.symm
  loopless := by
    constructor
    intro i h
    split at h <;> exact h.ne rfl

lemma mix_le {F K : SimpleGraph (Fin n)} (hF : F ≤ G) (hK : K ≤ G) (S : Set (Sym2 (Fin n))) :
    mix S F K ≤ G := by
  intro i j h
  by_cases e : s(i,j) ∈ S
  · exact hF (by simpa [mix,e] using h)
  exact hK (by simpa [mix,e] using h)

lemma mix_twice (S : Set (Sym2 (Fin n))) (F K : SimpleGraph (Fin n)) :
    mix S (mix S F K) (mix S K F) = F := by
  ext i j
  by_cases he : s(i,j) ∈ S <;> simp [mix,he]

theorem independent (hp : Depends S P) (hq : Depends T Q) (hd : Disjoint S T) :
    pr G (fun F => P F ∧ Q F) = pr G P * pr G Q := by
  have left (F K : SimpleGraph (Fin n)) : P (mix S F K) ↔ P F := by
    apply hp;intro i j he;simp [mix,he]
  have right (F K : SimpleGraph (Fin n)) : Q (mix S F K) ↔ Q K := by
    apply hq;intro i j he
    have hn : s(i,j) ∉ S := fun h => Set.disjoint_left.mp hd h he
    simp [mix,hn]
  let step := fun z : SimpleGraph (Fin n) × SimpleGraph (Fin n) =>
    (mix S z.1 z.2,mix S z.2 z.1)
  have hinv : Function.Involutive step := fun ⟨F,K⟩ => Prod.ext (mix_twice S F K) (mix_twice S K F)
  have he : ways G (fun F => P F ∧ Q F) * 2^G.edgeSet.ncard = ways G P * ways G Q := by
    unfold ways
    rw [← all_count,← Set.ncard_prod,← Set.ncard_prod]
    refine Set.ncard_congr (fun z _ => step z) ?_
      (fun _ _ _ _ h => hinv.injective h) ?_
    · rintro ⟨F,K⟩ ⟨⟨hF,hp',hq'⟩,hK⟩
      exact ⟨⟨mix_le hF hK S,(left F K).mpr hp'⟩,mix_le hK hF S,(right K F).mpr hq'⟩
    · rintro ⟨F,K⟩ ⟨⟨hF,hp'⟩,hK,hq'⟩
      exact ⟨step (F,K),⟨⟨mix_le hF hK S,(left F K).mpr hp',(right F K).mpr hq'⟩,
        mix_le hK hF S⟩,hinv _⟩
  unfold pr
  rw [div_mul_div_comm,← Nat.cast_mul,← he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (mul_div_mul_right _ _ (by positivity : (2:ℝ)^G.edgeSet.ncard ≠ 0)).symm

#print axioms half
#print axioms independent
end OMA.S_half_connected_spanning_subgraphs.FairStates

namespace OMA.S_half_connected_spanning_subgraphs.FairStates
open SimpleGraph Join Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {P Q : SimpleGraph (Fin n) → Prop}
variable {S T : Set (Sym2 (Fin n))}
variable {ι : Type}

lemma all_prob (G : SimpleGraph (Fin n)) (s : Finset ι) (f : ι → SimpleGraph (Fin n) → Prop)
    (E : ι → Set (Sym2 (Fin n))) (hd : ∀ i ∈ s, Depends (E i) (f i))
    (hi : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) :
    pr G (fun F => ∀ i ∈ s, f i F) = ∏ i ∈ s, pr G (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h]
    simp only [Finset.forall_mem_insert]
    have inside (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert.mpr (Or.inr hj)
    have ht : Depends {e | ∃ j ∈ s, e ∈ E j} (fun F => ∀ j ∈ s, f j F) := by
      intro F K he
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      exact hd j (inside j hj) _ _ (fun u v hm => he u v ⟨j,hj,hm⟩)
    have he : Disjoint (E i) {e | ∃ j ∈ s, e ∈ E j} := by
      apply Set.disjoint_left.mpr
      rintro e h1 ⟨j,hj,h2⟩
      exact Set.disjoint_left.mp (hi i (mem_insert_self _ _) j (inside _ hj)
        (by rintro rfl;contradiction)) h1 h2
    rw [independent (hd i (mem_insert_self _ _)) ht he]
    rw [ih (fun j hj => hd _ (inside j hj))
      (fun j hj k hk => hi _ (inside j hj) _ (inside k hk))]

lemma bit {x y : Fin n} (h : G.Adj x y) :
    pr G (fun F => F.Adj x y) = 1/2 := by
  let H := G ⊓ (link x y)ᶜ
  have hn : ¬ H.Adj x y := fun e => e.2.2 (link_edge h.ne)
  have hl : link x y ≤ G := by
    intro i j e
    have hm : (i=x ∧ j=y) ∨ (j=x ∧ i=y) := e.2
    rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.symm
  have he : H ⊔ link x y = G := by
    unfold H
    rw [sup_inf_right,sup_eq_left.mpr hl]
    simp
  have h0 : ways H (fun F => F.Adj x y) = 0 := by
    unfold ways
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    exact Set.eq_empty_of_forall_notMem (fun _ e => hn (e.1 e.2))
  have h1 : ways H (fun F => (F ⊔ link x y).Adj x y) = 2^H.edgeSet.ncard := by
    unfold ways
    simp only [sup_adj, link_edge h.ne, or_true,and_true,all_count]
  have hc := branch h.ne hn (fun F => F.Adj x y)
  have ht := branch h.ne hn (fun _ => True)
  rw [he,h0,h1,add_zero] at hc
  unfold ways at ht
  simp only [he,and_true,all_count] at ht
  unfold pr
  rw [hc, ← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_pow,ht]
  push_cast
  field_simp
  ring

lemma no_bit {x y : Fin n} (h : G.Adj x y) :
    pr G (fun F => ¬F.Adj x y) = 1/2 := by
  rw [compl G (fun F => F.Adj x y),bit h];norm_num

lemma dep_bit (x y : Fin n) : Depends {s(x,y)} (fun F => F.Adj x y) :=
  fun _ _ h => h _ _ rfl

lemma dep_not (h : Depends S P) : Depends S (fun F => ¬P F) :=
  fun _ _ e => not_congr (h _ _ e)

lemma dep_and (h : Depends S P) (k : Depends T Q) :
    Depends (S ∪ T) (fun F => P F ∧ Q F) :=
  fun _ _ e => and_congr (h _ _ (fun _ _ h => e _ _ (.inl h))) (k _ _ (fun _ _ h => e _ _ (.inr h)))

#print axioms all_prob
#print axioms bit
end OMA.S_half_connected_spanning_subgraphs.FairStates
