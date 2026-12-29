import NoLoss
import Prescribed
/-!
Realizing the original size and sum after length repair.
Liuning Peng with OpenAI Codex. Uses the price comparison and exchanges
following @Alex-Bouchet's notes 3261370 and 3262445.
-/
namespace Savings
open Finset
open PositiveBlocks (band Down)
open OMA.S_finance_monotone_count_vector_blocks

def encode : Bag →+ Bag :=
  { toFun := fun B => (B.filter (fun v => 2 ≤ v)).map (fun v => v-1)
    map_zero' := by simp
    map_add' := by intros; simp [Multiset.filter_add,Multiset.map_add] }

def decode : Bag →+ Bag := Multiset.mapAddMonoidHom (fun v => v+1)

lemma decode_size (B : Bag) : (decode B).card = B.card := Multiset.card_map _ _
lemma decode_weight (B : Bag) : (decode B).sum = weight B := by
  induction B using Multiset.induction_on with
  | empty => simp [weight]
  | cons i B ih =>
    have e : decode {i} = {i+1} := Multiset.map_singleton _ _
    rw [weight_cons,← Multiset.singleton_add,map_add,e,Multiset.sum_add,ih,Multiset.sum_singleton]
    omega

lemma encode_legal {B : Bag} {c : ℕ} (h : B.sum = c) : Legal c (encode B) := by
  constructor
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hx
    have := (Multiset.mem_filter.mp hv).2
    omega
  · rw [← decode_weight,← h]
    have e : decode (encode B) = B.filter (fun v => 2 ≤ v) := by
      change (((B.filter (fun v => 2 ≤ v)).map (fun v => v-1)).map (fun i => i+1)) = _
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (B.filter (fun v => 2 ≤ v))]
      exact Multiset.map_congr rfl fun v hv => Nat.sub_add_cancel (by
        have := (Multiset.mem_filter.mp hv).2; omega)
    rw [e]
    have eq := congrArg Multiset.sum (Multiset.filter_add_not (fun v => 2 ≤ v) B)
    rw [Multiset.sum_add] at eq
    omega

lemma encode_band (k : ℕ) (y : ℕ → ℕ) :
    encode (band (k+1) y) = band k (fun i => y (i+1)) := by
  unfold band
  rw [sum_range_succ',map_add,map_sum]
  have zero : encode (Multiset.replicate (y (0+1)) (0+1)) = 0 := by
    change ((Multiset.replicate _ _).filter (fun v : ℕ => 2 ≤ v)).map (fun v => v-1) = _
    simp [Multiset.mem_replicate]
  rw [zero,add_zero]
  apply sum_congr rfl
  intro i _
  change ((Multiset.replicate (y (i+1+1)) (i+1+1)).filter (fun v => 2 ≤ v)).map (fun v => v-1) = _
  rw [Multiset.filter_eq_self.mpr (by
    intro x hx; have := (Multiset.mem_replicate.mp hx).2; omega)]
  simp

lemma stock (k : ℕ) (y : ℕ → ℕ) :
    decode (band k (fun i => y (i+1))) + Multiset.replicate (y 1) 1 = band (k+1) y := by
  unfold band
  rw [map_sum,sum_range_succ']
  congr 1
  apply sum_congr rfl
  intro i _
  change (Multiset.replicate _ _).map (fun i : ℕ => i+1) = _
  simp

lemma enumerate {P : Pool} {m : ℕ} (h : P.card=m) :
    ∃ B : Fin m → Bag, ∑ i, B i = P.sum ∧ ∀ i, B i ∈ P := by
  induction P using Multiset.induction_on generalizing m with
  | empty =>
    simp at h
    subst m
    exact ⟨fun _ => 0,by simp,fun i => Fin.elim0 i⟩
  | cons A P ih =>
    rw [Multiset.card_cons] at h
    subst m
    obtain ⟨B,e,ok⟩ := ih rfl
    refine ⟨Fin.cons A B,?_,?_⟩
    · rw [Fin.sum_univ_succ];simp [e]
    · intro i
      refine Fin.cases (by simp) (fun j => ?_) i
      simp [ok]

lemma initial {k m c : ℕ} (y : ℕ → ℕ) (hc : k+1 ≤ c)
    (hy : ∀ v, 1 ≤ v → v < k+1 → y (v+1) ≤ y v)
    (wt : ∑ i ∈ range (k+1+1), i*y i = c*m) :
    ∃ P : Pool, P.card = m ∧ P.sum = band k (fun i => y (i+1)) ∧ ∀ B ∈ P, Legal c B := by
  have down : Down (k+1) y := by
    intro i j hi ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j ij ih =>
      intro hj
      exact (hy j (by omega) (by omega)).trans (ih (by omega))
  have w := (PositiveBlocks.weight_total (k+1) y).trans wt
  have pack := (PositiveBlocks.positive_all c (by omega)).small hc y down ⟨m,w⟩
  obtain ⟨f,hf,e⟩ := pack.index (by omega) w
  refine ⟨∑ i, ({encode (f i)} : Pool),by simp [Multiset.card_sum],?_,?_⟩
  · simp only [Multiset.sum_sum,Multiset.sum_singleton,← map_sum,e,encode_band]
  · intro B hb
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hb
    rw [Multiset.mem_singleton.mp hi]
    exact encode_legal (hf i)

end Savings
