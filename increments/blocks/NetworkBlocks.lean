import Trace
import Fill
/-!
Equivalence of typed binary inventories and exact block partitions.
Liuning Peng with OpenAI Codex.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace BlockNetwork
abbrev Bag := Multiset ℕ

def inputs : Bag →+ Packet := Multiset.mapAddMonoidHom (fun v => (1,v))
def values : Packet →+ Bag := Multiset.mapAddMonoidHom Prod.snd

lemma restore_values (s : Bag) : values (inputs s) = s := by
  change (s.map (fun v => ((1,v) : Label))).map Prod.snd = _
  rw [Multiset.map_map]
  exact Multiset.map_id _

lemma restore_inputs (B : Packet) (h : ∀ v ∈ B, v.1 = 1) : inputs (values B) = B := by
  change (B.map Prod.snd).map (fun v => ((1,v) : Label)) = _
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id B]
  exact Multiset.map_congr rfl fun v hv => Prod.ext (h v hv).symm rfl

lemma summary (s : Bag) : (inputs s).sum = (s.card,s.sum) := by
  induction s using Multiset.induction_on with
  | empty => simp; rfl
  | cons v s ih =>
    have atom : inputs {v} = {(1,v)} := by
      change Multiset.map _ ({v} : Bag) = _
      exact Multiset.map_singleton _ _
    rw [← Multiset.singleton_add,map_add,atom,Multiset.sum_add,Multiset.sum_singleton,ih]
    simp [Prod.mk_add_mk,add_comm]

lemma uniform {m : ℕ} (P : Forest) (r : Label)
    (h : P.map Multiset.sum = Multiset.replicate m r) :
    ∃ f : Fin m → Packet, (∑ i, f i) = P.sum ∧ ∀ i, (f i).sum = r := by
  induction m generalizing P with
  | zero =>
    have e : P.card = 0 := by simpa using congrArg Multiset.card h
    rw [Multiset.card_eq_zero.mp e]
    exact ⟨fun _ => 0,by simp,fun i => Fin.elim0 i⟩
  | succ m ih =>
    have mem : r ∈ P.map Multiset.sum := by rw [h]; simp [Multiset.mem_replicate]
    obtain ⟨B,hb,e⟩ := Multiset.mem_map.mp mem
    obtain ⟨T,et⟩ := Multiset.exists_cons_of_mem hb
    rw [et,Multiset.map_cons,e,Multiset.replicate_succ] at h
    have t : T.map Multiset.sum = Multiset.replicate m r := by
      apply add_left_cancel (a:=({r} : Packet))
      simpa only [Multiset.singleton_add] using h
    obtain ⟨g,eg,hg⟩ := ih T t
    refine ⟨Fin.cons B g,?_,?_⟩
    · rw [et,Multiset.sum_cons,Fin.sum_univ_succ];simp [eg]
    · intro i
      exact Fin.cases (by simpa using e) (fun j => by simpa using hg j) i

theorem blocks_iff (n K m c : ℕ) (hn : 2 ≤ n) (y : ℕ → ℕ) :
    (∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i = countMultiset K y) ↔
    Network (Multiset.replicate m (n,c)) (inputs (countMultiset K y)) := by
  rw [network_iff]
  constructor
  · rintro ⟨B,hB,cover⟩
    let P := ∑ i : Fin m, ({inputs (B i)} : Forest)
    refine ⟨P,?_,?_,?_⟩
    · change (Multiset.mapAddMonoidHom Multiset.sum) (∑ i, ({inputs (B i)} : Forest)) = _
      rw [map_sum]
      calc
        _ = ∑ _i : Fin m, ({(n,c)} : Packet) := by
          apply sum_congr rfl
          intro i _
          change (({inputs (B i)} : Forest).map Multiset.sum) = _
          rw [Multiset.map_singleton,summary,(hB i).1,(hB i).2.2]
        _ = _ := by simp [Multiset.nsmul_singleton]
    · unfold P
      rw [Multiset.sum_sum,← cover,map_sum]
      exact sum_congr rfl fun i _ => Multiset.sum_singleton _
    · intro W hw
      obtain ⟨i,_,e⟩ := Multiset.mem_sum.mp hw
      rw [Multiset.mem_singleton.mp e]
      constructor
      · change 2 ≤ ((B i).map (fun v => ((1,v) : Label))).card
        rwa [Multiset.card_map,(hB i).1]
      · intro v hv
        obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp hv
        exact Nat.zero_lt_one
  · rintro ⟨P,a,s,_⟩
    obtain ⟨f,e,h⟩ := uniform P (n,c) a
    have cover : ∑ i, values (f i) = countMultiset K y := by
      rw [← map_sum,e,s,restore_values]
    refine ⟨fun i => values (f i),fun i => ?_,cover⟩
    have one (v : Label) (hv : v ∈ f i) : v.1 = 1 := by
      have m : v ∈ inputs (countMultiset K y) := by
        rw [← s,← e]
        exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp m
      rfl
    have sig := summary (values (f i))
    rw [restore_inputs (f i) one,h] at sig
    refine ⟨(congrArg Prod.fst sig).symm,?_,(congrArg Prod.snd sig).symm⟩
    intro v hv
    have mem : v ∈ countMultiset K y := by
      rw [← cover]; exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
    obtain ⟨k,hk,hv'⟩ := Multiset.mem_sum.mp mem
    rw [(Multiset.mem_replicate.mp hv').2]
    exact Nat.le_of_lt_succ (mem_range.mp hk)

end BlockNetwork
