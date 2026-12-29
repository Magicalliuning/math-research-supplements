import Core
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Modulo two with an arbitrary graph of forced connections. For no
forced connections see the bipartiteness criterion in Kao, v0.2.0,
Proposition 6 (doi:10.5281/zenodo.24644056). We use a rooted double count. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join.Parity
open SimpleGraph
open scoped Classical
variable {n : ℕ} {r i j : Fin n} {H G J : SimpleGraph (Fin n)}

def Same (G : SimpleGraph (Fin n)) (c : Fin n → Bool) :=
  ∀ i j, G.Adj i j → c i = c j

def Opp (G : SimpleGraph (Fin n)) (c : Fin n → Bool) :=
  ∀ i j, G.Adj i j → c i ≠ c j

def frozen (r : Fin n) (G : SimpleGraph (Fin n)) :=
  {c : Fin n → Bool | c r = false ∧ Same G c}

def proper (r : Fin n) (H J : SimpleGraph (Fin n)) :=
  {c : Fin n → Bool | c r = false ∧ Same J c ∧ Opp H c}

private lemma disconnected (r : Fin n) (hg : ¬G.Connected) :
    (frozen r G).ncard ≡ 0 [MOD 2] := by
  obtain ⟨v,hv⟩ := (show ∃ v, ¬G.Reachable r v by
    by_contra! hn
    exact hg ((connected_iff_exists_forall_reachable G).mpr ⟨r,hn⟩))
  let flip := fun (c : Fin n → Bool) i => if G.Reachable r i then c i else !(c i)
  have hf : Function.Involutive flip := by
    intro c;funext i;unfold flip;split <;> simp
  have hflip {c} (h : c ∈ frozen r G) : flip c ∈ frozen r G := by
    refine ⟨by simp [flip,h.1],?_⟩
    intro i j e
    unfold flip
    rw [reach_iff r e,h.2 i j e]
  let A := {c | c ∈ frozen r G ∧ c v = false}
  let B := {c | c ∈ frozen r G ∧ c v = true}
  have hbt : A.ncard = B.ncard := by
    refine Set.ncard_congr (fun c _ => flip c) ?_ (fun _ _ _ _ h => hf.injective h) ?_
    · rintro c ⟨hc,h⟩
      exact ⟨hflip hc,by simp [flip,hv,h]⟩
    · rintro c ⟨hc,h⟩
      exact ⟨flip c,⟨hflip hc,by simp [flip,hv,h]⟩,hf c⟩
  have hu : frozen r G = A ∪ B := by
    ext c; simp only [A,B,Set.mem_union,Set.mem_ofPred_eq];cases c v <;> simp
  have hd : Disjoint A B := Set.disjoint_left.mpr fun c hc h =>
    Bool.false_ne_true (hc.2.symm.trans h.2)
  rw [hu,Set.ncard_union_eq hd,hbt,Nat.modEq_zero_iff_dvd]
  exact ⟨B.ncard,by omega⟩

private lemma frozen_parity (r : Fin n) (G : SimpleGraph (Fin n)) :
    (frozen r G).ncard ≡ (if G.Connected then 1 else 0) [MOD 2] := by
  split
  next hc =>
    have hs : frozen r G = {fun _ => false} := by
      ext c
      constructor
      · rintro ⟨hr,he⟩
        refine funext fun i => ?_
        exact (propagate hc (fun v => c v = false) (fun i j h => by
          exact iff_of_eq (congrArg (· = false) (he i j h))) r i).mp hr
      · rintro rfl
        exact ⟨rfl,fun _ _ _ => rfl⟩
    rw [hs,Set.ncard_singleton]
  next hc => exact disconnected r hc

def monoGraph (H : SimpleGraph (Fin n)) (c : Fin n → Bool) : SimpleGraph (Fin n) where
  Adj i j := H.Adj i j ∧ c i = c j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private lemma by_color (H J : SimpleGraph (Fin n)) (r : Fin n) (c : Fin n → Bool) :
    {G | G ≤ H ∧ c ∈ frozen r (G ⊔ J)}.ncard ≡ (if c ∈ proper r H J then 1 else 0) [MOD 2] := by
  by_cases hv : c r = false ∧ Same J c
  · have he : {G | G ≤ H ∧ c ∈ frozen r (G ⊔ J)} =
        {G | G ≤ monoGraph H c} := by
      ext G
      constructor
      · rintro ⟨hle,_,hs⟩ i j e
        exact ⟨hle e,hs i j (Or.inl e)⟩
      · intro h
        have hle : G ≤ monoGraph H c := h
        refine ⟨fun _ _ e => (hle e).1,hv.1,?_⟩
        intro i j e
        exact e.elim (fun h => (hle h).2) (hv.2 i j)
    rw [he,all_count]
    have hz : (monoGraph H c).edgeSet.ncard = 0 ↔ c ∈ proper r H J := by
      rw [Set.ncard_eq_zero (Set.toFinite _),edgeSet_eq_empty]
      constructor
      · intro he
        refine ⟨hv.1,hv.2,fun i j e hij => ?_⟩
        have h : (monoGraph H c).Adj i j := ⟨e,hij⟩
        rw [he] at h
        exact h
      · intro h;apply bot_unique
        exact fun i j e => (h.2.2 i j e.1 e.2).elim
    split
    next h => rw [hz.mpr h,pow_zero]
    next h => exact Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 (mt hz.mp h))
  · have he : {G | G ≤ H ∧ c ∈ frozen r (G ⊔ J)} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro G ⟨_,hr,hs⟩
      exact hv ⟨hr, fun i j e => hs i j (Or.inr e)⟩
    rw [he,Set.ncard_empty,if_neg (show c ∉ proper r H J from fun h => hv ⟨h.1,h.2.1⟩)]

private lemma count_sum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x | P x}.ncard = ∑ x, if P x then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_ofPred,Finset.sum_boole,Nat.cast_id]

private lemma add_mod {α : Type} {f g : α → ℕ} (s : Finset α)
    (he : ∀ i, f i ≡ g i [MOD 2]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD 2] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (he i).add ih

theorem forced_parity (H J : SimpleGraph (Fin n)) (r : Fin n) :
    {G | G ≤ H ∧ (G ⊔ J).Connected}.ncard ≡ (proper r H J).ncard [MOD 2] := by
  have ex : (∑ G : SimpleGraph (Fin n), if G ≤ H then (frozen r (G ⊔ J)).ncard else 0) =
      ∑ c : Fin n → Bool, {G | G ≤ H ∧ c ∈ frozen r (G ⊔ J)}.ncard := by
    calc
      _ = ∑ G : SimpleGraph (Fin n), ∑ c : Fin n → Bool,
          if G ≤ H ∧ c ∈ frozen r (G ⊔ J) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro G _
        by_cases h : G ≤ H
        · simp only [h,if_true,true_and]
          exact count_sum (· ∈ frozen r (G ⊔ J))
        · simp [h]
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (count_sum _).symm
  refine Nat.ModEq.trans ?_ (Nat.ModEq.trans (show _ ≡ _ [MOD 2] from congrArg (· % 2) ex) ?_)
  · rw [count_sum]
    apply add_mod
    intro G
    by_cases h : G ≤ H
    · simp only [h,if_true,true_and]
      exact (frozen_parity r _).symm
    · simp [h,Nat.ModEq]
  · have hp := count_sum (· ∈ proper r H J)
    change (proper r H J).ncard = _ at hp
    rw [hp]
    exact add_mod _ (by_color H J r)

#print axioms forced_parity
end OMA.S_half_connected_spanning_subgraphs.Join.Parity

namespace OMA.S_half_connected_spanning_subgraphs.Join.Parity
open SimpleGraph
open scoped Classical
variable {n : ℕ} {r a b : Fin n} {H G J : SimpleGraph (Fin n)}

lemma opp_step {c d : Fin n → Bool} (hc : Opp H c) (hd : Opp H d)
    {i j} (e : H.Adj i j) : (c i = d i ↔ c j = d j) := by
  have h := hc i j e
  have k := hd i j e
  cases hi : c i <;> cases hj : c j <;> cases ii : d i <;> cases jj : d j <;>
    simp_all

lemma opp_reach {c d : Fin n → Bool} (hc : Opp H c) (hd : Opp H d)
    {i j} (e : H.Reachable i j) : (c i = d i ↔ c j = d j) := by
  obtain ⟨p⟩ := e
  induction p with
  | nil => exact Iff.rfl
  | cons e _ ih => exact (opp_step hc hd e).trans ih

theorem forced_odd (H J : SimpleGraph (Fin n)) (r : Fin n) :
    {G | G ≤ H ∧ (G ⊔ J).Connected}.ncard % 2 = 1 ↔
      (H ⊔ J).Connected ∧ (proper r H J).Nonempty := by
  have hp := forced_parity H J r
  unfold Nat.ModEq at hp
  constructor
  · intro h
    have hs : 0 < {G | G ≤ H ∧ (G ⊔ J).Connected}.ncard := by omega
    obtain ⟨G,hle,hg⟩ := (Set.ncard_pos (Set.toFinite _)).mp hs
    exact ⟨hg.mono (sup_le_sup_right hle J),(Set.ncard_pos (Set.toFinite _)).mp (by omega)⟩
  · rintro ⟨hh,c,hc⟩
    have hs : proper r H J = {c} := by
      ext d
      constructor
      · intro hd
        have step (i j) (e : (H ⊔ J).Adj i j) : (d i = c i ↔ d j = c j) := by
          rcases e with e|e
          · exact opp_step hd.2.2 hc.2.2 e
          · rw [hd.2.1 i j e,hc.2.1 i j e]
        exact funext fun i => (propagate hh (fun v => d v=c v) step r i).mp
          (hd.1.trans hc.1.symm)
      · rintro rfl;exact hc
    rw [hp,hs,Set.ncard_singleton]

theorem connected_odd (H : SimpleGraph (Fin n)) (r : Fin n) :
    connectingCount H % 2 = 1 ↔ H.Connected ∧ ∃ c, c r = false ∧ Opp H c := by
  have hp := forced_odd H ⊥ r
  simp only [sup_bot_eq] at hp
  unfold connectingCount
  rw [hp]
  exact and_congr Iff.rfl ⟨fun ⟨c,h⟩ => ⟨c,h.1,h.2.2⟩,
    fun ⟨c,h,k⟩ => ⟨c,h,fun _ _ e => e.elim,k⟩⟩

theorem wired_odd (hab : a ≠ b) (H : SimpleGraph (Fin n)) :
    (wired H a b).ncard % 2 = 1 ↔
      touches H a b ∧ ∃ c, c a = false ∧ c b = false ∧ Opp H c := by
  have hp := forced_odd H (link a b) a
  simp only [with_link _ hab] at hp
  unfold wired
  rw [hp]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨c,ha,hs,ho⟩
    exact ⟨c,ha,(hs a b (link_edge hab)).symm.trans ha,ho⟩
  · rintro ⟨c,ha,hb,ho⟩
    refine ⟨c,ha,?_,ho⟩
    intro i j e
    have he : (i=a ∧ j=b) ∨ (j=a ∧ i=b) := e.2
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all

theorem split_odd_of_connected (hab : a ≠ b) (hh : H.Connected) :
    (splitSet H a b).ncard % 2 = 1 ↔ ∃ c, c a = false ∧ c b = true ∧ Opp H c := by
  have ht : touches H a b := fun i => Or.inl (hh a i)
  have hp := split_plus_connected H a b
  have h1 := (connected_odd H a).trans (and_iff_right hh)
  have h2 := (wired_odd hab H).trans (and_iff_right ht)
  constructor
  · intro h
    have hn : (wired H a b).ncard % 2 ≠ 1 := by
      intro hm
      obtain ⟨c,ha,_,hc⟩ := h2.mp hm
      have := h1.mpr ⟨c,ha,hc⟩
      omega
    obtain ⟨c,ha,hc⟩ := h1.mp (by omega)
    refine ⟨c,ha,?_,hc⟩
    cases hb : c b with
    | false => exact (hn (h2.mpr ⟨c,ha,hb,hc⟩)).elim
    | true => rfl
  · rintro ⟨c,ha,hb,hc⟩
    have h := h1.mpr ⟨c,ha,hc⟩
    have hn : (wired H a b).ncard % 2 ≠ 1 := by
      intro hm
      obtain ⟨d,hda,hdb,hd⟩ := h2.mp hm
      have := (opp_reach hc hd (hh a b)).mp (ha.trans hda.symm)
      simp_all
    omega

#print axioms forced_odd
#print axioms connected_odd
#print axioms wired_odd
#print axioms split_odd_of_connected
end OMA.S_half_connected_spanning_subgraphs.Join.Parity
