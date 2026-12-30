import BlockFrontier
import DegreeEnvelope

/-! All edges between distinct blocks count with their original
multiplicities. Every nonempty union of non-root blocks must be hit. -/
namespace OMA.S_half_connected_spanning_subgraphs.BlockFrontier
open SimpleGraph Join Finset Tune Frontier FairStates
open scoped Classical
variable {n k D : ℕ} {c : Fin n → Fin k} {U : Finset (Fin k)}
variable {G F H : SimpleGraph (Fin n)} {x y : Fin n}

def Same (H : SimpleGraph (Fin n)) (c : Fin n → Fin k) := ∀ i j, H.Adj i j → c i=c j

lemma hit (hc : Function.Surjective c) (hs : Same H c) (hu : (H ⊔ F).Connected)
    (r : Fin k) : active c (univ.erase r) F := by
  intro V hv hn
  obtain ⟨i,hi⟩ := hn
  obtain ⟨a,ha⟩ := hc i
  obtain ⟨b,hb⟩ := hc r
  by_contra h
  have hstep (x y) (e : (H ⊔ F).Adj x y) (hx : c x ∈ V) : c y ∈ V := by
    rcases e with he|he
    · rwa [← hs x y he]
    by_contra hy
    exact h ⟨y,x,hy,hx,he.symm⟩
  have he := propagate hu (fun z => c z ∈ V) (fun u v e =>
    ⟨hstep u v e,hstep v u e.symm⟩) a b
  rw [ha,hb] at he
  exact notMem_erase _ _ (hv (he.mp hi))

theorem condition (hc : Function.Surjective c) (hs : Same H c)
    (G : SimpleGraph (Fin n)) (r : Fin k) :
    (ways G (fun F => (H ⊔ F).Connected):ℝ) ≤
      2^G.edgeSet.ncard * potential G c (univ.erase r) := by
  refine le_trans ?_ (block_bound G c (univ.erase r))
  have hh : ways G (fun F => (H ⊔ F).Connected) ≤ ways G (active c (univ.erase r)) :=
    Set.ncard_le_ncard (fun _ h => ⟨h.1,hit hc hs h.2 r⟩)
  exact_mod_cast hh

theorem partition_product (hg : IsHalfConnected G) (hc : Function.Surjective c) (r : Fin k) :
    1/2 ≤ potential G c (univ.erase r) := by
  have hh := condition hc (H:=⊥) (fun _ _ h => h.elim) G r
  simp only [bot_sup_eq] at hh
  change (connectingCount G:ℝ) ≤ _ at hh
  have he : 2*(connectingCount G:ℝ)=2^G.edgeSet.ncard := by
    unfold IsHalfConnected at hg;exact_mod_cast hg
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^G.edgeSet.ncard by positivity)
  linarith only [hh,he]

noncomputable def external (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) :=
  G.edgeSet.toFinset.filter (fun e => ¬(e.map c).IsDiag)

lemma num_ports (c : Fin n → Fin k) (e : Sym2 (Fin n)) :
    (univ.filter (fun i => incident c i e)).card =
      if ¬(e.map c).IsDiag then 2 else 0 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [Sym2.map_mk,Sym2.mk_isDiag_iff]
    by_cases he : c x=c y
    · have hh : univ.filter (fun i => incident c i s(x,y))=∅ := by
        ext; simp [incident_pair,he]
      simp [hh,he]
    have hh : univ.filter (fun i => incident c i s(x,y)) = {c x,c y} := by
      ext i
      simp only [mem_filter,mem_univ,true_and,incident_pair,mem_insert,mem_singleton]
      constructor
      · exact fun h => h.elim (fun q => .inl q.1.symm) (fun q => .inr q.1.symm)
      rintro (rfl|rfl)
      · exact .inl ⟨rfl,Ne.symm he⟩
      exact .inr ⟨rfl,he⟩
    rw [hh,if_pos he,card_pair he]

theorem total_degree (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) :
    ∑ i, deg G c i = 2*(external G c).card := by
  have hh (i) : deg G c i = ∑ e ∈ G.edgeSet.toFinset,
      if incident c i e then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id];rfl
  simp_rw [hh]
  rw [sum_comm]
  simp only [sum_boole,Nat.cast_id,num_ports]
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  rfl

theorem block_envelope (hD : 1≤D) (G : SimpleGraph (Fin n)) (c : Fin n → Fin k)
    (U : Finset (Fin k)) :
    potential G c U * slope D ^ (D*U.card) ≤
      keep D ^ U.card * slope D ^ (∑ i ∈ U, deg G c i) := by
  have hr : 0 ≤ slope D := zero_le_one.trans (slope_ge_one hD)
  have he := prod_le_prod (s:=U)
    (fun i _ => mul_nonneg (keep_ge (deg G c i)) (pow_nonneg hr D))
    (fun i _ => majorant hD (deg G c i))
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,
    prod_pow_eq_pow_sum,← pow_mul] at he
  exact he

theorem select_root (hk : 0<k) (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) :
    ∃ r, k * (∑ i ∈ univ.erase r, deg G c i) ≤ (k-1)*(2*(external G c).card) := by
  obtain ⟨r,_,hr⟩ := exists_max_image univ (deg G c) ⟨⟨0,hk⟩,mem_univ _⟩
  refine ⟨r,?_⟩
  have h1 : (∑ i ∈ univ.erase r, deg G c i) ≤ (k-1)*deg G c r := by
    have ht := sum_le_card_nsmul (univ.erase r) (deg G c) (deg G c r)
      (fun i _ => hr i (mem_univ _))
    simpa only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul] using ht
  rw [← total_degree,← sum_erase_add _ _ (mem_univ r),mul_add,
    Nat.sub_mul,one_mul]
  have h2 := Nat.le_mul_of_pos_left (∑ i ∈ univ.erase r, deg G c i) hk
  omega

#print axioms condition
#print axioms partition_product
#print axioms total_degree
#print axioms block_envelope
#print axioms select_root
end OMA.S_half_connected_spanning_subgraphs.BlockFrontier
