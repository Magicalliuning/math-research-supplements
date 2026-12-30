import FrontierProduct
import FairStates

/-! Contract arbitrary color classes conceptually. All physical edges
remain distinct even if several cross between the same two classes. -/
namespace OMA.S_half_connected_spanning_subgraphs.BlockFrontier
open SimpleGraph Join Join.Rails Finset Tune Frontier FairStates
open scoped Classical
variable {n k : ℕ} {c : Fin n → Fin k} {U V : Finset (Fin k)}
variable {G F H : SimpleGraph (Fin n)} {x y : Fin n}

def exitAt (c : Fin n → Fin k) (U : Finset (Fin k)) (F : SimpleGraph (Fin n)) : Prop :=
  ∃ x y, c x∉U ∧ c y∈U ∧ F.Adj x y

def active (c : Fin n → Fin k) (U : Finset (Fin k)) (F : SimpleGraph (Fin n)) :=
  ∀ V ⊆ U, V.Nonempty → exitAt c V F

def incident (c : Fin n → Fin k) (i : Fin k) (e : Sym2 (Fin n)) :=
  ∃ x y, e=s(x,y) ∧ c x=i ∧ c y≠i

noncomputable def ports (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) (i : Fin k) :=
  G.edgeSet.toFinset.filter (incident c i)

noncomputable def deg (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) (i : Fin k) :=
  (ports G c i).card

noncomputable def potential (G : SimpleGraph (Fin n)) (c : Fin n → Fin k)
    (U : Finset (Fin k)) := ∏ i ∈ U, keep (deg G c i)

lemma incident_pair {i : Fin k} :
    incident c i s(x,y) ↔ (c x=i ∧ c y≠i) ∨ (c y=i ∧ c x≠i) := by
  constructor
  · rintro ⟨u,v,e,h1,h2⟩
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨h1,h2⟩
    exact .inr ⟨h1,h2⟩
  rintro (⟨h1,h2⟩|⟨h1,h2⟩)
  · exact ⟨x,y,rfl,h1,h2⟩
  exact ⟨y,x,Sym2.eq_swap,h1,h2⟩

lemma adding (hx : c x∉U) (hxy : x≠y) (G : SimpleGraph (Fin n)) :
    active c U (G ⊔ link x y) ↔ active c (U.erase (c y)) G := by
  constructor
  · intro ha V hv he
    obtain ⟨a,b,h1,h2,e⟩ := ha V (hv.trans (erase_subset _ _)) he
    rcases e with e|e
    · exact ⟨a,b,h1,h2,e⟩
    have hh : (a=x ∧ b=y) ∨ (b=x ∧ a=y) := e.2
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ((mem_erase.mp (hv h2)).1 rfl).elim
    exact (hx (mem_erase.mp (hv h2)).2).elim
  intro ha V hv he
  by_cases hh : c y∈V
  · exact ⟨x,y,fun h => hx (hv h),hh,.inr (link_edge hxy)⟩
  obtain ⟨a,b,h1,h2,e⟩ := ha V (fun i hi => mem_erase.mpr
    ⟨fun h => hh (h ▸ hi),hv hi⟩) he
  exact ⟨a,b,h1,h2,.inl e⟩

lemma add_ports (hxy : x≠y) (G : SimpleGraph (Fin n)) (i : Fin k) :
    ports (G ⊔ link x y) c i =
      if incident c i s(x,y) then insert s(x,y) (ports G c i) else ports G c i := by
  have he : (link x y).edgeSet = {s(x,y)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [mem_edgeSet,Set.mem_singleton_iff]
      constructor
      · intro h
        have hm : (a=x ∧ b=y) ∨ (b=x ∧ a=y) := h.2
        rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rfl
        exact Sym2.eq_swap
      intro h
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact link_edge hxy
      exact (link_edge hxy).symm
  unfold ports
  have he' : (G ⊔ link x y).edgeSet.toFinset = insert s(x,y) G.edgeSet.toFinset := by
    ext e
    simp only [Set.mem_toFinset,edgeSet_sup,he,Set.mem_union,Set.mem_singleton_iff,
      mem_insert,or_comm]
  refine Eq.trans (congrArg (Finset.filter (incident c i)) ?_) (filter_insert (incident c i) s(x,y) G.edgeSet.toFinset)
  refine Eq.trans ?_ he'
  congr 1
  exact Subsingleton.elim _ _

lemma split_potential (hxy : x≠y) (hx : c x∉U) (hy : c y∈U) (hn : ¬H.Adj x y) :
    2 * potential (H ⊔ link x y) c U =
      potential H c (U.erase (c y)) + potential H c U := by
  have hne : c x≠c y := fun e => hx (e.symm ▸ hy)
  have hs : potential (H ⊔ link x y) c (U.erase (c y)) = potential H c (U.erase (c y)) := by
    apply prod_congr rfl
    intro i hi
    have he : ¬incident c i s(x,y) := by
      rw [incident_pair]
      rintro (h|h)
      · exact hx (h.1.symm ▸ (mem_erase.mp hi).2)
      exact (mem_erase.mp hi).1 h.1.symm
    unfold deg
    rw [add_ports hxy,if_neg he]
  have h1 : deg (H ⊔ link x y) c (c y) = deg H c (c y)+1 := by
    have he : incident c (c y) s(x,y) := ⟨y,x,Sym2.eq_swap,rfl,hne⟩
    unfold deg
    rw [add_ports hxy,if_pos he,card_insert_of_notMem]
    exact fun h => hn ((mem_edgeSet H).mp (Set.mem_toFinset.mp (mem_filter.mp h).1))
  have h2 (F : SimpleGraph (Fin n)) : potential F c U =
      potential F c (U.erase (c y)) * keep (deg F c (c y)) := (prod_erase_mul _ _ hy).symm
  rw [h2 (H ⊔ link x y),h2 H,hs,h1]
  unfold keep;rw [step_succ];ring

theorem block_bound (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) (U : Finset (Fin k)) :
    (ways G (active c U):ℝ) ≤ 2^G.edgeSet.ncard * potential G c U := by
  induction G using WellFounded.induction
    (measure (fun F : SimpleGraph (Fin n) => F.edgeSet.ncard)).wf generalizing U with
  | h G ih =>
    by_cases hex : exitAt c U G
    · obtain ⟨x,y,hx,hy,e⟩ := hex
      obtain ⟨H,hn,eq,ht⟩ := trim e
      have h1 := ih H ht U
      have h2 := ih H ht (U.erase (c y))
      have hf : (fun F => active c U (F ⊔ link x y)) = active c (U.erase (c y)) :=
        funext (fun F => propext (adding hx e.ne F))
      have h3 : (2:ℝ)^(H ⊔ link x y).edgeSet.ncard = 2 * 2^H.edgeSet.ncard := by
        exact_mod_cast twice_total H e.ne hn
      rw [← eq,branch e.ne hn,hf,h3,Nat.cast_add,mul_comm (2:ℝ),mul_assoc,
        split_potential e.ne hx hy hn,mul_add]
      exact add_le_add h2 h1
    by_cases hu : U.Nonempty
    · have hw : ways G (active c U)=0 := by
        unfold ways
        rw [Set.ncard_eq_zero (Set.toFinite _)]
        apply Set.eq_empty_of_forall_notMem
        rintro F ⟨hf,ha⟩
        obtain ⟨x,y,hx,hy,e⟩ := ha U (Subset.refl _) hu
        exact hex ⟨x,y,hx,hy,hf e⟩
      rw [hw,Nat.cast_zero]
      exact mul_nonneg (by positivity) (prod_nonneg (fun _ _ => keep_ge _))
    have h1 : ways G (active c U) ≤ 2^G.edgeSet.ncard := by
      rw [← all_count]
      exact Set.ncard_le_ncard (fun _ h => h.1)
    have h0 : potential G c U=1 := by rw [not_nonempty_iff_eq_empty.mp hu,potential,prod_empty]
    rw [h0,mul_one];exact_mod_cast h1

#print axioms split_potential
#print axioms block_bound
end OMA.S_half_connected_spanning_subgraphs.BlockFrontier
