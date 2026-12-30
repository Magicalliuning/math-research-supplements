import TipCut

namespace OMA.S_half_connected_spanning_subgraphs.PowerTable
open SimpleGraph Finset Stars FairStates Tune Join
open scoped Classical
variable {r k : ℕ} {G : SimpleGraph (Fin r)} {F : SimpleGraph (Fin (r+k))}

def activeTips (G : SimpleGraph (Fin r)) (k : ℕ) (F : SimpleGraph (Fin (r+k))) :=
  ∀ i : Fin k, Live (full G k) (tip r k i) F

def middle (a : Fin r) := (univ.erase a).powerset.filter (fun S => 2≤S.card ∧ 2≤(Sᶜ).card)

lemma flip_block (S : Finset (Fin r)) (h : blocked k S F) : blocked k Sᶜ F := by
  intro i
  have hi := h i
  unfold stays at *
  rw [compl_compl]
  tauto

lemma find_block (a : Fin r) (h : activeTips G k F) (hd : ¬ F.Connected) :
    (∃ j ∈ univ, blocked k ({j} : Finset (Fin r)) F) ∨ ∃ S∈middle a, blocked k S F := by
  have hn : ¬Together (old r k) a F := fun ht => hd (sew a ht h)
  unfold Together at hn
  push Not at hn
  obtain ⟨b,hb⟩ := hn
  let S := univ.filter (fun j => ¬F.Reachable (old r k a) (old r k j))
  have mem (j) : j∈S ↔ ¬F.Reachable (old r k a) (old r k j) := by simp [S]
  have ha : a∉S := fun h => (mem a).mp h (.refl _)
  have hB : b∈S := (mem b).mpr hb
  have hS : blocked k S F := by
    intro i
    obtain ⟨x,hx,he⟩ := h i
    obtain ⟨j,_,rfl⟩ := (adj_tip _ _ _ _).mp hx
    have heq (u) (e : F.Adj (tip r k i) (old r k u)) : j∈S ↔ u∈S := by
      rw [mem,mem]
      exact not_congr ((reach_iff _ he).symm.trans (reach_iff _ e))
    by_cases hj : j∈S
    · exact Or.inr ⟨fun he' => he' j hj he,
        fun u hu e => mem_compl.mp hu ((heq u e).mp hj)⟩
    exact Or.inl ⟨fun u hu e => hj ((heq u e).mpr hu),
      fun he' => he' j (mem_compl.mpr hj) he⟩
  by_cases he : S.card=1
  · obtain ⟨j,hj⟩ := card_eq_one.mp he
    exact Or.inl ⟨j,mem_univ _,hj ▸ hS⟩
  by_cases he' : (Sᶜ).card=1
  · obtain ⟨j,hj⟩ := card_eq_one.mp he'
    exact Or.inl ⟨j,mem_univ _,hj ▸ flip_block S hS⟩
  have hs : 0<S.card := card_pos.mpr ⟨b,hB⟩
  have ht : 0<(Sᶜ).card := card_pos.mpr ⟨a,mem_compl.mpr ha⟩
  exact Or.inr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (fun j hj => mem_erase.mpr
    ⟨fun hj' => ha (hj' ▸ hj),mem_univ _⟩),by omega⟩,hS⟩

lemma singles (G : SimpleGraph (Fin r)) (k : ℕ) :
    pr (full G k) (fun F => ∃ i ∈ univ, blocked k ({i} : Finset (Fin r)) F)
      ≤ (r:ℝ)*(1/2)^k := by
  refine (union_bound _ _ (fun i => blocked k ({i} : Finset (Fin r)))).trans ?_
  have hs (i : Fin r) : pr (full G k) (blocked k {i}) ≤ (1/2:ℝ)^k := by
    have he := block_rate G k {i}
    rwa [singleton_rate (card_singleton i)] at he
  have h := sum_le_sum (s:=univ) (fun i _ => hs i)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h

lemma middles (G : SimpleGraph (Fin r)) (k : ℕ) (a : Fin r) :
    pr (full G k) (fun F => ∃ S∈middle a, blocked k S F) ≤ (2:ℝ)^(r-1)*(3/8)^k := by
  refine (union_bound _ _ (blocked k)).trans ?_
  have hs (S) (hS : S∈middle a) : pr (full G k) (blocked k S) ≤ (3/8:ℝ)^k :=
    (block_rate G k S).trans (pow_le_pow_left₀ (cut_nonnegative _)
      (middle_rate (mem_filter.mp hS).2.1 (mem_filter.mp hS).2.2) _)
  have h := sum_le_sum (s:=middle a) hs
  rw [sum_const,nsmul_eq_mul] at h
  have hh : (middle a).card ≤ 2^(r-1) := by
    have ht := card_filter_le (univ.erase a).powerset (fun S => 2≤S.card ∧ 2≤(Sᶜ).card)
    rwa [card_powerset,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at ht
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity))

theorem cut_lower (G : SimpleGraph (Fin r)) (k : ℕ) (a : Fin r) :
    keep r^k - (r*(1/2:ℝ)^k + 2^(r-1)*(3/8:ℝ)^k) ≤ rel (full G k) := by
  let P := fun F => ∃ i ∈ univ, blocked k ({i} : Finset (Fin r)) F
  let Q := fun F => ∃ S∈middle a, blocked k S F
  have hh : pr (full G k) (activeTips G k)=keep r^k := by
    have h := live_all G (fun _ : Fin k => (univ : Finset (Fin r)))
    simp only [card_univ,Fintype.card_fin,prod_const] at h
    exact h
  rw [← hh,sub_le_iff_le_add]
  have hs : pr (full G k) (activeTips G k) ≤
      pr (full G k) (fun F => F.Connected ∨ P F ∨ Q F) := by
    apply pr_mono
    exact fun _ _ h => or_iff_not_imp_left.mpr (find_block a h)
  exact hs.trans ((FairStates.union _ _ _).trans (add_le_add le_rfl
    ((FairStates.union _ _ _).trans (add_le_add (singles G k) (middles G k a)))))

#print axioms find_block
#print axioms cut_lower
end OMA.S_half_connected_spanning_subgraphs.PowerTable
