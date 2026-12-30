import FrontierBound
import DegreeEnvelope

/-! When x has d distinct contacts to designated roots, promoting x
to an extra root increases the successful count by at most the reciprocal
of 1−2^(-d). The original host need not be connected. -/
namespace OMA.S_half_connected_spanning_subgraphs.Lift
open SimpleGraph Finset Join Join.Rails Frontier Tune
open scoped Classical
variable {n d : ℕ} {x y : Fin n} {G F : SimpleGraph (Fin n)} {R : Set (Fin n)}

lemma reached {R T : Set (Fin n)} (hs : R⊆T) (h : Serves R F) : Serves T F := by
  intro i
  obtain ⟨r,hr,he⟩ := h i
  exact ⟨r,hs hr,he⟩

lemma along (h : F.Adj x y) : ¬(∃ r∈R,F.Reachable r x) →
    ¬(∃ r∈R,F.Reachable r y) := by
  rintro hx ⟨r,hr,he⟩
  exact hx ⟨r,hr,he.trans h.symm.reachable⟩

lemma crossing (h : Serves R (F ⊔ link x y)) :
    (∃ r∈R,F.Reachable r x) ∨ (∃ r∈R,F.Reachable r y) := by
  by_contra! hn
  let P i := ∃ r∈R,F.Reachable r i
  have hx : ¬P x := fun ⟨r,hr,he⟩ => hn.1 r hr he
  have hy : ¬P y := fun ⟨r,hr,he⟩ => hn.2 r hr he
  obtain ⟨r,hr,he⟩ := h x
  refine hx ((walk_pass P ?_ he).mp ⟨r,hr,.refl _⟩)
  intro a b e
  rcases e with e|e
  · exact exists_congr (fun r => and_congr Iff.rfl (reach_iff r e))
  have hh : (a=x ∧ b=y) ∨ (b=x ∧ a=y) := e.2
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact iff_of_false hx hy
  exact iff_of_false hy hx

lemma remove_root (h : Serves (insert x R) F) (hx : ∃ r∈R,F.Reachable r x) :
    Serves R F := by
  intro i
  obtain ⟨r,hr,he⟩ := h i
  rcases hr with rfl|h0
  · obtain ⟨s,hs,h1⟩ := hx
    exact ⟨s,hs,h1.trans he⟩
  exact ⟨r,h0,he⟩

lemma opens (hne : x≠y) (h : Serves R (F ⊔ link x y)) :
    Serves (insert x R) F ∨ Serves (insert y R) F := by
  have hw := (force_root (Set.mem_insert x R) hne F).mp (reached (Set.subset_insert _ _) h)
  rcases crossing h with ⟨r,hr,he⟩|⟨r,hr,he⟩
  · rw [Set.insert_comm] at hw
    exact .inr (remove_root hw ⟨r,.inr hr,he⟩)
  exact .inl (remove_root hw ⟨r,.inr hr,he⟩)

theorem branch_sum (hne : x≠y) (hn : ¬G.Adj x y) (R : Set (Fin n)) :
    Z (G ⊔ link x y) R ≤ Z G (insert x R) + Z G (insert y R) := by
  unfold Z
  rw [branch hne hn]
  let X := {F | F≤G ∧ Serves (insert x R) F}
  let Y := {F | F≤G ∧ Serves (insert y R) F}
  change _ ≤ X.ncard+Y.ncard
  rw [← Set.ncard_union_add_ncard_inter]
  apply Nat.add_le_add
  · refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro F ⟨hf,hs⟩
    exact (opens hne hs).elim (fun p => Or.inl ⟨hf,p⟩) (fun p => Or.inr ⟨hf,p⟩)
  exact Set.ncard_le_ncard (fun F h => ⟨⟨h.1,reached (Set.subset_insert _ _) h.2⟩,
    ⟨h.1,reached (Set.subset_insert _ _) h.2⟩⟩)

lemma doubling (a b q : ℕ) (_hq : 1 ≤ q) (h : (q-1)*a ≤ q*b) :
    (q*2-1)*(a+a) ≤ q*2*(a+b) := by
  rw [Nat.sub_mul,one_mul] at h
  rw [Nat.sub_mul,one_mul]
  rw [Nat.sub_le_iff_le_add] at h ⊢
  nlinarith

theorem lift_count (S : Finset (Fin n)) (hs : ∀ i∈S, i∈R)
    (he : ∀ i∈S, G.Adj i x) :
    (2^S.card-1)*Z G (insert x R) ≤ 2^S.card * Z G R := by
  induction S using Finset.induction_on generalizing G with
  | empty => simp
  | @insert i S hi ih =>
    have hv := mem_insert_self i S
    have ha := he i hv
    obtain ⟨H,hn,hg,_⟩ := trim ha
    have h1 (j) (hj : j∈S) : H.Adj j x := by
      have e := he j (mem_insert_of_mem hj)
      rw [← hg] at e
      rcases e with e|e
      · exact e
      have hh : (j=i ∧ x=x) ∨ (x=i ∧ j=x) := e.2
      exact (hh.elim (fun h => hi (h.1 ▸ hj)) (fun h => ha.ne h.1.symm)).elim
    have ht := ih (fun j hj => hs j (mem_insert_of_mem hj)) h1
    rw [← hg,root_edge (hs i hv) ha.ne hn,
      root_edge (show i∈insert x R from .inr (hs i hv)) ha.ne hn,Set.insert_idem,
      card_insert_of_notMem hi,pow_succ]
    exact doubling _ _ _ (Nat.two_pow_pos _) ht

lemma lift_real (S : Finset (Fin n)) (hs : ∀ i∈S, i∈R)
    (he : ∀ i∈S, G.Adj i x) (hd : d ≤ S.card) :
    keep d * Z G (insert x R) ≤ (Z G R:ℝ) := by
  have ht := (Nat.cast_le (α:=ℝ)).mpr (lift_count S hs he)
  rw [Nat.cast_mul,Nat.cast_sub (Nat.two_pow_pos _),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
  have hh : keep d ≤ keep S.card := sub_le_sub_left (step_mono hd) _
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  unfold keep step
  rw [one_div_pow]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^S.card by positivity)
  rw [← mul_assoc,mul_sub,mul_one,← div_eq_mul_one_div,div_self (by positivity)]
  exact ht

#print axioms branch_sum
#print axioms lift_count
#print axioms lift_real
end OMA.S_half_connected_spanning_subgraphs.Lift
