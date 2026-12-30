import BlockDefect

/-! A block of internal reliability at most one half can contribute one
additional mandatory crossing edge. The costs add over disjoint blocks. -/
namespace OMA.S_half_connected_spanning_subgraphs.Opposite
open SimpleGraph Join FairStates Finset
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin k} {i : Fin k}
variable {S : Finset (Fin k)}

def below (c : Fin n → Fin k) (S : Finset (Fin k)) (a : ℤ) (F : SimpleGraph (Fin n)) :=
  (failures c S F:ℤ) ≤ a

noncomputable def distFail (G : SimpleGraph (Fin n)) (c : Fin n → Fin k)
    (S : Finset (Fin k)) (a : ℤ) : ℝ := pr (intern G c) (below c S a)

lemma below_dep (c : Fin n → Fin k) (hi : i∉S) (a : ℤ) :
    Depends (area (cell c i))ᶜ (below c S a) := by
  intro F H e
  have hh : S.filter (fun j => ¬ whole c j F)=S.filter (fun j => ¬ whole c j H) := by
    refine filter_congr ?_
    intro j hj
    have he : i≠j := fun he => hi (he.symm ▸ hj)
    apply not_congr
    exact area_dep (cell c j) SimpleGraph.Connected F H (fun x y hx =>
      e x y (fun hy => Set.disjoint_left.mp (apart_cells he) hy hx))
  unfold below failures
  rw [hh]

lemma split_probability (G : SimpleGraph (Fin n)) (P Q : SimpleGraph (Fin n) → Prop) :
    pr G P = pr G (fun F => Q F ∧ P F) + pr G (fun F => ¬Q F ∧ P F) := by
  have he := part G P Q
  rw [show (fun F => P F ∧ Q F)=(fun F => Q F ∧ P F) from
    funext fun _ => propext and_comm,show (fun F => P F ∧ ¬Q F)=(fun F => ¬Q F ∧ P F)
    from funext fun _ => propext and_comm] at he
  unfold pr
  rw [← add_div,← Nat.cast_add,he]

theorem dist_step (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) (hi : i∉S) (a : ℤ) :
    distFail G c (insert i S) a =
      localRel G (cell c i) * distFail G c S a +
        (1-localRel G (cell c i)) * distFail G c S (a-1) := by
  have eg : (fun F => whole c i F ∧ below c (insert i S) a F) =
      (fun F => whole c i F ∧ below c S a F) := by
    funext F
    apply propext
    apply and_congr_right
    intro h
    simp only [below,failures,filter_insert,if_neg (not_not.mpr h)]
  have eb : (fun F => ¬whole c i F ∧ below c (insert i S) a F) =
      (fun F => ¬whole c i F ∧ below c S (a-1) F) := by
    funext F
    apply propext
    apply and_congr_right
    intro h
    have hm : i∉S.filter (fun j => ¬whole c j F) := fun he => hi (mem_filter.mp he).1
    simp only [below,failures,filter_insert,if_pos h,card_insert_of_notMem hm]
    omega
  have hd : Depends (area (cell c i)) (whole c i) :=
    area_dep (cell c i) SimpleGraph.Connected
  unfold distFail
  rw [split_probability _ (below c (insert i S) a) (whole c i),eg,eb,
    independent hd (below_dep c hi a) disjoint_compl_right,
    independent (dep_not hd) (below_dep c hi (a-1)) disjoint_compl_right,
    FairStates.compl,cell_law]

lemma fair_majorant (hi : i∉S) (hp : localRel G (cell c i) ≤ 1/2) (a : ℤ) :
    2*distFail G c (insert i S) a ≤ distFail G c S a + distFail G c S (a-1) := by
  have hm : distFail G c S (a-1) ≤ distFail G c S a := by
    apply pr_mono
    exact fun _ _ ht => ht.trans (by omega)
  rw [dist_step G c hi]
  linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hm)]

theorem weak_comparison (hp : ∀ i∈S, localRel G (cell c i)≤1/2)
    (a b : ℤ) (ha : a+b < S.card) :
    distFail G c S a + distFail G c S b ≤ 1 := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    have e (z : ℤ) (hz : z<0) : distFail G c ∅ z=0 := by
      have he : below c ∅ z=(fun _ => False) := by
        funext F
        simp [below,failures,not_le.mpr hz]
      rw [distFail,he,never]
    rw [card_empty] at ha
    by_cases hn : a<0
    · rw [e a hn,zero_add];exact upper _ _
    rw [e b (by omega),add_zero];exact upper _ _
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at ha
    have hm : ∀ j∈S, localRel G (cell c j)≤1/2 :=
      fun j hj => hp _ (mem_insert_of_mem hj)
    have he := hp i (mem_insert_self i S)
    linarith only [ih hm a (b-1) (by omega),ih hm (a-1) b (by omega),
      fair_majorant hi he a,fair_majorant hi he b]

theorem weak_floor (hn : 4≤n) (hg : IsHalfConnected G)
    (hk : 2≤k) (hc : Function.Surjective c)
    (hp : ∀ i∈S, localRel G (cell c i)≤1/2) :
    2*(k-1)+S.card ≤ (outside G c).edgeSet.ncard := by
  obtain ⟨a,b,h,he⟩ := failure_reflection hn hg hk hc S
  by_contra! hlt
  have h0 := weak_comparison hp (a:ℤ) (b:ℤ) (by omega)
  unfold distFail below at h0
  simp only [Int.ofNat_le] at h0
  exact he.not_ge h0

theorem all_weak_floor (hn : 4≤n) (hg : IsHalfConnected G)
    (hk : 2≤k) (hc : Function.Surjective c) :
    2*(k-1) + (univ.filter fun i => localRel G (cell c i)≤1/2).card ≤
      (outside G c).edgeSet.ncard :=
  weak_floor hn hg hk hc (fun _ h => (mem_filter.mp h).2)

#print axioms dist_step
#print axioms weak_comparison
#print axioms weak_floor
#print axioms all_weak_floor
end OMA.S_half_connected_spanning_subgraphs.Opposite
