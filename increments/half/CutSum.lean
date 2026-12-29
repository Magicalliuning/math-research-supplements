import Stable
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! A two-color partition sum on arbitrary induced sets. Insert a high
degree vertex and compare its two possible colors simultaneously. -/
namespace OMA.S_half_connected_spanning_subgraphs.Cuts
open SimpleGraph Finset FairStates
open scoped Classical
variable {n r : ℕ} {G : SimpleGraph (Fin n)} {S X : Finset (Fin n)} {x : Fin n}

noncomputable def between (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) : ℕ :=
  ∑ v ∈ A, (neighbors G B v).card

noncomputable def width (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : ℕ :=
  between G X (univ \ X)

lemma flip (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    between G A B = between G B A := by
  have h (U V : Finset (Fin n)) :
      between G U V = ∑ x ∈ U, ∑ y ∈ V, if G.Adj x y then (1:ℕ) else 0 := by
    simp only [between,neighbors,sum_boole,Nat.cast_id]
  rw [h,h B,sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => if_congr (adj_comm G _ _) rfl rfl))

lemma split_deg (G : SimpleGraph (Fin n)) (h : X ⊆ S) (x : Fin n) :
    (neighbors G X x).card + (neighbors G (S \ X) x).card = (neighbors G S x).card := by
  have hs : neighbors G X x ⊆ neighbors G S x :=
    fun _ hv => mem_filter.mpr ⟨h (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩
  have he : neighbors G (S \ X) x = neighbors G S x \ neighbors G X x := by
    ext y
    simp only [neighbors,mem_filter,mem_sdiff]
    tauto
  rw [he,add_comm,card_sdiff_add_card_eq_card hs]

noncomputable def Z (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℝ :=
  ∑ X ∈ S.powerset, (3/4:ℝ)^between G X (S \ X)

lemma two_powers (u v : ℕ) :
    (3/4:ℝ)^u+(3/4:ℝ)^v ≤ 1+(3/4:ℝ)^(u+v) := by
  have h (w : ℕ) : (3/4:ℝ)^w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [pow_add]
  linarith only [mul_nonneg (sub_nonneg.mpr (h u)) (sub_nonneg.mpr (h v))]

lemma insert_estimate (G : SimpleGraph (Fin n)) (hs : x ∉ S) :
    Z G (insert x S) ≤ Z G S * (1+(3/4:ℝ)^(neighbors G S x).card) := by
  unfold Z
  rw [sum_powerset_insert hs,← sum_add_distrib,sum_mul]
  apply sum_le_sum
  intro X hX
  have hx := mem_powerset.mp hX
  have h1 : insert x S \ X = insert x (S \ X) := by
    have hnx : x ∉ X := fun h => hs (hx h)
    ext y
    simp only [mem_sdiff,mem_insert]
    by_cases he : y=x
    · subst y;simp [hnx]
    simp [he]
  have h2 : insert x S \ insert x X = S \ X := by
    ext y
    simp only [mem_sdiff,mem_insert]
    by_cases he : y=x
    · subst y;simp [hs]
    simp [he]
  have h3 : between G X (insert x (S \ X)) =
      between G X (S \ X)+(neighbors G X x).card := by
    rw [flip,between,sum_insert (fun he => hs (mem_sdiff.mp he).1),add_comm,flip G X]
    rfl
  have h4 : between G (insert x X) (S \ X) =
      between G X (S \ X)+(neighbors G (S \ X) x).card := by
    rw [between,sum_insert (fun h => hs (hx h)),add_comm]
    rfl
  rw [h1,h2,h3,h4,pow_add,pow_add,← mul_add,← split_deg G hx x]
  exact mul_le_mul_of_nonneg_left (two_powers _ _) (by positivity)

theorem envelope (h : Limit G r) (S : Finset (Fin n)) :
    Z G S ≤ ∏ i ∈ range S.card, (1+(3/4:ℝ)^(i/r)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp [Z,between]
    obtain ⟨x,hx,hd⟩ := large_vertex h hne
    let T := S.erase x
    have hn : x ∉ T := notMem_erase _ _
    have hm : insert x T=S := insert_erase hx
    have hc := card_erase_add_one hx
    have hw : T.card=S.card-1 := by unfold T;omega
    have he : neighbors G T x = neighbors G S x := by
      ext y
      simp only [neighbors,T,mem_filter,mem_erase]
      exact ⟨fun hh => ⟨hh.1.2,hh.2⟩,fun hh => ⟨⟨hh.2.ne.symm,hh.1⟩,hh.2⟩⟩
    have hi := insert_estimate G hn
    rw [hm,he] at hi
    apply hi.trans
    rw [← hc,prod_range_succ]
    have hd' : T.card/r ≤ (neighbors G S x).card := by rwa [hw]
    exact mul_le_mul (ih T (erase_ssubset hx))
      (add_le_add le_rfl (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd'))
      (by positivity) (prod_nonneg fun _ _ => by positivity)

#print axioms flip
#print axioms insert_estimate
#print axioms envelope
end OMA.S_half_connected_spanning_subgraphs.Cuts
