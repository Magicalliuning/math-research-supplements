import WeakCells

/-! A bijective comparison of two lists of internal reliability bounds.
It includes the identity comparison on weak blocks and allows two
distinct probabilities whose sum is at most one. -/
namespace OMA.S_half_connected_spanning_subgraphs.Opposite
open SimpleGraph Join FairStates Finset
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin k}
variable {S : Finset (Fin k)} {f : Equiv.Perm (Fin k)}

lemma dist_mono (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) (S : Finset (Fin k))
    (a : ℤ) : distFail G c S (a-1) ≤ distFail G c S a := by
  apply pr_mono
  intro F _ h
  exact le_trans h (by omega : a-1≤a)

lemma paired_split {p q x y u v : ℝ} (hp : 0≤p) (h1 : p≤1) (hpq : p+q≤1)
    (huv : v≤u) (ha : x+v≤1) (hb : y+u≤1) :
    p*x+(1-p)*y+(q*u+(1-q)*v)≤1 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr huv),
    mul_le_mul_of_nonneg_left ha hp, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h1)]

theorem paired_comparison
    (hp : ∀ i∈S, localRel G (cell c i)+localRel G (cell c (f i))≤1)
    (a b : ℤ) (ha : a+b < S.card) :
    distFail G c S a + distFail G c (S.image f) b ≤ 1 := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    rw [image_empty]
    exact weak_comparison (fun _ h => (notMem_empty _ h).elim) a b ha
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at ha
    have hm : ∀ j∈S, localRel G (cell c j)+localRel G (cell c (f j))≤1 :=
      fun j hj => hp _ (mem_insert_of_mem hj)
    have hn : f i∉S.image f := by
      intro he
      obtain ⟨j,hj,eq⟩ := mem_image.mp he
      exact hi (f.injective eq ▸ hj)
    have h0 := nonneg (intern G c) (whole c i)
    have h1 := upper (intern G c) (whole c i)
    rw [cell_law] at h0 h1
    rw [image_insert,dist_step G c hi,dist_step G c hn]
    exact paired_split h0 h1 (hp _ (mem_insert_self _ _)) (dist_mono _ _ _ _)
      (ih hm a (b-1) (by omega)) (ih hm (a-1) b (by omega))

theorem paired_floor (hn : 4≤n) (hg : IsHalfConnected G)
    (hk : 2≤k) (hc : Function.Surjective c)
    (hs : S.image f = S)
    (hp : ∀ i∈S, localRel G (cell c i)+localRel G (cell c (f i))≤1) :
    2*(k-1)+S.card ≤ (outside G c).edgeSet.ncard := by
  obtain ⟨a,b,h,he⟩ := failure_reflection hn hg hk hc S
  by_contra! hlt
  have h0 := paired_comparison hp (a:ℤ) (b:ℤ) (by omega)
  rw [hs] at h0
  unfold distFail below at h0
  simp only [Int.ofNat_le] at h0
  exact he.not_ge h0

theorem two_cell_sum (hn : 4≤n) (hg : IsHalfConnected G)
    (hk : 2≤k) (hc : Function.Surjective c)
    (ht : (outside G c).edgeSet.ncard < 2*k) {i j : Fin k} (hij : i≠j) :
    1 < localRel G (cell c i)+localRel G (cell c j) := by
  by_contra! h
  have hs : ({i,j} : Finset (Fin k)).image (Equiv.swap i j)={i,j} := by
    rw [image_insert,image_singleton,Equiv.swap_apply_left,Equiv.swap_apply_right,pair_comm]
  have hp : ∀ u∈({i,j} : Finset (Fin k)),
      localRel G (cell c u)+localRel G (cell c (Equiv.swap i j u))≤1 := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · rwa [Equiv.swap_apply_left]
    obtain rfl := mem_singleton.mp hu
    rwa [Equiv.swap_apply_right,add_comm]
  have hh := paired_floor hn hg hk hc hs hp
  rw [card_pair hij] at hh
  omega

theorem tight_product (hn : 4≤n) (hg : IsHalfConnected G)
    (hk : 2≤k) (hc : Function.Surjective c)
    (ht : (outside G c).edgeSet.ncard = 2*(k-1)) :
    1/2 < ∏ i, localRel G (cell c i) := by
  obtain ⟨a,b,h,he⟩ := failure_reflection hn hg hk hc univ
  have h0 : (fun F => failures c univ F ≤ 0)=(fun F => ∀ i, whole c i F) := by
    funext F
    simp [failures,filter_eq_empty_iff]
  rw [show a=0 by omega,show b=0 by omega,h0,cells_product] at he
  linarith

#print axioms paired_comparison
#print axioms paired_floor
#print axioms two_cell_sum
#print axioms tight_product
end OMA.S_half_connected_spanning_subgraphs.Opposite
