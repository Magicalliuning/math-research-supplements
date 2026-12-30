import Through

/-!
A finite rooted map admits a cover by short backward walks from a few
marked labels. The proof counts disjoint strings of ancestors and does
not enumerate isomorphism classes.
-/
noncomputable section
open V13.Orbit
namespace V13.FanCover
variable {ι : Type} [DecidableEq ι] {r : ι} {p : ι → ι} {k : ℕ} {rank : ι → ℕ}

def segment (p : ι → ι) (k : ℕ) (i : ι) :=
  (Finset.range (k+1)).image (fun j => p^[j] i)

theorem mem {i j : ι} : j ∈ segment p k i ↔ ∃ n ≤ k, p^[n] i = j := by
  simp [segment,Finset.mem_image]

theorem top (p : ι → ι) (k : ℕ) (i : ι) : p^[k] i ∈ segment p k i :=
  mem.mpr ⟨k,le_rfl,rfl⟩

theorem drops (down : ∀ i, i ≠ r → rank (p i) < rank i) {i : ι}
    (far : r ∉ segment p k i) {a b : ℕ} (lt : a < b) (le : b ≤ k) :
    rank (p^[b] i) < rank (p^[a] i) := by
  induction b with
  | zero => omega
  | succ b ih =>
    have ne : p^[b] i ≠ r := fun e => far (mem.mpr ⟨b,by omega,e⟩)
    rw [Function.iterate_succ_apply']
    refine (down _ ne).trans_le ?_
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with e|e
    · rw [e]
    exact (ih e (by omega)).le

theorem segmentSize (down : ∀ i, i ≠ r → rank (p i) < rank i) {i : ι}
    (far : r ∉ segment p k i) : (segment p k i).card = k+1 := by
  unfold segment
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro a ha b hb eq
  simp only [Finset.mem_coe,Finset.mem_range] at ha hb
  have e : rank (p^[a] i) = rank (p^[b] i) := congrArg rank eq
  exact le_antisymm (not_lt.mp fun lt => (drops down far lt (by omega : a ≤ k)).ne e)
    (not_lt.mp fun lt => (drops down far lt (by omega : b ≤ k)).ne e.symm)

theorem conflict (down : ∀ i, i ≠ r → rank (p i) < rank i) {x y : ι}
    (far : r ∉ segment p k x) (maximal : rank (p^[k] y) ≤ rank (p^[k] x))
    (miss : p^[k] x ∉ segment p k y) : Disjoint (segment p k x) (segment p k y) := by
  apply Finset.disjoint_left.mpr
  intro j hj h
  obtain ⟨a,ak,e⟩ := mem.mp hj
  obtain ⟨b,bk,f⟩ := mem.mp h
  have transfer (t : ℕ) : p^[t+a] x = p^[t+b] y := by
    rw [Function.iterate_add_apply,Function.iterate_add_apply,e,f]
  rcases le_or_gt b a with le|lt
  · apply miss
    exact mem.mpr ⟨k-a+b,by omega,by rw [← transfer,Nat.sub_add_cancel ak]⟩
  have q := transfer (k-b)
  rw [Nat.sub_add_cancel bk] at q
  rw [← q] at maximal
  exact (drops down far (by omega : k-b+a < k) le_rfl).not_ge maximal

theorem chooseMarks (down : ∀ i, i ≠ r → rank (p i) < rank i)
    (S : Finset ι) (far : ∀ i ∈ S, r ∉ segment p k i) :
    ∃ T ⊆ S, (∀ i ∈ S, ∃ j ∈ T, p^[k] j ∈ segment p k i) ∧
      (T:Set ι).PairwiseDisjoint (segment p k) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|e
    · subst S
      exact ⟨∅,Finset.Subset.refl _,by simp,by simp⟩
    obtain ⟨x,hx,hi⟩ := S.exists_max_image (fun j => rank (p^[k] j)) e
    let A := S.filter fun i => p^[k] x ∉ segment p k i
    have sub : A ⊆ S := Finset.filter_subset _ _
    have small : A ⊂ S := ⟨sub,fun back => (Finset.mem_filter.mp (back hx)).2 (top _ _ _)⟩
    obtain ⟨T,t,cov,dis⟩ := ih A small (fun i h => far i (sub h))
    refine ⟨insert x T,Finset.insert_subset hx (t.trans sub),fun i h => ?_,?_⟩
    · by_cases z : p^[k] x ∈ segment p k i
      · exact ⟨x,Finset.mem_insert_self _ _,z⟩
      obtain ⟨j,hj,m⟩ := cov i (Finset.mem_filter.mpr ⟨h,z⟩)
      exact ⟨j,Finset.mem_insert_of_mem hj,m⟩
    have apart (y) (hy : y ∈ T) : Disjoint (segment p k x) (segment p k y) :=
      conflict down (far x hx) (hi y (sub (t hy))) (Finset.mem_filter.mp (t hy)).2
    intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with rfl|aa <;>
      rcases Finset.mem_insert.mp hb with rfl|bb
    · exact False.elim (ne rfl)
    · exact apart _ bb
    · exact (apart _ aa).symm
    exact dis aa bb ne

variable [Fintype ι]

theorem marked (tree : rooted r p) (k : ℕ) :
    ∃ T : Finset ι, T.card*(k+1) < Fintype.card ι ∧
      (∀ j ∈ T, r ∉ segment p k j) ∧
      (T:Set ι).PairwiseDisjoint (segment p k) ∧
      ∀ i, r ∈ segment p k i ∨ ∃ j ∈ T, p^[k] j ∈ segment p k i := by
  obtain ⟨rank,down⟩ := tree
  let S := Finset.univ.filter fun i => r ∉ segment p k i
  have far (i) (h : i ∈ S) : r ∉ segment p k i := (Finset.mem_filter.mp h).2
  obtain ⟨T,t,cov,dis⟩ := chooseMarks down S far
  refine ⟨T,?_,fun j h => far j (t h),dis,fun i => or_iff_not_imp_left.mpr fun no =>
    cov i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩)⟩
  have sub : T.biUnion (segment p k) ⊂ Finset.univ := by
    refine ⟨Finset.subset_univ _,fun h => ?_⟩
    obtain ⟨j,hj,m⟩ := Finset.mem_biUnion.mp (h (Finset.mem_univ r))
    exact far j (t hj) m
  have b := Finset.card_lt_card sub
  rw [Finset.card_biUnion dis,Finset.sum_congr rfl (fun j hj => segmentSize down (far j (t hj))),
    Finset.sum_const,smul_eq_mul,Finset.card_univ] at b
  exact b

end V13.FanCover
#print axioms V13.FanCover.conflict
#print axioms V13.FanCover.chooseMarks
#print axioms V13.FanCover.marked
