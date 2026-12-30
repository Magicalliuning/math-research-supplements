import FanCover

/-! The exact depth function attached to the weak parent map. The parent
of the root is arbitrary and its value is never followed past the root. -/
open V13.Orbit
namespace V13.FanCover

variable {ι : Type} {r : ι} {p : ι → ι} {d : ι → ℕ} {x : ι}

def depthLaw (r : ι) (p : ι → ι) (d : ι → ℕ) :=
  d r = 0 ∧ ∀ i, i ≠ r → d (p i)+1=d i

theorem depthExists (tree : rooted r p) : ∃ d, depthLaw r p d := by
  classical
  obtain ⟨rank,down⟩ := tree
  have ex (i) : ∃ n, p^[n] i = r := by
    induction i using (measure rank).wf.induction with
    | h i ih =>
      by_cases e : i=r
      · exact ⟨0,e⟩
      obtain ⟨n,a⟩ := ih _ (down _ e)
      exact ⟨n+1,by rw [Function.iterate_succ_apply];exact a⟩
  let d := fun i => Nat.find (ex i)
  have done (i) : p^[d i] i = r := Nat.find_spec (ex i)
  refine ⟨d,Nat.eq_zero_of_le_zero (Nat.find_min' (ex r) (show p^[0] r = r by rfl)),?_⟩
  intro i ne
  apply le_antisymm
  · have e := done i
    cases h : d i with
    | zero =>
      rw [h,Function.iterate_zero_apply] at e
      exact (ne e).elim
    | succ n =>
      rw [h,Function.iterate_succ_apply] at e
      exact Nat.succ_le_succ (Nat.find_min' (ex (p i)) e)
  exact Nat.find_min' (ex i) (by rw [Function.iterate_succ_apply];exact done _)

theorem depthLaw.zero (h : depthLaw r p d) (i : ι) : d i = 0 ↔ i=r := by
  refine ⟨fun e => by_contra fun n => ?_,fun e => e.symm ▸ h.1⟩
  have q := h.2 i n
  omega

theorem depthLaw.iter (h : depthLaw r p d) {j : ℕ} (le : j ≤ d x) :
    d (p^[j] x) + j = d x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have t := ih (by omega)
    have n : p^[j] x ≠ r := fun e => by have := (h.zero _).mpr e;omega
    have a := h.2 _ n
    rw [Function.iterate_succ_apply']
    omega

theorem depthLaw.reaches (h : depthLaw r p d) (i : ι) : p^[d i] i=r :=
  (h.zero _).mp (by have a := h.iter (x:=i) le_rfl;omega)

theorem depthLaw.distinct (h : depthLaw r p d) (i : ι) {j k : ℕ}
    (a : j ≤ d i) (b : k ≤ d i) (e : p^[j] i=p^[k] i) : j=k := by
  have t := h.iter a
  have u := h.iter b
  rw [e] at t
  omega

variable [DecidableEq ι]

theorem depthLaw.length (h : depthLaw r p d) (x : ι) :
    (segment p (d x) x).card=d x+1 := by
  unfold segment
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro j hj k hk eq
  exact h.distinct x (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) eq

theorem depthLaw.firstHit (h : depthLaw r p d) {S : Finset ι} (root : r ∈ S) (i : ι) :
    ∃ j ≤ d i, p^[j] i ∈ S ∧ ∀ k < j, p^[k] i ∉ S := by
  have ex : ∃ j, p^[j] i ∈ S := ⟨d i,by rw [h.reaches];exact root⟩
  exact ⟨Nat.find ex,Nat.find_min' ex (by rw [h.reaches];exact root),Nat.find_spec ex,
    fun _ lt => Nat.find_min ex lt⟩

theorem depthLaw.offCount [Fintype ι] (h : depthLaw r p d) {S : Finset ι}
    (root : r ∈ S) (i : ι) :
    ∃ j ≤ d i, p^[j] i ∈ S ∧ j + S.card ≤ Fintype.card ι := by
  obtain ⟨j,le,hit,pre⟩ := h.firstHit root i
  let A := (Finset.range j).image (fun m => p^[m] i)
  have size : A.card = j := by
    unfold A
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro a ha b hb e
    have aa := Finset.mem_range.mp ha
    have bb := Finset.mem_range.mp hb
    exact h.distinct i (j:=a) (k:=b) (by omega) (by omega) e
  have sub : A ⊆ Sᶜ := by
    intro y hy
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_compl.mpr (pre m (Finset.mem_range.mp hm))
  refine ⟨j,le,hit,?_⟩
  rw [← size]
  exact (Nat.add_le_add_right (Finset.card_le_card sub) _).trans_eq (Finset.card_compl_add_card S)

end V13.FanCover
#print axioms V13.FanCover.depthExists
#print axioms V13.FanCover.depthLaw.length
#print axioms V13.FanCover.depthLaw.offCount
