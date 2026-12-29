import CloudBounds
import Symmetry

open V13.Gram V13.Orbit
noncomputable section
namespace V13.Tube

variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}
    {X : Fin 3 → E} {f : ι → Labels}

def clustered (v : ι → E) (f : ι → Labels) (X : Fin 3 → E) :=
  Function.Surjective f ∧ ∀ i, nearPoint sample X (f i) (spoke v i)

theorem maxRepresentatives (v : ι → E) (sur : Function.Surjective f) :
    ∃ m : Labels → ι, (∀ i, f (m i) = i) ∧
      ∀ j, ‖spoke v j‖^2 ≤ ‖spoke v (m (f j))‖^2 := by
  classical
  have one (i : Labels) : ∃ a, f a = i ∧
      ∀ j, f j = i → ‖spoke v j‖^2 ≤ ‖spoke v a‖^2 := by
    obtain ⟨k,hk⟩ := sur i
    let S := Finset.univ.filter fun j => f j = i
    have q (a) : a ∈ S ↔ f a = i := by simp [S]
    obtain ⟨a,ha,top⟩ := Finset.exists_max_image S (fun j => ‖spoke v j‖^2) ⟨k,(q k).mpr hk⟩
    exact ⟨a,(q a).mp ha,fun j e => top j ((q j).mpr e)⟩
  choose m hit top using one
  exact ⟨m,hit,fun j => top (f j) j rfl⟩

omit [Fintype ι] in
theorem rootedByValue {p : Labels → Labels} {r : Labels} (V : Labels → ℝ)
    (up : ∀ i, i ≠ r → V i < V (p i)) : rooted r p := by
  classical
  let D (j : Labels) := Finset.univ.filter fun l => V j < V l
  refine ⟨fun i => (D i).card,fun i n => Finset.card_lt_card ⟨?_,?_⟩⟩
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(up i n).trans (Finset.mem_filter.mp hj).2⟩
  intro rev
  have lh := rev (show p i ∈ D i from Finset.mem_filter.mpr ⟨Finset.mem_univ _,up i n⟩)
  exact lt_irrefl _ (Finset.mem_filter.mp lh).2

theorem clusterTree (h : Shape v) (w : works v r p) (c : clustered v f X) :
    (∀ i, possible sample X (f r) i i) ∧
    ∃ g : Labels → Labels, rooted (f r) g ∧ ∀ i, i ≠ f r → possible sample X (f r) i (g i) := by
  obtain ⟨m,hit,top⟩ := maxRepresentatives v c.1
  have near (i) : nearPoint sample X i (spoke v (m i)) := by
    have q := c.2 (m i);rw [hit] at q;exact q
  let g (i) := f (p (m i))
  let V (i) := ‖spoke v (m i)‖^2
  have step (i) (n : i ≠ f r) :
      p (m i) ≠ m i ∧ blocked (centroid (hull v)) (v (m i)) (v (p (m i))) := by
    have d : m i ≠ r := fun e => n ((hit i).symm.trans (congrArg f e))
    exact ⟨(w _ d).1,(arrow_iff h _ _).mp (w _ d).2⟩
  have up (i) (n : i ≠ f r) : V i < V (g i) := by
    obtain ⟨ne,b⟩ := step i n
    exact (rise (h.inj.ne ne) b).trans_le (top _)
  constructor
  · intro i
    rw [possible,if_pos rfl]
    exact ⟨_,_,near i,c.2 r,rootTop h w _⟩
  refine ⟨g,rootedByValue V up,fun i n => ?_⟩
  have d : i ≠ g i := fun e => (up i n).ne (congrArg V e)
  rw [possible,if_neg d]
  refine ⟨_,_,near i,c.2 (p (m i)),?_⟩
  rw [spoke,spoke,sub_sub_sub_cancel_right,
    show v (m i)-v (p (m i)) = -(v (p (m i))-v (m i)) by abel,inner_neg_right]
  exact neg_nonpos.mpr (step i n).2

theorem clusterReject (h : Shape v) (w : works v r p) (nz : ∃ i, X i ≠ 0)
    (c : clustered v f X) {T : Node} (check : verify sample (f r) [] T = true) : False := by
  obtain ⟨comp,g,tree,steps⟩ := clusterTree h w c
  exact freeBranch (by decide +kernel) nz comp _ _ check g tree steps (by simp)

omit [Fintype ι] in
theorem clusterReflect (c : clustered v f X) :
    clustered v (mirror ∘ f) (reflect X) := by
  refine ⟨(Function.Involutive.surjective inv).comp c.1,fun i => ?_⟩
  unfold nearPoint
  rw [Function.comp_apply,mirrorLin,inv,unchanged]
  exact c.2 i

end V13.Tube
