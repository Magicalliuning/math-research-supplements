import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Coordinate Steiner symmetrization on compact convex sets. A slice
of the new body consists of the half-differences of its old slice. -/
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Wang.Steiner

abbrev Space (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def line (i : Fin (d+1)) (u : Space d) (t : ℝ) : Space (d+1) :=
  i.insertNth (α := fun _ => ℝ) t u

lemma same (i : Fin (d+1)) (u : Space d) (t : ℝ) : line i u t i = t :=
  i.insertNth_apply_same (α := fun _ => ℝ) t u

lemma other (i : Fin (d+1)) (u : Space d) (t : ℝ) (j : Fin d) :
    line i u t (i.succAbove j) = u j := i.insertNth_apply_succAbove (α := fun _ => ℝ) t u j

lemma line_cont (i : Fin (d+1)) (u : Space d) : Continuous (line i u) := by
  apply continuous_pi
  intro j
  refine i.succAboveCases ?_ (fun l => ?_) j
  · simp only [same]; exact continuous_id
  · simp only [other]; exact continuous_const

def mid (i : Fin d) (p : Space d × Space d) (j : Fin d) : ℝ :=
  if j = i then (p.1 i - p.2 i)/2 else p.1 j

def parallelPairs (i : Fin d) (K : Set (Space d)) :=
  (K ×ˢ K) ∩ {p | ∀ j, j ≠ i → p.1 j = p.2 j}

def symm (i : Fin d) (K : Set (Space d)) := mid i '' parallelPairs i K

lemma compact {K : Set (Space d)} (hk : IsCompact K) (i : Fin d) : IsCompact (symm i K) := by
  have hm : Continuous (mid i) := by
    apply continuous_pi
    intro j
    unfold mid
    split <;> fun_prop
  have hc : IsClosed {p : Space d × Space d | ∀ j, j ≠ i → p.1 j = p.2 j} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply j).comp continuous_fst)
        ((continuous_apply j).comp continuous_snd)
  exact ((hk.prod hk).inter_right hc).image hm

lemma convex {K : Set (Space d)} (hk : Convex ℝ K) (i : Fin d) : Convex ℝ (symm i K) := by
  rintro _ ⟨p,⟨hp,he⟩,rfl⟩ _ ⟨q,⟨hq,hf⟩,rfl⟩ a b ha hb hab
  refine ⟨a • p + b • q,⟨(hk.prod hk) hp hq ha hb hab,?_⟩,?_⟩
  · intro j hj
    change a • p.1 j + b • q.1 j = a • p.2 j + b • q.2 j
    rw [he j hj,hf j hj]
  · funext j
    change mid i (a • p + b • q) j = a • mid i p j + b • mid i q j
    simp only [mid,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    split <;> ring

lemma slice_compact {K : Set (Space (d+1))} (hk : IsCompact K) (i : Fin (d+1))
    (u : Space d) : IsCompact (line i u ⁻¹' K) := by
  have he : line i u ⁻¹' K =
      (fun x => x i) '' (K ∩ {x | ∀ j, x (i.succAbove j) = u j}) := by
    ext t
    constructor
    · intro ht
      exact ⟨line i u t,⟨ht,other i u t⟩,same i u t⟩
    · rintro ⟨x,⟨hx,hu⟩,rfl⟩
      have he : line i u (x i) = x := by
        funext j
        refine i.succAboveCases (same i u (x i)) (fun l => ?_) j
        exact (other i u _ l).trans (hu l).symm
      rwa [mem_preimage,he]
  rw [he]
  apply IsCompact.image _ (continuous_apply i)
  apply hk.inter_right
  rw [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_eq (continuous_apply _) continuous_const

lemma slice_convex {K : Set (Space (d+1))} (hk : Convex ℝ K) (i : Fin (d+1))
    (u : Space d) : Convex ℝ (line i u ⁻¹' K) := by
  intro x hx y hy a b ha hb hab
  rw [mem_preimage]
  have he : line i u (a • x + b • y) = a • line i u x + b • line i u y := by
    funext j
    refine i.succAboveCases ?_ (fun l => ?_) j
    · simp only [Pi.add_apply,Pi.smul_apply,same]
    · simp only [Pi.add_apply,Pi.smul_apply,other,← add_smul,hab,one_smul]
  rw [he]
  exact hk hx hy ha hb hab

lemma slice_symm (K : Set (Space (d+1))) (i : Fin (d+1)) (u : Space d) :
    line i u ⁻¹' symm i K =
      {t | ∃ x ∈ line i u ⁻¹' K, ∃ y ∈ line i u ⁻¹' K, (x-y)/2 = t} := by
  ext t
  constructor
  · rintro ⟨⟨x,y⟩,⟨⟨hx,hy⟩,hxy⟩,he⟩
    have hu (j) : x (i.succAbove j) = u j := by
      have hh := congrFun he (i.succAbove j)
      simpa only [mid,if_neg (i.succAbove_ne j),other] using hh
    have hx' : line i u (x i) = x := by
      funext j
      refine i.succAboveCases (same _ _ _) (fun l => ?_) j
      rw [other,hu]
    have hy' : line i u (y i) = y := by
      funext j
      refine i.succAboveCases (same _ _ _) (fun l => ?_) j
      rw [other,← hu,show y (i.succAbove l) = x (i.succAbove l) from
        (hxy _ (i.succAbove_ne l)).symm]
    refine ⟨x i,by rwa [mem_preimage,hx'],y i,by rwa [mem_preimage,hy'],?_⟩
    simpa only [mid,ite_true,same] using congrFun he i
  · rintro ⟨x,hx,y,hy,rfl⟩
    refine ⟨(line i u x,line i u y),⟨⟨hx,hy⟩,?_⟩,?_⟩
    · intro j
      refine i.succAboveCases (fun h => False.elim (h rfl)) (fun l _ => ?_) j
      exact (other i u x l).trans (other i u y l).symm
    · funext j
      refine i.succAboveCases ?_ (fun l => ?_) j
      · simp only [mid,ite_true,same]
      · simp only [mid,if_neg (i.succAbove_ne l),other]

end Wang.Steiner
