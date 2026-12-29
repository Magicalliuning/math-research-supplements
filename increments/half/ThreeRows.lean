import Alternating
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The alternating matching invariant for three rows. Row sizes are
k+1, k, k. There is no restriction on edges within each row. -/
namespace OMA.S_half_connected_spanning_subgraphs.Matching
open SimpleGraph Join Bundle Equiv Equiv.Perm Finset
open scoped Classical
variable {k n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A : Labels k → Fin n} {B I : Fin k → Fin n}

structure Rows (H : SimpleGraph (Fin n)) (A : Labels k → Fin n) (B I : Fin k → Fin n)
    : Prop extends Ports H A B where
  injI : Function.Injective I
  ai : ∀ i j, A i ≠ I j
  bi : ∀ i j, B i ≠ I j
  cover : ∀ v, (∃ i, v=A i) ∨ (∃ j, v=B j) ∨ (∃ i, v=I i)
  diag : ∀ i j, H.Adj (B i) (I j) → i=j

def Fits (H : SimpleGraph (Fin n)) (A : Labels k → Fin n) (B I : Fin k → Fin n) (τ : Order k) :=
  ∀ j : Fin k, H.Adj (A (τ j.succ)) (I j) ∧ H.Adj (B j) (I j)

def paths (A : Labels k → Fin n) (B I : Fin k → Fin n) (τ : Order k) :=
  links (headRow A τ) I univ ⊔ links B I univ

variable {τ : Order k}

lemma sep_b (h : Layout G A B τ) : Separated G B := by
  intro i j hr
  have he := h.sep _ _ (((h.ties i).trans hr).trans (h.ties j).symm)
  exact Fin.succ_injective _ (τ.injective he)

private lemma first_step {u v : Fin n} (h : G.Reachable u v) (hne : u ≠ v) :
    ∃ w, G.Adj u w ∧ G.Reachable w v := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact (hne rfl).elim
  | cons e q => exact ⟨_,e,⟨q⟩⟩

lemma forced_bi (h : Rows H A B I) (le : G ≤ H) (hg : Layout G A B τ)
    (j : Fin k) : G.Adj (B j) (I j) := by
  obtain ⟨v,hv,_⟩ := first_step (hg.ties j).symm (h.apart _ _).symm
  rcases h.cover v with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · exact (h.empty i j (le hv.symm)).elim
  · exact (hv.ne (congrArg B (sep_b hg j i hv.reachable))).elim
  · exact (h.diag j i (le hv)).symm ▸ hv

lemma slot (h : Rows H A B I) (le : G ≤ H) (hg : Layout G A B τ)
    (i : Labels k) (j : Fin k) (he : G.Reachable (A i) (I j)) : i = τ j.succ :=
  hg.sep _ _ (he.trans ((forced_bi h le hg j).symm.reachable.trans (hg.ties j).symm))

lemma forced_ai (h : Rows H A B I) (le : G ≤ H) (hg : Layout G A B τ)
    (j : Fin k) : G.Adj (A (τ j.succ)) (I j) := by
  obtain ⟨v,hv,_⟩ := first_step (hg.ties j) (h.apart _ _)
  rcases h.cover v with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · exact (hv.ne (congrArg A (hg.sep _ _ hv.reachable))).elim
  · exact (h.empty _ _ (le hv)).elim
  · have eq : j=i := Fin.succ_injective _ (τ.injective (slot h le hg _ _ hv.reachable))
    exact eq.symm ▸ hv

lemma paths_le (h : Fits G A B I τ) : paths A B I τ ≤ G := by
  intro v w he
  rcases he with he|he
  · obtain ⟨j,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := at_link he
    · exact (h j).1
    · exact (h j).1.symm
  · obtain ⟨j,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := at_link he
    · exact (h j).2
    · exact (h j).2.symm

lemma fits_paths (h : Rows H A B I) (τ : Order k) : Fits (paths A B I τ) A B I τ := by
  intro j
  exact ⟨Or.inl (present (mem_univ _) (h.ai _ _)), Or.inr (present (mem_univ _) (h.bi _ _))⟩

theorem determined (h : Rows H A B I) (le : G ≤ H) (hg : Layout G A B τ) :
    G = paths A B I τ := by
  have hs := forced_bi h le hg
  have hp := fits_paths h τ
  have eq (i j) (r : G.Reachable (I i) (I j)) : i=j :=
    sep_b hg i j (((hs i).reachable.trans r).trans (hs j).symm.reachable)
  have ea (i j) (e : G.Adj (A i) (I j)) : (paths A B I τ).Adj (A i) (I j) := by
    rw [slot h le hg i j e.reachable];exact (hp j).1
  have eb (i j) (e : G.Adj (B i) (I j)) : (paths A B I τ).Adj (B i) (I j) := by
    rw [h.diag _ _ (le e)];exact (hp j).2
  refine le_antisymm ?_ (paths_le (fun j => ⟨forced_ai h le hg j,hs j⟩))
  intro v w e
  rcases h.cover v with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases h.cover w with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · exact (e.ne (congrArg A (hg.sep _ _ e.reachable))).elim
  · exact (h.empty _ _ (le e)).elim
  · exact ea i j e
  · exact (h.empty _ _ (le e.symm)).elim
  · exact (e.ne (congrArg B (sep_b hg _ _ e.reachable))).elim
  · exact eb i j e
  · exact (ea _ _ e.symm).symm
  · exact (eb _ _ e.symm).symm
  · exact (e.ne (congrArg I (eq _ _ e.reachable))).elim

#print axioms determined
end OMA.S_half_connected_spanning_subgraphs.Matching
