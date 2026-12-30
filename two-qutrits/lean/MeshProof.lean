import CoreMesh
import Rapid
import TriExclusion
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def net (k : ℕ) (V : Array Site) := cloud k (den k) (cut k) (cash k) V

theorem same_ok {a b : Z3} (h : sameZ a b) : a=b := by
  rw [sameZ,decide_eq_true_eq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem net_column {k : ℕ} {V : Array Site} {p : DataPoint} {i : ℕ} (h : (net k V)[i]? = some p) :
    ∃ u, p.2 = column k u := by
  unfold net cloud at h
  simp only [Array.getElem?_map] at h
  cases e : V[i]? with
  | none => rw [e] at h; contradiction
  | some v =>
    rw [e] at h
    exact ⟨v.w, by cases h; rfl⟩
def forbidden (k : ℕ) (s : Shape) : Prop := ∀ X Q, EdgeTest k X Q s → ShapeOK s → False

theorem piece_sound (k : ℕ) (V : Array Site) (M : Guide) (a b c : Z3)
    (h : tryPiece (fieldN k) (net k V) M a b c) (s : Shape)
    (ht : InTri (lift3 a) (lift3 b) (lift3 c) s) : forbidden k s := by
  intro X Q he hs
  unfold tryPiece at h
  split at h
  next i j l =>
    split at h
    next A B C hA hB hC =>
      obtain ⟨u,hu⟩ := net_column hA
      obtain ⟨v,hv⟩ := net_column hB
      obtain ⟨w,hw⟩ := net_column hC
      simp only [matchPiece,Bool.and_eq_true] at h
      have h0 := h.2
      rw [hu,hv,hw] at h0
      exact one_triangle h0 ht he hs
    next => contradiction
  next => contradiction

def fillInner (k : ℕ) (W : Array DataPoint) (M : Guide) :=
  let f := tryPiece (fieldN k) W M
  if k=5 then descend f 7 a4 b4 c4
  else if k=3 then descend f 7 a6 b6 c6 && descend f 7 a6 c6 d6
  else descend f 7 a5 b5 c5 && descend f 7 a5 c5 d5
def coverInner (k : ℕ) (V : Array Site) (M : Guide) := fillInner k (net k V) M

theorem inner_excludes {k : ℕ} {V : Array Site} {M : Guide} (h : coverInner k V M) :
    InnerExcludes k := by
  intro X Q s he hs hi
  simp only [coverInner,fillInner,descend_eq] at h
  split at h
  next hk =>
    subst k
    exact fill_ok (piece_sound 5 V M) 7 h s (inner4 hs hi) X Q he hs
  next hk =>
    split at h
    next hl =>
      subst k
      rw [Bool.and_eq_true] at h
      rcases inner6 hs hi with ha|hb
      · exact fill_ok (piece_sound 3 V M) 7 h.1 s ha X Q he hs
      · exact fill_ok (piece_sound 3 V M) 7 h.2 s hb X Q he hs
    next hl =>
      have hi' : Edge.inner 4 s := by
        simpa [Edge.inner,innerLeft,innerBottom,innerTop,hk,hl] using hi
      rw [Bool.and_eq_true] at h
      rcases inner5 hs hi' with ha|hb
      · exact fill_ok (piece_sound k V M) 7 h.1 s ha X Q he hs
      · exact fill_ok (piece_sound k V M) 7 h.2 s hb X Q he hs

end
end Wave.SOS

#print axioms Wave.SOS.piece_sound
#print axioms Wave.SOS.inner_excludes
