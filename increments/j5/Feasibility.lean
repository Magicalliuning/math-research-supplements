import ConeImage
import OperatorDual
import Mathlib.Data.Matrix.Block

/-! An exact conic alternative for a pair of coupled two-row tests.
Variable order: two shared diagonal costs, their two slack blocks and
the full residuals on the ordinary and partially transposed sides. -/
noncomputable section
open Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
namespace Qutrit.U117

abbrev Big (I : Type) := SqM (I ⊕ I)
abbrev Payload (I : Type) := (SqM I × SqM I) × (Big I × Big I)
abbrev Slack (I : Type) := (SqM I × SqM I) × Payload I

variable {I : Type}
def embed (A B : SqM I) : Big I := Matrix.fromBlocks A 0 0 B

theorem embed_add (A B C D : SqM I) :
    embed (A+C) (B+D) = embed A B + embed C D := by
  ext i j
  cases i <;> cases j <;> simp [embed]

theorem embed_smul (t : ℝ) (A B : SqM I) :
    embed (t • A) (t • B) = t • embed A B := by
  ext i j
  cases i <;> cases j <;> simp [embed]

@[simp] theorem embed_zero : embed (0 : SqM I) 0 = 0 := fromBlocks_zero

theorem embed_psd [Fintype I] {A B : SqM I} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (embed A B).PosSemidef := by
  classical
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact IsHermitian.fromBlocks ha.1 (by simp) hb.1
  intro z
  simp only [embed,fromBlocks_mulVec,zero_mulVec,zero_add,add_zero,dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl,Sum.elim_inr]
  exact add_nonneg (ha.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
    (hb.dotProduct_mulVec_nonneg (z ∘ Sum.inr))

def admissible (I : Type) : Set (Slack I) :=
  let C := {M : SqM I | M.PosSemidef}
  let B := {M : Big I | M.PosSemidef}
  (C ×ˢ C) ×ˢ ((C ×ˢ C) ×ˢ (B ×ˢ B))

def system (I : Type) : Slack I →ₗ[ℝ] Payload I where
  toFun p := (p.1 - p.2.1,
    (embed p.1.1 p.1.2 + p.2.2.1, embed p.1.1 p.1.2 + p.2.2.2))
  map_add' p q := by
    simp [embed_add]
    abel_nf; simp
  map_smul' t p := by simp [embed_smul,smul_sub,smul_add]

theorem system_ker [Fintype I] : ∀ p ∈ admissible I, system I p = 0 → p = 0 := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩,r,s⟩ ⟨⟨ha,hb⟩,⟨hc,hd⟩,hr,hs⟩ h
  change a.PosSemidef at ha
  change b.PosSemidef at hb
  change r.PosSemidef at hr
  have h0 : (a,b) - (c,d) = (0,0) := congrArg Prod.fst h
  have h1 : embed a b + r = 0 := congrArg (fun z => z.2.1) h
  have h2 : embed a b + s = 0 := congrArg (fun z => z.2.2) h
  have he : embed a b = 0 := le_antisymm
    ((le_add_of_nonneg_right hr.nonneg).trans_eq h1) (embed_psd ha hb).nonneg
  have h3 : a = 0 := by
    ext i j
    exact congrArg (fun X : Big I => X (.inl i) (.inl j)) he
  have h4 : b = 0 := by
    ext i j
    exact congrArg (fun X : Big I => X (.inr i) (.inr j)) he
  rw [he,zero_add] at h1 h2
  have h5 : (a,b) = (c,d) := sub_eq_zero.mp h0
  rw [← h5,h3,h4,h1,h2]
  rfl

def FeasiblePair (K L : SqM I) (R S : Big I) : Prop :=
  ∃ A B : SqM I, A.PosSemidef ∧ B.PosSemidef ∧
    (A-K).PosSemidef ∧ (B-L).PosSemidef ∧
    (R-embed A B).PosSemidef ∧ (S-embed A B).PosSemidef

theorem pair_of_image {K L : SqM I} {R S : Big I}
    (h : ((K,L),R,S) ∈ system I '' admissible I) : FeasiblePair K L R S := by
  obtain ⟨⟨⟨A,B⟩,⟨C,D⟩,P,Q⟩,⟨⟨ha,hb⟩,⟨hc,hd⟩,hp,hq⟩,he⟩ := h
  have h1 : A-C = K := congrArg (fun z => z.1.1) he
  have h2 : B-D = L := congrArg (fun z => z.1.2) he
  have h3 : embed A B + P = R := congrArg (fun z => z.2.1) he
  have h4 : embed A B + Q = S := congrArg (fun z => z.2.2) he
  rw [← h1, ← h2, ← h3, ← h4]
  refine ⟨A,B,ha,hb,?_,?_,?_,?_⟩
  · rwa [sub_sub_cancel]
  · rwa [sub_sub_cancel]
  · rwa [add_sub_cancel_left]
  · rwa [add_sub_cancel_left]

variable [Fintype I]

theorem pair_via_functionals (K L : SqM I) (R S : Big I)
    (h : ∀ f : Payload I →ₗ[ℝ] ℝ,
      (∀ p ∈ admissible I, 0 ≤ f (system I p)) → 0 ≤ f ((K,L),R,S)) :
    FeasiblePair K L R S := by
  classical
  apply pair_of_image
  refine (cone_alternative (system I) ?_ ?_ ?_ ?_ system_ker _).mpr h
  · exact (closed_psd.prod closed_psd).prod
      ((closed_psd.prod closed_psd).prod (closed_psd.prod closed_psd))
  · exact (convex_psd.prod convex_psd).prod
      ((convex_psd.prod convex_psd).prod (convex_psd.prod convex_psd))
  · exact ⟨⟨PosSemidef.zero,PosSemidef.zero⟩,⟨PosSemidef.zero,PosSemidef.zero⟩,
      PosSemidef.zero,PosSemidef.zero⟩
  · rintro p ⟨⟨ha,hb⟩,⟨hc,hd⟩,hp,hq⟩ t ht
    exact ⟨⟨ha.smul ht,hb.smul ht⟩,⟨hc.smul ht,hd.smul ht⟩,hp.smul ht,hq.smul ht⟩

#print axioms pair_via_functionals
end Qutrit.U117
