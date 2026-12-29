import DelacorteBridge9
import H4R2_Core

/-!
# Exact Upstream-Signature `H4.R2` Reduction (24 7-Pin Core Frames) for Side-9 Delacorte Squares

Bridges `H4R2_Core.H4_to_24core` directly to `OMA.S_oeis_a261177.val 9`.
Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace DelacorteBridge9

theorem H4R2_to_24core (q : Fin (9 * 9) ≃ Fin 9 × Fin 9)
    (h59 : q 59 = (0, 0)) (h71 : q 71 = (8, 8)) (h79 : q 79 = (0, 8))
    (hcore : (q 35 = (0, 1) ∨ q 35 = (1, 0)) →
             (q 29 = (7, 8) ∨ q 29 = (8, 7)) →
             (q 39 = (7, 0) ∨ q 39 = (8, 0) ∨ q 39 = (8, 1)) →
             (q 47 = (7, 0) ∨ q 47 = (8, 0) ∨ q 47 = (8, 1)) →
             q 39 ≠ q 47 →
             OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) ≤ 298864) :
    OMA.S_oeis_a261177.val 9 (fun s => (q.symm s).val + 1) ≤ 298864 := by
  by_contra hlt
  push Not at hlt
  have hscore := four_val_eq_scoreLHS q
  have hgt : 4 * (298864 + 1) ≤ DelacorteCore.scoreLHS (toBij81 q).f := by omega
  have hb59 : (toBij81 q).f 59 = 0 := by simpa [h59] using toBij81_apply q 59
  have hb71 : (toBij81 q).f 71 = 80 := by simpa [h71] using toBij81_apply q 71
  have hb79 : (toBij81 q).f 79 = 8 := by simpa [h79] using toBij81_apply q 79
  obtain ⟨h35, h29, h39, h47, hne⟩ := H4R2_Core.H4_to_24core (toBij81 q) hb59 hb71 hb79 hgt
  have decode : ∀ (i : Fin 81) (r c : Fin 9), (toBij81 q).f i.val = 9 * r.val + c.val → q i = (r, c) := by
    intro i r c heq
    have h1 := toBij81_apply q i; rw [heq] at h1
    have hlt1 := (q i).2.isLt; have hlt2 := c.isLt
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have q35 : q 35 = (0, 1) ∨ q 35 = (1, 0) :=
    h35.imp (decode 35 (0 : Fin 9) (1 : Fin 9)) (decode 35 (1 : Fin 9) (0 : Fin 9))
  have q29 : q 29 = (7, 8) ∨ q 29 = (8, 7) :=
    h29.imp (decode 29 (7 : Fin 9) (8 : Fin 9)) (decode 29 (8 : Fin 9) (7 : Fin 9))
  have q39 : q 39 = (7, 0) ∨ q 39 = (8, 0) ∨ q 39 = (8, 1) := by
    rcases h39 with h | h | h
    · exact Or.inl (decode 39 7 0 h)
    · exact Or.inr (Or.inl (decode 39 8 0 h))
    · exact Or.inr (Or.inr (decode 39 8 1 h))
  have q47 : q 47 = (7, 0) ∨ q 47 = (8, 0) ∨ q 47 = (8, 1) := by
    rcases h47 with h | h | h
    · exact Or.inl (decode 47 7 0 h)
    · exact Or.inr (Or.inl (decode 47 8 0 h))
    · exact Or.inr (Or.inr (decode 47 8 1 h))
  have qne : q 39 ≠ q 47 := fun heq => hne (by
    have h1 := toBij81_apply q 39
    have h2 := toBij81_apply q 47
    rw [heq] at h1
    exact h1.trans h2.symm)
  have hle := hcore q35 q29 q39 q47 qne
  omega

end DelacorteBridge9
