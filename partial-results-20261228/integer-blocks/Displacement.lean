import LargeCase

/-!
Unrestricted displacement construction for one integer interval.
The displacement problem and the large-interval extension are due to prior
work of @lania980; this proof uses the two-band recursion for the middle range.
Written with OpenAI Codex.
-/
namespace DenewadePair

theorem splitWeight {R H M r : ℕ} (hR : 0 < R)
    (he : H=2*R+r) (hw : H*(H+1)=2*(R*M)) :
    ∃ t, r*(r+1)=2*(R*t) ∧ M=2*R+2*r+1+t := by
  rw [he] at hw
  have hh : R*(2*R+2*r+1) ≤ R*M := by nlinarith
  have hb := Nat.le_of_mul_le_mul_left hh hR
  refine ⟨M-(2*R+2*r+1),?_,by omega⟩
  rw [Nat.mul_sub_left_distrib]
  have h : R*M - R*(2*R+2*r+1) + R*(2*R+2*r+1) = R*M := Nat.sub_add_cancel hh
  nlinarith

theorem allPaths (H R M : ℕ) (hR : 0 < R) (hl : 2*R ≤ H+1)
    (hw : H*(H+1)=2*(R*M)) : Path M R (stretch 1 H) := by
  induction H using Nat.strong_induction_on generalizing M with
  | h H ih =>
    by_cases hb : H+1=2*R
    · have he : M=H := by
        apply Nat.eq_of_mul_eq_mul_left hR
        rw [hb] at hw
        nlinarith
      have ha : 2*(R-1)+1=H := by omega
      have hh := smallOdd (R-1)
      rw [ha,show R-1+1=R by omega] at hh
      rw [he]
      exact hh
    let r := H-2*R
    have he : H=2*R+r := by unfold r;omega
    obtain ⟨t,ht,hm⟩ := splitWeight hR he hw
    by_cases hsmall : r<2*R
    · rw [he,hm]
      rcases lt_or_ge r R with h|h
      · exact smallCase h ht
      · exact largeCase hR h hsmall ht
    have hshort := ih r (by omega) t (by omega) ht
    have hlong := longRun (by omega : 1 ≤ r+1) R
    have h := hshort.chain hlong
    rw [join 1 (r+1) r (2*R) H (by omega) (by omega),
        show t+(2*(r+1)+2*R-1)=M by omega] at h
    exact h

theorem displacement (H R M : ℕ) (hR : 0 < R) (hl : 2*R ≤ H+1)
    (hw : H*(H+1)=2*(R*M)) :
    Both (stretch 0 M) (stretch 1 H + pad (M-H)) (stretch R M) := by
  obtain ⟨z,h⟩ := allPaths H R M hR hl hw
  have hc := h.card
  simp only [stretch,pad,seq_size,Multiset.card_add] at hc
  rw [show M-H=z by omega]
  exact h

end DenewadePair
