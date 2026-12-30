import SevenTable

namespace HalfRuns
namespace Tree
attribute [local irreducible] possible
set_option maxHeartbeats 600000 in
theorem seven_impossible {v s r u b d a c : ℕ} (hv : 1≤v) (hr : v<r)
    (hu : MirrorDigits r u) (hb : MirrorDigits r b) (hd : MirrorDigits r d)
    (h3 : ¬3 ∣ u) (he : Eqns 49 (3^v) s (3^r) u b d) (hsmall : u<3^r)
    (hend : EndOK (3^v) (3^r) u)
    (ha : a<3^v) (hc : c=9 ∨ c=81) (hs : 8*a+c=3^v*s) : False := by
  have h0 : 0<r := by omega
  obtain ⟨p1,p1',p2,p2',p3,p4,p5,p6,p7,p8,p9,p10,p0,p0'⟩ := seven_table
  have hf : ∀ k : ℕ, possible 49 (3^v) s k=false → False :=
    fun _ hk => impossible h0 hu hb hd h3 he hsmall (fun _ => hend) hk
  by_cases hl : 4≤v
  · have hg := seven_shift (Nat.pow_le_pow_right (by decide : 0<3) hl) ha
      (Coupled.ternary_parity v) hc hs
    by_cases hk : 11≤v
    · have eq : possible 49 0 s 11=false := by
        rcases hg with ⟨_,h⟩|⟨_,h⟩
        · exact h.symm ▸ p0
        · exact h.symm ▸ p0'
      exact long_impossible (by decide) (by omega) hu hb hd h3 he (pow_dvd_pow 3 hk) eq
    · interval_cases v <;> norm_num at hg
      · exact hf 2 (by rw [show s=1 by omega]; exact p4)
      · exact hf 22 (by rw [show s=3 by omega]; exact p5)
      · exact hf 2 (by rw [show s=1 by omega]; exact p6)
      · exact hf 11 (by rw [show s=3 by omega]; exact p7)
      · exact hf 2 (by rw [show s=1 by omega]; exact p8)
      · exact hf 11 (by rw [show s=3 by omega]; exact p9)
      · exact hf 2 (by rw [show s=1 by omega]; exact p10)
  · interval_cases v <;> norm_num at ha hs
    · rcases show s=3 ∨ s=27 by omega with h|h
      · exact hf 4 (by rw [h]; exact p1)
      · exact hf 2 (by rw [h]; exact p1')
    · rcases show s=1 ∨ s=9 by omega with h|h
      · exact hf 2 (by rw [h]; exact p2)
      · exact hf 2 (by rw [h]; exact p2')
    · exact hf 12 (by rw [show s=3 by omega]; exact p3)

end Tree
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tree.seven_impossible
