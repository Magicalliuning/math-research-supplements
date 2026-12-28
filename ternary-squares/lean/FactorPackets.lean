import MixedEight

namespace HalfRuns
namespace Mixed

/-- A product of factors (1-T^e) with e at least three. -/
def high (T : ℤ) : List ℕ → ℤ
  | [] => 1
  | d::ds => (1-T^(d+3))*high T ds

theorem high_one (T : ℤ) (ds : List ℕ) : high T ds ≡ 1 [ZMOD T^3] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have h : 1-T^(d+3) ≡ 1 [ZMOD T^3] := by
      rw [pow_add]
      exact Int.modEq_iff_dvd.mpr ⟨T^d,by ring⟩
    rw [high]
    simpa using h.mul ih

theorem weight_add (a b T : ℤ) :
    weight a T*weight b T ≡ weight (a+b) T [ZMOD T^3] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-4*a*b*(a+b+1)-a*(2*a+1)*b*(2*b+1)*T,?_⟩
  unfold weight
  ring

theorem weight_linear (T : ℤ) (k : ℕ) :
    ((1-T)^k)^2 ≡ weight (-(k:ℤ)) T [ZMOD T^3] := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [pow_succ (1-T) k,mul_pow,show (1-T)^2=weight (-1) T by unfold weight; ring,
      Nat.cast_succ,neg_add]
    exact (ih.mul_right _).trans (weight_add _ _ _)

/-- The first-order coefficient is p-q. No bounds on the numbers or the
exponents of the other factors. The identity is over the integers. -/
def Packet (T D U : ℤ) (p q : ℕ) : Prop :=
  ∃ left right : List ℕ, U*(1-T)^p*high T left = D*(1-T)^q*high T right

theorem Packet.square {T D U : ℤ} {p q : ℕ} (h : Packet T D U p q) :
    U^2 ≡ D^2*weight ((p:ℤ)-q) T [ZMOD T^3] := by
  obtain ⟨left,right,he⟩ := h
  have h1 := (high_one T left).mul_left (U*(1-T)^p)
  have h2 := (high_one T right).mul_left (D*(1-T)^q)
  rw [he,mul_one] at h1
  rw [mul_one] at h2
  have h3 := (h1.symm.trans h2).pow 2
  rw [mul_pow,mul_pow] at h3
  have h4 := ((weight_linear T p).mul_left (U^2)).symm.trans
    (h3.trans ((weight_linear T q).mul_left (D^2)))
  have h5 := (weight_add (-(p:ℤ)) p T).mul_left (U^2)
  have h6 := (weight_add (-(q:ℤ)) p T).mul_left (D^2)
  rw [neg_add_cancel,show weight 0 T=1 by simp [weight],mul_one,← mul_assoc] at h5
  rw [← mul_assoc,show -(q:ℤ)+p=p-q by ring] at h6
  exact h5.symm.trans ((h4.mul_right _).trans h6)

theorem packet_first {n L x y z w p q : ℕ} (hn : 5≤n) (hs : SFAWindow n x y)
    (hl : 3*n≤L) (hw : SFAWindow L z w)
    (hp : p≤q+4) (hq : q≤p+3)
    (h : Packet (3^n) ((y:ℤ)-x) ((w:ℤ)-z) p q) : SFAFirst L (z^2) := by
  apply first_eight (a:=(p:ℤ)-q) hn hs hl hw (by omega) (by omega)
  rw [mul_comm 3 n,pow_mul]
  exact h.square

end Mixed
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Mixed.high_one
#print axioms HalfRuns.Mixed.weight_add
#print axioms HalfRuns.Mixed.weight_linear
#print axioms HalfRuns.Mixed.Packet.square
#print axioms HalfRuns.Mixed.packet_first
