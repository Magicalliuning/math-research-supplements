import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Separation of nondegenerate dyadic points on the double-copy conic. -/
namespace OMA.S_half_connected_spanning_subgraphs.Join

private lemma remove_odd (h : ℕ) (a b : ℤ) (ha : a % 2 = 1)
    (hd : (2:ℤ)^h ∣ a*b) : (2:ℤ)^h ∣ b := by
  have ho : Odd a.natAbs := by
    refine ⟨a.natAbs/2, ?_⟩
    omega
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow] at hd
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
  exact ((Nat.coprime_two_left.mpr ho).pow_left h).dvd_of_dvd_mul_left hd

private theorem sign_choice (h : ℕ) (p q : ℤ) (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hd : 4 * ((2:ℤ)^h)^2 ∣ (p-q)*(p+q)) :
    2 * ((2:ℤ)^h)^2 ∣ p-q ∨ 2 * ((2:ℤ)^h)^2 ∣ p+q := by
  have hu : 2 * ((2:ℤ)^h)^2 = 2^(h*2+1) := by rw [pow_succ' (2:ℤ) (h*2),pow_mul]
  have key (x y : ℤ) (he : 4 * ((2:ℤ)^h)^2 ∣ x*y) (hx : x%4 = 2) :
      2 * ((2:ℤ)^h)^2 ∣ y := by
    rw [hu]
    apply remove_odd _ (x/2) _ (by omega)
    obtain ⟨u,hu'⟩ := he
    refine ⟨u,?_⟩
    rw [← hu]
    have hx' : x = 2*(x/2) := by omega
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    calc
      _ = x*y := by rw [← mul_assoc,← hx']
      _ = _ := by rw [hu']; ring
  by_cases hx : (p-q)%4 = 2
  · exact Or.inr (key _ _ hd hx)
  · rw [mul_comm (p-q)] at hd
    exact Or.inl (key _ _ hd (by omega))

private theorem small_unit {x y : ℤ} (he : x^2 = 17*y^2+128^2)
    (hy : -16 < y ∧ y < 16) : y = 0 := by
  have hx : -145 < x ∧ x < 145 := by
    have hy' : y^2 < 16^2 := by nlinarith [mul_pos (show 0 < y+16 by omega) (show 0 < 16-y by omega)]
    constructor <;> by_contra! h <;> nlinarith
  have table : ∀ b : Fin 16, ∀ a : Fin 145,
      a.val^2 = 17*b.val^2+128^2 → b.val = 0 := by decide +kernel
  have h := table ⟨y.natAbs, by omega⟩ ⟨x.natAbs, by omega⟩
  have e : x.natAbs^2 = 17*y.natAbs^2+128^2 := by
    zify
    simp only [sq_abs]
    exact he
  have : y.natAbs = 0 := h e
  omega

/-- The coordinates are (2a/u,b/u), with reduced common denominator u. -/
structure Point (u a b : ℤ) : Prop where
  posA : 0 < a
  posB : 0 < b
  oddA : a % 2 = 1
  oddB : b % 2 = 1
  capA : 2*a < u
  capB : 2*b < u
  norm : 17*a^2 = 4*u^2 + b^2

private lemma cross_zero {u d a b c e : ℤ} (hu : 0 < u) (hd : 0 < d)
    (hf : ∃ f : ℤ, d*f = 64)
    (h1 : 17*a^2 = 4*u^2+b^2) (h2 : 17*c^2 = 4*(u*d)^2+e^2)
    (hb : -(u^2*d) < 2*(a*e-b*c) ∧ 2*(a*e-b*c) < u^2*d)
    (hw : 2*u^2 ∣ a*e-b*c) : a*e-b*c = 0 := by
  obtain ⟨w, hw⟩ := hw
  have hn : (17*a*c-b*e)^2 = 17*(a*e-b*c)^2 + 16*(u^2)^2*d^2 := by
    calc
      _ = 17*(a*e-b*c)^2 + (17*a^2-b^2)*(17*c^2-e^2) := by ring
      _ = _ := by rw [h1,h2]; ring
  have hz : 2*u^2 ∣ 17*a*c-b*e := by
    apply (Int.pow_dvd_pow_iff (n:=2) (by decide)).mp
    rw [hn,hw]
    exact ⟨17*w^2+4*d^2, by ring⟩
  obtain ⟨z,hz⟩ := hz
  have he : z^2 = 17*w^2+4*d^2 := by
    apply mul_left_cancel₀ (show (2*u^2)^2 ≠ 0 by positivity)
    rw [hz,hw] at hn
    linarith only [hn]
  have hwb : -d < 4*w ∧ 4*w < d := by
    rw [hw] at hb
    constructor
    · apply lt_of_mul_lt_mul_left _ (sq_nonneg u)
      linarith only [hb.1]
    · apply lt_of_mul_lt_mul_left _ (sq_nonneg u)
      linarith only [hb.2]
  obtain ⟨f,hf⟩ := hf
  have fp : 0 < f := by nlinarith
  have he' : (z*f)^2 = 17*(w*f)^2+128^2 := by
    rw [mul_pow z,he]
    nlinarith only [congrArg (fun t : ℤ => t^2) hf]
  have hy : -16 < w*f ∧ w*f < 16 := by
    constructor <;> nlinarith only [hf, mul_lt_mul_of_pos_right hwb.1 fp,
      mul_lt_mul_of_pos_right hwb.2 fp]
  have h0 := (mul_eq_zero.mp (small_unit he' hy)).resolve_right fp.ne'
  rw [hw,h0,mul_zero]

end OMA.S_half_connected_spanning_subgraphs.Join

namespace OMA.S_half_connected_spanning_subgraphs.Join

theorem separation {h j : ℕ} {a b c e : ℤ}
    (h1 : Point (2^h) a b) (h2 : Point (2^(h+j)) c e)
    (hj : j ≤ 6) : j = 0 ∧ a = c ∧ b = e := by
  rw [pow_add] at h2
  let u : ℤ := 2^h
  let d : ℤ := 2^j
  have hu : 0 < u := by unfold u; positivity
  have hd : 0 < d := by unfold d; positivity
  have hf : ∃ f : ℤ, d*f = 64 := by
    refine ⟨2^(6-j),?_⟩
    unfold d
    rw [← pow_add,Nat.add_sub_of_le hj]
    decide
  have hn : 17*a^2 = 4*u^2+b^2 := h1.norm
  have hn' : 17*c^2 = 4*(u*d)^2+e^2 := h2.norm
  have hdiv : 4 * u^2 ∣ (a*e-b*c)*(a*e+b*c) := by
    refine ⟨c^2-a^2*d^2, ?_⟩
    calc
      _ = c^2*(17*a^2-b^2) - a^2*(17*c^2-e^2) := by ring
      _ = _ := by rw [hn,hn']; ring
  have hp : a*e % 2 = 1 := by rw [Int.mul_emod, h1.oddA,h2.oddB]; decide
  have hq : b*c % 2 = 1 := by rw [Int.mul_emod, h1.oddB,h2.oddA]; decide
  have bd : 2*(a*e+b*c) < u^2*d := by
    have ba := mul_lt_mul_of_pos_right h1.capA h2.posB
    have bb := mul_lt_mul_of_pos_right h1.capB h2.posA
    have bc := mul_lt_mul_of_pos_left h2.capA hu
    have be := mul_lt_mul_of_pos_left h2.capB hu
    unfold u d at *
    linarith only [ba,bb,bc,be]
  have pp := mul_pos h1.posA h2.posB
  have pq := mul_pos h1.posB h2.posA
  have hdet : a*e-b*c = 0 := by
    rcases sign_choice h _ _ hp hq hdiv with hm|hm
    · exact cross_zero hu hd hf hn hn' (by constructor <;> linarith only [pp,pq,bd]) hm
    · have hs := cross_zero (c:=c) (e:=-e) hu hd hf hn
        (by rw [neg_sq]; exact hn') (by constructor <;> linarith only [pp,pq,bd])
        (by rw [mul_neg,sub_eq_add_neg,← neg_add]; exact dvd_neg.mpr hm)
      linarith only [hs,pp,pq]
  have hc : c = a*d := by
    have hh : c^2 = (a*d)^2 := by
      apply mul_left_cancel₀ (show 4*u^2 ≠ 0 by positivity)
      calc
        _ = c^2*(17*a^2-b^2) := by rw [hn]; ring
        _ = a^2*(17*c^2-e^2) := by
          have hsq := congrArg (fun z : ℤ => z^2) (sub_eq_zero.mp hdet)
          linarith only [hsq]
        _ = _ := by rw [hn']; ring
    nlinarith only [hh, h2.posA, mul_pos h1.posA hd]
  have hj' : j = 0 := by
    by_contra hne
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have : 2 ∣ c := by
      rw [hc]
      unfold d
      rw [hr,pow_succ]
      exact ⟨a * 2^r, by ring⟩
    have := h2.oddA
    omega
  have hd' : d = 1 := by unfold d; rw [hj',pow_zero]
  rw [hd',mul_one] at hc
  refine ⟨hj',hc.symm,?_⟩
  rw [hc,mul_comm b a,← mul_sub] at hdet
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_left h1.posA.ne')).symm

#print axioms separation
end OMA.S_half_connected_spanning_subgraphs.Join
