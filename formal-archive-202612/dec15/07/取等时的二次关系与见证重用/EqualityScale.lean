import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace EqualityScale

theorem degreeBudget (s f : ℕ) (h : 3 ≤ s) (hf : 2 ≤ f)
    (hdeg : (s-2)*f < s) : s = 3 ∧ f = 2 := by
  have hs := Nat.mul_le_mul_left (s-2) hf
  have hl := Nat.mul_le_mul_right f (show 1 ≤ s-2 by omega)
  omega

theorem boundaryBudget (s f : ℕ) (hf : 2 ≤ f)
    (hdeg : (s-2)*f ≤ s) : s ≤ 4 := by
  have hs := Nat.mul_le_mul_left (s-2) hf
  omega

theorem componentCount (b c o : ℕ)
    (hbc : b ≤ c+2) (hc : c ≤ o+1) : b ≤ o+3 := by omega

theorem rankCharge (new old newTr oldTr : ℕ)
    (ho : oldTr ≤ old)
    (h : newTr + old < oldTr + new) :
    old-oldTr < new-newTr := by omega

theorem stepCount (a b r d : ℕ) (hr : 2 ≤ r) (hd : 1 ≤ d)
    (ha : a ≤ r-1) (hb : b ≤ d-1) : a+b ≤ r+d-2 := by omega

theorem activeBound (a c s r d : ℕ)
    (hc : c ≤ (r+d-2)*(r-1)) (hs : s ≤ r-1) (ha : a ≤ c*s) :
    a ≤ (r+d-2)*(r-1)^2 := by
  rw [sq, ← Nat.mul_assoc]
  exact ha.trans (Nat.mul_le_mul hc hs)

theorem shrink (s r x : ℕ) (hs : 2*s ≤ r) (hx : x ≤ 2*s^3) :
    r*(r-1)^2+x ≤ 2*r^3 := by
  have hu := Nat.pow_le_pow_left hs 3
  have hl := Nat.mul_le_mul_left r (Nat.pow_le_pow_left (Nat.sub_le r 1) 2)
  nlinarith

theorem binomialRatio {F : Type*} [Field F] (a b x y : F) (n : ℕ)
    (hb : b ≠ 0) (hy : y ≠ 0) (hx : a+b*x^n = 0) (hz : a+b*y^n = 0) :
    (x / y)^n = 1 := by
  have he : b*x^n = b*y^n := add_left_cancel (hx.trans hz.symm)
  rw [div_pow,mul_left_cancel₀ hb he,div_self (pow_ne_zero _ hy)]

theorem chainStep (w : ℚ) (j : ℕ) :
    w*(2*w^j) = 2*w^(j+1) := by ring

theorem closure (x y u v : ℝ) (h : x+y=1) :
    u/2*(1+x^2-y^2) = u*x ∧ v/2*(1+y^2-x^2) = v*y := by
  have hy : y = 1-x := by linarith
  rw [hy]
  constructor <;> ring

theorem conic (x y : ℝ) (h : x+y=1) :
    (1-x^2-y^2)^2 = 4*x^2*y^2 := by
  have hy : y = 1-x := by linarith
  rw [hy]
  ring

theorem distinctRanks (l d q b D : ℕ)
    (hs : b=2*D+1) (hl : l+1 ≤ b) (hd : q+2 ≤ d)
    (h : D*(d-q)+q ≤ l) (hD : 2 ≤ D) :
    q=0 ∧ d=2 ∧ l=2*D := by
  have hh := Nat.mul_le_mul_left D (show 2 ≤ d-q by omega)
  have hn := Nat.mul_le_mul_right (d-q-2) hD
  have he : D*(d-q) = D*(d-q-2)+2*D := by
    conv => lhs; rhs; rw [show d-q = (d-q-2)+2 by omega]
    ring
  omega

theorem coordinateBudget {T : Type*} [AddCommGroup T] [Module ℚ T] {d e m : ℕ}
    (x : Fin m → Fin d → T) (w : Fin d → Fin e → T)
    (hw : ∀ i j, x i j = 0 ∨ ∃ k, x i j = w j k)
    (hx : LinearIndependent ℚ x) : m ≤ d*e := by
  classical
  let f : ((Fin d × Fin e) → ℚ) →ₗ[ℚ] (Fin d → T) :=
    { toFun := fun a j => ∑ k, a (j,k) • w j k
      map_add' := by
        intro a b; ext j
        simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro a b; ext j
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,smul_assoc] }
  have lift (i : Fin m) : ∃ a, f a = x i := by
    have rep (j : Fin d) : ∃ c : Fin e → ℚ, ∑ k, c k • w j k = x i j := by
      rcases hw i j with hz | ⟨k,hk⟩
      · refine ⟨0, ?_⟩
        simp [hz]
      · refine ⟨fun t => if t = k then 1 else 0, ?_⟩
        simp [ite_smul,hk]
    choose c hc using rep
    exact ⟨fun p => c p.1 p.2,funext hc⟩
  choose a ha using lift
  have hv : LinearIndependent ℚ (f ∘ a) := by
    rw [show f ∘ a = x from funext ha]
    exact hx
  have hu := (LinearIndependent.of_comp f hv).fintype_card_le_finrank
  simpa only [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] using hu

theorem linearReuse (k D r m : ℕ)
    (hk : r+2*D ≤ k) (hr : 2 ≤ r)
    (hm : 2*D ≤ m+3) (hu : m-1 ≤ 2*(r-2)) : 3*D ≤ k := by omega

theorem upperPower {F : Type*} [Field F] (t c : F) (ht : t ≠ 0)
    (n v a : ℤ) :
    c*t^v/t^(n-a) = c*t^(v-n)*t^a := by
  rw [mul_div_assoc, ← zpow_sub₀ ht, sub_sub_eq_add_sub,
      show v+a-n = v-n+a by omega, zpow_add₀ ht, mul_assoc]

theorem middlePower {F : Type*} [Field F] (t c : F) (ht : t ≠ 0)
    (n e a : ℤ) :
    c*t^e/t^(n-a) = t^(e-n+a)*c := by
  rw [mul_div_assoc, ← zpow_sub₀ ht, show e-(n-a) = e-n+a by omega,mul_comm]

theorem rootCompression {F : Type*} [Field F] (t : F) (ht : t ≠ 0)
    (n f a : ℤ) (c : ℤ → F) (I J : Finset ℤ) :
    ((∑ v ∈ I, c v * t^v) + (∑ e ∈ J, c e * t^e) + c f * t^f) / t^(n-a) =
    (∑ v ∈ I, c v * t^(v-n) * t^a) + (∑ e ∈ J, t^(e-n+a) * c e)
       + c f * t^(-(n-f-a)) := by
  have hd (S : Finset ℤ) :
      (∑ v ∈ S, c v*t^v)/t^(n-a) = ∑ v ∈ S, c v*t^v/t^(n-a) := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [add_div,add_div,hd I,hd J]
  have hu : (∑ v ∈ I, c v*t^v/t^(n-a)) = ∑ v ∈ I, c v*t^(v-n)*t^a :=
    Finset.sum_congr rfl (fun v _ => upperPower t (c v) ht n v a)
  have hm : (∑ e ∈ J, c e*t^e/t^(n-a)) = ∑ e ∈ J, t^(e-n+a)*c e :=
    Finset.sum_congr rfl (fun e _ => middlePower t (c e) ht n e a)
  rw [hu,hm,mul_div_assoc,← zpow_sub₀ ht,show f-(n-a) = -(n-f-a) by omega]

theorem derivativeCompression {F : Type*} [Field F] (t : F) (ht : t ≠ 0)
    (n f a : ℤ) (c B : ℤ → F) (I J : Finset ℤ) (hf : B f = 1) :
    (∑ v ∈ I, (B v-1)*c v*t^v) / t^(n-a)
    + (∑ e ∈ J, (B e-1)*c e*t^e) / t^(n-a)
    + (B f-1)*c f*t^f / t^(n-a) =
    (∑ v ∈ I, (B v-1)*c v*t^(v-n)*t^a)
    + (∑ e ∈ J, (B e-1)*t^(e-n+a)*c e) := by
  have h := rootCompression t ht n f a (fun j => (B j-1)*c j) I J
  rw [add_div,add_div] at h
  rw [h, hf,sub_self, zero_mul, zero_mul,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem wrongFactor :
    let t : ℚ := 2
    let Z := t
    let L := t^(0:ℤ)*Z -5+8/t
    let W := t^(1:ℤ)*Z -5+8/t
    let D := (4-1)*t^(0:ℤ)*Z + (3-1)*(-5)+(2-1)*8/t
    let E := (4-1)*t^(1:ℤ)*Z + (3-1)*(-5)+(2-1)*8/t
    t^4-5*t^3+8*t^2-4*t = 0 ∧ 4*t^3-15*t^2+16*t-4 = 0 ∧
    L = 4/t^2 ∧ W = 3 ∧ D = 0 ∧ E = 6 := by
  norm_num

end EqualityScale
#print axioms EqualityScale.degreeBudget
#print axioms EqualityScale.boundaryBudget
#print axioms EqualityScale.componentCount
#print axioms EqualityScale.rankCharge
#print axioms EqualityScale.stepCount
#print axioms EqualityScale.activeBound
#print axioms EqualityScale.shrink
#print axioms EqualityScale.binomialRatio
#print axioms EqualityScale.chainStep
#print axioms EqualityScale.closure
#print axioms EqualityScale.conic
#print axioms EqualityScale.distinctRanks
#print axioms EqualityScale.coordinateBudget
#print axioms EqualityScale.linearReuse
#print axioms EqualityScale.upperPower
#print axioms EqualityScale.middlePower
#print axioms EqualityScale.rootCompression
#print axioms EqualityScale.derivativeCompression
#print axioms EqualityScale.wrongFactor
