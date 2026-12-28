import BabaiSeressNilpotentBlocks
import BabaiSeressDenseCriterion
import Mathlib.NumberTheory.Bertrand

/-!
# 两类近似点对作用的统一直径界

把短词球碰撞或下中心列交换子给出的支撑条件接至原 Cayley 图。
指数先于次数、生成集、模型、幂零类和误差预算选定。
-/

namespace BabaiSeressBlockDiameter

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer BabaiSeressBlockProjection
  BabaiSeressNilpotentBlocks BabaiSeressMatchingPinned BabaiSeressQuarterSupport
open scoped Classical

universe u

private theorem factorial_diameter {X : Type*} [Fintype X] [DecidableEq X]
    {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤) :
    (BabaiSeressConjectures.cayleyGraph S).diam≤(Fintype.card X).factorial := by
  have ed : (BabaiSeressConjectures.cayleyGraph S).ediam ≤ (Fintype.card (alternatingGroup X) : ℕ) := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro x y
    obtain ⟨w,wc,hit⟩ := short_transporter gen (1 : alternatingGroup X) (x⁻¹*y)
    have eq : w=x⁻¹*y := by simpa using hit
    simpa [eq] using wc x
  have cap : Fintype.card (alternatingGroup X)≤Fintype.card (Perm X) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  rw [Fintype.card_perm] at cap
  exact (show (BabaiSeressConjectures.cayleyGraph S).diam≤Fintype.card (alternatingGroup X) by
    simpa [SimpleGraph.diam] using ENat.toNat_le_toNat ed (ENat.natCast_ne_top _)).trans cap

theorem quantitative_seed_bound {X : Type*} [Fintype X] [DecidableEq X]
    {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    {n D s E F : ℕ} (size : Fintype.card X=n) (pos : 0<n) (fp : 0<F) (scale : s=64*F)
    (expo : E=(128*s).factorial) {z : alternatingGroup X} (ne : z≠1) (zc : Short S (n^D) z)
    (seed : 4*(z : Perm X).support.card≤n ∨ z*z=1 ∧ F*(z : Perm X).support.card+n≤F*n) :
    let T := 400+4096*s
    let J := max D (520*s)+1+128*s
    (BabaiSeressConjectures.cayleyGraph S).diam≤n^(if T≤n then J+16 else n) := by
  dsimp only
  let T := 400+4096*s
  let J := max D (520*s)+1+128*s
  change _≤n^(if T≤n then J+16 else n)
  by_cases large : T≤n
  · rw [if_pos large]
    have hn : 400≤n := by dsimp only [T] at large; omega
    have hD : D≤J := by dsimp only [J]; omega
    obtain ⟨w,wn,wc,small⟩ : ∃ w : alternatingGroup X, w≠1 ∧ Short S (n^J) w ∧
        4*(w : Perm X).support.card≤n := by
      rcases seed with small|⟨zz,den⟩
      · exact ⟨z,ne,short_mono (Nat.pow_le_pow_right pos hD) zc,small⟩
      · obtain ⟨q,prime,above,below⟩ := Nat.exists_prime_lt_and_le_two_mul (128*s) (by omega)
        have cop : ¬q ∣ E := fun h => above.not_ge (prime.dvd_factorial.mp (expo ▸ h))
        obtain ⟨w,wn,wc,ws⟩ := quarter_with_marker gen zc ne zz fp
          (s := s) (by omega) expo prime.pos cop (by rw [size]; dsimp only [T] at large; omega)
          (by rw [size]; dsimp only [T] at large; omega) (by rwa [size])
        rw [size] at wc ws
        have base := BabaiSeressDenseCriterion.word_budget (q := q) (s := s) (D := D)
          (E := 1) (by omega : 8*1≤n) pos
        rw [Nat.mul_one] at base
        have fac : E≤n^(128*s) := expo ▸ (128*s).factorial_le_pow.trans
          (Nat.pow_le_pow_left (by dsimp only [T] at large; omega) _)
        have cap := Nat.mul_le_mul base fac
        rw [← pow_add] at cap
        exact ⟨w,wn,short_mono (cap.trans (Nat.pow_le_pow_right pos (by dsimp only [J]; omega))) wc,ws⟩
    obtain ⟨c,hc,cc⟩ := three_cycle_of_quarter_support gen (by rwa [size]) w wc wn (by rwa [size])
    have bound := diameter_of_one_short_three_cycle gen (by rw [size]; omega) hc cc
    rw [size] at bound
    have h6 : n^6≤n^J := Nat.pow_le_pow_right pos (by dsimp only [J]; omega)
    have h3 : n^3≤n^J := Nat.pow_le_pow_right pos (by dsimp only [J]; omega)
    have sup : (w : Perm X).support.card≤n := (card_le_univ _).trans_eq size
    have block : 4*(n^J+2*(2*n^6+n^3))*(w : Perm X).support.card^12 ≤ n^(J+13) := calc
      _ ≤ (28*n^J)*n^12 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left sup _)
      _ ≤ (n*n^J)*n^12 := by gcongr; omega
      _ = n^(J+13) := by rw [pow_add]; ring
    have h3' : n^3≤n^(J+13) := Nat.pow_le_pow_right pos (by omega)
    calc
      _ ≤ n*(4*(n^J+2*(2*n^6+n^3))*(w : Perm X).support.card^12+2*n^3) := bound
      _ ≤ n*(3*n^(J+13)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n*(n^2*n^(J+13)) := by gcongr; nlinarith
      _ = n^(J+16) := by rw [pow_add,pow_add]; ring
  · rw [if_neg large]
    have cap := factorial_diameter gen
    rw [size] at cap
    exact cap.trans n.factorial_le_pow

/-- Uniform in all positive degrees. The exponent is linear in the inverse
fixed-point density and in the exponent bounding the cost of the input. -/
theorem linear_density_diameter {X : Type*} [Fintype X] [DecidableEq X]
    {S : Set (alternatingGroup X)} (gen : Subgroup.closure S=⊤)
    {F D : ℕ} (fp : 0<F) (pos : 0<Fintype.card X)
    {z : alternatingGroup X} (ne : z≠1) (zc : Short S (Fintype.card X^D) z)
    (seed : 4*(z : Perm X).support.card≤Fintype.card X ∨
      z*z=1 ∧ F*(z : Perm X).support.card+Fintype.card X≤F*Fintype.card X) :
    (BabaiSeressConjectures.cayleyGraph S).diam≤Fintype.card X^(D+262144*F+400) := by
  have h := quantitative_seed_bound gen rfl pos fp (s := 64*F) rfl rfl ne zc seed
  apply h.trans (Nat.pow_le_pow_right pos ?_)
  split <;> omega

theorem uniform_density_diameter (F D : ℕ) (fp : 0<F) :
    ∃ C : ℕ, ∀ (X : Type u) [Fintype X] [DecidableEq X],
    ∀ (S : Set (alternatingGroup X)), Subgroup.closure S=⊤ → 0<Fintype.card X →
    ∀ z : alternatingGroup X, z≠1 → Short S (Fintype.card X^D) z →
    (4*(z : Perm X).support.card≤Fintype.card X ∨
      z*z=1 ∧ F*(z : Perm X).support.card+Fintype.card X≤F*Fintype.card X) →
    (BabaiSeressConjectures.cayleyGraph S).diam≤Fintype.card X^C := by
  exact ⟨D+262144*F+400,fun _ _ _ _ gen pos _ ne zc seed =>
    linear_density_diameter gen fp pos ne zc seed⟩

theorem uniform_seed_diameter (D : ℕ) : ∃ C : ℕ, ∀ (X : Type u) [Fintype X] [DecidableEq X],
    ∀ (S : Set (alternatingGroup X)), Subgroup.closure S=⊤ → 0<Fintype.card X →
    ∀ z : alternatingGroup X, z≠1 → Short S (Fintype.card X^D) z →
    (4*(z : Perm X).support.card≤Fintype.card X ∨
      z*z=1 ∧ 16*(z : Perm X).support.card+Fintype.card X≤16*Fintype.card X) →
    (BabaiSeressConjectures.cayleyGraph S).diam≤Fintype.card X^C :=
  uniform_density_diameter 16 D (by decide)

theorem uniform_block_diameter : ∃ C : ℕ, ∀ (K : Type u) [Fintype K] [DecidableEq K],
    ∀ (S : Set (alternatingGroup (Points K))), Subgroup.closure S=⊤ →
    4≤Fintype.card (Points K) → ∀ (M : Subgroup (Perm K)) (A : ℕ),
    (∀ r ∈ S, ∃ a : M, (projectionErrors (r : Perm (Points K)) a.val).card≤A) →
    ((∃ R : ℕ, Fintype.card M<(ball S R).card ∧ (32*R+16)*A≤Fintype.card (Points K)) ∨
     (∃ c : ℕ, M.lowerCentralSeries c=⊥ ∧ 16*(commutatorLength c+1)*A≤Fintype.card (Points K))) →
    (BabaiSeressConjectures.cayleyGraph S).diam≤Fintype.card (Points K)^C := by
  obtain ⟨C,valid⟩ := uniform_seed_diameter.{u} 1
  refine ⟨C,?_⟩
  intro K _ _ S gen room M A letters cases
  let n := Fintype.card (Points K)
  have pos : 0<A := positive_error gen room (fun r hr => by
    obtain ⟨a,ha⟩ := letters r hr
    exact ⟨a.val,ha⟩)
  have finish {L : ℕ} {z : alternatingGroup (Points K)} (le : L≤n) (ne : z≠1) (zc : Short S L z)
      (hs : 4*(z : Perm (Points K)).support.card≤n ∨
        z*z=1 ∧ 16*(z : Perm (Points K)).support.card+n≤16*n) :
      (BabaiSeressConjectures.cayleyGraph S).diam≤n^C :=
    valid (Points K) S gen (by omega) z ne (short_mono (by simpa only [pow_one] using le) zc) hs
  rcases cases with ⟨R,large,budget⟩|⟨c,terminal,budget⟩
  · obtain ⟨z,ne,zc,hs⟩ := seed_of_ball gen room M large letters budget
    have h := Nat.le_mul_of_pos_right (32*R+16) pos
    exact finish (by dsimp only [n]; omega) ne zc hs
  · obtain ⟨z,ne,zc,hs⟩ := seed_of_nilpotent_projection gen room M terminal letters budget
    have h := Nat.le_mul_of_pos_right (16*(commutatorLength c+1)) pos
    exact finish (by dsimp only [n]; omega) ne zc hs

theorem uniform_subgroup_diameter (B : ℕ) : ∃ C : ℕ, ∀ (K : Type u) [Fintype K] [DecidableEq K],
    ∀ (S : Set (alternatingGroup (Points K))), Subgroup.closure S=⊤ → 0<Fintype.card (Points K) →
    ∀ (H : Subgroup (alternatingGroup (Points K))) (T : Set H), Subgroup.closure T=⊤ →
    ∀ (M : Subgroup (Perm K)) (c A D : ℕ),
    Subgroup.upperCentralSeries H (c+1)≠⊤ → M.lowerCentralSeries c=⊥ →
    (∀ r ∈ T, Short S D r.val ∧ ∃ a : M, (projectionErrors (r.val : Perm (Points K)) a.val).card≤A) →
    16*(commutatorLength c+1)*A≤Fintype.card (Points K) →
    (2*(commutatorLength c+1))*D≤Fintype.card (Points K)^B →
    (BabaiSeressConjectures.cayleyGraph S).diam≤Fintype.card (Points K)^C := by
  obtain ⟨C,valid⟩ := uniform_seed_diameter.{u} B
  refine ⟨C,?_⟩
  intro K _ _ S gen pos H T genT M c A D deep nil letters budget cost
  obtain ⟨z,ne,zc,seed⟩ := seed_of_subgroup H T genT M deep nil letters budget
  exact valid (Points K) S gen pos z ne (short_mono cost zc) seed

end BabaiSeressBlockDiameter

#print axioms BabaiSeressBlockDiameter.uniform_block_diameter
#print axioms BabaiSeressBlockDiameter.uniform_subgroup_diameter
#print axioms BabaiSeressBlockDiameter.quantitative_seed_bound
#print axioms BabaiSeressBlockDiameter.uniform_density_diameter
#print axioms BabaiSeressBlockDiameter.linear_density_diameter
