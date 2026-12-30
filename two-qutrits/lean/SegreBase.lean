import SpectralMatrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
open MvPolynomial
namespace Wave.Segre
noncomputable section
abbrev Vars := I3 ⊕ I3
abbrev Big := MvPolynomial Idx ℂ
abbrev Small := MvPolynomial Vars ℂ
def param : Big →ₐ[ℂ] Small := aeval fun p => X (.inl p.1) * X (.inr p.2)
abbrev R := ↥param.range
def φ : Big →ₐ[ℂ] R := param.rangeRestrict

instance ringNoeth : IsNoetherianRing R :=
  isNoetherianRing_of_surjective Big R φ.toRingHom param.rangeRestrict_surjective
def order : Vars → ℕ
  | .inl i => if i=2 then 4 else i.val
  | .inr i => if i=2 then 5 else i.val+2
def eraseAt (n : ℕ) : Small →ₐ[ℂ] Small :=
  aeval fun x => if order x < n then 0 else X x
def chain (n : ℕ) : Ideal R := RingHom.ker ((eraseAt n).comp param.range.val)
instance chain_prime (n : ℕ) : (chain n).IsPrime := RingHom.ker_isPrime _

theorem in_chain (n : ℕ) (p : Big) :
    φ p ∈ chain n ↔ eraseAt n (param p) = 0 := Iff.rfl

theorem mem_var (n : ℕ) (p : Idx) :
    φ (X p) ∈ chain n ↔ order (.inl p.1) < n ∨ order (.inr p.2) < n := by
  rw [in_chain]
  simp only [param,eraseAt,aeval_X,map_mul,mul_eq_zero]
  split_ifs <;> simp_all [X_ne_zero]

theorem chain_lt (n : ℕ) (hn : n < 5) : chain n < chain (n+1) := by
  have e : (eraseAt (n+1)).comp (eraseAt n) = eraseAt (n+1) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hi : order i < n
    · simp [eraseAt,hi]; intro h; omega
    · simp [eraseAt,hi]
  have ex : ∃ p : Idx, min (order (.inl p.1)) (order (.inr p.2)) = n := by
    have h : ∀ d : Fin 5, ∃ p : Idx, min (order (.inl p.1)) (order (.inr p.2)) = d.val := by
      decide +kernel
    exact h ⟨n,hn⟩
  constructor
  · intro x hx
    change eraseAt (n+1) x.val = 0
    change eraseAt n x.val = 0 at hx
    rw [← e,AlgHom.comp_apply,hx,map_zero]
  · obtain ⟨p,hp⟩ := ex
    intro b
    have p1 : φ (X p) ∈ chain (n+1) := (mem_var _ _).mpr (by omega)
    have p2 := (mem_var _ _).mp (b p1)
    omega

theorem vertex_height : 5 ≤ (chain 5).height := by
  have H (n : ℕ) (hn : n ≤ 5) : (n:ℕ∞) ≤ (chain n).height := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (by omega)) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime (chain_lt n (by omega)))
  exact_mod_cast H 5 le_rfl

def zeroEval : Small →ₐ[ℂ] ℂ := aeval (fun _ => 0)
theorem erase_zero : zeroEval.comp ((eraseAt 5).comp param) = aeval (fun _ : Idx => (0:ℂ)) := by
  apply MvPolynomial.algHom_ext
  intro p
  have he : order (.inl p.1) < 5 := (by decide : ∀ a : I3, order (.inl a) < 5) p.1
  simp [param,eraseAt,he]
theorem at_zero {p : Big} (hp : φ p ∈ chain 5) : aeval (fun _ : Idx => (0:ℂ)) p = 0 := by
  rw [← erase_zero,AlgHom.comp_apply,AlgHom.comp_apply,(in_chain _ p).mp hp,map_zero]

theorem rank_one_mins {I : Ideal R} {z : Vec} (hz : z ∈ zeroLocus ℂ (Ideal.comap φ I))
    (i j a b : I3) : z (i,a) * z (j,b) = z (i,b) * z (j,a) := by
  let m : Big := X (i,a)*X (j,b) - X (i,b)*X (j,a)
  have e : φ m = 0 := by
    apply Subtype.ext
    change param m = 0
    simp only [m,param,map_sub,map_mul,aeval_X]
    ring
  have r : m ∈ Ideal.comap φ I := Ideal.mem_comap.mpr (e ▸ I.zero_mem)
  have b := (mem_zeroLocus_iff.mp hz) m r
  simpa [m,sub_eq_zero] using b
theorem rank_one_prod {I : Ideal R} {z : Vec} (hz : z ∈ zeroLocus ℂ (Ideal.comap φ I))
    (hne : z ≠ 0) : ∃ x y : I3 → ℂ, z = fun p => x p.1 * y p.2 := by
  obtain ⟨⟨j,b⟩,hb⟩ := Function.ne_iff.mp hne
  change z (j,b) ≠ 0 at hb
  refine ⟨fun i => z (i,b),fun a => z (j,a)/z (j,b),?_⟩
  funext ⟨i,a⟩
  rw [← mul_div_assoc,eq_div_iff hb]
  exact rank_one_mins hz i j a b


end
end Wave.Segre
#print axioms Wave.Segre.vertex_height
#print axioms Wave.Segre.rank_one_prod
