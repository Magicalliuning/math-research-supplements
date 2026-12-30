import BabaiSeressUnorientedPower
import Mathlib.Data.Sym.Sym2

/-! # 固定字母的幂如何限制无向四次幂近似 -/

namespace BabaiSeressLetterPeriods

open Equiv Equiv.Perm Finset BabaiSeressBrokenEdges BabaiSeressDiameterTransfer
open scoped Classical

universe u
variable {X : Type u} [Fintype X] [DecidableEq X]

def NoTwo (p : Perm X) : Prop := ∀ x, p (p x)=x → p x=x

private def edge (p : Perm X) (x : X) : Sym2 X := s(x,p x)
private def edges (p : Perm X) := univ.image (edge p)

omit [Fintype X] [DecidableEq X] in
private theorem edge_inj {p : Perm X} (nt : NoTwo p) : Function.Injective (edge p) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with h|⟨xy,yx⟩
  · exact h.1
  · exact (nt x (by rw [yx,← xy])).symm.trans yx

private theorem edge_mem (a : Perm X) (x y : X) :
    s(x,y) ∈ edges a ↔ y=a x ∨ y=a.symm x := by
  constructor
  · rintro h
    obtain ⟨z,_,hz⟩ := mem_image.mp h
    rcases Sym2.eq_iff.mp hz with ⟨zx,ay⟩|⟨zy,ax⟩
    · exact Or.inl ((congrArg a zx).symm.trans ay).symm
    · exact Or.inr (a.injective ((congrArg a zy.symm).trans (ax.trans (a.apply_symm_apply _).symm)))
  · rintro (rfl|rfl)
    · exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨a.symm x,mem_univ _,Sym2.eq_iff.mpr (Or.inr ⟨rfl,a.apply_symm_apply _⟩)⟩

private theorem edge_difference (a p : Perm X) :
    (breaks a p).image (edge p) = edges p \ edges a := by
  ext e
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,fun h =>
      (edge_mem a x (p x)).mp h |>.elim (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2⟩
  · rintro h
    obtain ⟨hp,ha⟩ := mem_sdiff.mp h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,
      fun f => ha ((edge_mem ..).mpr (Or.inl f)),fun b => ha ((edge_mem ..).mpr (Or.inr b))⟩,rfl⟩

theorem breaks_triangle (a b c : Perm X) (nt : NoTwo c) :
    (breaks a c).card ≤ (breaks a b).card+(breaks b c).card := by
  have inc : edges c \ edges a ⊆ (edges b \ edges a) ∪ (edges c \ edges b) := by
    intro e he
    obtain ⟨hc,ha⟩ := mem_sdiff.mp he
    by_cases hb : e∈edges b
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hb,ha⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hc,hb⟩)
  have le := (card_le_card inc).trans (card_union_le ..)
  rw [← edge_difference,← edge_difference,← edge_difference,
    card_image_of_injective _ (edge_inj nt),card_image_of_injective _ (edge_inj nt)] at le
  exact le.trans (Nat.add_le_add_right card_image_le _)

private theorem follows {a p : Perm X} {x : X} (ok : x∉breaks a p) :
    p x=a x ∨ p x=a.symm x := by
  by_cases h : p x=a x
  · exact Or.inl h
  · exact Or.inr (by by_contra b; exact ok (mem_filter.mpr ⟨mem_univ _,h,b⟩))

private theorem straight {a p : Perm X} (nt : NoTwo p) (k : ℕ) (x : X)
    (first : p x=a x) (clearPath : ∀ j<k, (p^j) x∉breaks a p) : (p^k) x=(a^k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,pow_succ,mul_apply,mul_apply,← first]
    by_cases zero : k=0
    · simp [zero]
    have next := follows (by simpa using clearPath 1 (by omega))
    have forward : p (p x)=a (p x) := by
      rcases next with f|r
      · exact f
      · have twice : p (p x)=x := by simpa only [first,symm_apply_apply] using r
        have fixed := nt x twice
        rw [fixed,first]
    exact ih _ forward (fun j hj => by
      simpa only [pow_succ,mul_apply] using clearPath (j+1) (by omega))

/-- An unbroken path follows a single orientation. A broken edge can spoil
at most `k` starting points when taking the `k`th power. -/
theorem breaks_power (a p : Perm X) (nt : NoTwo p) (k : ℕ) :
    (breaks (a^k) (p^k)).card ≤ k*(breaks a p).card := by
  let E := breaks a p
  let B (i : ℕ) := E.map (p^i).symm.toEmbedding
  have inc : breaks (a^k) (p^k) ⊆ (range k).biUnion B := by
    intro x hx
    by_contra miss
    have clearPath (i) (hi : i<k) : (p^i) x∉E := fun e =>
      miss (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_map.mpr ⟨(p^i) x,e,(p^i).symm_apply_apply _⟩⟩)
    by_cases zero : k=0
    · subst k; exact (mem_filter.mp hx).2.1 rfl
    have start := follows (by simpa only [pow_zero,one_apply] using clearPath 0 (by omega))
    rcases start with f|r
    · exact (mem_filter.mp hx).2.1 (straight nt k x f clearPath)
    · have reverse : breaks a⁻¹ p=E := by
        ext y
        change (_ ∈ univ.filter _) ↔ _ ∈ univ.filter _
        simp only [mem_filter,mem_univ,true_and]
        exact and_comm
      have same := straight (a := a⁻¹) nt k x r (fun i hi => reverse ▸ clearPath i hi)
      rw [inv_pow] at same
      exact (mem_filter.mp hx).2.2 same
  exact (card_le_card inc).trans (card_biUnion_le.trans (by simp [B,E]))

private abbrev conj (s p : Perm X) := s*p*s⁻¹

private theorem conjugate_count (s a p : Perm X) :
    (breaks (conj s a) (conj s p)).card=(breaks a p).card := by
  have eq : breaks (conj s a) (conj s p)=(breaks a p).map s.toEmbedding := by
    ext z
    obtain ⟨x,rfl⟩ := s.surjective z
    change _ ↔ s.toEmbedding x ∈ (breaks a p).map s.toEmbedding
    rw [Finset.mem_map']
    change _ ∈ univ.filter _ ↔ _ ∈ univ.filter _
    simp only [mem_filter,mem_univ,true_and]
    have inv : (conj s a)⁻¹=conj s a⁻¹ := by dsimp [conj]; group
    change (conj s p (s x)≠conj s a (s x) ∧ conj s p (s x)≠(conj s a)⁻¹ (s x)) ↔ _
    rw [inv]
    simp [conj,mul_apply]
  rw [eq,card_map]

omit [Fintype X] [DecidableEq X] in
private theorem conjugate_no_two (s p : Perm X) (nt : NoTwo p) : NoTwo (conj s p) := by
  intro z hz
  obtain ⟨x,rfl⟩ := s.surjective z
  have twice : p (p x)=x := by simpa [conj,mul_apply] using hz
  simp [conj,mul_apply,nt x twice]

/-- Sum of the expansion factors incurred under repeated conjugation. -/
def amplification (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => b*amplification b r+1

theorem iterated_breaks (s g : Perm X) (nt : NoTwo g) (b r : ℕ) :
    (breaks (g^(b^r)) (conj (s^r) g)).card ≤ amplification b r*(breaks (g^b) (conj s g)).card := by
  induction r with
  | zero =>
    simp only [pow_zero,pow_one,conj,one_mul,inv_one,mul_one,amplification,zero_mul]
    simp [breaks]
  | succ r ih =>
    let t := s^r
    let p := conj t g
    have ntp := conjugate_no_two t g nt
    have next : conj (s^(r+1)) g=conj t (conj s g) := by rw [pow_succ]; dsimp [t,conj]; group
    have cp : p^b=conj t (g^b) := (map_pow (MulAut.conj t).toMonoidHom g b).symm
    have last : (breaks (p^b) (conj (s^(r+1)) g)).card=(breaks (g^b) (conj s g)).card := by
      rw [cp,next,conjugate_count]
    have tri := breaks_triangle ((g^(b^r))^b) (p^b) (conj (s^(r+1)) g)
      (conjugate_no_two _ _ nt)
    have bound := breaks_power (g^(b^r)) p ntp b
    rw [last] at tri
    rw [pow_succ b r,pow_mul,amplification,Nat.add_mul,one_mul,Nat.mul_assoc]
    exact tri.trans (Nat.add_le_add_right (bound.trans (Nat.mul_le_mul_left b ih)) _)

private theorem conjugate_distance (t g : Perm X) :
    BabaiSeressSquareSurgery.distance g (conj t g)≤2*t.support.card := by
  have fact : g⁻¹*conj t g=(g⁻¹*t*g)*t⁻¹ := by dsimp [conj]; group
  unfold BabaiSeressSquareSurgery.distance
  rw [fact]
  have c : (g⁻¹*t*g).support.card=t.support.card := by simpa only [inv_inv] using (card_support_conj (σ := g⁻¹) (τ := t))
  have le := (card_le_card (support_mul_le (g⁻¹*t*g) t⁻¹)).trans (card_union_le ..)
  rwa [c,Perm.support_inv,← two_mul] at le

theorem return_breaks (s g : Perm X) (nt : NoTwo g) (b r : ℕ) :
    (breaks (g^(b^r)) g).card ≤ amplification b r*(breaks (g^b) (conj s g)).card+
      2*(s^r).support.card := by
  let a := g^(b^r)
  let p := conj (s^r) g
  have inc : breaks a g ⊆ breaks a p ∪ univ.filter (fun x => g x≠p x) := by
    intro x hx
    by_cases e : g x=p x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by simpa only [← e] using (mem_filter.mp hx).2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  have le := (card_le_card inc).trans (card_union_le ..)
  rw [← BabaiSeressSquareSurgery.distance_eq_card_filter] at le
  exact le.trans (Nat.add_le_add (iterated_breaks s g nt b r) (conjugate_distance ..))

/-- For an involutory letter the exceptional cycles have total size at most
five times the original edge error. A defect in the square costs twice its support. -/
theorem square_letter_periods (s g : Perm X) (nt : NoTwo g) :
    (univ.filter fun x => (g^15) x≠x ∧ (g^17) x≠x).card ≤
      5*(breaks (g^4) (s*g*s⁻¹)).card+2*(s^2).support.card := by
  have inc : (univ.filter fun x => (g^15) x≠x ∧ (g^17) x≠x) ⊆ breaks (g^16) g := by
    intro x hx
    obtain ⟨m,n⟩ := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro eq
      apply m
      apply g.injective
      rw [show (16:ℕ)=1+15 by decide,pow_add,pow_one,mul_apply] at eq
      exact eq.symm
    · intro eq
      have h := congrArg (fun y : X => (g^16) y) eq
      exact n (by rw [show (17:ℕ)=16+1 by decide,pow_succ,mul_apply]; exact h.trans ((g^16).apply_symm_apply x))
  exact (card_le_card inc).trans (return_breaks s g nt 4 2)

theorem support_power_255 (s g : Perm X) (nt : NoTwo g) :
    (g^255).support.card ≤ 5*(breaks (g^4) (s*g*s⁻¹)).card+2*(s^2).support.card := by
  apply (card_le_card ?_).trans (square_letter_periods s g nt)
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro fixed
    apply mem_support.mp hx
    have h := Function.IsFixedPt.perm_pow (show Function.IsFixedPt (g^15 : Perm X) x from fixed) 17
    rw [← pow_mul] at h
    exact h
  · intro fixed
    apply mem_support.mp hx
    have h := Function.IsFixedPt.perm_pow (show Function.IsFixedPt (g^17 : Perm X) x from fixed) 15
    rw [← pow_mul] at h
    exact h

/-- If `g^255` is a derangement, a comparison at the one-eighth threshold
forces the square of the comparison permutation to move at least 3n/16. -/
theorem no_near_involution {s g : Perm X} (nt : NoTwo g) (free : (g^255).support=univ)
    (fit : 8*(breaks (g^4) (s*g*s⁻¹)).card≤Fintype.card X) :
    3*Fintype.card X≤16*(s^2).support.card := by
  have bound := support_power_255 s g nt
  rw [free,card_univ] at bound
  omega

end BabaiSeressLetterPeriods

#print axioms BabaiSeressLetterPeriods.breaks_triangle
#print axioms BabaiSeressLetterPeriods.breaks_power
#print axioms BabaiSeressLetterPeriods.iterated_breaks
#print axioms BabaiSeressLetterPeriods.square_letter_periods
#print axioms BabaiSeressLetterPeriods.support_power_255
#print axioms BabaiSeressLetterPeriods.no_near_involution
