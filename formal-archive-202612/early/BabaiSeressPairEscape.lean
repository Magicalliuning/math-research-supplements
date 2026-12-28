import BabaiSeressMatchingPinned
import BabaiSeressQuarterSupport

/-!
# 几乎逐对作用的词与小支撑词

参照对合可以是奇置换，也无须知道它的原字长。若一个短词大多把点留在
自身所在的点对内，就考察它的平方。若平方为恒等，再用一个与参照对合
几乎交换、与该短词不交换的短词检测偏差。
-/

namespace BabaiSeressPairEscape

open Equiv Equiv.Perm Finset BabaiSeressDiameterTransfer
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

def errors (p t : Perm X) : Finset X := univ.filter fun x => p x≠x ∧ p x≠t x

def differs (a b : Perm X) : Finset X := univ.filter fun x => a x≠b x

theorem square_bound (p t : Perm X) (tt : t*t=1) :
    (p*p).support.card ≤ 2*(errors p t).card := by
  let E := errors p t
  have inc : (p*p).support ⊆ E ∪ E.map p.symm.toEmbedding := by
    intro x hx
    by_contra miss
    have ex : x∉E := fun h => miss (mem_union_left _ h)
    have epx : p x∉E := fun h => miss (mem_union_right _
      (mem_map.mpr ⟨p x,h,p.symm_apply_apply _⟩))
    have good {y : X} (hy : y∉E) : p y=y ∨ p y=t y := by
      by_contra! bad
      exact hy (mem_filter.mpr ⟨mem_univ _,bad⟩)
    apply mem_support.mp hx
    change p (p x)=x
    rcases good ex with fixed|pair
    · rw [fixed,fixed]
    · rcases good epx with fixed|next
      · exact fixed.trans (p.injective fixed)
      · rw [next,pair]
        exact congrArg (fun f : Perm X => f x) tt
  have cap := (card_le_card inc).trans (card_union_le ..)
  simpa only [card_map,two_mul] using cap

private theorem commute_bound (p r t : Perm X) :
    (differs (p*r) (r*p)).card ≤ 2*(differs p t).card+(differs (t*r) (r*t)).card := by
  let D := differs p t
  let B := differs (t*r) (r*t)
  have inc : differs (p*r) (r*p) ⊆ (D ∪ D.map r.symm.toEmbedding) ∪ B := by
    intro x hx
    by_contra miss
    have outside (h : x∈D ∪ D.map r.symm.toEmbedding) := miss (mem_union_left B h)
    have same (y : X) (hy : y∉D) : p y=t y := by
      by_contra bad
      exact hy (mem_filter.mpr ⟨mem_univ _,bad⟩)
    have a := same x (fun h => outside (mem_union_left _ h))
    have b := same (r x) (fun h => outside (mem_union_right _
      (mem_map.mpr ⟨r x,h,r.symm_apply_apply _⟩)))
    have c : t (r x)=r (t x) := by
      by_contra bad
      exact miss (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,bad⟩))
    exact (mem_filter.mp hx).2 (b.trans (c.trans (congrArg r a.symm)))
  have h := (card_le_card inc).trans (card_union_le ..)
  have h' := card_union_le D (D.map r.symm.toEmbedding)
  rw [card_map] at h'
  change _ ≤ 2*D.card+B.card
  omega

/-- `r` is allowed to break some of the reference pairs. The estimates
use only the original costs of `w` and `r`. -/
theorem quarter_or_dense {S : Set (alternatingGroup X)} {L D : ℕ}
    (w r : alternatingGroup X) (wc : Short S L w) (rc : Short S D r)
    (escape : ¬Commute w r) (t : Perm X) (tt : t*t=1)
    (few : 16*(errors (w : Perm X) t).card+
      8*(differs (t*(r : Perm X)) ((r : Perm X)*t)).card ≤ Fintype.card X) :
    (∃ z : alternatingGroup X, z≠1 ∧ Short S (2*(L+D)) z ∧
      4*(z : Perm X).support.card≤Fintype.card X) ∨
    w≠1 ∧ w*w=1 ∧ 16*(w : Perm X).support.card+Fintype.card X≤16*Fintype.card X := by
  classical
  let p : Perm X := w
  let k : Perm X := r
  let A := univ.filter (fun x : X => p x=x)
  let E := errors p t
  let B := differs (t*k) (k*t)
  change 16*E.card+8*B.card ≤ _ at few
  by_cases sq : w*w=1
  · have nz : w≠1 := by rintro rfl; exact escape (Commute.one_left _)
    have partition : A.card+p.support.card=Fintype.card X := by
      simpa only [A,support,card_univ] using univ.card_filter_add_card_filter_not (fun x : X => p x=x)
    by_cases fixed : Fintype.card X≤16*A.card
    · right
      exact ⟨nz,sq,by change 16*p.support.card+_≤_; omega⟩
    · left
      let z := (w*r)⁻¹*(r*w)
      have zne : z≠1 := fun eq => escape (inv_mul_eq_one.mp eq)
      have bound : (differs p t).card≤A.card+E.card := by
        apply (card_le_card (t := A ∪ E) ?_).trans (card_union_le ..)
        intro x hx
        by_cases eq : p x=x
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,eq,(mem_filter.mp hx).2⟩)
      have eq : (z : Perm X).support=differs (p*k) (k*p) := by
        ext x
        rw [mem_support]
        change (p*k).symm ((k*p) x)≠x ↔ x ∈ univ.filter _
        simp only [mem_filter,mem_univ,true_and]
        exact not_congr ((Equiv.symm_apply_eq (p*k)).trans eq_comm)
      have cap := commute_bound p k t
      refine ⟨z,zne,short_mono (by omega) (short_mul (short_inv (short_mul wc rc)) (short_mul rc wc)),?_⟩
      rw [eq]
      dsimp only [B] at few
      omega
  · left
    refine ⟨w*w,sq,short_mono (by omega) (short_mul wc wc),?_⟩
    have h := square_bound p t tt
    change 4*(p*p).support.card≤_
    change (p*p).support.card≤2*E.card at h
    omega

/-- It suffices that inexpensive permutations commuting with the
reference involution can take each point to at least half the domain. -/
theorem wide_orbit {S : Set (alternatingGroup X)} {L D : ℕ}
    (w : alternatingGroup X) (wc : Short S L w) (ne : w≠1)
    (t : Perm X) (tt : t*t=1) (other : (w : Perm X)≠t)
    (few : 16*(errors (w : Perm X) t).card≤Fintype.card X)
    (wide : ∀ x : X, ∃ Y : Finset X, Fintype.card X≤2*Y.card ∧
      ∀ y ∈ Y, ∃ g : alternatingGroup X, Short S D g ∧ Commute (g : Perm X) t ∧ (g : Perm X) x=y) :
    (∃ z : alternatingGroup X, z≠1 ∧ Short S (2*(L+D)) z ∧
      4*(z : Perm X).support.card≤Fintype.card X) ∨
    w≠1 ∧ w*w=1 ∧ 16*(w : Perm X).support.card+Fintype.card X≤16*Fintype.card X := by
  classical
  let p : Perm X := w
  by_cases sq : w*w=1
  · by_cases dense : 16*p.support.card+Fintype.card X≤16*Fintype.card X
    · exact Or.inr ⟨ne,sq,dense⟩
    let F := univ.filter (fun x : X => p x=x)
    have eq : F.card+p.support.card=Fintype.card X := by
      simpa only [F,support,card_univ] using univ.card_filter_add_card_filter_not (fun x : X => p x=x)
    obtain ⟨x,hx⟩ : ∃ x, p x≠t x := by
      by_contra! agree
      exact other (Equiv.ext agree)
    obtain ⟨Y,large,move⟩ := wide x
    have inc : differs p t ⊆ F ∪ errors p t := by
      intro y hy
      by_cases fixed : p y=y
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fixed⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fixed,(mem_filter.mp hy).2⟩)
    have cap := (card_le_card inc).trans (card_union_le ..)
    change 16*(errors p t).card≤_ at few
    obtain ⟨y,hy,outside⟩ := exists_mem_notMem_of_card_lt_card
      (show (differs p t).card < Y.card by omega)
    have at_y : p y=t y := by
      by_contra bad
      exact outside (mem_filter.mpr ⟨mem_univ _,bad⟩)
    obtain ⟨g,gc,gt,hit⟩ := move y hy
    have notcomm : ¬Commute w g := by
      intro maybe
      apply hx
      apply (g : Perm X).injective
      calc
        _ = p ((g : Perm X) x) := congrArg (fun u : alternatingGroup X => (u : Perm X) x) maybe.eq.symm
        _ = t ((g : Perm X) x) := hit.symm ▸ at_y
        _ = _ := congrArg (fun u : Perm X => u x) gt.eq.symm
    have zero : differs (t*(g : Perm X)) ((g : Perm X)*t)=∅ := by
      simp [differs,gt.eq]
    exact quarter_or_dense w g wc gc notcomm t tt (by rw [zero]; simpa using few)
  · left
    refine ⟨w*w,sq,short_mono (by omega) (short_mul wc wc),?_⟩
    have h := square_bound p t tt
    change 4*(p*p).support.card≤_
    change 16*(errors p t).card≤_ at few
    omega

def mate (K : Type*) : Perm (K × ZMod 2) :=
  (Equiv.refl K).prodCongr (Equiv.addRight 1)

/-- Type `K` labels pairs. A short lift over a transitive family of maps
on these labels supplies the wide orbit, independently of its fiber flips. -/
theorem pair_transport {K : Type*} [Fintype K] [DecidableEq K]
    {S : Set (alternatingGroup (K × ZMod 2))} {L D : ℕ}
    (w : alternatingGroup (K × ZMod 2)) (wc : Short S L w) (ne : w≠1)
    (other : (w : Perm (K × ZMod 2))≠mate K)
    (few : 16*(univ.filter (fun z : K × ZMod 2 => ((w : Perm _) z).1≠z.1)).card≤
      Fintype.card (K × ZMod 2))
    (move : ∀ a b : K, ∃ g : alternatingGroup (K × ZMod 2), Short S D g ∧
      Commute (g : Perm _) (mate K) ∧ ∀ i : ZMod 2, ((g : Perm _) (a,i)).1=b) :
    (∃ z : alternatingGroup (K × ZMod 2), z≠1 ∧ Short S (2*(L+D)) z ∧
      4*(z : Perm (K × ZMod 2)).support.card≤Fintype.card (K × ZMod 2)) ∨
    w≠1 ∧ w*w=1 ∧ 16*(w : Perm (K × ZMod 2)).support.card+Fintype.card (K × ZMod 2)≤
      16*Fintype.card (K × ZMod 2) := by
  classical
  let t := mate K
  have square : t*t=1 := by
    ext ⟨x,i⟩
    · rfl
    · change i+1+1=i
      exact (by decide : ∀ j : ZMod 2, j+1+1=j) i
  apply wide_orbit w wc ne t square other
  · apply (Nat.mul_le_mul_left _ (card_le_card ?_)).trans few
    intro z hz
    obtain ⟨hn,ht⟩ := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _,fun first => ?_⟩
    have binary : ∀ i j : ZMod 2, i=j ∨ i=j+1 := by decide
    rcases binary (((w : Perm _) z).2) z.2 with same|same
    · exact hn (Prod.ext first same)
    · exact ht (Prod.ext first same)
  · rintro ⟨x,i⟩
    choose g gc ct hit using move x
    let e : K ↪ K × ZMod 2 := ⟨fun y => (g y : Perm _) (x,i),fun a b eq =>
      (hit a i).symm.trans ((congrArg Prod.fst eq).trans (hit b i))⟩
    refine ⟨univ.map e,by simp [ZMod.card,Nat.mul_comm],?_⟩
    intro y hy
    obtain ⟨b,_,rfl⟩ := mem_map.mp hy
    exact ⟨g b,gc b,ct b,rfl⟩

end BabaiSeressPairEscape

#print axioms BabaiSeressPairEscape.square_bound
#print axioms BabaiSeressPairEscape.quarter_or_dense
#print axioms BabaiSeressPairEscape.wide_orbit
#print axioms BabaiSeressPairEscape.pair_transport
