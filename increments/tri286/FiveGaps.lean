import PeriodMean
import ResidueCost

/-! At gap five a fully occupied opposite residue would coexist with
an empty input residue. Three of the five distance classes then disappear. -/
namespace Tri286.Pairing
open Finset Tri286.Offset OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

lemma extremes (P : ℕ → ℕ) (H d : ℕ) (hd : 0<d)
    (bound : ∀ i, P i ≤ 2)
    (mean : ∀ t ≥ H, count P (t+d)-count P t=d)
    (t : ℕ) (ht : t ≥ H) (bad : P t ≠ 1) :
    (∃ i ≥ H, P i=2) ∧ (∃ j ≥ H, P j=0) := by
  have h := mean t ht
  unfold count at h
  rw [sum_range_add] at h
  have e : (∑ j ∈ range d, (P (t+j):ℤ)) = ∑ _j ∈ range d, (1:ℤ) := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_one]
    omega
  constructor
  · by_contra! low
    have lt : (∑ j ∈ range d, (P (t+j):ℤ)) < ∑ _j ∈ range d, (1:ℤ) := by
      refine sum_lt_sum (fun j _ => ?_) ⟨0,mem_range.mpr hd,?_⟩
      · have := low (t+j) (by omega)
        have := bound (t+j)
        omega
      have := low t ht
      have := bound t
      rw [add_zero]
      omega
    exact lt.ne e
  by_contra! high
  have lt : (∑ _j ∈ range d, (1:ℤ)) < ∑ j ∈ range d, (P (t+j):ℤ) := by
    refine sum_lt_sum (fun j _ => ?_) ⟨0,mem_range.mpr hd,?_⟩
    · have := high (t+j) (by omega)
      omega
    have := high t ht
    rw [add_zero]
    omega
  exact lt.ne e.symm

lemma residue_stable (P : ℕ → ℕ) (H : ℕ)
    (per : ∀ t ≥ H, ∀ k, P (t+k*5)=P t)
    (a b : ℕ) (ha : H≤a) (hb : a≤b) (hp : a%5=b%5) : P b=P a := by
  have he : a+((b-a)/5)*5=b := by omega
  exact he ▸ per a ha ((b-a)/5)

lemma no_extremes {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C H : ℕ)
    (per : ∀ t ≥ H, ∀ k, pair r J C 5 (t+k*5)=pair r J C 5 t)
    (cover : ∀ t ≥ H, src r J C t=mid r J C t+far r J C t)
    (a b : ℕ) (ha : H≤a) (hb : H≤b) (top : pair r J C 5 a=2)
    (bot : pair r J C 5 b=0) : False := by
  have ne : a%5≠b%5 := by
    intro e
    rcases le_total a b with le|le
    · have := residue_stable _ _ per a b ha le e
      omega
    have := residue_stable _ _ per b a hb le e.symm
    omega
  have yfull (z : ℕ) (hz : a≤z) (he : a%5=z%5) :
      far r J C z=1 ∧ mid r J C z=0 := by
    have h := (residue_stable _ _ per _ z ha hz he).trans top
    unfold pair at h
    have := src_le r J C (z+5)
    have := src_le r J C z
    have := cover z (by omega)
    omega
  have empty (z : ℕ) (hz : b+5≤z) (he : b%5=z%5) :
      src r J C z=0 ∧ mid r J C z=0 := by
    have h := (residue_stable _ _ per _ (z-5) hb (by omega) (by omega)).trans bot
    unfold pair at h
    rw [Nat.sub_add_cancel (by omega : 5≤z)] at h
    have := cover z (by omega)
    omega
  let Q := a+b+5
  let M := (range Q).sup r
  let T := a+5*(2*(M+C)+1)
  have have_pre (k : ℕ) : ∃ i, i+J < r i+C ∧ 2*(r i+C)=T+5*k+2*J+i := by
    have he := (yfull (T+5*k) (by dsimp [T];omega) (by dsimp [T];omega)).1
    unfold far at he
    split at he
    · assumption
    omega
  choose x hx using have_pre
  let D (k : ℕ) := r (x k)+C-(x k+J)
  have eq (k : ℕ) : x k+2*D k=T+5*k := by
    have := hx k
    dsimp [D]
    omega
  have xi : Function.Injective x := by
    intro i j e
    have u := (hx i).2
    rw [e] at u
    have := (hx j).2
    omega
  have di : Function.Injective D := by
    intro i j e
    have := (hx i).1
    have := (hx j).1
    dsimp [D] at e
    exact xi (projection_inj_Y r hr _ _ (Or.inl (by omega)))
  obtain ⟨u,w,thin⟩ := two_classes a b ne
  apply no_thin_sequence x D T xi di eq u w
  intro k
  have large : Q ≤ x k := by
    by_contra! e
    have le : r (x k) ≤ M := le_sup (f:=r) (mem_range.mpr e)
    have := (hx k).2
    dsimp [T] at this
    omega
  have bound : a+b+5 ≤ x k := large
  have xmark : src r J C (x k)=1 := if_pos (hx k).1
  have mmark : mid r J C (x k+D k)=1 := by
    apply if_pos
    exact ⟨x k,(hx k).1,by have := (hx k).1;dsimp [D];omega⟩
  have res : (x k+2*D k)%5=a%5 := by rw [eq];dsimp [T];omega
  apply thin
  · intro h
    have := (yfull (x k+D k) (by omega) (by omega)).2
    omega
  · intro h
    have := (empty (x k+D k) (by omega) (by omega)).2
    omega
  intro h
  have := (empty (x k) (by omega) (by omega)).1
  omega

theorem five_pair {v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C : ℕ) (miss : ∀ x, r x+C ≠ x+J) (other : ∀ x, r x+(C+5) ≠ x+J) :
    ∃ H, ∀ x ≥ H, pair r J C 5 x=1 := by
  obtain ⟨H,per,cover,mean⟩ := balanced_period hr J C 5 (by decide) miss other
  refine ⟨H,fun x hx => ?_⟩
  by_contra e
  have bound (i : ℕ) : pair r J C 5 i ≤ 2 :=
    Nat.add_le_add (src_le r J C (i+5)) (far_le r J C i)
  obtain ⟨⟨a,ha,h₁⟩,⟨b,hb,h₂⟩⟩ := extremes _ _ 5 (by decide) bound mean x hx e
  exact no_extremes hr J C H per cover a b ha hb h₁ h₂

end Tri286.Pairing
