import Marks13
import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1_H2_R1
namespace FormalThirteen
open scoped Classical
open Finset

set_option maxHeartbeats 1200000 in
private theorem hall_of_val_bound (n T : ℕ)
    (x : {i : Fin (n*n) // ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))} → Fin n × Fin n)
    (hx : Function.Injective x)
    (hbound : ∀ q : Fin (n*n) ≃ Fin n × Fin n,
      (∀ i : {i : Fin (n*n) // ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))}, q i.val = x i) →
      OMA.S_oeis_a261177.val n (fun s => (q.symm s).val + 1) ≤ T) :
    let I := Fin (n*n)
    let S := Fin n × Fin n
    let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
    let Wg (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
    let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
    let R := {s // s ∉ Set.range x}
    let P := {i // ¬C i}
    let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ n*n/2
    let X (s : S) : ℤ := s.1.val
    let Y (s : S) : ℤ := s.2.val
    let a (i : Subtype A) (j : Subtype C) := Wg i.val.val j.val - 1
    let w (i : Subtype A) (s : R) :=
      (∑ j, a i j) * ((X s.val)^2 + (Y s.val)^2) -
      2 * (∑ j, a i j * X (x j)) * X s.val -
      2 * (∑ j, a i j * Y (x j)) * Y s.val
    let b (i : Subtype A) := ∑ j, a i j * ((X (x j))^2 + (Y (x j))^2)
    ∃ (L : Subtype A → Finset R) (u : Subtype A → ℤ) (v : R → ℤ),
      (∀ i, (L i).card = Fintype.card (Subtype A) ∧
        ∀ s, s ∉ L i → ∀ t ∈ L i, w i s ≤ w i t) ∧
      (∀ i, ∀ s ∈ L i, w i s ≤ u i + v s) ∧ (∀ s, 0 ≤ v s) ∧
      (∑ s, ∑ t, D s t) +
      (∑ i : {i // C i}, ∑ j : {j // C j}, (Wg i.val j.val - 1) * D (x i) (x j)) +
      2 * ((∑ i, b i) + (∑ i, u i) + ∑ s, v s) < 2*((T:ℤ)+1) := by
  let I := Fin (n*n)
  let S := Fin n × Fin n
  let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
  let Wg (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
  let R := {s // s ∉ Set.range x}
  let P := {i // ¬C i}
  let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ n*n/2
  let X (s : S) : ℤ := s.1.val
  let Y (s : S) : ℤ := s.2.val
  let a (i : Subtype A) (j : Subtype C) := Wg i.val.val j.val - 1
  let w (i : Subtype A) (s : R) :=
    (∑ j, a i j) * ((X s.val)^2 + (Y s.val)^2) -
    2 * (∑ j, a i j * X (x j)) * X s.val -
    2 * (∑ j, a i j * Y (x j)) * Y s.val
  let b (i : Subtype A) := ∑ j, a i j * ((X (x j))^2 + (Y (x j))^2)
  have e : Nonempty (P ≃ R) := by
    have h := Fintype.card_congr (Equiv.ofInjective x hx)
    have size : Fintype.card I = Fintype.card S := Fintype.card_congr
      (finProdFinEquiv (m:=n) (n:=n)).symm
    refine ⟨Fintype.equivOfCardEq ?_⟩
    unfold P R
    rw [Fintype.card_subtype_compl C,Fintype.card_subtype_compl (fun j => j ∈ Set.range x)]
    exact congrArg₂ Nat.sub size h
  let gain (i : P) (s : R) := ∑ j : Subtype C, (Wg i.val j.val - 1) * D s.val (x j)
  have free : ∀ i, ¬A i → ∀ j, gain i j = 0 := by
    intro i hi j
    apply sum_eq_zero
    intro k _
    have ne : i.val ≠ k.val := fun h => i.property (h.symm ▸ k.property)
    have one : Wg i.val k.val = 1 := by
      rcases not_not.mp i.property with u|p
      · simp [Wg,u]
      have low := OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1.common _ _ ne
      have h := (p.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ (k.val.val+1))).resolve_right
        (by intro eq; exact hi ⟨p.one_lt,eq ▸ low⟩)
      unfold Wg; rw [h]; rfl
    rw [one,sub_self,zero_mul]
  have moment (i : Subtype A) (s : R) : gain i.val s = w i s + b i :=
    OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1.single_row (a i) (fun j => X (x j)) (fun j => Y (x j)) (X s.val) (Y s.val)
  obtain ⟨equiv⟩ := e
  apply (OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1.short_iff A gain equiv free w b moment
    ((∑ s, ∑ t, D s t) + (∑ i : Subtype C, ∑ j : Subtype C,
      (Wg i.val j.val - 1) * D (x i) (x j))) (2*((T:ℤ)+1))).mp
  obtain ⟨u, v, f, feas, eqf⟩ := OMA.R_oeis_a261177_R1_H1_R1_H4_R2.prices equiv gain
  let q : I ≃ S := (Equiv.sumCompl C).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective x hx) f).trans (Equiv.sumCompl (fun s => s ∈ Set.range x)))
  have qc (i : Subtype C) : q i.val = x i := by
    rw [show i.val = Equiv.sumCompl C (.inl i) from rfl]
    unfold q; rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  have qp (i : P) : q i.val = (f i).val := by
    rw [show i.val = Equiv.sumCompl C (.inr i) from rfl]
    unfold q; rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  have hval := hbound q qc
  let σ : Equiv.Perm S := q.symm.trans finProdFinEquiv.symm
  have hfn : (fun s : S => (finProdFinEquiv (σ s)).val + 1) = (fun s : S => (q.symm s).val + 1) := by
    funext s; simp [σ]
  have hval' : OMA.S_oeis_a261177.val n (fun s => (finProdFinEquiv (σ s)).val + 1) ≤ T := by
    rwa [hfn]
  have hsum := (OMA.R_oeis_a261177_R1_H1_R1_H4_R2.undo n T σ).mp hval'
  have qeq : finProdFinEquiv.symm.trans σ.symm = q := by
    apply Equiv.ext; intro i; change q (finProdFinEquiv (finProdFinEquiv.symm i)) = q i
    rw [Equiv.apply_symm_apply]
  change (∑ i, ∑ j, Wg i j * D ((finProdFinEquiv.symm.trans σ.symm) i) ((finProdFinEquiv.symm.trans σ.symm) j)) < _ at hsum
  rw [qeq] at hsum
  have ind : ∀ i j : I, ¬C i → ¬C j → i ≠ j → Wg i j = 1 := by
    intro i j ha hb ij
    rcases not_not.mp ha with ha|ha
    · simp [Wg, ha]
    rcases not_not.mp hb with hb|hb
    · simp [Wg, hb]
    have ne : i.val + 1 ≠ j.val + 1 := fun u => ij (Fin.ext (Nat.succ.inj u))
    have w1 : Nat.gcd (i.val + 1) (j.val + 1) = 1 := (Nat.coprime_primes ha hb).mpr ne
    simp [Wg, w1]
  rw [OMA.R_oeis_a261177_R1_H1_R1_H4_R2.expandPairs C Wg D q
    (fun i j => by unfold Wg; rw [Nat.gcd_comm])
    (fun s t => by unfold D; ring) (fun s => by simp [D]) ind] at hsum
  refine ⟨u, v, feas, ?_⟩
  rw [eqf]
  simp only [qc, qp] at hsum
  exact hsum

open DelacorteRadialBound
theorem outside (q : Label 13 ≃ Cell 13)
    (h : ¬((q 119).1.val = 0 ∨ (q 119).1.val = 12) ∨ ¬((q 119).2.val = 0 ∨ (q 119).2.val = 12)) :
    siteScore q ≤ 3216072 := by
  apply Pack.Marks13.miss q 119 (by decide)
  have tr : ∀ s : Cell 13, Two.corner s →
      (s.1.val = 0 ∨ s.1.val = 12) ∧ (s.2.val = 0 ∨ s.2.val = 12) := by
    unfold Two.corner Two.edge;decide +kernel
  intro ok
  rcases h with h|h
  · exact h (tr _ ok).1
  exact h (tr _ ok).2

set_option maxHeartbeats 1600000 in
theorem solved : OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H3_R1_H2_R1.H2 := by
  intro x hx _ pin
  let i : {j : Fin (13*13) // ¬(j.val+1 = 1 ∨ Nat.Prime (j.val+1))} := ⟨119, by decide⟩
  have out := ((pin i).2 rfl).1
  apply hall_of_val_bound 13 3216080 x hx
  intro q hq
  have a : q 119 = x i := hq i
  have h : ¬((q 119).1.val = 0 ∨ (q 119).1.val = 12) ∨ ¬((q 119).2.val = 0 ∨ (q 119).2.val = 12) := by
    rw [a]; exact not_and_or.mp out
  exact (outside q h).trans (by decide)
end FormalThirteen
#check FormalThirteen.solved
#print axioms FormalThirteen.outside
#print axioms FormalThirteen.solved
